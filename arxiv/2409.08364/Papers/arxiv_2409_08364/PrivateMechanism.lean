module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Benvenuti, Brendan Bialy, Miriam
   Dennis, Matthew Hale, "Guaranteed Feasibility in Differentially Private Linearly Constrained
   Convex Optimization", arXiv:2409.08364 (v1), https://arxiv.org/abs/2409.08364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2409_08364.ProblemSetup

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Algorithm 1, Privacy Guarantee (Theorem 1), and Guaranteed Feasibility (Theorem 2)

Formalization of Algorithm 1 (`\label{algo:solve}`), the privatization map
`\eqref{eq:tildeaij}`–`\eqref{eq:abarpost}`, Problem `(DP-P)` (`\eqref{opt:DP}`), Theorem 1
(`\label{thm:privacy}`), and Theorem 2 (`\label{lem:feasible}`) of Benvenuti, Bialy, Dennis, and
Hale, *Guaranteed Feasibility in Differentially Private Linearly Constrained Convex Optimization*
(`arXiv:2409.08364v1`).

## Main declarations

- `Papers.«arxiv-2409.08364».rowNonzeroCount`,
  `Papers.«arxiv-2409.08364».SameZeroSupport`,
  `Papers.«arxiv-2409.08364».rowTruncationRadius`,
  `Papers.«arxiv-2409.08364».perturbMatrixRaw`,
  `Papers.«arxiv-2409.08364».perturbMatrix`,
  `Papers.«arxiv-2409.08364».noiseSupportBox`: Algorithm 1 deterministic noise-to-matrix maps.
- `Papers.«arxiv-2409.08364».noiseRowMeasure`,
  `Papers.«arxiv-2409.08364».noiseMatrixMeasure`,
  `Papers.«arxiv-2409.08364».privatizeRowRawMeasure`,
  `Papers.«arxiv-2409.08364».privatizeMatrixRawMeasure`,
  `Papers.«arxiv-2409.08364».privatizeMatrixMeasure`: probability laws induced by Algorithm 1.
- `Papers.«arxiv-2409.08364».algorithm1_privacy`,
  `Papers.«arxiv-2409.08364».algorithm1_solution_privacy`,
  `Papers.«arxiv-2409.08364».sameZeroSupport_of_matrixAdjacent_of_rowNonzeroCount_eq`,
  `Papers.«arxiv-2409.08364».algorithm1_privacy_of_rowNonzeroCount_eq`: repaired Theorem 1
  (`\label{thm:privacy}`) requiring `\delta \in (0, 1/2)` and shared public zero pattern
  (`SameZeroSupport`, or equal row nonzero counts under `matrixAdjacent`).
- `Papers.«arxiv-2409.08364».primalFeasibleSet_privatized_subset_original`,
  `Papers.«arxiv-2409.08364».primalFeasibleSet_supremumMatrix_subset_privatized`,
  `Papers.«arxiv-2409.08364».primalFeasibleSet_supremumMatrix_eq_iInter`,
  `Papers.«arxiv-2409.08364».privatizedProblem_feasible_and_subset`,
  `Papers.«arxiv-2409.08364».privatizedProblem_feasible_and_attained`,
  `Papers.«arxiv-2409.08364».privatizedProblem_feasible_and_attained_of_commonPrimalFeasible`:
  unconditional containment and repaired Theorem 2 (`\label{lem:feasible}`).

## Source correspondence

- `ACC/LCSS/3-Private_Constraints.tex` and `ACC/LCSS/5-Appendix.tex`:
  - `\eqref{eq:tildeaij}`, `\eqref{eq:abarpost}`, `\label{algo:solve}`, `\eqref{opt:DP}`:
    `rowNonzeroCount`, `rowTruncationRadius`, `perturbMatrixRaw`, `perturbMatrix`,
    `privatizeMatrixMeasure`.
  - `\label{thm:privacy}` (`\label{pf:privacy}`): `algorithm1_privacy`,
    `algorithm1_solution_privacy`, `sameZeroSupport_of_matrixAdjacent_of_rowNonzeroCount_eq`,
    `algorithm1_privacy_of_rowNonzeroCount_eq`.
  - `\label{lem:feasible}` (`\label{pf:feasible}`): `primalFeasibleSet_privatized_subset_original`,
    `primalFeasibleSet_supremumMatrix_subset_privatized`,
    `primalFeasibleSet_supremumMatrix_eq_iInter`, `privatizedProblem_feasible_and_subset`,
    `privatizedProblem_feasible_and_attained`,
    `privatizedProblem_feasible_and_attained_of_commonPrimalFeasible`.

## Formalization notes

- Theorem 1 (`\label{thm:privacy}`) states `\delta \in [0, 1/2)`, including `\delta = 0`, where
  `s_i` is undefined and bounded-support mechanisms cannot satisfy `(\varepsilon, 0)`-DP;
  `algorithm1_privacy` requires `0 < \delta` and `SameZeroSupport` (matching the paper's convention
  that zero entries are public).
- Theorem 2 (`\label{lem:feasible}`) omits `x \ge 0` from Assumption 3 (`\label{ass:feast}`) and
  claims `\{x : \bar{A} x \le b\} = \bigcap_{A \in \mathscr{A}} \{x : A x \le b\}` without
  requiring `\bar{A} \in \overline{\mathscr{A}}` (both fail in `Counterexamples.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory LinearProgramming Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2409_08364

/-! ### Algorithm 1 parameters, support patterns, and perturbation maps -/

section Algorithm1Defs

/-- Number `n_i^0` of nonzero entries in row `i` of `A` (Algorithm 1, line 3). -/
def rowNonzeroCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card

/-- Unfolding formula for `rowNonzeroCount`. -/
lemma rowNonzeroCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNonzeroCount A i = (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card :=
  rfl

/-- `rowNonzeroCount A i ≤ n`. -/
lemma rowNonzeroCount_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNonzeroCount A i ≤ n := by
  simpa [rowNonzeroCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ A i j ≠ 0)

/-- If `A i j ≠ 0`, then `1 ≤ rowNonzeroCount A i`. -/
lemma one_le_rowNonzeroCount_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    1 ≤ rowNonzeroCount A i := by
  rw [rowNonzeroCount_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩⟩

/-- If `rowNonzeroCount A i = 0`, then every entry in row `i` vanishes. -/
lemma eq_zero_of_rowNonzeroCount_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} (hz : rowNonzeroCount A i = 0) (j : Fin n) : A i j = 0 := by
  by_contra hne
  have h1 := one_le_rowNonzeroCount_of_ne_zero hne
  omega

/-- Shared sparsity pattern predicate: `A` and `A'` vanish at the exact same `(i, j)` entries
(Section 3 treats zero entries as public non-interaction structure). -/
def SameZeroSupport {m n : ℕ} (A A' : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, A i j = 0 ↔ A' i j = 0

/-- Unfolding formula for `SameZeroSupport`. -/
lemma sameZeroSupport_def {m n : ℕ} (A A' : Matrix (Fin m) (Fin n) ℝ) :
    SameZeroSupport A A' = (∀ i : Fin m, ∀ j : Fin n, A i j = 0 ↔ A' i j = 0) :=
  rfl

/-- Characterization of `SameZeroSupport`. -/
@[simp, grind =]
lemma sameZeroSupport_iff {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℝ} :
    SameZeroSupport A A' ↔ ∀ i : Fin m, ∀ j : Fin n, A i j = 0 ↔ A' i j = 0 :=
  Iff.rfl

/-- Matrices with the same zero support have equal row nonzero counts. -/
lemma rowNonzeroCount_eq_of_sameZeroSupport {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : SameZeroSupport A A') (i : Fin m) :
    rowNonzeroCount A i = rowNonzeroCount A' i := by
  rw [rowNonzeroCount_def, rowNonzeroCount_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hsupp i j]

/-- Calibrated truncation radius `s_i = (k / ε) * log (n_i^0 * (e^ε - 1) / δ + 1)`
(Algorithm 1, line 4). -/
def rowTruncationRadius (k ε δ : ℝ) (n0 : ℕ) : ℝ :=
  (k / ε) * Real.log ((n0 : ℝ) * (Real.exp ε - 1) / δ + 1)

/-- Unfolding formula for `rowTruncationRadius`. -/
lemma rowTruncationRadius_def (k ε δ : ℝ) (n0 : ℕ) :
    rowTruncationRadius k ε δ n0 =
      (k / ε) * Real.log ((n0 : ℝ) * (Real.exp ε - 1) / δ + 1) :=
  rfl

/-- At `n0 = 0`, `rowTruncationRadius k ε δ 0 = 0`. -/
@[simp]
lemma rowTruncationRadius_zero (k ε δ : ℝ) : rowTruncationRadius k ε δ 0 = 0 := by
  simp [rowTruncationRadius_def]

/-- When `1 ≤ n0`, `0 < k`, `0 < ε`, and `0 < δ ≤ 1`, `k ≤ rowTruncationRadius k ε δ n0`. -/
lemma le_rowTruncationRadius {k ε δ : ℝ} {n0 : ℕ} (hn : 1 ≤ n0)
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    k ≤ rowTruncationRadius k ε δ n0 :=
  sensitivity_le_truncatedLaplaceRadius hε hδ0 hδ1 hk (Nat.one_le_cast.mpr hn)

/-- `0 ≤ rowTruncationRadius k ε δ n0` for `0 ≤ k`, `0 < ε`, `0 < δ`. -/
lemma rowTruncationRadius_nonneg {k ε δ : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) (hδ0 : 0 < δ)
    (n0 : ℕ) : 0 ≤ rowTruncationRadius k ε δ n0 := by
  rw [rowTruncationRadius_def]
  refine mul_nonneg (div_nonneg hk hε.le) (Real.log_nonneg ?_)
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
  have hterm : 0 ≤ (n0 : ℝ) * (Real.exp ε - 1) / δ := by positivity
  linarith

/-- For `1 ≤ n0`, `0 < k`, `0 < ε`, and `0 < δ`, `0 < rowTruncationRadius k ε δ n0`. -/
lemma rowTruncationRadius_pos {k ε δ : ℝ} {n0 : ℕ} (hn : 1 ≤ n0)
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    0 < rowTruncationRadius k ε δ n0 := by
  rw [rowTruncationRadius_def]
  refine mul_pos (div_pos hk hε) (Real.log_pos ?_)
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hn' : (0 : ℝ) < n0 := Nat.cast_pos.mpr hn
  have hpos : 0 < (n0 : ℝ) * (Real.exp ε - 1) / δ := by positivity
  linarith

/-- Raw perturbed matrix `\tilde{a}_{i,j}^0 = a_{i,j}^0 + s_i + z_{i,j}` on nonzero entries and
`0` on zero entries (`\eqref{eq:tildeaij}`). -/
def perturbMatrixRaw {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if A i j = 0 then 0 else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j

/-- Unfolding formula for `perturbMatrixRaw`. -/
lemma perturbMatrixRaw_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    perturbMatrixRaw A k ε δ Z =
      Matrix.of fun i j ↦
        if A i j = 0 then 0
        else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j :=
  rfl

/-- Evaluation formula for `perturbMatrixRaw`. -/
@[simp, grind =]
lemma perturbMatrixRaw_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    perturbMatrixRaw A k ε δ Z i j =
      if A i j = 0 then 0
      else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j :=
  rfl

/-- Clamped privatized matrix `\tilde{A}` from Algorithm 1 (`\eqref{eq:abarpost}`): nonzero entries
are replaced by `\min\{a_{i,j} + s_i + z_{i,j}, \bar{A}_{i,j}\}` and zero entries remain `0`. -/
def perturbMatrix {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if A i j = 0 then 0
    else min (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j) (Abar i j)

/-- Unfolding formula for `perturbMatrix`. -/
lemma perturbMatrix_def {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    perturbMatrix A Abar k ε δ Z =
      Matrix.of fun i j ↦
        if A i j = 0 then 0
        else min (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j) (Abar i j) :=
  rfl

/-- Evaluation formula for `perturbMatrix`. -/
@[simp, grind =]
lemma perturbMatrix_apply {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    perturbMatrix A Abar k ε δ Z i j =
      if A i j = 0 then 0
      else min (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j) (Abar i j) :=
  rfl

/-- Clamping operator mapping a raw matrix `M` to `\tilde{A}` while keeping zero entries fixed. -/
def clampMatrix {m n : ℕ} (zeroMask : Fin m → Fin n → Prop)
    (Abar M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    @ite ℝ (zeroMask i j) (Classical.propDecidable _) 0 (min (M i j) (Abar i j))

/-- Unfolding formula for `clampMatrix`. -/
lemma clampMatrix_def {m n : ℕ} (zeroMask : Fin m → Fin n → Prop)
    (Abar M : Matrix (Fin m) (Fin n) ℝ) :
    clampMatrix zeroMask Abar M =
      Matrix.of fun i j ↦
        @ite ℝ (zeroMask i j) (Classical.propDecidable _) 0 (min (M i j) (Abar i j)) :=
  rfl

/-- Evaluation formula for `clampMatrix`. -/
@[simp, grind =]
lemma clampMatrix_apply {m n : ℕ} (zeroMask : Fin m → Fin n → Prop)
    (Abar M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    clampMatrix zeroMask Abar M i j =
      @ite ℝ (zeroMask i j) (Classical.propDecidable _) 0 (min (M i j) (Abar i j)) :=
  rfl

/-- `clampMatrix` is continuous and hence Borel measurable. -/
lemma measurable_clampMatrix {m n : ℕ} (zeroMask : Fin m → Fin n → Prop)
    (Abar : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (clampMatrix zeroMask Abar) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  change Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦
    @ite ℝ (zeroMask i j) (Classical.propDecidable _) 0 (min (M i j) (Abar i j))
  by_cases hij : zeroMask i j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact Matrix.measurable_apply.min measurable_const

/-- `perturbMatrix` factors as `clampMatrix` composed with `perturbMatrixRaw`. -/
lemma perturbMatrix_eq_clampMatrix {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    perturbMatrix A Abar k ε δ Z =
      clampMatrix (fun i j ↦ A i j = 0) Abar (perturbMatrixRaw A k ε δ Z) := by
  ext i j
  by_cases h0 : A i j = 0 <;> simp [clampMatrix_apply, h0]

/-- Noise box support condition `-s_i ≤ Z i j ≤ s_i` for all entries `(i, j)`. -/
def noiseSupportBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Z | ∀ i j, Z i j ∈ Set.Icc
    (-(rowTruncationRadius k ε δ (rowNonzeroCount A i)))
    (rowTruncationRadius k ε δ (rowNonzeroCount A i))}

/-- Unfolding formula for `noiseSupportBox`. -/
lemma noiseSupportBox_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    noiseSupportBox A k ε δ =
      {Z | ∀ i j, Z i j ∈ Set.Icc
        (-(rowTruncationRadius k ε δ (rowNonzeroCount A i)))
        (rowTruncationRadius k ε δ (rowNonzeroCount A i))} :=
  rfl

/-- Characterization of `noiseSupportBox`. -/
@[simp, grind =]
lemma mem_noiseSupportBox_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {k ε δ : ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} :
    Z ∈ noiseSupportBox A k ε δ ↔
      ∀ i j, Z i j ∈ Set.Icc
        (-(rowTruncationRadius k ε δ (rowNonzeroCount A i)))
        (rowTruncationRadius k ε δ (rowNonzeroCount A i)) :=
  Iff.rfl

/-- `noiseSupportBox` is Borel measurable. -/
lemma measurableSet_noiseSupportBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    MeasurableSet (noiseSupportBox A k ε δ) := by
  have heq : noiseSupportBox A k ε δ =
      ⋂ i : Fin m, ⋂ j : Fin n, (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z i j) ⁻¹'
        Set.Icc (-(rowTruncationRadius k ε δ (rowNonzeroCount A i)))
          (rowTruncationRadius k ε δ (rowNonzeroCount A i)) := by
    ext Z
    simp [noiseSupportBox_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage Matrix.measurable_apply

/-- On `noiseSupportBox`, whenever `A ≤ Abar` entrywise, `A ≤ perturbMatrix A Abar k ε δ Z`
entrywise. -/
theorem entry_le_perturbMatrix {m n : ℕ} {A Abar : Matrix (Fin m) (Fin n) ℝ}
    (hle : ∀ i j, A i j ≤ Abar i j) {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hZ : Z ∈ noiseSupportBox A k ε δ) (i : Fin m) (j : Fin n) :
    A i j ≤ perturbMatrix A Abar k ε δ Z i j := by
  rw [perturbMatrix_apply]
  split_ifs with h0
  · rw [h0]
  · refine le_min ?_ (hle i j)
    have hlow := (hZ i j).1
    linarith

/-- Whenever `A ≤ Abar` entrywise, `perturbMatrix A Abar k ε δ Z ≤ Abar` entrywise. -/
theorem perturbMatrix_le_upper {m n : ℕ} {A Abar : Matrix (Fin m) (Fin n) ℝ}
    (hle : ∀ i j, A i j ≤ Abar i j) (k ε δ : ℝ) (Z : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    perturbMatrix A Abar k ε δ Z i j ≤ Abar i j := by
  rw [perturbMatrix_apply]
  split_ifs with h0
  · simpa [h0] using hle i j
  · exact min_le_right _ _

/-- On `noiseSupportBox`, the entrywise perturbation `perturbMatrix A Abar k ε δ Z i j - A i j`
is bounded above by `min (2 * s_i) (Abar i j - A i j)` (and vanishes on zero entries). -/
theorem perturbMatrix_sub_entry_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (Abar : Matrix (Fin m) (Fin n) ℝ) {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hZ : Z ∈ noiseSupportBox A k ε δ) (i : Fin m) (j : Fin n) :
    perturbMatrix A Abar k ε δ Z i j - A i j ≤
      if A i j = 0 then 0
      else min (2 * rowTruncationRadius k ε δ (rowNonzeroCount A i)) (Abar i j - A i j) := by
  rw [perturbMatrix_apply]
  split_ifs with h0
  · simp [h0]
  · have hup := (hZ i j).2
    refine le_min ?_ ?_
    · have h1 :
          min (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j) (Abar i j) ≤
            A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j := min_le_left _ _
      linarith
    · have h2 :
          min (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j) (Abar i j) ≤
            Abar i j := min_le_right _ _
      linarith

end Algorithm1Defs

/-! ### Algorithm 1 probability laws and Theorem 1 (privacy) -/

section Algorithm1Privacy

/-- Row-wise raw truncated Laplace noise measure on `Fin n → ℝ`: coordinate `j` is deterministic
`0` if `A i j = 0`, and `truncatedLaplaceMeasure (A i j + s_i) (k / ε) s_i` otherwise. -/
def privatizeRowRawMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) (i : Fin m) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun j : Fin n ↦
    if A i j = 0 then Measure.dirac 0
    else truncatedLaplaceMeasure
      (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i))
      (k / ε) (rowTruncationRadius k ε δ (rowNonzeroCount A i))

/-- Unfolding formula for `privatizeRowRawMeasure`. -/
lemma privatizeRowRawMeasure_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ)
    (i : Fin m) :
    privatizeRowRawMeasure A k ε δ i =
      Measure.pi fun j : Fin n ↦
        if A i j = 0 then Measure.dirac 0
        else truncatedLaplaceMeasure
          (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i))
          (k / ε) (rowTruncationRadius k ε δ (rowNonzeroCount A i)) :=
  rfl

/-- Each `privatizeRowRawMeasure` is a probability measure for `k > 0, ε > 0, δ > 0`. -/
lemma isProbabilityMeasure_privatizeRowRawMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (i : Fin m) :
    IsProbabilityMeasure (privatizeRowRawMeasure A k ε δ i) := by
  have hcoord : ∀ j : Fin n, IsProbabilityMeasure
      (if A i j = 0 then Measure.dirac 0
       else truncatedLaplaceMeasure
        (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i))
        (k / ε) (rowTruncationRadius k ε δ (rowNonzeroCount A i))) := by
    intro j
    split_ifs with h0
    · infer_instance
    · have hs := rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero h0) hk hε hδ0
      exact isProbabilityMeasure_truncatedLaplaceMeasure (div_pos hk hε) hs _
  rw [privatizeRowRawMeasure_def]
  infer_instance

/-- Joint raw matrix law before clamping (`\tilde{A}^0`), factored across rows. -/
def privatizeMatrixRawMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  Measure.map Matrix.of (Measure.pi fun i : Fin m ↦ privatizeRowRawMeasure A k ε δ i)

/-- Unfolding formula for `privatizeMatrixRawMeasure`. -/
lemma privatizeMatrixRawMeasure_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    privatizeMatrixRawMeasure A k ε δ =
      Measure.map Matrix.of (Measure.pi fun i : Fin m ↦ privatizeRowRawMeasure A k ε δ i) :=
  rfl

/-- `privatizeMatrixRawMeasure` is a probability measure for `k > 0, ε > 0, δ > 0`. -/
lemma isProbabilityMeasure_privatizeMatrixRawMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    IsProbabilityMeasure (privatizeMatrixRawMeasure A k ε δ) := by
  have hrow : ∀ i : Fin m, IsProbabilityMeasure (privatizeRowRawMeasure A k ε δ i) :=
    fun i ↦ isProbabilityMeasure_privatizeRowRawMeasure A hk hε hδ0 i
  rw [privatizeMatrixRawMeasure_def]
  infer_instance

/-- Row-wise base truncated Laplace noise distribution on `Fin n → ℝ`: `Dirac 0` on an
identically zero row and `truncatedLaplacePiMeasure 0 (k / ε) s_i` otherwise. -/
def noiseRowMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) (i : Fin m) :
    Measure (Fin n → ℝ) :=
  if rowNonzeroCount A i = 0 then Measure.pi fun _ : Fin n ↦ Measure.dirac 0
  else truncatedLaplacePiMeasure 0 (fun _ : Fin n ↦ k / ε)
    (fun _ : Fin n ↦ rowTruncationRadius k ε δ (rowNonzeroCount A i))

/-- Unfolding formula for `noiseRowMeasure`. -/
lemma noiseRowMeasure_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) (i : Fin m) :
    noiseRowMeasure A k ε δ i =
      if rowNonzeroCount A i = 0 then Measure.pi fun _ : Fin n ↦ Measure.dirac 0
      else truncatedLaplacePiMeasure 0 (fun _ : Fin n ↦ k / ε)
        (fun _ : Fin n ↦ rowTruncationRadius k ε δ (rowNonzeroCount A i)) :=
  rfl

/-- Each `noiseRowMeasure` is a probability measure whenever `k > 0`, `ε > 0`, `δ > 0`. -/
lemma isProbabilityMeasure_noiseRowMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (i : Fin m) :
    IsProbabilityMeasure (noiseRowMeasure A k ε δ i) := by
  rw [noiseRowMeasure_def]
  split_ifs with h0
  · infer_instance
  · have hs := rowTruncationRadius_pos (Nat.pos_of_ne_zero h0) hk hε hδ0
    exact isProbabilityMeasure_truncatedLaplacePiMeasure (fun _ ↦ div_pos hk hε) (fun _ ↦ hs)

/-- Base truncated Laplace noise matrix distribution `Z_{i,j} \sim \mathcal{L}_T(k/\varepsilon,
[-s_i, s_i])` on rows with nonzero entries and `Dirac 0` on identically zero rows. -/
def noiseMatrixMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  Measure.map Matrix.of (Measure.pi fun i : Fin m ↦ noiseRowMeasure A k ε δ i)

/-- Unfolding formula for `noiseMatrixMeasure`. -/
lemma noiseMatrixMeasure_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    noiseMatrixMeasure A k ε δ =
      Measure.map Matrix.of (Measure.pi fun i : Fin m ↦ noiseRowMeasure A k ε δ i) :=
  rfl

/-- `noiseMatrixMeasure` is a probability measure whenever `k > 0`, `ε > 0`, `δ > 0`. -/
theorem isProbabilityMeasure_noiseMatrixMeasure {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    IsProbabilityMeasure (noiseMatrixMeasure A k ε δ) := by
  have hrow : ∀ i : Fin m, IsProbabilityMeasure (noiseRowMeasure A k ε δ i) :=
    fun i ↦ isProbabilityMeasure_noiseRowMeasure A hk hε hδ0 i
  rw [noiseMatrixMeasure_def]
  infer_instance

/-- Almost every sample `Z` drawn from `noiseMatrixMeasure A k ε δ` lies in `noiseSupportBox`. -/
theorem ae_mem_noiseSupportBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∀ᵐ Z ∂noiseMatrixMeasure A k ε δ, Z ∈ noiseSupportBox A k ε δ := by
  have hrowProb : ∀ i : Fin m, IsProbabilityMeasure (noiseRowMeasure A k ε δ i) :=
    fun i ↦ isProbabilityMeasure_noiseRowMeasure A hk hε hδ0 i
  rw [noiseMatrixMeasure_def, ae_map_iff (p := (· ∈ noiseSupportBox A k ε δ))
    (Matrix.measurable_of _ _ _).aemeasurable (measurableSet_noiseSupportBox A k ε δ)]
  simp_rw [mem_noiseSupportBox_iff, Matrix.of_apply, Filter.eventually_all]
  intro i j
  have hrow : ∀ᵐ zRow ∂noiseRowMeasure A k ε δ i,
      zRow j ∈ Set.Icc
        (-(rowTruncationRadius k ε δ (rowNonzeroCount A i)))
        (rowTruncationRadius k ε δ (rowNonzeroCount A i)) := by
    rw [noiseRowMeasure_def]
    split_ifs with h0
    · rw [h0, rowTruncationRadius_zero, neg_zero, Set.Icc_self]
      have hz := Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) (i := j)
      refine (hz.eventually ?_).mono fun _ hx ↦ hx
      rw [ae_dirac_eq, Filter.eventually_pure]
      exact Set.mem_singleton 0
    · have hae := ae_mem_Icc_truncatedLaplacePiMeasure
        (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ k / ε)
        (fun _ ↦ rowTruncationRadius k ε δ (rowNonzeroCount A i))
      filter_upwards [hae] with zRow hz
      simpa using hz j
  exact (Measure.tendsto_eval_ae_ae (μ := fun i : Fin m ↦ noiseRowMeasure A k ε δ i)
    (i := i)).eventually hrow

/-- Mapping the base noise law `noiseMatrixMeasure A k ε δ` via `perturbMatrixRaw A k ε δ`
yields `privatizeMatrixRawMeasure A k ε δ`. -/
theorem noiseMatrixMeasure_map_perturbMatrixRaw {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    (noiseMatrixMeasure A k ε δ).map (perturbMatrixRaw A k ε δ) =
      privatizeMatrixRawMeasure A k ε δ := by
  have hrowProb : ∀ i : Fin m, IsProbabilityMeasure (noiseRowMeasure A k ε δ i) :=
    fun i ↦ isProbabilityMeasure_noiseRowMeasure A hk hε hδ0 i
  let rowMap (i : Fin m) (zRow : Fin n → ℝ) : Fin n → ℝ := fun j ↦
    if A i j = 0 then 0
    else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + zRow j
  have hrow_map (i : Fin m) : Measurable (rowMap i) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases h0 : A i j = 0
    · simp [rowMap, h0]
    · simp only [rowMap, h0, ↓reduceIte]
      exact measurable_const.add (measurable_pi_apply j)
  have hmeas_raw : Measurable (perturbMatrixRaw A k ε δ) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    change Measurable fun Z : Matrix (Fin m) (Fin n) ℝ ↦
      if A i j = 0 then 0 else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j
    by_cases h0 : A i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact measurable_const.add Matrix.measurable_apply
  have hmeas_rows : Measurable (fun (zMat : Fin m → Fin n → ℝ) i ↦ rowMap i (zMat i)) :=
    measurable_pi_iff.mpr fun i ↦ (hrow_map i).comp (measurable_pi_apply i)
  have h_eq :
      perturbMatrixRaw A k ε δ ∘ (Matrix.of : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) =
        Matrix.of ∘ (fun zMat i ↦ rowMap i (zMat i)) := by
    ext zMat i j
    simp [perturbMatrixRaw_apply, rowMap]
  rw [noiseMatrixMeasure_def, privatizeMatrixRawMeasure_def,
    Measure.map_map hmeas_raw (Matrix.measurable_of _ _ _), h_eq,
    ← Measure.map_map (Matrix.measurable_of _ _ _) hmeas_rows,
    Measure.pi_map_pi (fun i ↦ (hrow_map i).aemeasurable)]
  congr 1
  congr 1
  ext1 i
  rw [noiseRowMeasure_def, privatizeRowRawMeasure_def]
  have hcol_map (j : Fin n) : Measurable (fun x : ℝ ↦
      if A i j = 0 then (0 : ℝ)
      else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + x) := by
    by_cases h0 : A i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact measurable_const.add measurable_id
  have hrow_eq : rowMap i = fun zRow j ↦
      if A i j = 0 then 0
      else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + zRow j := rfl
  split_ifs with h0
  · have hA0 : ∀ j : Fin n, A i j = 0 := eq_zero_of_rowNonzeroCount_eq_zero h0
    rw [hrow_eq, Measure.pi_map_pi (fun j ↦ (hcol_map j).aemeasurable)]
    congr 1
    ext1 j
    simp only [hA0 j, ↓reduceIte]
    rw [Measure.map_const, measure_univ, one_smul]
  · have hs := rowTruncationRadius_pos (Nat.pos_of_ne_zero h0) hk hε hδ0
    have hprob_t : IsProbabilityMeasure
        (truncatedLaplaceMeasure 0 (k / ε)
          (rowTruncationRadius k ε δ (rowNonzeroCount A i))) :=
      isProbabilityMeasure_truncatedLaplaceMeasure (div_pos hk hε) hs 0
    rw [truncatedLaplacePiMeasure_def, hrow_eq]
    simp only [Pi.zero_apply]
    rw [Measure.pi_map_pi (fun j ↦ (hcol_map j).aemeasurable)]
    congr 1
    ext1 j
    by_cases hij : A i j = 0
    · simp only [hij, ↓reduceIte]
      rw [Measure.map_const, measure_univ, one_smul]
    · simp only [hij, ↓reduceIte]
      have hshift :
          (fun x : ℝ ↦ A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + x) =
            (· + (A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i))) := by
        ext x; ring
      rw [hshift, truncatedLaplaceMeasure_map_add_const, zero_add]

/-- Final Algorithm 1 distribution of `\tilde{A}` obtained by clamping `privatizeMatrixRawMeasure`
against `Abar`. -/
def privatizeMatrixMeasure {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (privatizeMatrixRawMeasure A k ε δ).map (clampMatrix (fun i j ↦ A i j = 0) Abar)

/-- Unfolding formula for `privatizeMatrixMeasure`. -/
lemma privatizeMatrixMeasure_def {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    privatizeMatrixMeasure A Abar k ε δ =
      (privatizeMatrixRawMeasure A k ε δ).map (clampMatrix (fun i j ↦ A i j = 0) Abar) :=
  rfl

/-- `privatizeMatrixMeasure` is equivalently the pushforward of `noiseMatrixMeasure A k ε δ`
under `perturbMatrix A Abar k ε δ`. -/
theorem noiseMatrixMeasure_map_perturbMatrix {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    (noiseMatrixMeasure A k ε δ).map (perturbMatrix A Abar k ε δ) =
      privatizeMatrixMeasure A Abar k ε δ := by
  rw [privatizeMatrixMeasure_def, ← noiseMatrixMeasure_map_perturbMatrixRaw A hk hε hδ0]
  have hmeas_raw : Measurable (perturbMatrixRaw A k ε δ) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    change Measurable fun Z : Matrix (Fin m) (Fin n) ℝ ↦
      if A i j = 0 then 0 else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j
    by_cases h0 : A i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact measurable_const.add Matrix.measurable_apply
  rw [Measure.map_map (measurable_clampMatrix _ _) hmeas_raw]
  congr 1
  ext Z i j
  by_cases h0 : A i j = 0 <;> simp [clampMatrix_apply, h0]

/-- `privatizeMatrixMeasure` is a probability measure whenever `k > 0`, `ε > 0`, `δ > 0`. -/
lemma isProbabilityMeasure_privatizeMatrixMeasure {m n : ℕ}
    (A Abar : Matrix (Fin m) (Fin n) ℝ) {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hδ0 : 0 < δ) :
    IsProbabilityMeasure (privatizeMatrixMeasure A Abar k ε δ) := by
  have hprob : IsProbabilityMeasure (privatizeMatrixRawMeasure A k ε δ) :=
    isProbabilityMeasure_privatizeMatrixRawMeasure A hk hε hδ0
  rw [privatizeMatrixMeasure_def]
  infer_instance

/-- Row-wise raw truncated Laplace privacy under `vecAdjacent k` and shared zero pattern. -/
theorem privatizeRowRawMeasure_privacy {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : SameZeroSupport A A') {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (i₀ : Fin m) (hadj : vecAdjacent k (A i₀) (A' i₀)) :
    IsApproxIndistinguishable ε δ
      (privatizeRowRawMeasure A k ε δ i₀) (privatizeRowRawMeasure A' k ε δ i₀) := by
  have hprobA : ∀ j : Fin n, IsProbabilityMeasure
      (if A i₀ j = 0 then Measure.dirac 0
       else truncatedLaplaceMeasure
        (A i₀ j + rowTruncationRadius k ε δ (rowNonzeroCount A i₀))
        (k / ε) (rowTruncationRadius k ε δ (rowNonzeroCount A i₀))) := by
    intro j
    split_ifs with h0
    · infer_instance
    · have hs := rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero h0) hk hε hδ0
      exact isProbabilityMeasure_truncatedLaplaceMeasure (div_pos hk hε) hs _
  have hprobA' : ∀ j : Fin n, IsProbabilityMeasure
      (if A' i₀ j = 0 then Measure.dirac 0
       else truncatedLaplaceMeasure
        (A' i₀ j + rowTruncationRadius k ε δ (rowNonzeroCount A' i₀))
        (k / ε) (rowTruncationRadius k ε δ (rowNonzeroCount A' i₀))) := by
    intro j
    split_ifs with h0
    · infer_instance
    · have hs := rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero h0) hk hε hδ0
      exact isProbabilityMeasure_truncatedLaplaceMeasure (div_pos hk hε) hs _
  obtain ⟨j₀, hcol, hdiff⟩ := hadj
  have hcnt : rowNonzeroCount A i₀ = rowNonzeroCount A' i₀ :=
    rowNonzeroCount_eq_of_sameZeroSupport hsupp i₀
  rw [privatizeRowRawMeasure_def, privatizeRowRawMeasure_def]
  refine IsApproxIndistinguishable.pi_of_unique_diff hε.le hδ0.le ⟨j₀, fun j hj ↦ ?_, ?_⟩
  · have hEq := hcol j hj
    simp only [hEq, hcnt]
  · by_cases h0 : A i₀ j₀ = 0
    · have h0' : A' i₀ j₀ = 0 := (hsupp i₀ j₀).mp h0
      simp only [h0, h0', ↓reduceIte]
      exact (isApproxIndistinguishable_zero_zero_refl (Measure.dirac (0 : ℝ))).mono hε.le hδ0.le
    · have h0' : A' i₀ j₀ ≠ 0 := fun hz ↦ h0 ((hsupp i₀ j₀).mpr hz)
      simp only [h0, h0', ↓reduceIte, hcnt]
      have hn : 1 ≤ rowNonzeroCount A' i₀ := one_le_rowNonzeroCount_of_ne_zero h0'
      have hδ_le1 : δ ≤ 1 := hδ1.trans (by norm_num)
      have hdist : |(A i₀ j₀ + rowTruncationRadius k ε δ (rowNonzeroCount A' i₀)) -
          (A' i₀ j₀ + rowTruncationRadius k ε δ (rowNonzeroCount A' i₀))| ≤ k := by
        simpa [add_sub_add_right_eq_sub] using hdiff
      have hind := isApproxIndistinguishable_truncatedLaplaceMeasure_of_params_delta
        hε hδ0 hδ_le1 hk (Nat.one_le_cast.mpr hn) hdist
      simpa [rowTruncationRadius_def] using hind

/-- **Theorem 1 (`thm:privacy`, raw matrix step).** Under `matrixAdjacent k A A'` and
shared zero support (`SameZeroSupport A A'`), `privatizeMatrixRawMeasure` is
`(ε, δ)`-differentially private for `k > 0`, `ε > 0`, and `δ ∈ (0, 1/2]`. -/
theorem privatizeMatrixRawMeasure_privacy {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℝ}
    (hsupp : SameZeroSupport A A') {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hadj : matrixAdjacent k A A') :
    IsApproxIndistinguishable ε δ
      (privatizeMatrixRawMeasure A k ε δ) (privatizeMatrixRawMeasure A' k ε δ) := by
  have hprobA : ∀ i : Fin m, IsProbabilityMeasure (privatizeRowRawMeasure A k ε δ i) :=
    fun i ↦ isProbabilityMeasure_privatizeRowRawMeasure A hk hε hδ0 i
  have hprobA' : ∀ i : Fin m, IsProbabilityMeasure (privatizeRowRawMeasure A' k ε δ i) :=
    fun i ↦ isProbabilityMeasure_privatizeRowRawMeasure A' hk hε hδ0 i
  obtain ⟨i₀, hrow, hadj_row⟩ := hadj
  rw [privatizeMatrixRawMeasure_def, privatizeMatrixRawMeasure_def]
  refine IsApproxIndistinguishable.map ?_ (Matrix.measurable_of _ _ _)
  refine IsApproxIndistinguishable.pi_of_unique_diff hε.le hδ0.le ⟨i₀, fun i hi ↦ ?_, ?_⟩
  · have hA_eq : A i = A' i := hrow i hi
    have hcnt : rowNonzeroCount A i = rowNonzeroCount A' i :=
      rowNonzeroCount_eq_of_sameZeroSupport hsupp i
    rw [privatizeRowRawMeasure_def, privatizeRowRawMeasure_def]
    congr 1
    ext1 j
    simp only [congrFun hA_eq j, hcnt]
  · exact privatizeRowRawMeasure_privacy hsupp hk hε hδ0 hδ1 i₀ hadj_row

/-- **Theorem 1 (`thm:privacy`, repaired for `δ ∈ (0, 1/2)` and shared zero support).**
Clamping `\tilde{A}^0` with `supremumMatrix 𝒜` preserves `(ε, δ)`-differential privacy for the
full privatized constraint matrix `\tilde{A}` across `matrixAdjacent k A A'` pairs with
`SameZeroSupport A A'`. -/
theorem algorithm1_privacy {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    {A A' : Matrix (Fin m) (Fin n) ℝ} (hsupp : SameZeroSupport A A')
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hadj : matrixAdjacent k A A') :
    IsApproxIndistinguishable ε δ
      (privatizeMatrixMeasure A (supremumMatrix 𝒜) k ε δ)
      (privatizeMatrixMeasure A' (supremumMatrix 𝒜) k ε δ) := by
  have hraw := privatizeMatrixRawMeasure_privacy hsupp hk hε hδ0 hδ1.le hadj
  have hpost := hraw.map (measurable_clampMatrix (fun i j ↦ A i j = 0) (supremumMatrix 𝒜))
  have hclamp_eq :
      clampMatrix (fun i j ↦ A' i j = 0) (supremumMatrix 𝒜) =
        clampMatrix (fun i j ↦ A i j = 0) (supremumMatrix 𝒜) := by
    ext M i j
    simp only [clampMatrix_apply, hsupp i j]
  rw [privatizeMatrixMeasure_def, privatizeMatrixMeasure_def, hclamp_eq]
  exact hpost

/-- **Theorem 1 (`thm:privacy`, post-processing of `(DP-P)` solutions).**
Releasing the output of any measurable solver `solve : Matrix (Fin m) (Fin n) ℝ → Fin n → ℝ`
applied to the privatized matrix `\tilde{A}` remains `(ε, δ)`-differentially private. -/
theorem algorithm1_solution_privacy {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    {solve : Matrix (Fin m) (Fin n) ℝ → Fin n → ℝ} (hsolve : Measurable solve)
    {A A' : Matrix (Fin m) (Fin n) ℝ} (hsupp : SameZeroSupport A A')
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hadj : matrixAdjacent k A A') :
    IsApproxIndistinguishable ε δ
      ((privatizeMatrixMeasure A (supremumMatrix 𝒜) k ε δ).map solve)
      ((privatizeMatrixMeasure A' (supremumMatrix 𝒜) k ε δ).map solve) :=
  (algorithm1_privacy 𝒜 hsupp hk hε hδ0 hδ1 hadj).map hsolve

/-- Under single-entry adjacency (`matrixAdjacent k A A'`), equality of the row nonzero counts
`rowNonzeroCount A i = rowNonzeroCount A' i` (Section 3's public zero-count assumption) forces
`SameZeroSupport A A'`. -/
theorem sameZeroSupport_of_matrixAdjacent_of_rowNonzeroCount_eq {m n : ℕ} {k : ℝ}
    {A A' : Matrix (Fin m) (Fin n) ℝ} (hadj : matrixAdjacent k A A')
    (hcnt : ∀ i : Fin m, rowNonzeroCount A i = rowNonzeroCount A' i) :
    SameZeroSupport A A' := by
  classical
  obtain ⟨i₀, hrow, j₀, hcol, _⟩ := hadj
  intro i j
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = j₀
    · subst hj
      have herase :
          (Finset.univ.erase j |>.filter fun c : Fin n ↦ A i c ≠ 0).card =
            (Finset.univ.erase j |>.filter fun c : Fin n ↦ A' i c ≠ 0).card := by
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        exact and_congr_right fun hc ↦ by rw [hcol c hc]
      have hsplit (B : Matrix (Fin m) (Fin n) ℝ) :
          rowNonzeroCount B i =
            ((Finset.univ.erase j).filter fun c : Fin n ↦ B i c ≠ 0).card +
              (if B i j ≠ 0 then 1 else 0) := by
        have hpart : (Finset.univ.filter fun c : Fin n ↦ B i c ≠ 0) =
            if B i j ≠ 0 then
              insert j ((Finset.univ.erase j).filter fun c : Fin n ↦ B i c ≠ 0)
            else (Finset.univ.erase j).filter fun c : Fin n ↦ B i c ≠ 0 := by
          conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j), Finset.filter_insert]
        rw [rowNonzeroCount_def, hpart]
        by_cases hB : B i j ≠ 0
        · rw [ite_eq_left hB, ite_eq_left hB, Finset.card_insert_of_notMem (by simp)]
        · rw [ite_eq_right hB, ite_eq_right hB, add_zero]
      have hcnt0 := hcnt i
      rw [hsplit A, hsplit A', herase] at hcnt0
      by_cases hA : A i j = 0 <;> by_cases hA' : A' i j = 0
      · simp [hA, hA']
      · simp [hA, hA'] at hcnt0
      · simp [hA, hA'] at hcnt0
      · simp [hA, hA']
    · rw [hcol j hj]
  · rw [congrFun (hrow i hi) j]

/-- **Theorem 1 (`thm:privacy`, public row-nonzero-count formulation).**
When adjacent matrices share row nonzero counts `∀ i, rowNonzeroCount A i = rowNonzeroCount A' i`,
Algorithm 1 satisfies `(ε, δ)`-differential privacy for `k > 0`, `ε > 0`, and `δ ∈ (0, 1/2)`. -/
theorem algorithm1_privacy_of_rowNonzeroCount_eq {m n : ℕ}
    (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)) {A A' : Matrix (Fin m) (Fin n) ℝ}
    (hcnt : ∀ i : Fin m, rowNonzeroCount A i = rowNonzeroCount A' i)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hadj : matrixAdjacent k A A') :
    IsApproxIndistinguishable ε δ
      (privatizeMatrixMeasure A (supremumMatrix 𝒜) k ε δ)
      (privatizeMatrixMeasure A' (supremumMatrix 𝒜) k ε δ) :=
  algorithm1_privacy 𝒜 (sameZeroSupport_of_matrixAdjacent_of_rowNonzeroCount_eq hadj hcnt)
    hk hε hδ0 hδ1 hadj

end Algorithm1Privacy

/-! ### Guaranteed feasibility and Theorem 2 (repaired) -/

section GuaranteedFeasibility

/-- **Theorem 2 (`lem:feasible`, unconditional containment in original feasible set).**
For any bounded family `𝒜`, `A ∈ 𝒜`, and noise draw `Z ∈ noiseSupportBox A k ε δ`, every
feasible point (and hence every optimal solution) of Problem `(DP-P)` is feasible for
Problem `(P)`. -/
theorem primalFeasibleSet_privatized_subset_original {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ) {k ε δ : ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ) :
    primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b ⊆
      primalFeasibleSet A b :=
  primalFeasibleSet_anti
    (fun i j ↦ entry_le_perturbMatrix (entry_le_supremumMatrix hbdd hA) hZ i j) b

/-- Any optimal solution `\tilde{x}^*` of Problem `(DP-P)` satisfies all original constraints of
Problem `(P)`. -/
theorem mem_primalFeasibleSet_of_mem_privatized_optimal {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ) (g : (Fin n → ℝ) → ℝ)
    {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ)
    {xTilde : Fin n → ℝ}
    (hxTilde : xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    xTilde ∈ primalFeasibleSet A b :=
  primalFeasibleSet_privatized_subset_original hbdd hA b hZ hxTilde.1

/-- Under `noiseMatrixMeasure A k ε δ`, the privatized feasible set is contained in the original
feasible set almost surely. -/
theorem ae_primalFeasibleSet_privatized_subset_original {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∀ᵐ Z ∂noiseMatrixMeasure A k ε δ,
      primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b ⊆
        primalFeasibleSet A b := by
  filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
  exact primalFeasibleSet_privatized_subset_original hbdd hA b hZ

/-- The feasible set of the entrywise supremum matrix `supremumMatrix 𝒜` is always contained in
the privatized feasible set of `(DP-P)`. -/
theorem primalFeasibleSet_supremumMatrix_subset_privatized {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ) (k ε δ : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    primalFeasibleSet (supremumMatrix 𝒜) b ⊆
      primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b :=
  primalFeasibleSet_anti
    (fun i j ↦ perturbMatrix_le_upper (entry_le_supremumMatrix hbdd hA) k ε δ Z i j) b

/-- Unconditional half of the intersection identity (`5-Appendix.tex:44-47`): any point feasible
for `supremumMatrix 𝒜` belongs to `⋂ A ∈ 𝒜, primalFeasibleSet A b`. -/
theorem primalFeasibleSet_supremumMatrix_subset_iInter {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜) (b : Fin m → ℝ) :
    primalFeasibleSet (supremumMatrix 𝒜) b ⊆ ⋂ A ∈ 𝒜, primalFeasibleSet A b := by
  intro x hx
  simp only [Set.mem_iInter]
  intro A hA
  exact primalFeasibleSet_anti (entry_le_supremumMatrix hbdd hA) b hx

/-- **Repaired intersection identity (`5-Appendix.tex:40-47`).**
When `supremumMatrix 𝒜 ∈ closure 𝒜` (e.g., for closed box/product matrix families), the primal
feasible set of `supremumMatrix 𝒜` equals the common feasible intersection
`⋂ A ∈ 𝒜, primalFeasibleSet A b`. -/
theorem primalFeasibleSet_supremumMatrix_eq_iInter {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    (hs : supremumMatrix 𝒜 ∈ closure 𝒜) (b : Fin m → ℝ) :
    primalFeasibleSet (supremumMatrix 𝒜) b = ⋂ A ∈ 𝒜, primalFeasibleSet A b := by
  refine Set.Subset.antisymm (primalFeasibleSet_supremumMatrix_subset_iInter hbdd b) ?_
  intro x hx
  simp only [Set.mem_iInter, mem_primalFeasibleSet_iff] at hx ⊢
  have h𝒜ne : 𝒜.Nonempty := closure_nonempty_iff.mp ⟨supremumMatrix 𝒜, hs⟩
  obtain ⟨A₀, hA₀⟩ := h𝒜ne
  refine ⟨fun i ↦ ?_, (hx A₀ hA₀).2⟩
  have hcont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ (A *ᵥ x) i) := by
    change Continuous fun A : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, A i j * x j
    fun_prop
  have hle : ∀ A ∈ 𝒜, (A *ᵥ x) i ≤ b i := fun A hA ↦ (hx A hA).1 i
  have hsub : 𝒜 ⊆ {A : Matrix (Fin m) (Fin n) ℝ | (A *ᵥ x) i ≤ b i} := hle
  have hclosed : IsClosed {A : Matrix (Fin m) (Fin n) ℝ | (A *ᵥ x) i ≤ b i} :=
    isClosed_le hcont continuous_const
  exact (hclosed.closure_subset_iff.mpr hsub) hs

/-- **Theorem 2 (`lem:feasible`, repaired feasibility and attainment).**
If `𝒜` is bounded, `A ∈ 𝒜`, `primalFeasibleSet (supremumMatrix 𝒜) b` is nonempty (implied by
`HasCommonPrimalFeasible 𝒜 b` when `supremumMatrix 𝒜 ∈ closure 𝒜`), `primalFeasibleSet A b` is
compact, and `g` is `L`-Lipschitz and concave, then for every noise draw
`Z ∈ noiseSupportBox A k ε δ`, Problem `(DP-P)` has a nonempty feasible set and attains an optimal
solution `\tilde{x}^*`, and `\tilde{x}^*` satisfies all original constraints of Problem `(P)`. -/
theorem privatizedProblem_feasible_and_attained {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ)
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    (hne_sup : (primalFeasibleSet (supremumMatrix 𝒜) b).Nonempty)
    (hcomp : IsCompact (primalFeasibleSet A b)) (k ε δ : ℝ)
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ) :
    (primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b).Nonempty ∧
      ∃ xTilde : Fin n → ℝ,
        xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g ∧
          xTilde ∈ primalFeasibleSet A b := by
  let Atilde := perturbMatrix A (supremumMatrix 𝒜) k ε δ Z
  have hsub_sup : primalFeasibleSet (supremumMatrix 𝒜) b ⊆ primalFeasibleSet Atilde b :=
    primalFeasibleSet_supremumMatrix_subset_privatized hbdd hA b k ε δ Z
  have hsub_orig : primalFeasibleSet Atilde b ⊆ primalFeasibleSet A b :=
    primalFeasibleSet_privatized_subset_original hbdd hA b hZ
  have hne : (primalFeasibleSet Atilde b).Nonempty := hne_sup.mono hsub_sup
  have hcomp_tilde : IsCompact (primalFeasibleSet Atilde b) :=
    hcomp.of_isClosed_subset (isClosed_primalFeasibleSet Atilde b) hsub_orig
  have hcont_g : Continuous g := by
    have hcont_eucl : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) := hg.1.continuous
    have heq : g = (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) ∘
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
      ext x; rfl
    rw [heq]
    exact hcont_eucl.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))
  obtain ⟨xTilde, hx_mem, hmax⟩ := hcomp_tilde.exists_isMaxOn hne hcont_g.continuousOn
  refine ⟨hne, xTilde, ⟨hx_mem, fun y hy ↦ hmax hy⟩, hsub_orig hx_mem⟩

/-- Almost-sure variant of Theorem 2 (`lem:feasible`) under `noiseMatrixMeasure A k ε δ`. -/
theorem ae_privatizedProblem_feasible_and_attained {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ)
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    (hne_sup : (primalFeasibleSet (supremumMatrix 𝒜) b).Nonempty)
    (hcomp : IsCompact (primalFeasibleSet A b)) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∀ᵐ Z ∂noiseMatrixMeasure A k ε δ,
      ∃ xTilde : Fin n → ℝ,
        xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g ∧
          xTilde ∈ primalFeasibleSet A b := by
  filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
  exact (privatizedProblem_feasible_and_attained hbdd hA b hg hne_sup hcomp k ε δ hZ).2

/-- **Theorem 2 (`lem:feasible`, nonemptiness and containment without compactness).**
For any bounded family `𝒜`, `A ∈ 𝒜`, nonempty `primalFeasibleSet (supremumMatrix 𝒜) b`, and
noise draw `Z ∈ noiseSupportBox A k ε δ`, the privatized Problem `(DP-P)` has a nonempty feasible
set contained in `primalFeasibleSet A b`. -/
theorem privatizedProblem_feasible_and_subset {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) (b : Fin m → ℝ)
    (hne_sup : (primalFeasibleSet (supremumMatrix 𝒜) b).Nonempty) (k ε δ : ℝ)
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ) :
    (primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b).Nonempty ∧
      primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b ⊆
        primalFeasibleSet A b :=
  ⟨hne_sup.mono (primalFeasibleSet_supremumMatrix_subset_privatized hbdd hA b k ε δ Z),
    primalFeasibleSet_privatized_subset_original hbdd hA b hZ⟩

/-- **Theorem 2 (`lem:feasible`, via repaired Assumption 3 `HasCommonPrimalFeasible` and
`supremumMatrix 𝒜 ∈ closure 𝒜`).** Combines `primalFeasibleSet_supremumMatrix_eq_iInter` with
`privatizedProblem_feasible_and_attained`. -/
theorem privatizedProblem_feasible_and_attained_of_commonPrimalFeasible {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    (hs : supremumMatrix 𝒜 ∈ closure 𝒜) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜)
    (b : Fin m → ℝ) (hfeas : HasCommonPrimalFeasible 𝒜 b)
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    (hcomp : IsCompact (primalFeasibleSet A b)) (k ε δ : ℝ)
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ) :
    (primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b).Nonempty ∧
      ∃ xTilde : Fin n → ℝ,
        xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g ∧
          xTilde ∈ primalFeasibleSet A b := by
  have hne_sup : (primalFeasibleSet (supremumMatrix 𝒜) b).Nonempty := by
    rw [primalFeasibleSet_supremumMatrix_eq_iInter hbdd hs b, ← hasCommonPrimalFeasible_def]
    exact hfeas
  exact privatizedProblem_feasible_and_attained hbdd hA b hg hne_sup hcomp k ε δ hZ

end GuaranteedFeasibility

end Papers.arxiv_2409_08364
