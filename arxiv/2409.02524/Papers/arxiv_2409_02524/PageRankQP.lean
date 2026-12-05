module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Fabio Durastante, Beatrice
   Meini, "Enforcing Katz and PageRank Centrality Measures in Complex Networks",
   arXiv:2409.02524 (v2), https://arxiv.org/abs/2409.02524. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_02524/README.md.
-/

public import Papers.arxiv_2409_02524.PageRank
public import Papers.arxiv_2409_02524.KatzQP

import Mathlib.Tactic.FinCases

/-!
# Quadratic Programming Formulation for PageRank Centrality Enforcement

Section 4.1 (`\label{sec:QP-PageRank}`) of Cipolla–Durastante–Meini
(`arXiv:2409.02524v2`), formalized under standard Lean axioms: commutation matrix `K`, vectorized
PageRank formulation (`eq:pagerank_ref`), partition into diagonal indices `ℱ` and off-diagonal
indices `𝒞`, pattern-reduced formulation (`eq:pagerank_vec`), shifted nonnegative formulation
(`eq:QP1_PR`), standard convex block QP (`eq:p1PR_standard_form_Final`,
`eq:PR_QP_formulation_Blocks`), global-minimizer equivalence, and a `Fin 3` joint non-vacuity
witness.

## Main declarations

* `commutationMatrix`, `offDiagSelectorMatrix`, `patternIndicator`, `IsPRQPRefFeasible`,
  `pageRankObjective_eq_vec`, `isPageRankFeasible_iff_prQPRefFeasible`.
* `OffDiagPatternIdx`, `DiagPatternIdx`, `diagPatternIdxEquiv`, `offDiagPatternSel`,
  `prPatternShift`, `prShiftedObjective`, `IsPRReducedFeasible`, `IsPRShiftedFeasible`,
  `isPageRankFeasible_iff_prReducedFeasible`, `isPRReducedFeasible_iff_prShiftedFeasible`,
  `pageRankObjective_patternMatrix_eq_mul_prShiftedObjective`.
* `PRQPVar`, `PRQPCon`, `prQPQ`, `prQPc`, `prQPL`, `prQPb`, `prQPQ_posSemidef`,
  `prStandardQPObjective`, `IsPRStandardQPFeasible`, `isPRShiftedFeasible_iff_exists_standardQP`,
  `isMin_prShiftedObjective_iff_isMin_prStandardQPObjective`, `prStandardQP_nonempty_witness`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`),
Section 4.1 (`\label{sec:QP-PageRank}`).

## Formalization notes

* Section 4.1 allows `M ∈ {0, 1}^{n × n}` while `eq:pagerank_ref` writes the zero-pattern
  selector `1 1ᵀ - (M + I) ⊙ 1 1ᵀ`. If `M` has a nonzero diagonal entry `M i i = 1`, then
  `(M + I) i i = 2`, so `(1 1ᵀ - (M + I) ⊙ 1 1ᵀ) i i = -1 ≠ 0`, which erroneously forces
  `Δ i i = 0`. Equivalently, either `M` must satisfy `∀ i, M i i = 0` (the assumption used in
  `isPageRankFeasible_iff_prQPRefFeasible`) or `M + I` must be replaced by its `{0, 1}` support
  indicator `patternIndicator (M + 1)` (as in
  `diagonal_vec_allOnes_sub_hadamard_patternIndicator_mulVec_eq_zero_iff`).
-/

public section

namespace Papers.arxiv_2409_02524

open scoped BigOperators Matrix Kronecker

section CommutationAndRef

variable {ι : Type*}

/-- Orthogonal commutation matrix `K` satisfying `K *ᵥ Δ.vec = Δᵀ.vec`. -/
def commutationMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℝ :=
  fun p q ↦ if p = q.swap then 1 else 0

/-- Definitional expansion of `commutationMatrix`. -/
theorem commutationMatrix_def (ι : Type*) [DecidableEq ι] :
    commutationMatrix ι = fun p q ↦ if p = q.swap then 1 else 0 := by rfl

/-- Entrywise evaluation of `commutationMatrix`. -/
@[simp]
theorem commutationMatrix_apply (ι : Type*) [DecidableEq ι] (p q : ι × ι) :
    commutationMatrix ι p q = if p = q.swap then 1 else 0 := by rfl

/-- The commutation matrix `K` is symmetric (`Kᵀ = K`). -/
theorem commutationMatrix_transpose (ι : Type*) [DecidableEq ι] :
    (commutationMatrix ι)ᵀ = commutationMatrix ι := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.transpose_apply, commutationMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h1 : c = b ∧ d = a
  · simp [h1]
  · have h2 : ¬ (a = d ∧ b = c) := fun h ↦ h1 ⟨h.2.symm, h.1.symm⟩
    simp [h1, h2]

/-- The commutation matrix `K` is an involution (`K * K = 1`). -/
theorem commutationMatrix_mul_self [Fintype ι] [DecidableEq ι] :
    commutationMatrix ι * commutationMatrix ι = 1 := by
  ext p q
  simp only [Matrix.mul_apply, commutationMatrix_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single q.swap]
  · simp [Prod.swap_swap]
  · intro r _ hr
    simp [hr]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Orthogonality of the commutation matrix (`K * Kᵀ = 1`). -/
theorem commutationMatrix_mul_transpose [Fintype ι] [DecidableEq ι] :
    commutationMatrix ι * (commutationMatrix ι)ᵀ = 1 := by
  rw [commutationMatrix_transpose, commutationMatrix_mul_self]

/-- Action of the commutation matrix on column-wise matrix vectorizations: `K *ᵥ Δ.vec = Δᵀ.vec`.
-/
theorem commutationMatrix_mulVec_vec [Fintype ι] [DecidableEq ι] (Δ : Matrix ι ι ℝ) :
    commutationMatrix ι *ᵥ Δ.vec = Δᵀ.vec := by
  ext p
  simp only [Matrix.mulVec, dotProduct, commutationMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p.swap]
  · simp
  · intro r _ hr
    have hne : p ≠ r.swap := fun h ↦ hr (by rw [h, Prod.swap_swap])
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Identity `((uᵀ ⊗ I) * K) *ᵥ Δ.vec = Δᵀ *ᵥ u`. -/
theorem kroneckerRowMulId_commutationMatrix_mulVec_vec [Fintype ι] [DecidableEq ι] (u : ι → ℝ)
    (Δ : Matrix ι ι ℝ) : (kroneckerRowMulId u * commutationMatrix ι) *ᵥ Δ.vec = Δᵀ *ᵥ u := by
  rw [← Matrix.mulVec_mulVec, commutationMatrix_mulVec_vec, kroneckerRowMulId_mulVec_vec]

/-- Off-diagonal `{0, 1}` selector matrix `1 1ᵀ - I ⊙ 1 1ᵀ`. -/
def offDiagSelectorMatrix (ι : Type*) [DecidableEq ι] : Matrix ι ι ℝ :=
  allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι

/-- Definitional expansion of `offDiagSelectorMatrix`. -/
theorem offDiagSelectorMatrix_def (ι : Type*) [DecidableEq ι] :
    offDiagSelectorMatrix ι = allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι := by rfl

/-- Entrywise evaluation of `offDiagSelectorMatrix`. -/
@[simp]
theorem offDiagSelectorMatrix_apply (ι : Type*) [DecidableEq ι] (i j : ι) :
    offDiagSelectorMatrix ι i j = if i = j then 0 else 1 := by
  rw [offDiagSelectorMatrix_def, Matrix.sub_apply, Matrix.hadamard_apply, allOnesMatrix_apply,
    mul_one]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Multiplying `Δ.vec` on the left by `diag(vec(1 1ᵀ - I ⊙ 1 1ᵀ))` yields `(offDiagMatrix Δ).vec`.
-/
theorem diagonal_vec_offDiag_mulVec_eq [Fintype ι] [DecidableEq ι] (Δ : Matrix ι ι ℝ) :
    Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec =
      (offDiagMatrix Δ).vec := by
  ext ⟨j, i⟩
  simp only [Matrix.mulVec_diagonal, Matrix.vec, Matrix.sub_apply, Matrix.hadamard_apply,
    allOnesMatrix_apply, mul_one]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij, hij]

/-- Vectorized form of the PageRank perturbation objective (`eq:pagerank_ref`). -/
theorem pageRankObjective_eq_vec [Fintype ι] [DecidableEq ι] (β : ℝ) (Δ : Matrix ι ι ℝ) :
    pageRankObjective β Δ =
      β * Matrix.vecL2Norm Δ.vec ^ 2 +
        (1 - β) * Matrix.l1VecNorm
          (Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
            Δ.vec) := by
  rw [pageRankObjective_def, frobeniusNorm_eq_vecL2Norm_vec, entryL1Norm_eq_l1VecNorm_vec,
    diagonal_vec_offDiag_mulVec_eq]

/-- `{0, 1}` support indicator matrix of `M`: entry `(i, j)` is `1` if `M i j ≠ 0` and `0` if
`M i j = 0`. -/
noncomputable def patternIndicator (M : Matrix ι ι ℝ) : Matrix ι ι ℝ := by
  classical exact fun i j ↦ if M i j = 0 then 0 else 1

/-- Definitional expansion of `patternIndicator`. -/
theorem patternIndicator_def (M : Matrix ι ι ℝ) :
    patternIndicator M = by
      classical exact fun i j ↦ if M i j = 0 then 0 else 1 := by rfl

/-- Evaluation of `patternIndicator M` at a zero entry of `M`. -/
@[simp]
theorem patternIndicator_apply_eq_zero {M : Matrix ι ι ℝ} {i j : ι} (h : M i j = 0) :
    patternIndicator M i j = 0 := by
  classical simp [patternIndicator_def, h]

/-- Evaluation of `patternIndicator M` at a nonzero entry of `M`. -/
@[simp]
theorem patternIndicator_apply_ne_zero {M : Matrix ι ι ℝ} {i j : ι} (h : M i j ≠ 0) :
    patternIndicator M i j = 1 := by
  classical simp [patternIndicator_def, h]

/-- When `M ∈ {0, 1}^{n × n}` has zero diagonal, `patternIndicator (M + 1) = M + 1`. -/
theorem patternIndicator_add_one_eq_of_zero_one_diag_zero [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hMdiag : ∀ i, M i i = 0) :
    patternIndicator (M + 1) = M + 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have h1 : (M + (1 : Matrix ι ι ℝ)) i i = 1 := by simp [hMdiag i]
    rw [patternIndicator_apply_ne_zero (by rw [h1]; exact one_ne_zero), h1]
  · rcases hM01 i j with h | h
    · have h0 : (M + (1 : Matrix ι ι ℝ)) i j = 0 := by simp [Matrix.one_apply_ne hij, h]
      rw [patternIndicator_apply_eq_zero h0, h0]
    · have h1 : (M + (1 : Matrix ι ι ℝ)) i j = 1 := by simp [Matrix.one_apply_ne hij, h]
      rw [patternIndicator_apply_ne_zero (by rw [h1]; exact one_ne_zero), h1]

/-- For an arbitrary matrix `M`, `diag(vec(1 1ᵀ - indicator(M) ⊙ 1 1ᵀ)) vec(Δ) = 0 ↔ Δ ∈ 𝕊(M)`.
-/
theorem diagonal_vec_allOnes_sub_hadamard_patternIndicator_mulVec_eq_zero_iff [Fintype ι]
    [DecidableEq ι] (M Δ : Matrix ι ι ℝ) :
    Matrix.diagonal (allOnesMatrix ι - patternIndicator M ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ↔
      InPattern M Δ := by
  rw [funext_iff, Prod.forall, @forall_comm ι ι, inPattern_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.mulVec_diagonal, Matrix.vec, Matrix.sub_apply, Matrix.hadamard_apply,
    allOnesMatrix_apply, mul_one, Pi.zero_apply]
  by_cases hM : M i j = 0
  · simp [hM]
  · simp [hM]

variable [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the full vectorized PageRank problem (`eq:pagerank_ref`). -/
def IsPRQPRefFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (Δ : Matrix ι ι ℝ) : Prop :=
  (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι) *ᵥ Δ.vec =
      α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) ∧
    kroneckerRowMulId (fun _ ↦ 1) *ᵥ Δ.vec = 0 ∧
    Matrix.diagonal (allOnesMatrix ι - (M + 1) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ∧
    -(Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ A.vec) ≤
      Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec

/-- Definitional expansion of `IsPRQPRefFeasible`. -/
theorem isPRQPRefFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (Δ : Matrix ι ι ℝ) :
    IsPRQPRefFeasible M A α v πHat Δ ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι) *ᵥ Δ.vec =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) ∧
        kroneckerRowMulId (fun _ ↦ 1) *ᵥ Δ.vec = 0 ∧
        Matrix.diagonal (allOnesMatrix ι - (M + 1) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ∧
        -(Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
            A.vec) ≤
          Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
            Δ.vec := by
  rfl

/-- `simp` characterization of `IsPRQPRefFeasible`. -/
@[simp]
theorem isPRQPRefFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {v πHat : ι → ℝ}
    {Δ : Matrix ι ι ℝ} :
    IsPRQPRefFeasible M A α v πHat Δ ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι) *ᵥ Δ.vec =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) ∧
        kroneckerRowMulId (fun _ ↦ 1) *ᵥ Δ.vec = 0 ∧
        Matrix.diagonal (allOnesMatrix ι - (M + 1) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ∧
        -(Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
            A.vec) ≤
          Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
            Δ.vec := by
  rfl

private lemma inv_degreeMatrix_transpose (A : Matrix ι ι ℝ) :
    ((degreeMatrix A)⁻¹)ᵀ = (degreeMatrix A)⁻¹ := by
  rw [degreeMatrix_def, Matrix.inv_diagonal, Matrix.diagonal_transpose]

private lemma pageRankLinearEq_iff_kronecker (A Δ : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0)
    (v πHat : ι → ℝ) :
    ((1 : Matrix ι ι ℝ) - α • ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ) *ᵥ πHat = (1 - α) • v ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι) *ᵥ Δ.vec =
        α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) := by
  have hT : ((degreeMatrix A)⁻¹ * (A + Δ))ᵀ *ᵥ πHat =
      Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) + Δᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) := by
    rw [Matrix.transpose_mul, inv_degreeMatrix_transpose, ← Matrix.mulVec_mulVec,
      Matrix.transpose_add, Matrix.add_mulVec]
  rw [kroneckerRowMulId_commutationMatrix_mulVec_vec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hT, funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  constructor <;> intro h <;> field_simp [hα] at h ⊢ <;> linarith

/-- Equivalence between `IsPageRankFeasible` and the full vectorized problem `eq:pagerank_ref`
when `α ≠ 0`, `∑ i, πHat i = 1`, `M ∈ {0, 1}^{n × n}`, and `∀ i, M i i = 0`. -/
theorem isPageRankFeasible_iff_prQPRefFeasible {M A : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    {v πHat : ι → ℝ} (hπ_sum : ∑ i, πHat i = 1) (hM01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hMdiag : ∀ i, M i i = 0) (Δ : Matrix ι ι ℝ) :
    IsPageRankFeasible M A α v πHat Δ ↔ IsPRQPRefFeasible M A α v πHat Δ := by
  have hpat :
      Matrix.diagonal (allOnesMatrix ι - (M + 1) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec = 0 ↔
        InPattern (M + 1) Δ := by
    nth_rw 1 [← patternIndicator_add_one_eq_of_zero_one_diag_zero hM01 hMdiag]
    exact diagonal_vec_allOnes_sub_hadamard_patternIndicator_mulVec_eq_zero_iff (M + 1) Δ
  have hrow : kroneckerRowMulId (fun _ ↦ 1) *ᵥ Δ.vec = 0 ↔ Δ *ᵥ (fun _ ↦ 1) = 0 := by
    rw [kroneckerRowMulId_mulVec_vec]
  have hoff :
      -(Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
            A.vec) ≤
          Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ Δ.vec ↔
        ∀ i j, i ≠ j → 0 ≤ (A + Δ) i j := by
    rw [diagonal_vec_offDiag_mulVec_eq A, diagonal_vec_offDiag_mulVec_eq Δ, Pi.le_def, Prod.forall,
      @forall_comm ι ι]
    refine forall₂_congr fun i j ↦ ?_
    simp only [Pi.neg_apply, Matrix.vec, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, neg_le_iff_add_nonneg']
  rw [isPageRankFeasible_def, isPRQPRefFeasible_def, hpat, hrow, hoff]
  constructor
  · rintro ⟨hp, hd, ho, hG⟩
    refine ⟨?_, hd, hp, ho⟩
    exact (pageRankLinearEq_iff_kronecker A Δ hα v πHat).mp
      ((googleRowMatrix_transpose_mulVec_eq_iff_fixed_D hd α v hπ_sum).mp hG)
  · rintro ⟨hlin, hd, hp, ho⟩
    refine ⟨hp, hd, ho, ?_⟩
    exact (googleRowMatrix_transpose_mulVec_eq_iff_fixed_D hd α v hπ_sum).mpr
      ((pageRankLinearEq_iff_kronecker A Δ hα v πHat).mpr hlin)

end CommutationAndRef

section PatternPartitionAndShifted

variable {ι : Type*}

/-- Off-diagonal sparsity pattern indices `𝒞`: elements `q ∈ PatternVecIdx (M + 1)` with
`q.1.1 ≠ q.1.2`. -/
@[expose] def OffDiagPatternIdx [DecidableEq ι] (M : Matrix ι ι ℝ) : Type _ :=
  {q : PatternVecIdx (M + 1) // q.1.1 ≠ q.1.2}

/-- `Fintype` instance on `OffDiagPatternIdx M`. -/
noncomputable instance instFintypeOffDiagPatternIdx [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Fintype (OffDiagPatternIdx M) :=
  Subtype.fintype fun q : PatternVecIdx (M + 1) ↦ q.1.1 ≠ q.1.2

/-- `DecidableEq` instance on `OffDiagPatternIdx M`. -/
instance instDecidableEqOffDiagPatternIdx [DecidableEq ι] (M : Matrix ι ι ℝ) :
    DecidableEq (OffDiagPatternIdx M) := Subtype.instDecidableEq

/-- Diagonal sparsity pattern indices `ℱ`: elements `q ∈ PatternVecIdx (M + 1)` with
`q.1.1 = q.1.2`. -/
@[expose] def DiagPatternIdx [DecidableEq ι] (M : Matrix ι ι ℝ) : Type _ :=
  {q : PatternVecIdx (M + 1) // q.1.1 = q.1.2}

/-- `Fintype` instance on `DiagPatternIdx M`. -/
noncomputable instance instFintypeDiagPatternIdx [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Fintype (DiagPatternIdx M) :=
  Subtype.fintype fun q : PatternVecIdx (M + 1) ↦ q.1.1 = q.1.2

/-- `DecidableEq` instance on `DiagPatternIdx M`. -/
instance instDecidableEqDiagPatternIdx [DecidableEq ι] (M : Matrix ι ι ℝ) :
    DecidableEq (DiagPatternIdx M) := Subtype.instDecidableEq

section Cardinalities

variable [DecidableEq ι]

/-- Equivalence between `DiagPatternIdx M` (`ℱ`) and `ι` when `(M + 1) i i ≠ 0` for all `i`. -/
def diagPatternIdxEquiv (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0) :
    DiagPatternIdx M ≃ ι where
  toFun d := d.1.1.1
  invFun i := ⟨⟨(i, i), hdiag i⟩, rfl⟩
  left_inv d := by
    rcases d with ⟨⟨⟨j, i⟩, hM⟩, hji⟩
    dsimp only at hji
    subst hji
    rfl
  right_inv _ := rfl

/-- Evaluation of `diagPatternIdxEquiv`. -/
@[simp]
theorem diagPatternIdxEquiv_apply (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0)
    (d : DiagPatternIdx M) : diagPatternIdxEquiv M hdiag d = d.1.1.1 := by rfl

/-- Evaluation of `(diagPatternIdxEquiv M hdiag).symm`. -/
@[simp]
theorem diagPatternIdxEquiv_symm_apply (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0)
    (i : ι) : (diagPatternIdxEquiv M hdiag).symm i = ⟨⟨(i, i), hdiag i⟩, rfl⟩ := by rfl

variable [Fintype ι]

/-- Cardinality of `DiagPatternIdx M` equals `Fintype.card ι` when `(M + 1) i i ≠ 0` for all `i`.
-/
theorem card_diagPatternIdx (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0) :
    Fintype.card (DiagPatternIdx M) = Fintype.card ι :=
  Fintype.card_congr (diagPatternIdxEquiv M hdiag)

/-- Partition identity `|ι| + |𝒞| = n_{p_{M + I}}` when `(M + 1) i i ≠ 0` for all `i`. -/
theorem card_add_card_offDiagPatternIdx (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0) :
    Fintype.card ι + Fintype.card (OffDiagPatternIdx M) = patternCount (M + 1) := by
  have heq := Fintype.card_congr (Equiv.sumCompl fun q : PatternVecIdx (M + 1) ↦ q.1.1 = q.1.2)
  rw [Fintype.card_sum, card_patternVecIdx] at heq
  change Fintype.card (DiagPatternIdx M) + Fintype.card (OffDiagPatternIdx M) =
    patternCount (M + 1) at heq
  rwa [card_diagPatternIdx M hdiag] at heq

/-- Cardinality `|𝒞| = n_{p_{M + I}} - |ι|` when `(M + 1) i i ≠ 0` for all `i`. -/
theorem card_offDiagPatternIdx (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0) :
    Fintype.card (OffDiagPatternIdx M) = patternCount (M + 1) - Fintype.card ι := by
  have h := card_add_card_offDiagPatternIdx M hdiag
  omega

end Cardinalities

variable [DecidableEq ι]

/-- Selector matrix `I_{|𝒞| × n_{P_{M+I}}}` extracting the off-diagonal pattern coordinates
`𝒞 = OffDiagPatternIdx M`. -/
def offDiagPatternSel (M : Matrix ι ι ℝ) :
    Matrix (OffDiagPatternIdx M) (PatternVecIdx (M + 1)) ℝ :=
  fun c q ↦ if c.1 = q then 1 else 0

/-- Definitional expansion of `offDiagPatternSel`. -/
theorem offDiagPatternSel_def (M : Matrix ι ι ℝ) :
    offDiagPatternSel M = fun c q ↦ if c.1 = q then 1 else 0 := by rfl

/-- Entrywise evaluation of `offDiagPatternSel`. -/
@[simp]
theorem offDiagPatternSel_apply (M : Matrix ι ι ℝ) (c : OffDiagPatternIdx M)
    (q : PatternVecIdx (M + 1)) :
    offDiagPatternSel M c q = if c.1 = q then 1 else 0 := by rfl

variable [Fintype ι]

/-- Multiplying `offDiagPatternSel M` by a pattern vector extracts its `𝒞`-coordinates. -/
@[simp]
theorem offDiagPatternSel_mulVec (M : Matrix ι ι ℝ) (x : PatternVecIdx (M + 1) → ℝ)
    (c : OffDiagPatternIdx M) : (offDiagPatternSel M *ᵥ x) c = x c.1 := by
  simp [Matrix.mulVec, dotProduct, offDiagPatternSel_apply]

/-- Action of `(offDiagPatternSel M)ᵀ` on an off-diagonal coordinate: recovers `y ⟨q, hq⟩`. -/
theorem transpose_offDiagPatternSel_mulVec_of_ne (M : Matrix ι ι ℝ)
    (y : OffDiagPatternIdx M → ℝ) {q : PatternVecIdx (M + 1)} (hq : q.1.1 ≠ q.1.2) :
    ((offDiagPatternSel M)ᵀ *ᵥ y) q = y ⟨q, hq⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, offDiagPatternSel_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨q, hq⟩]
  · simp
  · intro c _ hc
    have hne : c.1 ≠ q := fun h ↦ hc (Subtype.ext h)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Action of `(offDiagPatternSel M)ᵀ` on a diagonal coordinate: vanishes identically. -/
theorem transpose_offDiagPatternSel_mulVec_of_eq (M : Matrix ι ι ℝ)
    (y : OffDiagPatternIdx M → ℝ) {q : PatternVecIdx (M + 1)} (hq : q.1.1 = q.1.2) :
    ((offDiagPatternSel M)ᵀ *ᵥ y) q = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, offDiagPatternSel_apply]
  exact Finset.sum_eq_zero fun c _ ↦ by
    have hne : c.1 ≠ q := fun h ↦ c.2 (by rw [h]; exact hq)
    simp [hne]

/-- The `ℓ¹` norm of `off-diag(patternMatrix (M + 1) x)` equals `‖offDiagPatternSel M *ᵥ x‖₁`.
-/
theorem entryL1Norm_offDiagMatrix_patternMatrix (M : Matrix ι ι ℝ)
    (x : PatternVecIdx (M + 1) → ℝ) :
    Matrix.entryL1Norm (offDiagMatrix (patternMatrix (M + 1) x)) =
      Matrix.l1VecNorm (offDiagPatternSel M *ᵥ x) := by
  rw [Matrix.entryL1Norm_def, Matrix.l1VecNorm_def]
  let g : ι × ι → ℝ := fun p ↦ |offDiagMatrix (patternMatrix (M + 1) x) p.2 p.1|
  have hsum : (∑ i : ι, ∑ j : ι, |offDiagMatrix (patternMatrix (M + 1) x) i j|) =
      ∑ p : ι × ι, g p := (Fintype.sum_prod_type_right g).symm
  rw [hsum]
  refine (Fintype.sum_of_injective (fun c : OffDiagPatternIdx M ↦ c.1.1)
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun c ↦ |(offDiagPatternSel M *ᵥ x) c|) g ?_ ?_).symm
  · intro p hp
    by_cases h12 : p.1 = p.2
    · simp [g, h12]
    · by_cases hM : (M + 1) p.2 p.1 = 0
      · simp [g, Ne.symm h12, transpose_patternProj_mulVec_of_eq_zero (M + 1) x hM]
      · exact False.elim (hp ⟨⟨⟨p, hM⟩, h12⟩, rfl⟩)
  · intro c
    simp only [g, offDiagMatrix_apply_ne _ c.2.symm, patternMatrix_apply,
      transpose_patternProj_mulVec_of_ne_zero (M + 1) x c.1.2, offDiagPatternSel_mulVec]
    rfl

/-- For `Δ ∈ 𝕊(M + I)`, `‖offDiagPatternSel M *ᵥ (P_{M+I} vec(Δ))‖₁ = ‖off-diag(Δ)‖₁`. -/
theorem l1VecNorm_offDiagPatternSel_mulVec_patternProj_vec {M Δ : Matrix ι ι ℝ}
    (hΔ : InPattern (M + 1) Δ) :
    Matrix.l1VecNorm (offDiagPatternSel M *ᵥ (patternProj (M + 1) *ᵥ Δ.vec)) =
      Matrix.entryL1Norm (offDiagMatrix Δ) := by
  rw [← entryL1Norm_offDiagMatrix_patternMatrix M (patternProj (M + 1) *ᵥ Δ.vec),
    patternMatrix_patternProj_vec_of_inPattern hΔ]

/-- Shift vector `a = P_{M+I} vec(off-diag(A))` appearing in `eq:QP1_PR`. -/
noncomputable def prPatternShift (M A : Matrix ι ι ℝ) : PatternVecIdx (M + 1) → ℝ :=
  patternProj (M + 1) *ᵥ (offDiagMatrix A).vec

/-- Definitional expansion of `prPatternShift`. -/
theorem prPatternShift_def (M A : Matrix ι ι ℝ) :
    prPatternShift M A = patternProj (M + 1) *ᵥ (offDiagMatrix A).vec := by rfl

/-- On diagonal indices `q ∈ ℱ`, `prPatternShift M A q = 0`. -/
@[simp]
theorem prPatternShift_apply_eq (M A : Matrix ι ι ℝ) {q : PatternVecIdx (M + 1)}
    (hq : q.1.1 = q.1.2) : prPatternShift M A q = 0 := by
  rw [prPatternShift_def, patternProj_mulVec, Matrix.vec, hq, offDiagMatrix_apply_eq]

/-- On off-diagonal indices `q ∈ 𝒞`, `prPatternShift M A q = A q.1.2 q.1.1`. -/
@[simp]
theorem prPatternShift_apply_ne (M A : Matrix ι ι ℝ) {q : PatternVecIdx (M + 1)}
    (hq : q.1.1 ≠ q.1.2) : prPatternShift M A q = A q.1.2 q.1.1 := by
  rw [prPatternShift_def, patternProj_mulVec, Matrix.vec, offDiagMatrix_apply_ne A hq.symm]

/-- Equivalent formula `a = P_{M+I} diag(vec(1 1ᵀ - I ⊙ 1 1ᵀ)) vec(A)` from Section 4.1. -/
theorem prPatternShift_eq_patternProj_diagonal_mulVec (M A : Matrix ι ι ℝ) :
    prPatternShift M A =
      patternProj (M + 1) *ᵥ
        (Matrix.diagonal (allOnesMatrix ι - (1 : Matrix ι ι ℝ) ⊙ allOnesMatrix ι).vec *ᵥ
          A.vec) := by
  rw [prPatternShift_def, diagonal_vec_offDiag_mulVec_eq]

/-- Shifted objective `‖x̄ - a‖₂² + τ ‖x̄_𝒞 - a_𝒞‖₁` (`eq:QP1_PR`). -/
noncomputable def prShiftedObjective {M : Matrix ι ι ℝ} (τ : ℝ)
    (a xBar : PatternVecIdx (M + 1) → ℝ) : ℝ :=
  Matrix.vecL2Norm (xBar - a) ^ 2 + τ * Matrix.l1VecNorm (offDiagPatternSel M *ᵥ (xBar - a))

/-- Definitional expansion of `prShiftedObjective`. -/
theorem prShiftedObjective_def {M : Matrix ι ι ℝ} (τ : ℝ)
    (a : PatternVecIdx (M + 1) → ℝ) :
    prShiftedObjective (M := M) τ a = fun xBar ↦
      Matrix.vecL2Norm (xBar - a) ^ 2 +
        τ * Matrix.l1VecNorm (offDiagPatternSel M *ᵥ (xBar - a)) := by
  rfl

/-- Application lemma for `prShiftedObjective`. -/
@[simp]
theorem prShiftedObjective_apply {M : Matrix ι ι ℝ} (τ : ℝ)
    (a xBar : PatternVecIdx (M + 1) → ℝ) :
    prShiftedObjective τ a xBar =
      Matrix.vecL2Norm (xBar - a) ^ 2 +
        τ * Matrix.l1VecNorm (offDiagPatternSel M *ᵥ (xBar - a)) := by
  rfl

/-- Feasibility predicate for the pattern-reduced formulation (`eq:pagerank_vec`). -/
def IsPRReducedFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (x : PatternVecIdx (M + 1) → ℝ) : Prop :=
  (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
        (patternProj (M + 1))ᵀ) *ᵥ x =
      α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) ∧
    (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ x = 0 ∧
    ∀ c : OffDiagPatternIdx M, -(patternProj (M + 1) *ᵥ A.vec) c.1 ≤ x c.1

/-- Definitional expansion of `IsPRReducedFeasible`. -/
theorem isPRReducedFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (x : PatternVecIdx (M + 1) → ℝ) :
    IsPRReducedFeasible M A α v πHat x ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
            (patternProj (M + 1))ᵀ) *ᵥ x =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) ∧
        (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ x = 0 ∧
        ∀ c : OffDiagPatternIdx M, -(patternProj (M + 1) *ᵥ A.vec) c.1 ≤ x c.1 := by
  rfl

/-- `simp` characterization of `IsPRReducedFeasible`. -/
@[simp]
theorem isPRReducedFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {v πHat : ι → ℝ}
    {x : PatternVecIdx (M + 1) → ℝ} :
    IsPRReducedFeasible M A α v πHat x ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
            (patternProj (M + 1))ᵀ) *ᵥ x =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) ∧
        (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ x = 0 ∧
        ∀ c : OffDiagPatternIdx M, -(patternProj (M + 1) *ᵥ A.vec) c.1 ≤ x c.1 := by
  rfl

/-- Feasibility predicate for the shifted QP formulation (`eq:QP1_PR`). -/
def IsPRShiftedFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) : Prop :=
  (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
        (patternProj (M + 1))ᵀ) *ᵥ xBar =
      α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) +
        (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
          (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
    (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ xBar =
      (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
    ∀ c : OffDiagPatternIdx M, 0 ≤ xBar c.1

/-- Definitional expansion of `IsPRShiftedFeasible`. -/
theorem isPRShiftedFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) :
    IsPRShiftedFeasible M A α v πHat xBar ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
            (patternProj (M + 1))ᵀ) *ᵥ xBar =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) +
            (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
              (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
        (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ xBar =
          (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
        ∀ c : OffDiagPatternIdx M, 0 ≤ xBar c.1 := by
  rfl

/-- `simp` characterization of `IsPRShiftedFeasible`. -/
@[simp]
theorem isPRShiftedFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {v πHat : ι → ℝ}
    {xBar : PatternVecIdx (M + 1) → ℝ} :
    IsPRShiftedFeasible M A α v πHat xBar ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
            (patternProj (M + 1))ᵀ) *ᵥ xBar =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) +
            (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
              (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
        (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ xBar =
          (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
        ∀ c : OffDiagPatternIdx M, 0 ≤ xBar c.1 := by
  rfl

/-- Equivalence between `IsPageRankFeasible` on `patternMatrix (M + 1) x` and
`IsPRReducedFeasible` (`eq:pagerank_vec`). -/
theorem isPageRankFeasible_patternMatrix_iff {M A : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    {v πHat : ι → ℝ} (hπ_sum : ∑ i, πHat i = 1) (hA : ∀ i j, 0 ≤ A i j)
    (x : PatternVecIdx (M + 1) → ℝ) :
    IsPageRankFeasible M A α v πHat (patternMatrix (M + 1) x) ↔
      IsPRReducedFeasible M A α v πHat x := by
  have hrow_eq :
      patternMatrix (M + 1) x *ᵥ (fun _ ↦ 1) =
        (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ x := by
    rw [← kroneckerRowMulId_mulVec_vec, vec_patternMatrix, Matrix.mulVec_mulVec]
  have hoff :
      (∀ i j, i ≠ j → 0 ≤ (A + patternMatrix (M + 1) x) i j) ↔
        ∀ c : OffDiagPatternIdx M, -(patternProj (M + 1) *ᵥ A.vec) c.1 ≤ x c.1 := by
    refine ⟨fun hnn c ↦ ?_, fun hle i j hij ↦ ?_⟩
    · have hq := hnn c.1.1.2 c.1.1.1 c.2.symm
      rw [Matrix.add_apply, patternMatrix_apply,
        transpose_patternProj_mulVec_of_ne_zero (M + 1) x c.1.2] at hq
      have hproj := patternProj_mulVec (M + 1) A.vec c.1
      change -((patternProj (M + 1) *ᵥ A.vec) c.1) ≤ x c.1
      rw [hproj]
      exact neg_le_iff_add_nonneg'.mpr hq
    · by_cases hM : (M + 1) i j = 0
      · rw [Matrix.add_apply, (inPattern_patternMatrix (M + 1) x).eq_zero hM, add_zero]
        exact hA i j
      · have hq := hle ⟨⟨(j, i), hM⟩, hij.symm⟩
        have hproj := patternProj_mulVec (M + 1) A.vec ⟨(j, i), hM⟩
        change -((patternProj (M + 1) *ᵥ A.vec) ⟨(j, i), hM⟩) ≤ x ⟨(j, i), hM⟩ at hq
        rw [hproj] at hq
        rw [Matrix.add_apply, patternMatrix_apply,
          transpose_patternProj_mulVec_of_ne_zero (M + 1) x hM]
        exact neg_le_iff_add_nonneg'.mp hq
  rw [isPageRankFeasible_def, isPRReducedFeasible_def]
  constructor
  · rintro ⟨_, hΔ, hnn, hG⟩
    have hlin := (pageRankLinearEq_iff_kronecker A _ hα v πHat).mp
      ((googleRowMatrix_transpose_mulVec_eq_iff_fixed_D hΔ α v hπ_sum).mp hG)
    rw [vec_patternMatrix, Matrix.mulVec_mulVec] at hlin
    exact ⟨hlin, hrow_eq.symm.trans hΔ, hoff.mp hnn⟩
  · rintro ⟨hlin, hrow, hle⟩
    have hΔ : patternMatrix (M + 1) x *ᵥ (fun _ ↦ 1) = 0 := hrow_eq.trans hrow
    rw [← Matrix.mulVec_mulVec, ← vec_patternMatrix] at hlin
    exact ⟨inPattern_patternMatrix (M + 1) x, hΔ, hoff.mpr hle,
      (googleRowMatrix_transpose_mulVec_eq_iff_fixed_D hΔ α v hπ_sum).mpr
        ((pageRankLinearEq_iff_kronecker A _ hα v πHat).mpr hlin)⟩

/-- Equivalence between `IsPageRankFeasible` on `Δ ∈ 𝕊(M + I)` and `IsPRReducedFeasible` on
`P_{M+I} vec(Δ)`. -/
theorem isPageRankFeasible_iff_prReducedFeasible {M A : Matrix ι ι ℝ} {α : ℝ} (hα : α ≠ 0)
    {v πHat : ι → ℝ} (hπ_sum : ∑ i, πHat i = 1) (hA : ∀ i j, 0 ≤ A i j)
    {Δ : Matrix ι ι ℝ} (hΔ : InPattern (M + 1) Δ) :
    IsPageRankFeasible M A α v πHat Δ ↔
      IsPRReducedFeasible M A α v πHat (patternProj (M + 1) *ᵥ Δ.vec) := by
  conv_lhs => rw [← patternMatrix_patternProj_vec_of_inPattern hΔ]
  exact isPageRankFeasible_patternMatrix_iff hα hπ_sum hA _

/-- Existential feasibility equivalence between `IsPageRankFeasible` and `IsPRReducedFeasible`.
-/
theorem exists_isPageRankFeasible_iff_exists_prReducedFeasible {M A : Matrix ι ι ℝ} {α : ℝ}
    (hα : α ≠ 0) (v : ι → ℝ) {πHat : ι → ℝ} (hπ_sum : ∑ i, πHat i = 1)
    (hA : ∀ i j, 0 ≤ A i j) :
    (∃ Δ : Matrix ι ι ℝ, IsPageRankFeasible M A α v πHat Δ) ↔
      ∃ x : PatternVecIdx (M + 1) → ℝ, IsPRReducedFeasible M A α v πHat x :=
  ⟨fun ⟨Δ, hΔ⟩ ↦ ⟨patternProj (M + 1) *ᵥ Δ.vec, (isPageRankFeasible_iff_prReducedFeasible hα
      hπ_sum hA ((isPageRankFeasible_def M A α v πHat Δ).mp hΔ).1).mp hΔ⟩,
    fun ⟨x, hx⟩ ↦ ⟨patternMatrix (M + 1) x,
      (isPageRankFeasible_patternMatrix_iff hα hπ_sum hA x).mpr hx⟩⟩

/-- Equivalence between `IsPRReducedFeasible` and `IsPRShiftedFeasible` under the change of
variables `x̄ = x + a`. -/
theorem isPRReducedFeasible_iff_prShiftedFeasible (M A : Matrix ι ι ℝ) (α : ℝ)
    (v πHat : ι → ℝ) (x : PatternVecIdx (M + 1) → ℝ) :
    IsPRReducedFeasible M A α v πHat x ↔
      IsPRShiftedFeasible M A α v πHat (x + prPatternShift M A) := by
  rw [isPRReducedFeasible_def, isPRShiftedFeasible_def, Matrix.mulVec_add, Matrix.mulVec_add]
  refine and_congr ⟨fun h ↦ by rw [h], add_right_cancel⟩
    (and_congr ⟨fun h ↦ by rw [h, zero_add], fun h ↦ by simpa using h⟩ ?_)
  refine forall_congr' fun c ↦ ?_
  rw [Pi.add_apply, prPatternShift_apply_ne M A c.2, patternProj_mulVec, Matrix.vec]
  exact neg_le_iff_add_nonneg

/-- Exact objective scaling between `pageRankObjective` and `prShiftedObjective` (`eq:QP1_PR`).
-/
theorem pageRankObjective_patternMatrix_eq_mul_prShiftedObjective {M A : Matrix ι ι ℝ} {β : ℝ}
    (hβ : β ≠ 0) (x : PatternVecIdx (M + 1) → ℝ) :
    pageRankObjective β (patternMatrix (M + 1) x) =
      β * prShiftedObjective ((1 - β) / β) (prPatternShift M A) (x + prPatternShift M A) := by
  rw [pageRankObjective_def, frobeniusNorm_eq_vecL2Norm_vec, vec_patternMatrix,
    vecL2Norm_transpose_mulVec_patternProj, entryL1Norm_offDiagMatrix_patternMatrix,
    prShiftedObjective_apply, add_sub_cancel_right]
  field_simp [hβ]

end PatternPartitionAndShifted

section StandardQP

variable {ι : Type*}

/-- Variable index type `(n_{P_{M+I}} ⊕ |𝒞|) ⊕ |𝒞|` for `eq:p1PR_standard_form_Final`. -/
abbrev PRQPVar [DecidableEq ι] (M : Matrix ι ι ℝ) : Type _ :=
  (PatternVecIdx (M + 1) ⊕ OffDiagPatternIdx M) ⊕ OffDiagPatternIdx M

/-- Constraint index type `(ι ⊕ ι) ⊕ |𝒞|` for `eq:PR_QP_formulation_Blocks`. -/
abbrev PRQPCon [DecidableEq ι] (M : Matrix ι ι ℝ) : Type _ :=
  (ι ⊕ ι) ⊕ OffDiagPatternIdx M

section Cardinality

variable [Fintype ι] [DecidableEq ι]

/-- Dimension formula for `PRQPVar M`. -/
theorem card_prQPVar (M : Matrix ι ι ℝ) :
    Fintype.card (PRQPVar M) = patternCount (M + 1) + 2 * Fintype.card (OffDiagPatternIdx M) := by
  simp only [Fintype.card_sum, card_patternVecIdx]
  ring

/-- Dimension formula `3 n_{p_{M+I}} - 2 |ι|` for `PRQPVar M` when `(M + 1) i i ≠ 0` for all `i`.
-/
theorem card_prQPVar_of_diag_ne_zero (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0) :
    Fintype.card (PRQPVar M) = 3 * patternCount (M + 1) - 2 * Fintype.card ι := by
  have hpart := card_add_card_offDiagPatternIdx M hdiag
  rw [card_prQPVar]
  omega

/-- Row dimension formula `2 |ι| + |𝒞|` for `PRQPCon M`. -/
theorem card_prQPCon (M : Matrix ι ι ℝ) :
    Fintype.card (PRQPCon M) = 2 * Fintype.card ι + Fintype.card (OffDiagPatternIdx M) := by
  simp only [Fintype.card_sum]
  ring

/-- Row dimension formula `|ι| + n_{p_{M+I}}` for `PRQPCon M` when `(M + 1) i i ≠ 0` for all
`i`. -/
theorem card_prQPCon_of_diag_ne_zero (M : Matrix ι ι ℝ) (hdiag : ∀ i, (M + 1) i i ≠ 0) :
    Fintype.card (PRQPCon M) = Fintype.card ι + patternCount (M + 1) := by
  rw [card_prQPCon, ← card_add_card_offDiagPatternIdx M hdiag]
  ring

end Cardinality

variable [DecidableEq ι]

/-- Quadratic Hessian matrix `Q = blkdiag(2 I, 0, 0)` in `eq:PR_QP_formulation_Blocks`. -/
def prQPQ (M : Matrix ι ι ℝ) : Matrix (PRQPVar M) (PRQPVar M) ℝ :=
  Matrix.fromBlocks3 ((2 : ℝ) • 1) 0 0 0 0 0 0 0 0

/-- Definitional expansion of `prQPQ`. -/
theorem prQPQ_def (M : Matrix ι ι ℝ) :
    prQPQ M = Matrix.fromBlocks3 ((2 : ℝ) • 1) 0 0 0 0 0 0 0 0 := by rfl

/-- Symmetry of the QP Hessian `prQPQ M`. -/
theorem prQPQ_isSymm (M : Matrix ι ι ℝ) : (prQPQ M).IsSymm := by
  rw [Matrix.IsSymm, prQPQ_def, Matrix.fromBlocks3_transpose]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero]

/-- Action of `prQPQ M` on a 3-block vector `(x̄; ℓ⁺; ℓ⁻)`. -/
theorem prQPQ_mulVec_vec3 [Fintype ι] (M : Matrix ι ι ℝ) (xBar : PatternVecIdx (M + 1) → ℝ)
    (lPos lNeg : OffDiagPatternIdx M → ℝ) :
    prQPQ M *ᵥ Matrix.vec3 xBar lPos lNeg = Matrix.vec3 ((2 : ℝ) • xBar) 0 0 := by
  rw [prQPQ_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Matrix.zero_mulVec, add_zero]

/-- Positive semidefiniteness of the QP Hessian `prQPQ M`. -/
theorem prQPQ_posSemidef [Finite ι] (M : Matrix ι ι ℝ) : (prQPQ M).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (prQPQ_isSymm M)) fun x ↦ ?_
  rw [← Matrix.vec3_surjective x, star_trivial, prQPQ_mulVec_vec3, Matrix.dotProduct_vec3,
    dotProduct_zero, dotProduct_zero, add_zero, add_zero]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun q _ ↦ by nlinarith [sq_nonneg (x (Sum.inl (Sum.inl q)))]

variable [Fintype ι]

/-- Linear cost vector `c = (-2 a; τ 1_{|𝒞|}; τ 1_{|𝒞|})` with `τ = (1 - β) / β`. -/
noncomputable def prQPc (M A : Matrix ι ι ℝ) (β : ℝ) : PRQPVar M → ℝ :=
  Matrix.vec3 ((-2 : ℝ) • prPatternShift M A) (fun _ ↦ (1 - β) / β) (fun _ ↦ (1 - β) / β)

/-- Definitional expansion of `prQPc`. -/
theorem prQPc_def (M A : Matrix ι ι ℝ) (β : ℝ) :
    prQPc M A β =
      Matrix.vec3 ((-2 : ℝ) • prPatternShift M A) (fun _ ↦ (1 - β) / β) (fun _ ↦ (1 - β) / β) :=
  by rfl

/-- Equality constraint block matrix `L` in `eq:PR_QP_formulation_Blocks`. -/
noncomputable def prQPL (M A : Matrix ι ι ℝ) (πHat : ι → ℝ) :
    Matrix (PRQPCon M) (PRQPVar M) ℝ :=
  Matrix.fromBlocks3
    (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
      (patternProj (M + 1))ᵀ) 0 0
    (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) 0 0
    (-(offDiagPatternSel M)) 1 (-1)

/-- Definitional expansion of `prQPL`. -/
theorem prQPL_def (M A : Matrix ι ι ℝ) (πHat : ι → ℝ) :
    prQPL M A πHat = Matrix.fromBlocks3
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
        (patternProj (M + 1))ᵀ) 0 0
      (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) 0 0
      (-(offDiagPatternSel M)) 1 (-1) := by rfl

/-- Right-hand side vector `b` in `eq:PR_QP_formulation_Blocks`. -/
noncomputable def prQPb (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ) : PRQPCon M → ℝ :=
  Matrix.vec3
    (α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) +
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
        (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A)
    ((kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A)
    (-(offDiagPatternSel M *ᵥ prPatternShift M A))

/-- Definitional expansion of `prQPb`. -/
theorem prQPb_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ) :
    prQPb M A α v πHat = Matrix.vec3
      (α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) +
        (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
          (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A)
      ((kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A)
      (-(offDiagPatternSel M *ᵥ prPatternShift M A)) := by rfl

/-- Standard QP objective `(1/2) xᵀ Q x + cᵀ x` (`eq:p1PR_standard_form_Final`). -/
noncomputable def prStandardQPObjective (M A : Matrix ι ι ℝ) (β : ℝ) (x : PRQPVar M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ prQPQ M *ᵥ x) + prQPc M A β ⬝ᵥ x

/-- Definitional expansion of `prStandardQPObjective`. -/
theorem prStandardQPObjective_def (M A : Matrix ι ι ℝ) (β : ℝ) :
    prStandardQPObjective M A β =
      fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ prQPQ M *ᵥ x) + prQPc M A β ⬝ᵥ x := by rfl

/-- Application lemma for `prStandardQPObjective`. -/
@[simp]
theorem prStandardQPObjective_apply (M A : Matrix ι ι ℝ) (β : ℝ) (x : PRQPVar M → ℝ) :
    prStandardQPObjective M A β x =
      (1 / 2 : ℝ) * (x ⬝ᵥ prQPQ M *ᵥ x) + prQPc M A β ⬝ᵥ x := by rfl

/-- Feasibility predicate `L x = b ∧ ∀ i ∈ \widehat{𝒞}, 0 ≤ x_i` for
`eq:p1PR_standard_form_Final`. -/
def IsPRStandardQPFeasible (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (x : PRQPVar M → ℝ) : Prop :=
  prQPL M A πHat *ᵥ x = prQPb M A α v πHat ∧
    (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inl (Sum.inl c.1))) ∧
    (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inl (Sum.inr c))) ∧
    (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inr c))

/-- Definitional expansion of `IsPRStandardQPFeasible`. -/
theorem isPRStandardQPFeasible_def (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (x : PRQPVar M → ℝ) :
    IsPRStandardQPFeasible M A α v πHat x ↔
      prQPL M A πHat *ᵥ x = prQPb M A α v πHat ∧
        (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inl (Sum.inl c.1))) ∧
        (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inl (Sum.inr c))) ∧
        (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inr c)) := by rfl

/-- `simp` characterization of `IsPRStandardQPFeasible`. -/
@[simp]
theorem isPRStandardQPFeasible_iff {M A : Matrix ι ι ℝ} {α : ℝ} {v πHat : ι → ℝ}
    {x : PRQPVar M → ℝ} :
    IsPRStandardQPFeasible M A α v πHat x ↔
      prQPL M A πHat *ᵥ x = prQPb M A α v πHat ∧
        (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inl (Sum.inl c.1))) ∧
        (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inl (Sum.inr c))) ∧
        (∀ c : OffDiagPatternIdx M, 0 ≤ x (Sum.inr c)) := by rfl

/-- Block matrix-vector product `L *ᵥ (x̄; ℓ⁺; ℓ⁻)`. -/
@[simp]
theorem prQPL_mulVec_vec3 (M A : Matrix ι ι ℝ) (πHat : ι → ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) (lPos lNeg : OffDiagPatternIdx M → ℝ) :
    prQPL M A πHat *ᵥ Matrix.vec3 xBar lPos lNeg =
      Matrix.vec3
        ((kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
          (patternProj (M + 1))ᵀ) *ᵥ xBar)
        ((kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ xBar)
        (-(offDiagPatternSel M *ᵥ xBar) + lPos - lNeg) := by
  rw [prQPL_def, Matrix.fromBlocks3_mulVec_vec3]
  simp [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, sub_eq_add_neg, add_assoc]

/-- Equivalence of `L *ᵥ (x̄; ℓ⁺; ℓ⁻) = b` with the block equations of
`eq:PR_QP_formulation_Blocks`. -/
theorem prQPL_mulVec_vec3_eq_prQPb_iff (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) (lPos lNeg : OffDiagPatternIdx M → ℝ) :
    prQPL M A πHat *ᵥ Matrix.vec3 xBar lPos lNeg = prQPb M A α v πHat ↔
      (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
            (patternProj (M + 1))ᵀ) *ᵥ xBar =
          α⁻¹ • (πHat - (1 - α) • v) - Aᵀ *ᵥ ((degreeMatrix A)⁻¹ *ᵥ πHat) +
            (kroneckerRowMulId ((degreeMatrix A)⁻¹ *ᵥ πHat) * commutationMatrix ι *
              (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
        (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ xBar =
          (kroneckerRowMulId (fun _ ↦ 1) * (patternProj (M + 1))ᵀ) *ᵥ prPatternShift M A ∧
        lPos - lNeg = offDiagPatternSel M *ᵥ (xBar - prPatternShift M A) := by
  rw [prQPL_mulVec_vec3, prQPb_def, Matrix.vec3_ext_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [Matrix.mulVec_sub, funext_iff, funext_iff]
  refine forall_congr' fun c ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma prPosPart_sub_negPart (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total t 0 with h | h <;> simp [h]

private lemma prPosPart_add_negPart (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]

private lemma isPRStandardQPFeasible_posPart_negPart {M A : Matrix ι ι ℝ} {α : ℝ}
    {v πHat : ι → ℝ} {xBar : PatternVecIdx (M + 1) → ℝ}
    (h : IsPRShiftedFeasible M A α v πHat xBar) :
    let d := offDiagPatternSel M *ᵥ (xBar - prPatternShift M A)
    IsPRStandardQPFeasible M A α v πHat
      (Matrix.vec3 xBar (fun c ↦ max (d c) 0) (fun c ↦ max (-d c) 0)) := by
  obtain ⟨hlin1, hlin2, hx⟩ := (isPRShiftedFeasible_def M A α v πHat xBar).mp h
  refine ⟨(prQPL_mulVec_vec3_eq_prQPb_iff ..).mpr
    ⟨hlin1, hlin2, funext fun _ ↦ prPosPart_sub_negPart _⟩, ?_, ?_, ?_⟩
  · intro c
    rw [Matrix.vec3_inl_inl]
    exact hx c
  · intro c
    rw [Matrix.vec3_inl_inr]
    exact le_max_right _ _
  · intro c
    rw [Matrix.vec3_inr]
    exact le_max_right _ _

/-- Feasibility equivalence between `IsPRShiftedFeasible` (`eq:QP1_PR`) and the standard block QP
`IsPRStandardQPFeasible` (`eq:p1PR_standard_form_Final`). -/
theorem isPRShiftedFeasible_iff_exists_standardQP (M A : Matrix ι ι ℝ) (α : ℝ) (v πHat : ι → ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) :
    IsPRShiftedFeasible M A α v πHat xBar ↔
      ∃ lPos lNeg : OffDiagPatternIdx M → ℝ,
        IsPRStandardQPFeasible M A α v πHat (Matrix.vec3 xBar lPos lNeg) := by
  refine ⟨fun h ↦ ⟨_, _, isPRStandardQPFeasible_posPart_negPart h⟩, ?_⟩
  rintro ⟨lPos, lNeg, hL, hx, _, _⟩
  rw [prQPL_mulVec_vec3_eq_prQPb_iff] at hL
  refine ⟨hL.1, hL.2.1, fun c ↦ ?_⟩
  simpa using hx c

/-- Explicit evaluation of `prStandardQPObjective` on a 3-block vector `(x̄; ℓ⁺; ℓ⁻)`. -/
theorem prStandardQPObjective_vec3_eq (M A : Matrix ι ι ℝ) (β : ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) (lPos lNeg : OffDiagPatternIdx M → ℝ) :
    prStandardQPObjective M A β (Matrix.vec3 xBar lPos lNeg) =
      Matrix.vecL2Norm (xBar - prPatternShift M A) ^ 2 -
        Matrix.vecL2Norm (prPatternShift M A) ^ 2 +
        ((1 - β) / β) * (∑ c, lPos c + ∑ c, lNeg c) := by
  set a := prPatternShift M A
  have hsq (u : PatternVecIdx (M + 1) → ℝ) : Matrix.vecL2Norm u ^ 2 = ∑ q, u q ^ 2 :=
    vecL2Norm_sq_eq_sum_sq u
  rw [prStandardQPObjective_apply, prQPQ_mulVec_vec3, prQPc_def, Matrix.dotProduct_vec3,
    Matrix.dotProduct_vec3, dotProduct_zero, dotProduct_zero, add_zero, add_zero, hsq, hsq]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have h1 : (1 / 2 : ℝ) * ∑ q, xBar q * (2 * xBar q) + ∑ q, (-2 : ℝ) * a q * xBar q =
      ∑ q, (xBar q - a q) ^ 2 - ∑ q, a q ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ c, ((1 - β) / β) * lPos c + ∑ c, ((1 - β) / β) * lNeg c =
      ((1 - β) / β) * (∑ c, lPos c + ∑ c, lNeg c) := by
    simp only [← Finset.mul_sum, mul_add]
  linarith [h1, h2]

/-- Lower bound relating `prShiftedObjective` and `prStandardQPObjective` for feasible triples
`(x̄; ℓ⁺; ℓ⁻)` when `0 < β ≤ 1`. -/
theorem prShiftedObjective_sub_le_prStandardQPObjective (M A : Matrix ι ι ℝ) (α : ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (v πHat : ι → ℝ) (xBar : PatternVecIdx (M + 1) → ℝ)
    (lPos lNeg : OffDiagPatternIdx M → ℝ)
    (hfeas : IsPRStandardQPFeasible M A α v πHat (Matrix.vec3 xBar lPos lNeg)) :
    prShiftedObjective ((1 - β) / β) (prPatternShift M A) xBar -
        Matrix.vecL2Norm (prPatternShift M A) ^ 2 ≤
      prStandardQPObjective M A β (Matrix.vec3 xBar lPos lNeg) := by
  set a := prPatternShift M A
  obtain ⟨hL, _, hPos, hNeg⟩ := (isPRStandardQPFeasible_def M A α v πHat _).mp hfeas
  have hdiff := ((prQPL_mulVec_vec3_eq_prQPb_iff M A α v πHat xBar lPos lNeg).mp hL).2.2
  have hl1 : Matrix.l1VecNorm (offDiagPatternSel M *ᵥ (xBar - a)) ≤ ∑ c, lPos c + ∑ c, lNeg c :=
    by
    rw [Matrix.l1VecNorm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hp : 0 ≤ lPos c := by simpa using hPos c
    have hm : 0 ≤ lNeg c := by simpa using hNeg c
    rw [show (offDiagPatternSel M *ᵥ (xBar - a)) c = lPos c - lNeg c from (congrFun hdiff c).symm]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp, abs_of_nonneg hm])
  rw [prStandardQPObjective_vec3_eq, prShiftedObjective_apply]
  linarith [mul_le_mul_of_nonneg_left hl1 (div_nonneg (sub_nonneg.mpr hβ1) hβ0.le)]

/-- Exact objective match at the positive/negative splitting `ℓ⁺ = (x̄_𝒞 - a_𝒞)⁺`,
`ℓ⁻ = (x̄_𝒞 - a_𝒞)⁻`. -/
theorem prStandardQPObjective_vec3_eq_of_posPart_negPart (M A : Matrix ι ι ℝ) (β : ℝ)
    (xBar : PatternVecIdx (M + 1) → ℝ) :
    let a := prPatternShift M A
    let d := offDiagPatternSel M *ᵥ (xBar - a)
    prStandardQPObjective M A β
        (Matrix.vec3 xBar (fun c ↦ max (d c) 0) (fun c ↦ max (-d c) 0)) =
      prShiftedObjective ((1 - β) / β) a xBar - Matrix.vecL2Norm a ^ 2 := by
  intro a d
  have hl1 : ∑ c, max (d c) 0 + ∑ c, max (-d c) 0 = Matrix.l1VecNorm d := by
    rw [Matrix.l1VecNorm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ prPosPart_add_negPart _
  rw [prStandardQPObjective_vec3_eq, prShiftedObjective_apply, hl1]
  ring

/-- Global-minimizer equivalence between `eq:QP1_PR` and `eq:p1PR_standard_form_Final`. -/
theorem isMin_prShiftedObjective_iff_isMin_prStandardQPObjective (M A : Matrix ι ι ℝ) (α : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (v πHat : ι → ℝ)
    {xBar : PatternVecIdx (M + 1) → ℝ} :
    let a := prPatternShift M A
    let d := offDiagPatternSel M *ᵥ (xBar - a)
    (∀ yBar, IsPRShiftedFeasible M A α v πHat yBar →
        prShiftedObjective ((1 - β) / β) a xBar ≤
          prShiftedObjective ((1 - β) / β) a yBar) ↔
      (∀ z : PRQPVar M → ℝ, IsPRStandardQPFeasible M A α v πHat z →
        prStandardQPObjective M A β
            (Matrix.vec3 xBar (fun c ↦ max (d c) 0) (fun c ↦ max (-d c) 0)) ≤
          prStandardQPObjective M A β z) := by
  intro a d
  have heq_x := prStandardQPObjective_vec3_eq_of_posPart_negPart M A β xBar
  refine ⟨fun hmin z hz ↦ ?_, fun hmin yBar hyBar ↦ ?_⟩
  · rw [← Matrix.vec3_surjective z] at hz ⊢
    linarith [hmin _ ((isPRShiftedFeasible_iff_exists_standardQP M A α v πHat _).mpr ⟨_, _, hz⟩),
      prShiftedObjective_sub_le_prStandardQPObjective M A α hβ0 hβ1 v πHat _ _ _ hz]
  · have heq_y := prStandardQPObjective_vec3_eq_of_posPart_negPart M A β yBar
    linarith [hmin _ (isPRStandardQPFeasible_posPart_negPart hyBar)]

end StandardQP

section Witness

/-- Joint non-vacuity witness on `Fin 3` (`P₃` path graph) showing all hypotheses and all four
PageRank QP feasibility formulations (`IsPageRankFeasible`, `IsPRQPRefFeasible`,
`IsPRReducedFeasible`, `IsPRShiftedFeasible`, `IsPRStandardQPFeasible`) are jointly realized with
a nonzero perturbation `Δ ≠ 0` and exact objective consistency. -/
theorem prStandardQP_nonempty_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
    let α : ℝ := 3 / 4
    let β : ℝ := 1 / 2
    let v : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let πHat : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let σ : Fin 3 → ℝ := ![-1 / 4, 1 / 2, -1 / 4]
    let Δ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal σ * (A - degreeMatrix A)
    let x := patternProj (A + 1) *ᵥ Δ.vec
    let xBar := x + prPatternShift A A
    let d := offDiagPatternSel A *ᵥ (xBar - prPatternShift A A)
    let z := Matrix.vec3 xBar (fun c ↦ max (d c) 0) (fun c ↦ max (-d c) 0)
    (0 < α ∧ α < 1) ∧ (0 < β ∧ β ≤ 1) ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < degreeVec A i) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0) ∧
      (∑ i, v i = 1) ∧ (∑ i, πHat i = 1) ∧ Δ ≠ 0 ∧
      IsPageRankFeasible A A α v πHat Δ ∧ IsPRQPRefFeasible A A α v πHat Δ ∧
      IsPRReducedFeasible A A α v πHat x ∧ IsPRShiftedFeasible A A α v πHat xBar ∧
      IsPRStandardQPFeasible A A α v πHat z ∧
      pageRankObjective β Δ =
        β * prShiftedObjective ((1 - β) / β) (prPatternShift A A) xBar ∧
      prStandardQPObjective A A β z =
        prShiftedObjective ((1 - β) / β) (prPatternShift A A) xBar -
          Matrix.vecL2Norm (prPatternShift A A) ^ 2 := by
  intro A α β v πHat σ Δ x xBar d z
  have hα : 0 < α ∧ α < 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hβ : 0 < β ∧ β ≤ 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdeg : ∀ i : Fin 3, degreeVec A i = ![1, 2, 1] i := fun i ↦ by
    rw [degreeVec_apply]
    fin_cases i <;> simp [A, Fin.sum_univ_three]; norm_num
  have hrow : ∀ i, 0 < degreeVec A i := fun i ↦ by
    fin_cases i <;> rw [hdeg] <;> norm_num
  have hM01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hMdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hv_sum : ∑ i, v i = 1 := by simp [v, Fin.sum_univ_three]; norm_num
  have hπ_sum : ∑ i, πHat i = 1 := by simp [πHat, Fin.sum_univ_three]; norm_num
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply] at h00
    dsimp only [Δ] at h00
    rw [Matrix.diagonal_mul, Matrix.sub_apply, degreeMatrix_apply_eq, hdeg 0] at h00
    simp [σ, A] at h00
  have hσ_ge : ∀ i : Fin 3, -1 ≤ σ i := fun i ↦ by
    fin_cases i <;> norm_num [σ]
  have hpat : InPattern (A + 1) Δ := by
    rw [inPattern_iff]
    intro i j hij
    by_cases heq : i = j
    · subst heq
      have hge1 : 1 ≤ (A + (1 : Matrix (Fin 3) (Fin 3) ℝ)) i i := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq]
        linarith [hA_nn i i]
      linarith
    · have hAij : A i j = 0 := by simpa [Matrix.add_apply, Matrix.one_apply_ne heq] using hij
      simp [Δ, Matrix.diagonal_mul, hAij, heq]
  have hΔ_row : Δ *ᵥ (fun _ ↦ 1) = 0 := by
    have hAD : (A - degreeMatrix A) *ᵥ (fun _ ↦ 1) = 0 := by
      rw [Matrix.sub_mulVec, ← degreeVec_def, degreeMatrix_def]
      ext i
      simp [Matrix.mulVec_diagonal]
    rw [show Δ = Matrix.diagonal σ * (A - degreeMatrix A) from rfl, ← Matrix.mulVec_mulVec, hAD,
      Matrix.mulVec_zero]
  have hoff : ∀ i j, i ≠ j → 0 ≤ (A + Δ) i j := fun i j hij ↦ by
    rw [Matrix.add_apply, show Δ i j = σ i * A i j by
      simp [Δ, Matrix.diagonal_mul, hij]]
    have hfac : A i j + σ i * A i j = (1 + σ i) * A i j := by ring
    rw [hfac]
    exact mul_nonneg (by linarith [hσ_ge i]) (hA_nn i j)
  have hG : (googleRowMatrix α (A + Δ) v)ᵀ *ᵥ πHat = πHat := by
    rw [eq_sigmahatpi rfl hrow hα.1.ne' v hπ_sum σ]
    ext i
    have htr : ∀ a b : Fin 3, transitionMatrix A a b = (degreeVec A a)⁻¹ * A a b :=
      fun a b ↦ transitionMatrix_apply (fun k ↦ (hrow k).ne') a b
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> simp [htr, hdeg, A, σ, v, πHat, α] <;> norm_num
  have hPR : IsPageRankFeasible A A α v πHat Δ :=
    isPageRankFeasible_iff.mpr ⟨hpat, hΔ_row, hoff, hG⟩
  have hRef : IsPRQPRefFeasible A A α v πHat Δ :=
    (isPageRankFeasible_iff_prQPRefFeasible hα.1.ne' hπ_sum hM01 hMdiag Δ).mp hPR
  have hRed : IsPRReducedFeasible A A α v πHat x :=
    (isPageRankFeasible_iff_prReducedFeasible hα.1.ne' hπ_sum hA_nn hpat).mp hPR
  have hShift : IsPRShiftedFeasible A A α v πHat xBar :=
    (isPRReducedFeasible_iff_prShiftedFeasible A A α v πHat x).mp hRed
  have hStd : IsPRStandardQPFeasible A A α v πHat z :=
    isPRStandardQPFeasible_posPart_negPart hShift
  have hObj1 : pageRankObjective β Δ =
      β * prShiftedObjective ((1 - β) / β) (prPatternShift A A) xBar := by
    calc pageRankObjective β Δ
        = pageRankObjective β (patternMatrix (A + 1) x) := by
          rw [patternMatrix_patternProj_vec_of_inPattern hpat]
      _ = β * prShiftedObjective ((1 - β) / β) (prPatternShift A A) xBar :=
          pageRankObjective_patternMatrix_eq_mul_prShiftedObjective hβ.1.ne' x
  have hObj2 : prStandardQPObjective A A β z =
      prShiftedObjective ((1 - β) / β) (prPatternShift A A) xBar -
        Matrix.vecL2Norm (prPatternShift A A) ^ 2 :=
    prStandardQPObjective_vec3_eq_of_posPart_negPart A A β xBar
  exact ⟨hα, hβ, hA_nn, hrow, hM01, hMdiag, hv_sum, hπ_sum, hΔ_ne, hPR, hRef, hRed, hShift, hStd,
    hObj1, hObj2⟩

end Witness

end Papers.arxiv_2409_02524
