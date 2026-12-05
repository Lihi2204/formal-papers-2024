module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre O. Falcao, "Fast Mutual Information
   Computation for Large Binary Datasets", arXiv:2411.19702 (v1),
   https://arxiv.org/abs/2411.19702v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2411_19702.GramMatrices
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn

/-!
# Bulk Matrix Mutual Information for Binary Datasets (`arXiv:2411.19702v1`)

Formalizes Sections 1–3 of Andre O. Falcao,
*"Fast Mutual Information Computation for Large Binary Datasets"*, `arXiv:2411.19702v1` (2024).

## Main declarations

- `jointProb11`, `jointProb00`, `jointProb01`, `jointProb10`: empirical joint probability matrices
  `P_{ab} = n⁻¹ • G_{ab}`.
- `marginalProb1`, `marginalProb0`: marginal probability vectors extracted from the diagonals of
  `G₁₁` and `G₀₀`.
- `expectedProb11`, `expectedProb00`, `expectedProb10`, `expectedProb01`: outer-product expected
  joint probability matrices `E_{ab} = P_a ⊗ P_bᵀ`.
- `pairwiseMI`: pairwise binary Shannon mutual information (Equations (1)–(2)).
- `bulkMIMatrix`: Hadamard-product bulk mutual information matrix (Equation (3)).
- `bulkMIMatrix_apply_eq_pairwiseMI`: proof that `(bulkMIMatrix D) j k = pairwiseMI D j k`.
- `fastBulkMIMatrix`, `fastBulkMIMatrix_eq_bulkMIMatrix`: single-multiplication bulk MI algorithm
  combining Equation (3) with Equations (5)–(6), avoiding `¬D` and three matrix multiplications.
- `bulkMIMatrix_apply_mul_log_two_eq_discreteKLDiv`, `bulkMIMatrix_nonneg`,
  `bulkMIMatrix_transpose`: information-theoretic bridge to `InformationTheory.discreteKLDiv`,
  non-negativity, and symmetry.
- `epsRegMIMatrix`, `tendsto_epsRegMIMatrix_apply`: asymptotic exactness of the `ε`-regularized
  matrix MI formula as `ε → 0⁺`.
- `sampleBinaryDataset`: concrete `4 × 3` binary dataset sanity check (`MI = 1` bit and `0` bits).

## Source correspondence

- Section 1, Equation (1) and Section 2, Step 5, Equations (2)–(3): `pairwiseMI`,
  `pairwiseMI_eq_expanded`, `miComponentMatrix`, `bulkMIMatrix`,
  `bulkMIMatrix_apply_eq_pairwiseMI`.
- Section 2, Steps 2–4: `jointProb11`, `jointProb00`, `jointProb01`, `jointProb10`,
  `marginalProb1`, `marginalProb0`, `expectedProb11`, `expectedProb00`, `expectedProb10`,
  `expectedProb01`.
- Section 2, Step 5 (`ε`-regularization remark): `epsRegMIComponent`, `epsRegMIMatrix`,
  `tendsto_epsRegMIMatrix_apply`.
- Section 3.1 combined with Section 2: `fastBulkMIMatrix`, `fastBulkMIMatrix_eq_bulkMIMatrix`,
  `fastBulkMIMatrix_apply_eq_pairwiseMI`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2411_19702

open scoped Matrix Filter Topology

section JointAndMarginalProbabilities

variable {ι κ : Type*}

/-- Joint probability matrix `P₁₁ = n⁻¹ • G₁₁` for joint outcome `(1, 1)`. -/
def jointProb11 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • gram11 D

/-- Joint probability matrix `P₀₀ = n⁻¹ • G₀₀` for joint outcome `(0, 0)`. -/
def jointProb00 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • gram00 D

/-- Joint probability matrix `P₀₁ = n⁻¹ • G₀₁` for joint outcome `(0, 1)`. -/
def jointProb01 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • gram01 D

/-- Joint probability matrix `P₁₀ = n⁻¹ • G₁₀` for joint outcome `(1, 0)`. -/
def jointProb10 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • gram10 D

@[simp]
lemma jointProb11_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    jointProb11 D j k = (Fintype.card ι : ℝ)⁻¹ * gram11 D j k := by
  rw [jointProb11, Matrix.smul_apply, smul_eq_mul]

@[simp]
lemma jointProb00_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    jointProb00 D j k = (Fintype.card ι : ℝ)⁻¹ * gram00 D j k := by
  rw [jointProb00, Matrix.smul_apply, smul_eq_mul]

@[simp]
lemma jointProb01_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    jointProb01 D j k = (Fintype.card ι : ℝ)⁻¹ * gram01 D j k := by
  rw [jointProb01, Matrix.smul_apply, smul_eq_mul]

@[simp]
lemma jointProb10_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    jointProb10 D j k = (Fintype.card ι : ℝ)⁻¹ * gram10 D j k := by
  rw [jointProb10, Matrix.smul_apply, smul_eq_mul]

private lemma card_pos_real [Fintype ι] [Nonempty ι] : (0 : ℝ) < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma binary_entry_nonneg {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (i : ι) (j : κ) :
    0 ≤ D i j := by
  rcases (isBinaryMatrix_iff D).mp hD i j with h0 | h1 <;> linarith

private lemma binary_one_sub_nonneg {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (i : ι) (j : κ) :
    0 ≤ 1 - D i j := by
  rcases (isBinaryMatrix_iff D).mp hD i j with h0 | h1 <;> linarith

/-- Non-negativity of `P₁₁` entries for a binary matrix. -/
theorem jointProb11_nonneg [Fintype ι] {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j k : κ) :
    0 ≤ jointProb11 D j k := by
  rw [jointProb11_apply, gram11_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (binary_entry_nonneg hD i j) (binary_entry_nonneg hD i k)

/-- Non-negativity of `P₀₀` entries for a binary matrix. -/
theorem jointProb00_nonneg [Fintype ι] {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j k : κ) :
    0 ≤ jointProb00 D j k := by
  rw [jointProb00_apply, gram00_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (binary_one_sub_nonneg hD i j) (binary_one_sub_nonneg hD i k)

/-- Non-negativity of `P₀₁` entries for a binary matrix. -/
theorem jointProb01_nonneg [Fintype ι] {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j k : κ) :
    0 ≤ jointProb01 D j k := by
  rw [jointProb01_apply, gram01_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (binary_one_sub_nonneg hD i j) (binary_entry_nonneg hD i k)

/-- Non-negativity of `P₁₀` entries for a binary matrix. -/
theorem jointProb10_nonneg [Fintype ι] {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j k : κ) :
    0 ≤ jointProb10 D j k := by
  rw [jointProb10_apply, gram10_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (binary_entry_nonneg hD i j) (binary_one_sub_nonneg hD i k)

/-- For a nonempty dataset, the four joint probability matrices sum entrywise to `1`. -/
theorem jointProb_sum_eq_one [Fintype ι] [Nonempty ι] (D : Matrix ι κ ℝ) (j k : κ) :
    jointProb11 D j k + jointProb10 D j k + jointProb01 D j k + jointProb00 D j k = 1 := by
  have hsum := congr_fun (congr_fun (gram11_add_gram10_add_gram01_add_gram00 D) j) k
  simp only [Matrix.add_apply, sampleCountMatrix_apply] at hsum
  simp only [jointProb11_apply, jointProb10_apply, jointProb01_apply, jointProb00_apply]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos_real
  calc
    (Fintype.card ι : ℝ)⁻¹ * gram11 D j k + (Fintype.card ι : ℝ)⁻¹ * gram10 D j k +
        (Fintype.card ι : ℝ)⁻¹ * gram01 D j k + (Fintype.card ι : ℝ)⁻¹ * gram00 D j k
      = (Fintype.card ι : ℝ)⁻¹ *
          (gram11 D j k + gram10 D j k + gram01 D j k + gram00 D j k) := by ring
    _ = (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) := by rw [hsum]
    _ = 1 := inv_mul_cancel₀ hne

/-- Marginal probability vector `P₁ = n⁻¹ • Diag(G₁₁)` for `X = 1`. -/
def marginalProb1 [Fintype ι] (D : Matrix ι κ ℝ) : κ → ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • (gram11 D).diag

/-- Marginal probability vector `P₀ = n⁻¹ • Diag(G₀₀)` for `X = 0`. -/
def marginalProb0 [Fintype ι] (D : Matrix ι κ ℝ) : κ → ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • (gram00 D).diag

@[simp]
lemma marginalProb1_apply [Fintype ι] (D : Matrix ι κ ℝ) (j : κ) :
    marginalProb1 D j = (Fintype.card ι : ℝ)⁻¹ * gram11 D j j := by
  rw [marginalProb1, Pi.smul_apply, smul_eq_mul, Matrix.diag_apply]

@[simp]
lemma marginalProb0_apply [Fintype ι] (D : Matrix ι κ ℝ) (j : κ) :
    marginalProb0 D j = (Fintype.card ι : ℝ)⁻¹ * gram00 D j j := by
  rw [marginalProb0, Pi.smul_apply, smul_eq_mul, Matrix.diag_apply]

/-- Because binary entries satisfy `D_{ij}² = D_{ij}`, `P₁(j)` equals the empirical mean
`n⁻¹ ∑ i, D i j`. -/
theorem marginalProb1_apply_eq_mean [Fintype ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j : κ) :
    marginalProb1 D j = (Fintype.card ι : ℝ)⁻¹ * colSumVec D j := by
  rw [marginalProb1_apply, gram11_apply, colSumVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hD.mul_self_entry i j

/-- Because complementary binary entries satisfy `(1 - D_{ij})² = 1 - D_{ij}`, `P₀(j)` equals
`n⁻¹ ∑ i, (1 - D i j)`. -/
theorem marginalProb0_apply_eq_mean [Fintype ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j : κ) :
    marginalProb0 D j = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (1 - D i j) := by
  rw [marginalProb0_apply, gram00_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := hD.complementMatrix.mul_self_entry i j
  simpa only [complementMatrix_apply] using h

/-- For a nonempty binary dataset, `P₁(j) + P₀(j) = 1`. -/
theorem marginalProb1_add_marginalProb0 [Fintype ι] [Nonempty ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j : κ) :
    marginalProb1 D j + marginalProb0 D j = 1 := by
  rw [marginalProb1_apply_eq_mean hD, marginalProb0_apply_eq_mean hD, colSumVec_apply]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos_real
  calc
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, D i j +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (1 - D i j)
      = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (D i j + (1 - D i j)) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
    _ = (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) := by simp
    _ = 1 := inv_mul_cancel₀ hne

/-- Row marginal consistency `P₁₁(j, k) + P₁₀(j, k) = P₁(j)` for binary `D`. -/
theorem jointProb11_add_jointProb10_eq_marginalProb1 [Fintype ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j k : κ) :
    jointProb11 D j k + jointProb10 D j k = marginalProb1 D j := by
  rw [jointProb11_apply, jointProb10_apply, marginalProb1_apply_eq_mean hD,
    gram11_apply, gram10_apply, colSumVec_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Row marginal consistency `P₀₁(j, k) + P₀₀(j, k) = P₀(j)` for binary `D`. -/
theorem jointProb01_add_jointProb00_eq_marginalProb0 [Fintype ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j k : κ) :
    jointProb01 D j k + jointProb00 D j k = marginalProb0 D j := by
  rw [jointProb01_apply, jointProb00_apply, marginalProb0_apply_eq_mean hD,
    gram01_apply, gram00_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Column marginal consistency `P₁₁(j, k) + P₀₁(j, k) = P₁(k)` for binary `D`. -/
theorem jointProb11_add_jointProb01_eq_marginalProb1 [Fintype ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j k : κ) :
    jointProb11 D j k + jointProb01 D j k = marginalProb1 D k := by
  rw [jointProb11_apply, jointProb01_apply, marginalProb1_apply_eq_mean hD,
    gram11_apply, gram01_apply, colSumVec_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Column marginal consistency `P₁₀(j, k) + P₀₀(j, k) = P₀(k)` for binary `D`. -/
theorem jointProb10_add_jointProb00_eq_marginalProb0 [Fintype ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j k : κ) :
    jointProb10 D j k + jointProb00 D j k = marginalProb0 D k := by
  rw [jointProb10_apply, jointProb00_apply, marginalProb0_apply_eq_mean hD,
    gram10_apply, gram00_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem marginalProb1_nonneg [Fintype ι] {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j : κ) :
    0 ≤ marginalProb1 D j := by
  rw [← jointProb11_add_jointProb10_eq_marginalProb1 hD j j]
  exact add_nonneg (jointProb11_nonneg hD j j) (jointProb10_nonneg hD j j)

theorem marginalProb0_nonneg [Fintype ι] {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j : κ) :
    0 ≤ marginalProb0 D j := by
  rw [← jointProb01_add_jointProb00_eq_marginalProb0 hD j j]
  exact add_nonneg (jointProb01_nonneg hD j j) (jointProb00_nonneg hD j j)

/-- Expected joint probability matrix `E₁₁ = P₁ ⊗ P₁ᵀ` under independence. -/
def expectedProb11 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Matrix.vecMulVec (marginalProb1 D) (marginalProb1 D)

/-- Expected joint probability matrix `E₀₀ = P₀ ⊗ P₀ᵀ` under independence. -/
def expectedProb00 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Matrix.vecMulVec (marginalProb0 D) (marginalProb0 D)

/-- Expected joint probability matrix `E₁₀ = P₁ ⊗ P₀ᵀ` under independence. -/
def expectedProb10 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Matrix.vecMulVec (marginalProb1 D) (marginalProb0 D)

/-- Expected joint probability matrix `E₀₁ = P₀ ⊗ P₁ᵀ` under independence. -/
def expectedProb01 [Fintype ι] (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  Matrix.vecMulVec (marginalProb0 D) (marginalProb1 D)

@[simp]
lemma expectedProb11_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    expectedProb11 D j k = marginalProb1 D j * marginalProb1 D k := by
  rw [expectedProb11, Matrix.vecMulVec_apply]

@[simp]
lemma expectedProb00_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    expectedProb00 D j k = marginalProb0 D j * marginalProb0 D k := by
  rw [expectedProb00, Matrix.vecMulVec_apply]

@[simp]
lemma expectedProb10_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    expectedProb10 D j k = marginalProb1 D j * marginalProb0 D k := by
  rw [expectedProb10, Matrix.vecMulVec_apply]

@[simp]
lemma expectedProb01_apply [Fintype ι] (D : Matrix ι κ ℝ) (j k : κ) :
    expectedProb01 D j k = marginalProb0 D j * marginalProb1 D k := by
  rw [expectedProb01, Matrix.vecMulVec_apply]

end JointAndMarginalProbabilities

section BulkMutualInformation

variable {ι κ : Type*} [Fintype ι]

/-- Single base-2 mutual information summand `p · log₂(p / e)` with convention `0 · log₂ 0 = 0`. -/
def miScalarTerm (p e : ℝ) : ℝ :=
  if p = 0 then 0 else p * Real.logb 2 (p / e)

lemma miScalarTerm_def (p e : ℝ) :
    miScalarTerm p e = if p = 0 then 0 else p * Real.logb 2 (p / e) := by
  rw [miScalarTerm]

/-- Empirical joint probability `P(X_j = a, X_k = b)` indexed by `a, b : Bool`. -/
def jointOutcomeProb (D : Matrix ι κ ℝ) (a b : Bool) (j k : κ) : ℝ :=
  match a, b with
  | true, true => jointProb11 D j k
  | true, false => jointProb10 D j k
  | false, true => jointProb01 D j k
  | false, false => jointProb00 D j k

/-- Empirical marginal probability `P(X_j = a)` indexed by `a : Bool`. -/
def marginalOutcomeProb (D : Matrix ι κ ℝ) (a : Bool) (j : κ) : ℝ :=
  match a with
  | true => marginalProb1 D j
  | false => marginalProb0 D j

/-- Pairwise Shannon mutual information `MI(X_j; X_k)` from Equation (1). -/
def pairwiseMI (D : Matrix ι κ ℝ) (j k : κ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool,
    miScalarTerm (jointOutcomeProb D a b j k)
      (marginalOutcomeProb D a j * marginalOutcomeProb D b k)

/-- Explicit 4-term unrolled expansion of `pairwiseMI` (Equation (2)). -/
theorem pairwiseMI_eq_expanded (D : Matrix ι κ ℝ) (j k : κ) :
    pairwiseMI D j k =
      miScalarTerm (jointProb11 D j k) (marginalProb1 D j * marginalProb1 D k) +
      miScalarTerm (jointProb10 D j k) (marginalProb1 D j * marginalProb0 D k) +
      miScalarTerm (jointProb01 D j k) (marginalProb0 D j * marginalProb1 D k) +
      miScalarTerm (jointProb00 D j k) (marginalProb0 D j * marginalProb0 D k) := by
  rw [pairwiseMI]
  simp only [Fintype.sum_bool, jointOutcomeProb, marginalOutcomeProb]
  ring

/-- Elementwise Hadamard product `P ⊙ log₂(P / E)` for one joint state `(a, b)`. -/
def miComponentMatrix (P E : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  P ⊙ Matrix.of (fun j k ↦ if P j k = 0 then 0 else Real.logb 2 (P j k / E j k))

@[simp]
lemma miComponentMatrix_apply (P E : Matrix κ κ ℝ) (j k : κ) :
    miComponentMatrix P E j k = miScalarTerm (P j k) (E j k) := by
  rw [miComponentMatrix, Matrix.hadamard_apply, Matrix.of_apply, miScalarTerm_def]
  split_ifs with hp
  · simp [hp]
  · rfl

/-- Vectorized bulk mutual information matrix (Equation (3)) computed via Hadamard products. -/
def bulkMIMatrix (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  miComponentMatrix (jointProb11 D) (expectedProb11 D) +
  miComponentMatrix (jointProb10 D) (expectedProb10 D) +
  miComponentMatrix (jointProb01 D) (expectedProb01 D) +
  miComponentMatrix (jointProb00 D) (expectedProb00 D)

/-- Main equivalence theorem (Equation (1) = Equation (2) = Equation (3)): every `(j, k)` entry of
the vectorized `bulkMIMatrix` equals the pairwise Shannon mutual information `pairwiseMI D j k`. -/
theorem bulkMIMatrix_apply_eq_pairwiseMI (D : Matrix ι κ ℝ) (j k : κ) :
    bulkMIMatrix D j k = pairwiseMI D j k := by
  rw [bulkMIMatrix, pairwiseMI_eq_expanded]
  simp only [Matrix.add_apply, miComponentMatrix_apply, expectedProb11_apply,
    expectedProb10_apply, expectedProb01_apply, expectedProb00_apply]

/-- Single-multiplication bulk mutual information matrix combining Equation (3) with the
optimized Gram reductions (Equations (5)–(6)) so `¬D` is never materialized and only `G₁₁ = Dᵀ * D`
requires matrix multiplication. -/
def fastBulkMIMatrix (D : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  let g11 := gram11 D
  let c := colSumMatrix D
  let g00 := sampleCountMatrix ι κ ℝ - c - cᵀ + g11
  let g01 := c - g11
  let g10 := g01ᵀ
  let nInv := (Fintype.card ι : ℝ)⁻¹
  let p11 := nInv • g11
  let p00 := nInv • g00
  let p01 := nInv • g01
  let p10 := nInv • g10
  let p1 := nInv • g11.diag
  let p0 := nInv • g00.diag
  miComponentMatrix p11 (Matrix.vecMulVec p1 p1) +
  miComponentMatrix p10 (Matrix.vecMulVec p1 p0) +
  miComponentMatrix p01 (Matrix.vecMulVec p0 p1) +
  miComponentMatrix p00 (Matrix.vecMulVec p0 p0)

/-- Exact correctness of the single-multiplication algorithm: `fastBulkMIMatrix D = bulkMIMatrix D`
for every matrix `D`. -/
theorem fastBulkMIMatrix_eq_bulkMIMatrix (D : Matrix ι κ ℝ) :
    fastBulkMIMatrix D = bulkMIMatrix D := by
  have hg00 :
      sampleCountMatrix ι κ ℝ - colSumMatrix D - (colSumMatrix D)ᵀ + gram11 D = gram00 D :=
    (gram00_eq_optimized D).symm
  have hg01 : colSumMatrix D - gram11 D = gram01 D :=
    (gram01_eq_optimized D).symm
  have hg10 : (gram01 D)ᵀ = gram10 D :=
    (gram10_eq_gram01_transpose D).symm
  simp only [fastBulkMIMatrix, bulkMIMatrix, hg00, hg01, hg10, jointProb11, jointProb00,
    jointProb01, jointProb10, marginalProb1, marginalProb0, expectedProb11, expectedProb00,
    expectedProb10, expectedProb01]

/-- Every `(j, k)` entry produced by `fastBulkMIMatrix` equals `pairwiseMI D j k`. -/
theorem fastBulkMIMatrix_apply_eq_pairwiseMI (D : Matrix ι κ ℝ) (j k : κ) :
    fastBulkMIMatrix D j k = pairwiseMI D j k := by
  rw [fastBulkMIMatrix_eq_bulkMIMatrix, bulkMIMatrix_apply_eq_pairwiseMI]

end BulkMutualInformation

section InformationTheoryBridge

variable {ι κ : Type*} [Fintype ι]

/-- Empirical joint distribution on `Bool × Bool` for variable pair `(j, k)`. -/
def jointOutcomeVec (D : Matrix ι κ ℝ) (j k : κ) : Bool × Bool → ℝ :=
  fun ab ↦ jointOutcomeProb D ab.1 ab.2 j k

/-- Independence product distribution on `Bool × Bool` for variable pair `(j, k)`. -/
def prodOutcomeVec (D : Matrix ι κ ℝ) (j k : κ) : Bool × Bool → ℝ :=
  fun ab ↦ marginalOutcomeProb D ab.1 j * marginalOutcomeProb D ab.2 k

/-- Bridge to `InformationTheory.discreteKLDiv`: `(bulkMIMatrix D) j k * log 2` equals the
natural-log discrete Kullback–Leibler divergence between the empirical joint distribution and
the product of marginals. -/
theorem bulkMIMatrix_apply_mul_log_two_eq_discreteKLDiv (D : Matrix ι κ ℝ) (j k : κ) :
    bulkMIMatrix D j k * Real.log 2 =
      InformationTheory.discreteKLDiv (jointOutcomeVec D j k) (prodOutcomeVec D j k) := by
  rw [bulkMIMatrix_apply_eq_pairwiseMI, pairwiseMI, InformationTheory.discreteKLDiv_def,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [miScalarTerm_def, jointOutcomeVec, prodOutcomeVec, Real.logb]
  by_cases hp : jointOutcomeProb D a b j k = 0
  · simp [hp]
  · have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [hp, ↓reduceIte]
    field_simp [hlog2]

/-- Non-negativity of bulk mutual information for any nonempty binary dataset, deduced from
Gibbs' inequality (`InformationTheory.discreteKLDiv_nonneg`). -/
theorem bulkMIMatrix_nonneg [Nonempty ι] {D : Matrix ι κ ℝ}
    (hD : IsBinaryMatrix D) (j k : κ) :
    0 ≤ bulkMIMatrix D j k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : 0 ≤ bulkMIMatrix D j k * Real.log 2 from nonneg_of_mul_nonneg_left h hlog2
  rw [bulkMIMatrix_apply_mul_log_two_eq_discreteKLDiv]
  refine InformationTheory.discreteKLDiv_nonneg ?_ ?_ ?_ ?_ ?_
  · rintro ⟨_ | _, _ | _⟩
    · exact jointProb00_nonneg hD j k
    · exact jointProb01_nonneg hD j k
    · exact jointProb10_nonneg hD j k
    · exact jointProb11_nonneg hD j k
  · rintro ⟨_ | _, _ | _⟩
    · exact mul_nonneg (marginalProb0_nonneg hD j) (marginalProb0_nonneg hD k)
    · exact mul_nonneg (marginalProb0_nonneg hD j) (marginalProb1_nonneg hD k)
    · exact mul_nonneg (marginalProb1_nonneg hD j) (marginalProb0_nonneg hD k)
    · exact mul_nonneg (marginalProb1_nonneg hD j) (marginalProb1_nonneg hD k)
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, jointOutcomeVec, jointOutcomeProb]
    have hsum := jointProb_sum_eq_one D j k
    linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, prodOutcomeVec, marginalOutcomeProb]
    have hj := marginalProb1_add_marginalProb0 hD j
    have hk := marginalProb1_add_marginalProb0 hD k
    calc
      marginalProb1 D j * marginalProb1 D k + marginalProb1 D j * marginalProb0 D k +
          (marginalProb0 D j * marginalProb1 D k + marginalProb0 D j * marginalProb0 D k)
        = (marginalProb1 D j + marginalProb0 D j) * (marginalProb1 D k + marginalProb0 D k) := by
            ring
      _ = 1 * 1 := by rw [hj, hk]
      _ = 1 := one_mul 1
  · rintro ⟨a, b⟩ hprod
    simp only [prodOutcomeVec] at hprod
    rcases mul_eq_zero.mp hprod with ha | hb
    · cases a
      · simp only [marginalOutcomeProb] at ha
        have hrow := jointProb01_add_jointProb00_eq_marginalProb0 hD j k
        rw [ha] at hrow
        cases b
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb01_nonneg hD j k, jointProb00_nonneg hD j k]
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb01_nonneg hD j k, jointProb00_nonneg hD j k]
      · simp only [marginalOutcomeProb] at ha
        have hrow := jointProb11_add_jointProb10_eq_marginalProb1 hD j k
        rw [ha] at hrow
        cases b
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb11_nonneg hD j k, jointProb10_nonneg hD j k]
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb11_nonneg hD j k, jointProb10_nonneg hD j k]
    · cases b
      · simp only [marginalOutcomeProb] at hb
        have hcol := jointProb10_add_jointProb00_eq_marginalProb0 hD j k
        rw [hb] at hcol
        cases a
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb10_nonneg hD j k, jointProb00_nonneg hD j k]
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb10_nonneg hD j k, jointProb00_nonneg hD j k]
      · simp only [marginalOutcomeProb] at hb
        have hcol := jointProb11_add_jointProb01_eq_marginalProb1 hD j k
        rw [hb] at hcol
        cases a
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb11_nonneg hD j k, jointProb01_nonneg hD j k]
        · simp only [jointOutcomeVec, jointOutcomeProb]
          linarith [jointProb11_nonneg hD j k, jointProb01_nonneg hD j k]

/-- Symmetry of the bulk mutual information matrix: `(bulkMIMatrix D)ᵀ = bulkMIMatrix D`. -/
theorem bulkMIMatrix_transpose (D : Matrix ι κ ℝ) :
    (bulkMIMatrix D)ᵀ = bulkMIMatrix D := by
  ext j k
  simp only [Matrix.transpose_apply, bulkMIMatrix, Matrix.add_apply, miComponentMatrix_apply,
    expectedProb11_apply, expectedProb10_apply, expectedProb01_apply, expectedProb00_apply]
  have hp11 : jointProb11 D k j = jointProb11 D j k := by
    have h := congr_fun (congr_fun (gram11_transpose D) k) j
    rw [Matrix.transpose_apply] at h
    rw [jointProb11_apply, jointProb11_apply, h]
  have hp00 : jointProb00 D k j = jointProb00 D j k := by
    have h := congr_fun (congr_fun (gram00_transpose D) k) j
    rw [Matrix.transpose_apply] at h
    rw [jointProb00_apply, jointProb00_apply, h]
  have hp10 : jointProb10 D k j = jointProb01 D j k := by
    have h := congr_fun (congr_fun (gram10_eq_gram01_transpose D) k) j
    rw [Matrix.transpose_apply] at h
    rw [jointProb10_apply, jointProb01_apply, h]
  have hp01 : jointProb01 D k j = jointProb10 D j k := by
    have h := congr_fun (congr_fun (gram01_eq_gram10_transpose D) k) j
    rw [Matrix.transpose_apply] at h
    rw [jointProb01_apply, jointProb10_apply, h]
  rw [hp11, hp00, hp10, hp01, mul_comm (marginalProb1 D k) (marginalProb1 D j),
    mul_comm (marginalProb1 D k) (marginalProb0 D j),
    mul_comm (marginalProb0 D k) (marginalProb1 D j),
    mul_comm (marginalProb0 D k) (marginalProb0 D j)]
  ring

end InformationTheoryBridge

section EpsilonRegularization

variable {ι κ : Type*} [Fintype ι]

/-- `ε`-regularized Hadamard MI component `P ⊙ log₂((P + ε) / (E + ε))` (Section 2, Step 5). -/
def epsRegMIComponent (P E : Matrix κ κ ℝ) (ε : ℝ) : Matrix κ κ ℝ :=
  P ⊙ Matrix.of (fun j k ↦ Real.logb 2 ((P j k + ε) / (E j k + ε)))

@[simp]
lemma epsRegMIComponent_apply (P E : Matrix κ κ ℝ) (ε : ℝ) (j k : κ) :
    epsRegMIComponent P E ε j k = P j k * Real.logb 2 ((P j k + ε) / (E j k + ε)) := by
  rw [epsRegMIComponent, Matrix.hadamard_apply, Matrix.of_apply]

/-- `ε`-regularized bulk mutual information matrix for numerical stability when `E_{ab} = 0`. -/
def epsRegMIMatrix (D : Matrix ι κ ℝ) (ε : ℝ) : Matrix κ κ ℝ :=
  epsRegMIComponent (jointProb11 D) (expectedProb11 D) ε +
  epsRegMIComponent (jointProb10 D) (expectedProb10 D) ε +
  epsRegMIComponent (jointProb01 D) (expectedProb01 D) ε +
  epsRegMIComponent (jointProb00 D) (expectedProb00 D) ε

private lemma tendsto_epsReg_term {p e : ℝ} (hp0 : 0 ≤ p) (himp : 0 < p → 0 < e) :
    Filter.Tendsto (fun ε : ℝ ↦ p * Real.logb 2 ((p + ε) / (e + ε))) (𝓝[>] 0)
      (𝓝 (miScalarTerm p e)) := by
  rw [miScalarTerm_def]
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have he_pos : 0 < e := himp hp_pos
    have he_ne : e ≠ 0 := ne_of_gt he_pos
    have hcont_div :
        Filter.Tendsto (fun ε : ℝ ↦ (p + ε) / (e + ε)) (𝓝[>] 0) (𝓝 (p / e)) := by
      have h1 : Filter.Tendsto (fun ε : ℝ ↦ p + ε) (𝓝[>] 0) (𝓝 p) := by
        simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := p)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))
            Filter.tendsto_id)
      have h2 : Filter.Tendsto (fun ε : ℝ ↦ e + ε) (𝓝[>] 0) (𝓝 e) := by
        simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := e)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))
            Filter.tendsto_id)
      exact h1.div h2 he_ne
    have hratio_pos : 0 < p / e := div_pos hp_pos he_pos
    have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) (p / e) := by
      unfold Real.logb
      exact (Real.continuousAt_log (ne_of_gt hratio_pos)).div_const _
    exact tendsto_const_nhds.mul (hlog_cont.tendsto.comp hcont_div)

/-- Asymptotic exactness of `ε`-regularization: as `ε → 0⁺`, every entry of `epsRegMIMatrix D ε`
converges to the exact mutual information `bulkMIMatrix D j k`. -/
theorem tendsto_epsRegMIMatrix_apply {D : Matrix ι κ ℝ} (hD : IsBinaryMatrix D) (j k : κ) :
    Filter.Tendsto (fun ε : ℝ ↦ epsRegMIMatrix D ε j k) (𝓝[>] 0) (𝓝 (bulkMIMatrix D j k)) := by
  simp only [epsRegMIMatrix, bulkMIMatrix, Matrix.add_apply, epsRegMIComponent_apply,
    miComponentMatrix_apply, expectedProb11_apply, expectedProb10_apply,
    expectedProb01_apply, expectedProb00_apply]
  refine (((tendsto_epsReg_term (jointProb11_nonneg hD j k) fun hp ↦ ?_).add
    (tendsto_epsReg_term (jointProb10_nonneg hD j k) fun hp ↦ ?_)).add
    (tendsto_epsReg_term (jointProb01_nonneg hD j k) fun hp ↦ ?_)).add
    (tendsto_epsReg_term (jointProb00_nonneg hD j k) fun hp ↦ ?_)
  · refine mul_pos ?_ ?_
    · linarith [jointProb11_add_jointProb10_eq_marginalProb1 hD j k, jointProb10_nonneg hD j k]
    · linarith [jointProb11_add_jointProb01_eq_marginalProb1 hD j k, jointProb01_nonneg hD j k]
  · refine mul_pos ?_ ?_
    · linarith [jointProb11_add_jointProb10_eq_marginalProb1 hD j k, jointProb11_nonneg hD j k]
    · linarith [jointProb10_add_jointProb00_eq_marginalProb0 hD j k, jointProb00_nonneg hD j k]
  · refine mul_pos ?_ ?_
    · linarith [jointProb01_add_jointProb00_eq_marginalProb0 hD j k, jointProb00_nonneg hD j k]
    · linarith [jointProb11_add_jointProb01_eq_marginalProb1 hD j k, jointProb11_nonneg hD j k]
  · refine mul_pos ?_ ?_
    · linarith [jointProb01_add_jointProb00_eq_marginalProb0 hD j k, jointProb01_nonneg hD j k]
    · linarith [jointProb10_add_jointProb00_eq_marginalProb0 hD j k, jointProb10_nonneg hD j k]

end EpsilonRegularization

section ConcreteVerification

/-- Concrete `4 × 3` binary dataset with two identical columns (`0`, `1`) and one independent
column (`2`), verifying joint non-vacuity and exact mutual information values. -/
def sampleBinaryDataset : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0

theorem sampleBinaryDataset_isBinary : IsBinaryMatrix sampleBinaryDataset := by
  rw [isBinaryMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sampleBinaryDataset]

/-- Identical balanced binary columns `0` and `1` have mutual information `1` bit. -/
theorem fastBulkMIMatrix_sampleBinaryDataset_zero_one :
    fastBulkMIMatrix sampleBinaryDataset 0 1 = 1 := by
  rw [fastBulkMIMatrix_apply_eq_pairwiseMI, pairwiseMI_eq_expanded]
  have hp11 : jointProb11 sampleBinaryDataset 0 1 = 1 / 2 := by
    simp [jointProb11_apply, gram11_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hp10 : jointProb10 sampleBinaryDataset 0 1 = 0 := by
    simp [jointProb10_apply, gram10_apply, Fin.sum_univ_four, sampleBinaryDataset]
  have hp01 : jointProb01 sampleBinaryDataset 0 1 = 0 := by
    simp [jointProb01_apply, gram01_apply, Fin.sum_univ_four, sampleBinaryDataset]
  have hp00 : jointProb00 sampleBinaryDataset 0 1 = 1 / 2 := by
    simp [jointProb00_apply, gram00_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm10 : marginalProb1 sampleBinaryDataset 0 = 1 / 2 := by
    simp [marginalProb1_apply, gram11_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm11 : marginalProb1 sampleBinaryDataset 1 = 1 / 2 := by
    simp [marginalProb1_apply, gram11_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm00 : marginalProb0 sampleBinaryDataset 0 = 1 / 2 := by
    simp [marginalProb0_apply, gram00_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm01 : marginalProb0 sampleBinaryDataset 1 = 1 / 2 := by
    simp [marginalProb0_apply, gram00_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  rw [hp11, hp10, hp01, hp00, hm10, hm11, hm00, hm01]
  simp only [miScalarTerm_def]
  norm_num [Real.logb_self_eq_one]

/-- Independent balanced binary columns `0` and `2` have mutual information `0` bits. -/
theorem fastBulkMIMatrix_sampleBinaryDataset_zero_two :
    fastBulkMIMatrix sampleBinaryDataset 0 2 = 0 := by
  rw [fastBulkMIMatrix_apply_eq_pairwiseMI, pairwiseMI_eq_expanded]
  have hp11 : jointProb11 sampleBinaryDataset 0 2 = 1 / 4 := by
    simp [jointProb11_apply, gram11_apply, Fin.sum_univ_four, sampleBinaryDataset]
  have hp10 : jointProb10 sampleBinaryDataset 0 2 = 1 / 4 := by
    simp [jointProb10_apply, gram10_apply, Fin.sum_univ_four, sampleBinaryDataset]
  have hp01 : jointProb01 sampleBinaryDataset 0 2 = 1 / 4 := by
    simp [jointProb01_apply, gram01_apply, Fin.sum_univ_four, sampleBinaryDataset]
  have hp00 : jointProb00 sampleBinaryDataset 0 2 = 1 / 4 := by
    simp [jointProb00_apply, gram00_apply, Fin.sum_univ_four, sampleBinaryDataset]
  have hm10 : marginalProb1 sampleBinaryDataset 0 = 1 / 2 := by
    simp [marginalProb1_apply, gram11_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm12 : marginalProb1 sampleBinaryDataset 2 = 1 / 2 := by
    simp [marginalProb1_apply, gram11_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm00 : marginalProb0 sampleBinaryDataset 0 = 1 / 2 := by
    simp [marginalProb0_apply, gram00_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  have hm02 : marginalProb0 sampleBinaryDataset 2 = 1 / 2 := by
    simp [marginalProb0_apply, gram00_apply, Fin.sum_univ_four, sampleBinaryDataset]; norm_num
  rw [hp11, hp10, hp01, hp00, hm10, hm12, hm00, hm02]
  simp only [miScalarTerm_def]
  norm_num

end ConcreteVerification

end Papers.arxiv_2411_19702
