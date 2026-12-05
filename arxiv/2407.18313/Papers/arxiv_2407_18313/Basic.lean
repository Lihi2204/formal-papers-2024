module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Leeuw, "Majorizing Stress Formula
   Two", arXiv:2407.18313, https://arxiv.org/abs/2407.18313. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.18313/README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions and Matrix Identities for Stress Formula Two

Core definitions, trace identities, positive semidefiniteness, kernel properties, scale/ray
invariance, Moore–Penrose pseudoinverse formula, and Torgerson double-centering identity for
Kruskal's stress formula two (`arXiv:2407.18313`, Sections 1–3 and Appendix `stress2.R`).

## Main declarations

* `IsMDSWeights`, `IsMDSDissim`: standing hypotheses on dissimilarity weights and dissimilarities.
* `pairDist`, `dbar`, `rawStress`, `eta1Sq`, `eta2Sq`, `sigma1`, `sigma2`: Euclidean pairwise
  distances, weighted mean distance, raw stress `\sigma_R`, denominators `\eta_1^2`, `\eta_2^2`,
  and normalized stress functions `\sigma_1`, `\sigma_2`.
* `basisLaplacian`, `matV`, `matB`, `etaDeltaSq`, `matM`: MDS Laplacian matrices `A_{ij}`, `V`,
  `B(X)`, total weighted squared dissimilarity `\eta^2(\Delta)`, and the stress-two matrix `M(X)`.
* `pairDist_sq_eq_trace_basisLaplacian`, `trace_transpose_mul_matV_mul_eq_eta1Sq`,
  `trace_transpose_mul_matB_mul_eq`, `trace_transpose_mul_matM_mul_eq_dbar_sq`: trace identities.
* `posSemidef_basisLaplacian`, `posSemidef_matV`, `posSemidef_matB`, `posSemidef_matM`: positive
  semidefiniteness of the MDS matrices.
* `rawStress_smul_eq`, `rayOptScale`, `rawStress_smul_rayOptScale_le`: quadratic ray expansion
  and optimal ray rescaling.
* `pinv_eq_add_consensus_inv_sub`, `torgersonDoubleCentering_eq`: pseudoinverse and Torgerson
  double-centering identities from `stress2.R`.

## Source correspondence

* Equations `(1)`–`(3)` (`\label{eq:stress1def}`, `\label{eq:stress2def}`, `\label{eq:doverdef}`):
  `sigma1`, `sigma2`, `dbar` (with the squared residual `(\delta_{ij} - d_{ij}(X))^2` in `(1)`–`(2)`
  matching `(4a)` and `stress2.R`).
* Equations `(4a)`–`(4c)` (`\label{eq:rawdef}`, `\label{eq:eta1def}`, `\label{eq:eta2def}`):
  `rawStress`, `eta1Sq`, `eta2Sq`.
* Equations `(7)`–`(11)` (`\label{eq:adef}`, `\label{eq:d2froma}`, `\label{eq:vdef}`,
  `\label{eq:bdef}`, `\label{eq:etadeltadef}`, `\label{eq:mdef}`): `basisLaplacian`,
  `pairDist_sq_eq_trace_basisLaplacian`, `matV`, `matB`, `etaDeltaSq`, `matM`.
* Appendix `stress2.R` and `torgerson`: `rayOptScale`, `pinv_eq_add_consensus_inv_sub`,
  `torgersonDoubleCentering_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18313

open Matrix Finset

/-! ### 1. Standing Hypotheses and Stress Definitions -/

/-- Standing assumptions on an `n × n` MDS weight matrix `W`: non-negative entries, symmetry,
vanishing diagonal, and unit total weight over pairs `i > j`. -/
def IsMDSWeights {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, W i i = 0) ∧
    (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1

/-- Standing assumptions on an `n × n` MDS dissimilarity matrix `Delta`: non-negative entries,
symmetry, and vanishing diagonal. -/
def IsMDSDissim {n : ℕ} (Delta : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ Delta i j) ∧ Delta.IsSymm ∧ (∀ i, Delta i i = 0)

theorem isMDSWeights_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsMDSWeights W ↔
      (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, W i i = 0) ∧
        (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1 := Iff.rfl

theorem isMDSDissim_def {n : ℕ} (Delta : Matrix (Fin n) (Fin n) ℝ) :
    IsMDSDissim Delta ↔ (∀ i j, 0 ≤ Delta i j) ∧ Delta.IsSymm ∧ (∀ i, Delta i i = 0) := Iff.rfl

/-- Euclidean distance `d_{ij}(X) = ‖X_i - X_j‖_2` between rows `i` and `j` of `X`. -/
noncomputable def pairDist {n p : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ s : Fin p, (X i s - X j s) ^ 2)

theorem pairDist_def {n p : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) :
    pairDist i j X = Real.sqrt (∑ s : Fin p, (X i s - X j s) ^ 2) := rfl

/-- Pairwise Euclidean distances are always non-negative. -/
theorem pairDist_nonneg {n p : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ pairDist i j X := Real.sqrt_nonneg _

/-- Squared pairwise Euclidean distance `d_{ij}(X)^2 = ∑_s (X_{is} - X_{js})^2`. -/
@[simp] theorem pairDist_sq {n p : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) :
    pairDist i j X ^ 2 = ∑ s : Fin p, (X i s - X j s) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Pairwise Euclidean distance is symmetric in `i` and `j`. -/
theorem pairDist_symm {n p : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) :
    pairDist i j X = pairDist j i X := by
  simp only [pairDist_def]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  ring

/-- Self-distance `d_{ii}(X)` is zero. -/
@[simp] theorem pairDist_self {n p : ℕ} (i : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) :
    pairDist i i X = 0 := by simp [pairDist_def]

/-- Positive scalar scaling scales pairwise distances linearly: `d_{ij}(α • X) = α * d_{ij}(X)`. -/
theorem pairDist_smul_of_pos {n p : ℕ} {α : ℝ} (hα : 0 < α) (i j : Fin n)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    pairDist i j (α • X) = α * pairDist i j X := by
  simp only [pairDist_def, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ s : Fin p, (α * X i s - α * X j s) ^ 2 =
      α ^ 2 * ∑ s : Fin p, (X i s - X j s) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]

/-- Adding a rank-one row translation `fun _ s ↦ c s` leaves pairwise distances invariant. -/
theorem pairDist_add_const_rows {n p : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin p) ℝ)
    (c : Fin p → ℝ) :
    pairDist i j (X + Matrix.of fun _ s ↦ c s) = pairDist i j X := by
  simp [pairDist_def]

/-- Weighted mean distance `\overline{d}(X) = ∑_{i > j} w_{ij} d_{ij}(X)`. -/
noncomputable def dbar {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * pairDist i j X

theorem dbar_def {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    dbar W X = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * pairDist i j X := rfl

theorem dbar_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ dbar W X :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (pairDist_nonneg i j X)

theorem dbar_smul_of_pos {n p : ℕ} {α : ℝ} (hα : 0 < α) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    dbar W (α • X) = α * dbar W X := by
  simp only [dbar_def, pairDist_smul_of_pos hα, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Kruskal's raw stress `\sigma_R(X) = ∑_{i > j} w_{ij} (\delta_{ij} - d_{ij}(X))^2`. -/
noncomputable def rawStress {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * (Delta i j - pairDist i j X) ^ 2

theorem rawStress_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rawStress W Delta X =
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * (Delta i j - pairDist i j X) ^ 2 := rfl

theorem rawStress_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (Delta : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ rawStress W Delta X :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (sq_nonneg _)

/-- Denominator `\eta_1^2(X) = ∑_{i > j} w_{ij} d_{ij}(X)^2` of stress formula one. -/
noncomputable def eta1Sq {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * pairDist i j X ^ 2

theorem eta1Sq_def {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    eta1Sq W X = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * pairDist i j X ^ 2 := rfl

theorem eta1Sq_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ eta1Sq W X :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (sq_nonneg _)

theorem eta1Sq_smul_of_pos {n p : ℕ} {α : ℝ} (hα : 0 < α) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    eta1Sq W (α • X) = α ^ 2 * eta1Sq W X := by
  simp only [eta1Sq_def, pairDist_smul_of_pos hα, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Denominator `\eta_2^2(X) = ∑_{i > j} w_{ij} (d_{ij}(X) - \overline{d}(X))^2` of stress
formula two. -/
noncomputable def eta2Sq {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * (pairDist i j X - dbar W X) ^ 2

theorem eta2Sq_def {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    eta2Sq W X =
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * (pairDist i j X - dbar W X) ^ 2 := rfl

theorem eta2Sq_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ eta2Sq W X :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (sq_nonneg _)

theorem eta2Sq_smul_of_pos {n p : ℕ} {α : ℝ} (hα : 0 < α) (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    eta2Sq W (α • X) = α ^ 2 * eta2Sq W X := by
  simp only [eta2Sq_def, pairDist_smul_of_pos hα, dbar_smul_of_pos hα, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Kruskal's normalized stress formula one `\sigma_1(X) = \sigma_R(X) / \eta_1^2(X)`. -/
noncomputable def sigma1 {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  rawStress W Delta X / eta1Sq W X

theorem sigma1_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    sigma1 W Delta X = rawStress W Delta X / eta1Sq W X := rfl

/-- Kruskal's stress formula two `\sigma_2(X) = \sigma_R(X) / \eta_2^2(X)`. -/
noncomputable def sigma2 {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  rawStress W Delta X / eta2Sq W X

theorem sigma2_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    sigma2 W Delta X = rawStress W Delta X / eta2Sq W X := rfl

theorem sigma2_nonneg {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (Delta : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ sigma2 W Delta X :=
  div_nonneg (rawStress_nonneg hW Delta X) (eta2Sq_nonneg hW X)

/-- Variance identity `\eta_2^2(X) = \eta_1^2(X) - \overline{d}(X)^2` when weights sum to `1`. -/
theorem eta2Sq_eq_eta1Sq_sub_dbar_sq {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    eta2Sq W X = eta1Sq W X - dbar W X ^ 2 := by
  simp only [eta2Sq_def, eta1Sq_def]
  have hexp : ∀ i (j : Fin n), W i j * (pairDist i j X - dbar W X) ^ 2 =
      W i j * pairDist i j X ^ 2 - 2 * dbar W X * (W i j * pairDist i j X) +
        dbar W X ^ 2 * W i j := fun i j ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change eta1Sq W X - 2 * dbar W X * dbar W X +
      dbar W X ^ 2 * (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = eta1Sq W X - dbar W X ^ 2
  rw [hsum]
  ring

/-- Stress-two denominator never exceeds stress-one denominator: `\eta_2^2(X) ≤ \eta_1^2(X)`. -/
theorem eta2Sq_le_eta1Sq {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j) = 1)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    eta2Sq W X ≤ eta1Sq W X := by
  rw [eta2Sq_eq_eta1Sq_sub_dbar_sq hsum]
  linarith [sq_nonneg (dbar W X)]

/-! ### 2. Basis Laplacian Matrices, `V`, `B(X)`, `\eta^2(\Delta)`, and `M(X)` -/

/-- Pairwise basis Laplacian `A_{ij} = (e_i - e_j)(e_i - e_j)^T` on `Fin n`. -/
def basisLaplacian {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)

theorem basisLaplacian_def {n : ℕ} (i j : Fin n) :
    basisLaplacian i j =
      vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1) := rfl

@[simp] theorem basisLaplacian_apply {n : ℕ} (i j a b : Fin n) :
    basisLaplacian i j a b =
      ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) *
        ((if b = i then 1 else 0) - (if b = j then 1 else 0)) := by
  simp [basisLaplacian_def, vecMulVec_apply, Pi.single_apply]

@[simp] theorem transpose_basisLaplacian {n : ℕ} (i j : Fin n) :
    (basisLaplacian i j)ᵀ = basisLaplacian i j := by
  ext a b; simp [basisLaplacian_apply, mul_comm]

theorem isHermitian_basisLaplacian {n : ℕ} (i j : Fin n) :
    (basisLaplacian i j).IsHermitian :=
  isHermitian_iff_isSymm.mpr (transpose_basisLaplacian i j)

/-- Trace pairing `\mathrm{tr}(X^T A_{ij} Y) = ∑_s (X_{is} - X_{js})(Y_{is} - Y_{js})`. -/
theorem trace_transpose_mul_basisLaplacian_mul {n p : ℕ} (i j : Fin n)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * basisLaplacian i j * Y).trace = ∑ s : Fin p, (X i s - X j s) * (Y i s - Y j s) := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, basisLaplacian_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : ∀ a : Fin n,
      (∑ b : Fin n, X b s *
        (((if b = i then (1 : ℝ) else 0) - (if b = j then 1 else 0)) *
          ((if a = i then 1 else 0) - (if a = j then 1 else 0)))) =
      (X i s - X j s) * ((if a = i then 1 else 0) - (if a = j then 1 else 0)) := fun a ↦ by
    have hmul : ∀ b : Fin n,
        X b s * (((if b = i then (1 : ℝ) else 0) - (if b = j then 1 else 0)) *
          ((if a = i then 1 else 0) - (if a = j then 1 else 0))) =
        ((if b = i then X b s else 0) - (if b = j then X b s else 0)) *
          ((if a = i then 1 else 0) - (if a = j then 1 else 0)) := fun b ↦ by
      split_ifs <;> ring
    simp only [hmul, ← sum_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  have h2 : ∀ a : Fin n,
      (X i s - X j s) * ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) * Y a s =
      (X i s - X j s) * ((if a = i then Y a s else 0) - (if a = j then Y a s else 0)) := fun a ↦ by
    split_ifs <;> ring
  simp only [h1, h2, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- Squared Euclidean distance in quadratic form: `d_{ij}(X)^2 = \mathrm{tr}(X^T A_{ij} X)`. -/
theorem pairDist_sq_eq_trace_basisLaplacian {n p : ℕ} (i j : Fin n)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    pairDist i j X ^ 2 = (Xᵀ * basisLaplacian i j * X).trace := by
  rw [pairDist_sq, trace_transpose_mul_basisLaplacian_mul]
  exact sum_congr rfl fun s _ ↦ sq (X i s - X j s)

/-- Each `A_{ij}` is positive semidefinite. -/
theorem posSemidef_basisLaplacian {n : ℕ} (i j : Fin n) :
    (basisLaplacian i j).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_basisLaplacian i j) fun x ↦ ?_
  have hdot : x ⬝ᵥ (basisLaplacian i j *ᵥ x) = (x i - x j) ^ 2 := by
    simp [dotProduct, mulVec, basisLaplacian_apply, mul_sub, sub_mul, sum_sub_distrib,
      sum_ite_eq']
    ring
  simpa [star_trivial, hdot] using sq_nonneg (x i - x j)

/-- Constant row-sum annihilation `A_{ij} *ᵥ 1 = 0`. -/
@[simp] theorem basisLaplacian_mulVec_const {n : ℕ} (i j : Fin n) (c : ℝ) :
    basisLaplacian i j *ᵥ (fun _ ↦ c) = 0 := by
  ext a; simp [mulVec, dotProduct, basisLaplacian_apply, sub_mul, sum_sub_distrib, sum_ite_eq']

/-- MDS weight Laplacian `V = ∑_{i > j} w_{ij} A_{ij}`. -/
def matV {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j • basisLaplacian i j

theorem matV_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    matV W = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j • basisLaplacian i j := rfl

@[simp] theorem transpose_matV {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (matV W)ᵀ = matV W := by
  simp [matV_def, transpose_sum]

theorem posSemidef_matV {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    (matV W).PosSemidef := by
  unfold matV
  refine posSemidef_sum univ fun i _ ↦ posSemidef_sum _ fun j _ ↦ ?_
  exact (posSemidef_basisLaplacian i j).smul (hW i j)

@[simp] theorem matV_mulVec_const {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    matV W *ᵥ (fun _ ↦ c) = 0 := by
  simp [matV_def, Matrix.sum_mulVec, smul_mulVec]

theorem trace_transpose_mul_matV_mul_eq_eta1Sq {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * matV W * X).trace = eta1Sq W X := by
  simp only [matV_def, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, ← pairDist_sq_eq_trace_basisLaplacian, eta1Sq_def]

/-- MDS dissimilarity-ratio matrix
`B(X) = ∑_{i > j, d_{ij}(X) > 0} w_{ij} (\delta_{ij} / d_{ij}(X)) A_{ij}`. -/
noncomputable def matB {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
    (if 0 < pairDist i j X then W i j * (Delta i j / pairDist i j X) else 0) • basisLaplacian i j

theorem matB_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    matB W Delta X = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      (if 0 < pairDist i j X then W i j * (Delta i j / pairDist i j X) else 0) •
        basisLaplacian i j := rfl

@[simp] theorem transpose_matB {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (matB W Delta X)ᵀ = matB W Delta X := by
  simp only [matB_def, transpose_sum, transpose_smul, transpose_basisLaplacian]

theorem posSemidef_matB {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hDelta : ∀ i j, 0 ≤ Delta i j) (X : Matrix (Fin n) (Fin p) ℝ) :
    (matB W Delta X).PosSemidef := by
  unfold matB
  refine posSemidef_sum univ fun i _ ↦ posSemidef_sum _ fun j _ ↦ ?_
  split_ifs with hd
  · exact (posSemidef_basisLaplacian i j).smul
      (mul_nonneg (hW i j) (div_nonneg (hDelta i j) hd.le))
  · simp [PosSemidef.zero]

@[simp] theorem matB_mulVec_const {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) :
    matB W Delta X *ᵥ (fun _ ↦ c) = 0 := by
  simp only [matB_def, Matrix.sum_mulVec, smul_mulVec, basisLaplacian_mulVec_const, smul_zero,
    sum_const_zero]

theorem trace_transpose_mul_matB_mul_eq {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * matB W Delta X * X).trace =
      ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * Delta i j * pairDist i j X := by
  simp only [matB_def, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, ← pairDist_sq_eq_trace_basisLaplacian]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs with hd
  · field_simp [hd.ne']
  · have hd0 : pairDist i j X = 0 := le_antisymm (le_of_not_gt hd) (pairDist_nonneg i j X)
    simp [hd0]

/-- Total weighted squared dissimilarity `\eta^2(\Delta) = ∑_{i > j} w_{ij} \delta_{ij}^2`. -/
def etaDeltaSq {n : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * Delta i j ^ 2

theorem etaDeltaSq_def {n : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ) :
    etaDeltaSq W Delta = ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * Delta i j ^ 2 := rfl

/-- Raw stress expansion
`\sigma_R(X) = \eta^2(\Delta) + \mathrm{tr}(X^T V X) - 2 \mathrm{tr}(X^T B(X) X)`. -/
theorem rawStress_eq_trace_form {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rawStress W Delta X =
      etaDeltaSq W Delta + (Xᵀ * matV W * X).trace - 2 * (Xᵀ * matB W Delta X * X).trace := by
  rw [trace_transpose_mul_matV_mul_eq_eta1Sq, trace_transpose_mul_matB_mul_eq,
    rawStress_def, etaDeltaSq_def, eta1Sq_def]
  have hexp : ∀ i (j : Fin n), W i j * (Delta i j - pairDist i j X) ^ 2 =
      W i j * Delta i j ^ 2 + W i j * pairDist i j X ^ 2 -
        2 * (W i j * Delta i j * pairDist i j X) := fun i j ↦ by ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib]
  have h2 : ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), 2 * (W i j * Delta i j * pairDist i j X) =
      2 * ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), W i j * Delta i j * pairDist i j X := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
  rw [h2]

/-- Stress-two denominator matrix
`M(X) = \overline{d}(X) ∑_{i > j, d_{ij}(X) > 0} (w_{ij} / d_{ij}(X)) A_{ij}`. -/
noncomputable def matM {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  dbar W X • ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
    (if 0 < pairDist i j X then W i j / pairDist i j X else 0) • basisLaplacian i j

theorem matM_def {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    matM W X = dbar W X • ∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      (if 0 < pairDist i j X then W i j / pairDist i j X else 0) • basisLaplacian i j := rfl

@[simp] theorem transpose_matM {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (matM W X)ᵀ = matM W X := by
  simp only [matM_def, transpose_smul, transpose_sum, transpose_basisLaplacian]

theorem posSemidef_matM {n p : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (matM W X).PosSemidef := by
  unfold matM
  refine PosSemidef.smul ?_ (dbar_nonneg hW X)
  refine posSemidef_sum univ fun i _ ↦ posSemidef_sum _ fun j _ ↦ ?_
  split_ifs with hd
  · exact (posSemidef_basisLaplacian i j).smul (div_nonneg (hW i j) hd.le)
  · simp [PosSemidef.zero]

@[simp] theorem matM_mulVec_const {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (c : ℝ) :
    matM W X *ᵥ (fun _ ↦ c) = 0 := by
  simp only [matM_def, smul_mulVec, Matrix.sum_mulVec, basisLaplacian_mulVec_const, smul_zero,
    sum_const_zero]

/-- Trace pairing `\mathrm{tr}(X^T M(X) X) = \overline{d}(X)^2`. -/
theorem trace_transpose_mul_matM_mul_eq_dbar_sq {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * matM W X * X).trace = dbar W X ^ 2 := by
  simp only [matM_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.sum_mul, trace_sum, ← pairDist_sq_eq_trace_basisLaplacian]
  have hsum : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      (if 0 < pairDist i j X then W i j / pairDist i j X else 0) * pairDist i j X ^ 2) =
      dbar W X := by
    rw [dbar_def]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs with hd
    · field_simp [hd.ne']
    · have hd0 : pairDist i j X = 0 := le_antisymm (le_of_not_gt hd) (pairDist_nonneg i j X)
      simp [hd0]
  rw [hsum, sq]

/-! ### 3. Optimal Ray Scaling, Pseudoinverse, and Torgerson Double Centering -/

/-- Exact quadratic expansion of raw stress along a positive ray `α • X` (`α > 0`). -/
theorem rawStress_smul_eq {n p : ℕ} {α : ℝ} (hα : 0 < α) (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rawStress W Delta (α • X) =
      etaDeltaSq W Delta - 2 * α * (Xᵀ * matB W Delta X * X).trace + α ^ 2 * eta1Sq W X := by
  have hcross : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i),
      W i j * Delta i j * pairDist i j (α • X)) =
      α * (Xᵀ * matB W Delta X * X).trace := by
    rw [trace_transpose_mul_matB_mul_eq, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pairDist_smul_of_pos hα]
    ring
  rw [rawStress_eq_trace_form, trace_transpose_mul_matV_mul_eq_eta1Sq,
    eta1Sq_smul_of_pos hα, trace_transpose_mul_matB_mul_eq, hcross]
  ring

/-- Optimal ray scale factor `\lambda = \mathrm{tr}(X^T B(X) X) / \eta_1^2(X)` minimizing raw
stress along `\{\lambda X : \lambda > 0\}` (`stress2.R`, `lbda <- enum / eden`). -/
noncomputable def rayOptScale {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (Xᵀ * matB W Delta X * X).trace / eta1Sq W X

theorem rayOptScale_def {n p : ℕ} (W Delta : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    rayOptScale W Delta X = (Xᵀ * matB W Delta X * X).trace / eta1Sq W X := rfl

/-- Rescaling `X` by `\lambda = \mathrm{rayOptScale}\ W\ \Delta\ X > 0` decreases raw stress below
both `\sigma_R(X)` and `\eta^2(\Delta)`. -/
theorem rawStress_smul_rayOptScale_le {n p : ℕ} {W Delta : Matrix (Fin n) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (heta : 0 < eta1Sq W X)
    (hlam : 0 < rayOptScale W Delta X) :
    rawStress W Delta (rayOptScale W Delta X • X) ≤ rawStress W Delta X ∧
      rawStress W Delta (rayOptScale W Delta X • X) ≤ etaDeltaSq W Delta := by
  set lam := rayOptScale W Delta X
  have htr : (Xᵀ * matB W Delta X * X).trace = lam * eta1Sq W X :=
    (div_eq_iff heta.ne').mp rfl
  rw [rawStress_smul_eq hlam, rawStress_eq_trace_form, trace_transpose_mul_matV_mul_eq_eta1Sq, htr]
  constructor
  · have hsq : 0 ≤ (lam - 1) ^ 2 * eta1Sq W X := mul_nonneg (sq_nonneg _) heta.le
    linarith
  · have hsq : 0 ≤ lam ^ 2 * eta1Sq W X := mul_nonneg (sq_nonneg _) heta.le
    linarith

/-- Moore–Penrose pseudoinverse formula `(U + n⁻¹ J)⁻¹ - n⁻¹ J = U⁺` (`stress2.R`, line 699) for a
symmetric positive semidefinite zero-row-sum matrix `U` whose kernel consists solely of constant
vectors. -/
theorem pinv_eq_add_consensus_inv_sub {n : ℕ} [NeZero n] {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) (hU1 : U *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ x, U *ᵥ x = 0 → ∀ i j, x i = x j) :
    let J1 : Matrix (Fin n) (Fin n) ℝ :=
      vecMulVec (consensusUnitVec (Fin n)) (consensusUnitVec (Fin n))
    Matrix.pinv U = (U + J1)⁻¹ - J1 := by
  intro J1
  have hUsymm : Uᵀ = U := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hU.isHermitian.eq
  have hJ1_symm : J1ᵀ = J1 := by simp [J1, transpose_vecMulVec]
  have hJ1_mul_self : J1 * J1 = J1 := by
    simp [J1, vecMulVec_mul_vecMulVec, consensusUnitVec_dotProduct_self]
  have hU_J1 : U * J1 = 0 := by
    ext i j
    have hcol : U *ᵥ consensusUnitVec (Fin n) = 0 := by
      simpa [consensusUnitVec_def, mulVec_smul] using
        congrArg ((Real.sqrt (Fintype.card (Fin n)))⁻¹ • ·) hU1
    have hent : (U * J1) i j =
        consensusUnitVec (Fin n) j * (U *ᵥ consensusUnitVec (Fin n)) i := by
      simp only [J1, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hent, hcol, Pi.zero_apply, mul_zero]; rfl
  have hJ1_U : J1 * U = 0 := by
    calc J1 * U = J1ᵀ * Uᵀ := by rw [hJ1_symm, hUsymm]
      _ = (U * J1)ᵀ := (transpose_mul U J1).symm
      _ = 0 := by rw [hU_J1, transpose_zero]
  set M : Matrix (Fin n) (Fin n) ℝ := U + J1
  have hM_herm : M.IsHermitian :=
    isHermitian_iff_isSymm.mpr (show (U + J1)ᵀ = U + J1 by rw [transpose_add, hUsymm, hJ1_symm])
  have hM_pd : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
    have hq : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (U *ᵥ x) + (consensusUnitVec (Fin n) ⬝ᵥ x) ^ 2 := by
      simp [M, J1, add_mulVec, dotProduct_add, vecMulVec_mulVec, dotProduct_smul,
        op_smul_eq_smul, smul_eq_mul, dotProduct_comm x (consensusUnitVec (Fin n)), sq]
    have h1 : 0 ≤ x ⬝ᵥ (U *ᵥ x) := by simpa [star_trivial] using hU.dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ (consensusUnitVec (Fin n) ⬝ᵥ x) ^ 2 := sq_nonneg _
    simp only [star_trivial]
    refine lt_of_le_of_ne (by linarith) (fun h0 ↦ hx ?_)
    have hUx0 : x ⬝ᵥ (U *ᵥ x) = 0 := by linarith
    have hrx0 : consensusUnitVec (Fin n) ⬝ᵥ x = 0 := sq_eq_zero_iff.mp (by linarith)
    have hUx : U *ᵥ x = 0 := by
      simpa [star_trivial] using (hU.dotProduct_mulVec_zero_iff (x := x)).mp hUx0
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hconst : x = fun _ ↦ x i₀ := funext fun i ↦ hker x hUx i i₀
    rw [hconst, consensusUnitVec_dotProduct_const] at hrx0
    have hsqrt : Real.sqrt (Fintype.card (Fin n)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hxi0 : x i₀ = 0 := (mul_eq_zero.mp hrx0).resolve_right hsqrt
    ext i
    rw [congrFun hconst i, hxi0, Pi.zero_apply]
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hMM : M * M⁻¹ = 1 := M.mul_nonsing_inv hdet
  have hM'M : M⁻¹ * M = 1 := M.nonsing_inv_mul hdet
  have hMJ1 : M * J1 = J1 := by rw [add_mul, hU_J1, zero_add, hJ1_mul_self]
  have hJ1M : J1 * M = J1 := by rw [mul_add, hJ1_U, zero_add, hJ1_mul_self]
  have hMinvJ1 : M⁻¹ * J1 = J1 := by
    calc M⁻¹ * J1 = M⁻¹ * (M * J1) := by rw [hMJ1]
      _ = (M⁻¹ * M) * J1 := (Matrix.mul_assoc _ _ _).symm
      _ = J1 := by rw [hM'M, Matrix.one_mul]
  have hJ1Minv : J1 * M⁻¹ = J1 := by
    calc J1 * M⁻¹ = (J1 * M) * M⁻¹ := by rw [hJ1M]
      _ = J1 * (M * M⁻¹) := Matrix.mul_assoc _ _ _
      _ = J1 := by rw [hMM, Matrix.mul_one]
  have hUeq : U = M - J1 := (add_sub_cancel_right U J1).symm
  have hUG : U * (M⁻¹ - J1) = 1 - J1 := by
    calc U * (M⁻¹ - J1) = (M - J1) * (M⁻¹ - J1) := by rw [hUeq]
      _ = M * M⁻¹ - M * J1 - J1 * M⁻¹ + J1 * J1 := by
            simp only [sub_mul, mul_sub]; abel
      _ = 1 - J1 := by rw [hMM, hMJ1, hJ1Minv, hJ1_mul_self]; abel
  have hGU : (M⁻¹ - J1) * U = 1 - J1 := by
    calc (M⁻¹ - J1) * U = (M⁻¹ - J1) * (M - J1) := by rw [hUeq]
      _ = M⁻¹ * M - M⁻¹ * J1 - J1 * M + J1 * J1 := by
            simp only [sub_mul, mul_sub]; abel
      _ = 1 - J1 := by rw [hM'M, hMinvJ1, hJ1M, hJ1_mul_self]; abel
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hUG, sub_mul, Matrix.one_mul, hJ1_U, sub_zero]
  · rw [hGU, sub_mul, Matrix.one_mul, mul_sub, hJ1Minv, hJ1_mul_self, sub_self, sub_zero]
  · rw [hUG]
    exact isHermitian_iff_isSymm.mpr (isSymm_one.sub hJ1_symm)
  · rw [hGU]
    exact isHermitian_iff_isSymm.mpr (isSymm_one.sub hJ1_symm)

/-- Entrywise Torgerson double-centering identity (`torgerson` in `stress2.R`, lines 738–741):
`-(1 / 2 : ℝ) • (Π * D2 * Π)` equals `-0.5 * (D2_{ij} - r_i - c_j + m)`. -/
theorem torgersonDoubleCentering_eq {n : ℕ} [NeZero n] (D2 : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (-(1 / 2 : ℝ) • (consensusProjMatrix (Fin n) * D2 * consensusProjMatrix (Fin n))) i j =
      -(1 / 2 : ℝ) * (D2 i j - (∑ k : Fin n, D2 i k) / n - (∑ k : Fin n, D2 k j) / n +
        (∑ k : Fin n, ∑ l : Fin n, D2 k l) / (n : ℝ) ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, consensusProjMatrix_apply,
    Fintype.card_fin, sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, div_eq_inv_mul]
  have hs0 : ∑ x : Fin n, (n : ℝ)⁻¹ * D2 x j = (n : ℝ)⁻¹ * ∑ k : Fin n, D2 k j :=
    (mul_sum _ _ _).symm
  have hs1 : ∑ x : Fin n, D2 i x * (n : ℝ)⁻¹ = (∑ k : Fin n, D2 i k) * (n : ℝ)⁻¹ :=
    (sum_mul _ _ _).symm
  have hs2 : ∑ x : Fin n, (∑ b : Fin n, (n : ℝ)⁻¹ * D2 b x) * (n : ℝ)⁻¹ =
      (∑ k : Fin n, ∑ l : Fin n, D2 k l) * ((n : ℝ) ^ 2)⁻¹ := by
    have hmul : ∀ x : Fin n, (∑ b : Fin n, (n : ℝ)⁻¹ * D2 b x) * (n : ℝ)⁻¹ =
        (∑ b : Fin n, D2 b x) * ((n : ℝ) ^ 2)⁻¹ := fun x ↦ by
      rw [← mul_sum]
      ring
    simp only [hmul, ← sum_mul]
    congr 1
    exact Finset.sum_comm (f := fun (i : Fin n) (b : Fin n) ↦ D2 b i)
  rw [hs0, hs1, hs2]
  ring

end Papers.arxiv_2407_18313
