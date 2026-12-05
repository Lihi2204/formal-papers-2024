module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin,
   Chen Jiang, Dongyeop Kang, "BBScoreV2: Learning Time-Evolution and Latent Alignment from
   Stochastic Representation", arXiv:2405.17764 (v4), https://arxiv.org/abs/2405.17764. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17764.Likelihood

/-!
# Brownian Bridge Sequence Covariance MLE (`arXiv:2405.17764v4`, Section 3.3 and Appendix C.2)

This module formalizes the single-sequence and multi-sequence scatter matrices, spatial covariance
maximum likelihood estimators, matrix Fréchet derivative stationarity, global maximum likelihood
optimality and uniqueness, and singular-scatter boundary unboundedness of Section 3.3
(Proposition 2) and Appendix C.2 of Zhang, Sheng, Lin, Jiang, and Kang (`arXiv:2405.17764v4`),
proved under standard Lean axioms:

1. **Scatter matrices and covariance MLEs (`seqScatter`, `seqCovMLE`, `multiSeqScatter`,
   `multiSeqCovMLE`)**: defines `(s - μ) Σ_T⁻¹ (s - μ)ᵀ` and the pooled estimator
   `\widehat{Σ} = (∑ i, (T_i - 1))⁻¹ ∑ i, (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ`, characterizes
   strict positive definiteness via column spanning (`posDef_seqScatter_iff` and
   `posDef_multiSeqScatter_iff`), and proves the self-MLE trace `trace_inv_seqCovMLE_mul`.
2. **Fréchet stationarity and global optimality (`multiSeqNegLogObj`,
   `hasFDerivAt_multiSeqNegLogObj`, `fderiv_multiSeqNegLogObj_eq_zero_iff`,
   `isGlobalMaxOn_multiSeqLogLik`, `eq_multiSeqCovMLE_of_isMaxOn`)**: proves first-order matrix
   Fréchet stationarity `fderiv ℝ (multiSeqNegLogObj barS) Σ = 0 ↔ Σ = multiSeqCovMLE barS` on
   `{Σ | Σ.PosDef}` when `0 < ∑ i, (T i - 1)`, together with global optimality and uniqueness of
   `seqCovMLE` and `multiSeqCovMLE` over `{Σ | Σ.PosDef}` under positive-definite scatter.
3. **Boundary unboundedness, discrepancy counterexample, and non-vacuity witness
   (`not_bddAbove_multiSeqLogLik_of_not_posDef`, `erratum_thm2_missing_posDef_counterexample`,
   `exists_fin2_multiSeqCovMLE_witness`)**: proves unboundedness of the log-likelihood on
   `{Σ | Σ.PosDef}` whenever the scatter matrix is singular, constructs an explicit `ℝ²`
   counterexample when positive definiteness of the scatter matrix fails, and exhibits a concrete
   `Fin 2` non-vacuity witness in `ℝ²`.

## Main declarations

* `Papers.«arxiv-2405.17764».seqScatter`, `Papers.«arxiv-2405.17764».seqCovMLE`
* `Papers.«arxiv-2405.17764».posDef_seqScatter_iff`
* `Papers.«arxiv-2405.17764».trace_inv_seqCovMLE_mul`
* `Papers.«arxiv-2405.17764».multiSeqScatter`, `Papers.«arxiv-2405.17764».multiSeqCovMLE`
* `Papers.«arxiv-2405.17764».posDef_multiSeqScatter_iff`
* `Papers.«arxiv-2405.17764».multiSeqNegLogObj`
* `Papers.«arxiv-2405.17764».hasFDerivAt_multiSeqNegLogObj`
* `Papers.«arxiv-2405.17764».fderiv_multiSeqNegLogObj_apply`
* `Papers.«arxiv-2405.17764».fderiv_multiSeqNegLogObj_eq_zero_iff`
* `Papers.«arxiv-2405.17764».isGlobalMaxOn_multiSeqLogLik`
* `Papers.«arxiv-2405.17764».eq_multiSeqCovMLE_of_isMaxOn`
* `Papers.«arxiv-2405.17764».isGlobalMaxOn_seqLogLik`
* `Papers.«arxiv-2405.17764».eq_seqCovMLE_of_isMaxOn`
* `Papers.«arxiv-2405.17764».not_bddAbove_multiSeqLogLik_of_not_posDef`
* `Papers.«arxiv-2405.17764».not_bddAbove_seqLogLik_of_not_posDef`
* `Papers.«arxiv-2405.17764».erratum_thm2_missing_posDef_counterexample`
* `Papers.«arxiv-2405.17764».exists_fin2_multiSeqCovMLE_witness`

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 3.3 Proposition 2 and Appendix C.2).

## Formalization notes

* **Omitted positive-definiteness assumption on the scatter matrix** (Section 3.3, Proposition 2):
  the covariance MLE statement omits the full-rank / positive-definiteness hypothesis
  `S = ∑_{i=1}^n (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ ≻ 0` (which in particular requires
  `∑_{i=1}^n (T_i - 1) ≥ d` and non-collinear centered residuals). When `S` is singular,
  `det \widehat{Σ} = 0` so `\widehat{Σ}` lies outside `{Σ | Σ.PosDef}` and the log-likelihood is
  unbounded above on `{Σ | Σ.PosDef}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_17764

/-! ### 1. Scatter Matrices, Covariance MLE, Fréchet Stationarity, and Optimality -/

section ScatterAndMLE

/-- Single-sequence scatter matrix `(s - μ) Σ_T⁻¹ (s - μ)ᵀ ∈ ℝ^{d × d}`. -/
def seqScatter {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ

/-- Unfolding lemma for `seqScatter`. -/
theorem seqScatter_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    seqScatter barS =
      seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ := by rfl

/-- For `2 ≤ T`, `seqScatter barS` equals `(s - μ) * bridgePrecisionMatrix T * (s - μ)ᵀ`. -/
theorem seqScatter_eq_mul_bridgePrecisionMatrix {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hT : 2 ≤ T) :
    seqScatter barS =
      seqCenteredMatrix barS * bridgePrecisionMatrix T * (seqCenteredMatrix barS)ᵀ := by
  rw [seqScatter_def, bridgeCovMatrix_inv hT]

/-- `seqScatter barS` is positive semidefinite for all `T`. -/
theorem posSemidef_seqScatter {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    (seqScatter barS).PosSemidef := by
  rw [seqScatter_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_bridgeCovMatrix T).inv.mul_mul_conjTranspose_same (seqCenteredMatrix barS)

/-- Spanning characterization of positive-definite `seqScatter barS` for `2 ≤ T`:
`(seqScatter barS).PosDef` holds if and only if no nonzero vector `v : Fin d → ℝ` annihilates
every column of `seqCenteredMatrix barS`. -/
theorem posDef_seqScatter_iff {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) (hT : 2 ≤ T) :
    (seqScatter barS).PosDef ↔
      ∀ v : Fin d → ℝ,
        (∀ j : Fin (T - 1), ∑ r : Fin d, v r * seqCenteredMatrix barS r j = 0) → v = 0 := by
  have heq : seqScatter barS =
      matrixNormalScatter (fun _ : Unit ↦ seqInteriorMatrix barS)
        (fun _ : Unit ↦ seqMeanMatrix barS) (fun _ : Unit ↦ bridgeCovMatrix T) := by
    simp [seqScatter_def, matrixNormalScatter_def, seqCenteredMatrix_def]
  rw [heq, posDef_matrixNormalScatter_iff _ _ _ fun _ ↦ bridgeCovMatrix_posDef hT]
  simp only [← seqCenteredMatrix_def]
  exact ⟨fun h v hv ↦ h v fun _ j ↦ hv j, fun h v hv ↦ h v fun j ↦ hv () j⟩

/-- Single-sequence covariance maximum likelihood estimator
`\widehat{Σ} = (T - 1)⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ`. -/
def seqCovMLE {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((T - 1 : ℕ) : ℝ))⁻¹ • seqScatter barS

/-- Unfolding lemma for `seqCovMLE`. -/
theorem seqCovMLE_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    seqCovMLE barS = (((T - 1 : ℕ) : ℝ))⁻¹ • seqScatter barS := by rfl

/-- For `1 ≤ T`, `seqCovMLE barS` written with real subtraction `(T : ℝ) - 1`. -/
theorem seqCovMLE_eq_of_one_le {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) (hT : 1 ≤ T) :
    seqCovMLE barS = ((T : ℝ) - 1)⁻¹ • seqScatter barS := by
  rw [seqCovMLE_def, Nat.cast_sub hT, Nat.cast_one]

/-- `seqCovMLE barS` is positive semidefinite for all `T`. -/
theorem posSemidef_seqCovMLE {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ) :
    (seqCovMLE barS).PosSemidef :=
  (posSemidef_seqScatter barS).smul (inv_nonneg.mpr (Nat.cast_nonneg (T - 1)))

/-- For `2 ≤ T` and positive-definite `seqScatter barS`, `seqCovMLE barS` is strictly
positive definite. -/
theorem posDef_seqCovMLE {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hS : (seqScatter barS).PosDef) (hT : 2 ≤ T) :
    (seqCovMLE barS).PosDef :=
  hS.smul (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))

/-- Self-MLE trace identity: when `seqScatter barS` is positive definite and `2 ≤ T`,
`tr((seqCovMLE barS)⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ) = (T - 1) * d`. -/
theorem trace_inv_seqCovMLE_mul {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hS : (seqScatter barS).PosDef) (hT : 2 ≤ T) :
    ((seqCovMLE barS)⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
      (seqCenteredMatrix barS)ᵀ).trace = ((T - 1 : ℕ) : ℝ) * (d : ℝ) := by
  have hN : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_unit : IsUnit (seqScatter barS).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hinv : (seqCovMLE barS)⁻¹ = ((T - 1 : ℕ) : ℝ) • (seqScatter barS)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [seqCovMLE_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul, Matrix.mul_nonsing_inv _ hS_unit]
  calc
    ((seqCovMLE barS)⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace
        = ((seqCovMLE barS)⁻¹ * seqScatter barS).trace := by
          rw [seqScatter_def]
          simp only [Matrix.mul_assoc]
    _ = (((T - 1 : ℕ) : ℝ) • ((seqScatter barS)⁻¹ * seqScatter barS)).trace := by
          rw [hinv, smul_mul_assoc]
    _ = ((T - 1 : ℕ) : ℝ) * (d : ℝ) := by
          rw [Matrix.nonsing_inv_mul _ hS_unit, Matrix.trace_smul, Matrix.trace_one,
            Fintype.card_fin, smul_eq_mul]

/-- Multi-sequence pooled scatter matrix
`S = ∑ i, (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ ∈ ℝ^{d × d}`. -/
def multiSeqScatter {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : I, seqScatter (barS i)

/-- Unfolding lemma for `multiSeqScatter`. -/
theorem multiSeqScatter_def {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqScatter barS = ∑ i : I, seqScatter (barS i) := by rfl

/-- Expanded sum formula for `multiSeqScatter`. -/
theorem multiSeqScatter_eq_sum {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqScatter barS =
      ∑ i : I, seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ := by rfl

/-- Identification of `multiSeqScatter` with `matrixNormalScatter`. -/
theorem multiSeqScatter_eq_matrixNormalScatter {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqScatter barS =
      matrixNormalScatter (fun i ↦ seqInteriorMatrix (barS i))
        (fun i ↦ seqMeanMatrix (barS i)) (fun i ↦ bridgeCovMatrix (T i)) := by
  simp only [multiSeqScatter_eq_sum, matrixNormalScatter_def, seqCenteredMatrix_def]

/-- `multiSeqScatter barS` is positive semidefinite. -/
theorem posSemidef_multiSeqScatter {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    (multiSeqScatter barS).PosSemidef := by
  rw [multiSeqScatter_eq_matrixNormalScatter]
  exact posSemidef_matrixNormalScatter _ _ _ fun i ↦ posSemidef_bridgeCovMatrix (T i)

/-- Spanning characterization of positive-definite `multiSeqScatter barS` when `∀ i, 2 ≤ T i`. -/
theorem posDef_multiSeqScatter_iff {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) (hT : ∀ i, 2 ≤ T i) :
    (multiSeqScatter barS).PosDef ↔
      ∀ v : Fin d → ℝ,
        (∀ (i : I) (j : Fin (T i - 1)),
          ∑ r : Fin d, v r * seqCenteredMatrix (barS i) r j = 0) →
        v = 0 := by
  rw [multiSeqScatter_eq_matrixNormalScatter,
    posDef_matrixNormalScatter_iff _ _ _ fun i ↦ bridgeCovMatrix_posDef (hT i)]
  simp only [← seqCenteredMatrix_def]

/-- Multi-sequence covariance maximum likelihood estimator
`\widehat{Σ} = (∑ i, (T_i - 1))⁻¹ ∑ i, (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ`. -/
def multiSeqCovMLE {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (∑ i : I, ((T i - 1 : ℕ) : ℝ))⁻¹ • multiSeqScatter barS

/-- Unfolding lemma for `multiSeqCovMLE`. -/
theorem multiSeqCovMLE_def {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqCovMLE barS = (∑ i : I, ((T i - 1 : ℕ) : ℝ))⁻¹ • multiSeqScatter barS := by rfl

/-- For `∀ i, 1 ≤ T i`, `multiSeqCovMLE barS` written with real subtraction `(T i : ℝ) - 1`. -/
theorem multiSeqCovMLE_eq_of_one_le {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) (hT : ∀ i, 1 ≤ T i) :
    multiSeqCovMLE barS = (∑ i : I, ((T i : ℝ) - 1))⁻¹ • multiSeqScatter barS := by
  have hcast : (∑ i : I, ((T i - 1 : ℕ) : ℝ)) = ∑ i : I, ((T i : ℝ) - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hT i), Nat.cast_one]
  rw [multiSeqCovMLE_def, hcast]

/-- Identification of `multiSeqCovMLE` with `matrixNormalCovMLE`. -/
theorem multiSeqCovMLE_eq_matrixNormalCovMLE {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqCovMLE barS =
      matrixNormalCovMLE (fun i ↦ seqInteriorMatrix (barS i))
        (fun i ↦ seqMeanMatrix (barS i)) (fun i ↦ bridgeCovMatrix (T i)) := by
  have hN : (∑ i : I, ((T i - 1 : ℕ) : ℝ)) =
      (matrixNormalSampleSize (fun i ↦ Fin (T i - 1)) : ℝ) := by
    simp [matrixNormalSampleSize_def]
  rw [multiSeqCovMLE_def, matrixNormalCovMLE_def, hN, multiSeqScatter_eq_matrixNormalScatter]

/-- `multiSeqCovMLE barS` is positive semidefinite. -/
theorem posSemidef_multiSeqCovMLE {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) :
    (multiSeqCovMLE barS).PosSemidef := by
  rw [multiSeqCovMLE_eq_matrixNormalCovMLE]
  exact posSemidef_matrixNormalCovMLE _ _ _ fun i ↦ posSemidef_bridgeCovMatrix (T i)

/-- When `multiSeqScatter barS` is positive definite and `0 < ∑ i, (T i - 1)`,
`multiSeqCovMLE barS` is strictly positive definite. -/
theorem posDef_multiSeqCovMLE {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hS : (multiSeqScatter barS).PosDef) (hN : 0 < ∑ i : I, (T i - 1)) :
    (multiSeqCovMLE barS).PosDef := by
  have hN_real : (0 : ℝ) < ∑ i : I, ((T i - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hN
  rw [multiSeqCovMLE_def]
  exact hS.smul (inv_pos.mpr hN_real)

/-- For a single indexed sequence (`I = Fin 1`), `multiSeqScatter` reduces to `seqScatter`. -/
theorem multiSeqScatter_fin_one {T : Fin 1 → ℕ} {d : ℕ}
    (barS : ∀ i : Fin 1, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqScatter barS = seqScatter (barS 0) := by
  rw [multiSeqScatter_def, Fin.sum_univ_one]

/-- For a single indexed sequence (`I = Fin 1`), `multiSeqCovMLE` reduces to `seqCovMLE`. -/
theorem multiSeqCovMLE_fin_one {T : Fin 1 → ℕ} {d : ℕ}
    (barS : ∀ i : Fin 1, Fin (T i + 1) → Fin d → ℝ) :
    multiSeqCovMLE barS = seqCovMLE (barS 0) := by
  rw [multiSeqCovMLE_def, seqCovMLE_def, Fin.sum_univ_one, multiSeqScatter_fin_one]

/-- Negative covariance log-likelihood objective
`g(U) = ∑ i, (T_i - 1) log|U| + ∑ i, tr(U⁻¹ (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ)`. -/
def multiSeqNegLogObj {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : I, ((T i - 1 : ℕ) : ℝ)) * Real.log U.det +
    ∑ i : I, (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
      (seqCenteredMatrix (barS i))ᵀ).trace

/-- Unfolding lemma for `multiSeqNegLogObj`. -/
theorem multiSeqNegLogObj_def {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqNegLogObj barS U =
      (∑ i : I, ((T i - 1 : ℕ) : ℝ)) * Real.log U.det +
        ∑ i : I, (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
          (seqCenteredMatrix (barS i))ᵀ).trace := by rfl

/-- Identification of `multiSeqNegLogObj` with `matrixNormalNegLogObj`. -/
theorem multiSeqNegLogObj_eq_matrixNormalNegLogObj {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqNegLogObj barS U =
      matrixNormalNegLogObj (∑ i : I, ((T i - 1 : ℕ) : ℝ)) (multiSeqScatter barS) U := by
  rw [multiSeqNegLogObj_def, matrixNormalNegLogObj_def, multiSeqScatter_eq_sum,
    Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_assoc]

/-- Exact affine relation between `multiSeqLogLik barS U` and `multiSeqNegLogObj barS U`:
maximizing `multiSeqLogLik barS` is equivalent to minimizing `multiSeqNegLogObj barS`. -/
theorem multiSeqLogLik_eq_neg_half_multiSeqNegLogObj {I : Type*} [Fintype I]
    {T : I → ℕ} {d : ℕ} (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqLogLik barS U =
      -(1 / 2 : ℝ) * (multiSeqNegLogObj barS U +
        ((d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ)) * Real.log (2 * Real.pi) +
          (d : ℝ) * ∑ i : I, Real.log (bridgeCovMatrix (T i)).det)) := by
  rw [multiSeqLogLik_def, multiSeqNegLogObj_def]
  ring

/-- At a positive-definite covariance matrix `U`, the Fréchet derivative of
`multiSeqNegLogObj barS` is
`H ↦ (((∑ i, (T_i - 1)) • U⁻¹ - U⁻¹ * multiSeqScatter barS * U⁻¹) * H).trace`. -/
theorem hasFDerivAt_multiSeqNegLogObj {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) :
    HasFDerivAt (multiSeqNegLogObj barS)
      (traceMulCLM ((∑ i : I, ((T i - 1 : ℕ) : ℝ)) • U⁻¹ -
        U⁻¹ * multiSeqScatter barS * U⁻¹)) U := by
  have hfun : multiSeqNegLogObj barS =
      matrixNormalNegLogObj (∑ i : I, ((T i - 1 : ℕ) : ℝ)) (multiSeqScatter barS) :=
    funext fun W ↦ multiSeqNegLogObj_eq_matrixNormalNegLogObj barS W
  rw [hfun]
  exact hasFDerivAt_matrixNormalNegLogObj _ (multiSeqScatter barS) hU

/-- Pointwise evaluation of the Fréchet derivative of `multiSeqNegLogObj barS` at a
positive-definite matrix `U`. -/
theorem fderiv_multiSeqNegLogObj_apply {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (H : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ (multiSeqNegLogObj barS) U H =
      (((∑ i : I, ((T i - 1 : ℕ) : ℝ)) • U⁻¹ -
        U⁻¹ * multiSeqScatter barS * U⁻¹) * H).trace := by
  rw [(hasFDerivAt_multiSeqNegLogObj barS hU).fderiv]
  rfl

/-- First-order matrix stationarity of `multiSeqNegLogObj barS`: for `0 < ∑ i, (T_i - 1)` and
positive-definite `U`, `fderiv ℝ (multiSeqNegLogObj barS) U = 0` holds if and only if
`U = multiSeqCovMLE barS`. -/
theorem fderiv_multiSeqNegLogObj_eq_zero_iff {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hN : 0 < ∑ i : I, (T i - 1)) {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) :
    fderiv ℝ (multiSeqNegLogObj barS) U = 0 ↔ U = multiSeqCovMLE barS := by
  have hN_real : (0 : ℝ) < ∑ i : I, ((T i - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hN
  have hfun : multiSeqNegLogObj barS =
      matrixNormalNegLogObj (∑ i : I, ((T i - 1 : ℕ) : ℝ)) (multiSeqScatter barS) :=
    funext fun W ↦ multiSeqNegLogObj_eq_matrixNormalNegLogObj barS W
  rw [hfun, multiSeqCovMLE_def]
  exact fderiv_matrixNormalNegLogObj_eq_zero_iff hN_real (multiSeqScatter barS) hU

private lemma nonempty_of_posDef_multiSeqScatter {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    {barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ}
    (hS : (multiSeqScatter barS).PosDef) (hd : 0 < d) : Nonempty I := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hzero : multiSeqScatter barS = 0 := by
    rw [multiSeqScatter_def]
    exact Finset.sum_eq_zero fun i _ ↦ (hemp.false i).elim
  let v : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 ⟨0, hd⟩
    simp [v] at h0
  have hpos := hS.dotProduct_mulVec_pos hv_ne
  simp only [star_trivial, hzero, Matrix.zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma sampleSize_pos_of_posDef_multiSeqScatter {I : Type*} [Fintype I]
    {T : I → ℕ} {d : ℕ} {barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ}
    (hS : (multiSeqScatter barS).PosDef) (hT : ∀ i, 2 ≤ T i) (hd : 0 < d) :
    0 < matrixNormalSampleSize (fun i ↦ Fin (T i - 1)) := by
  obtain ⟨i₀⟩ := nonempty_of_posDef_multiSeqScatter hS hd
  rw [matrixNormalSampleSize_def]
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp only [Fintype.card_fin]
  have hi₀ := hT i₀
  omega

/-- **Global optimality of `multiSeqCovMLE`**: when `multiSeqScatter barS` is positive definite
and `∀ i, 2 ≤ T i`, `multiSeqCovMLE barS` globally maximizes `multiSeqLogLik barS` over
`{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`. -/
theorem isGlobalMaxOn_multiSeqLogLik {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hS : (multiSeqScatter barS).PosDef) (hT : ∀ i, 2 ≤ T i) :
    IsMaxOn (multiSeqLogLik barS) {U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}
      (multiSeqCovMLE barS) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [isMaxOn_iff]
    intro U _
    rw [Subsingleton.elim U (multiSeqCovMLE barS)]
  · have hN : 0 < matrixNormalSampleSize (fun i ↦ Fin (T i - 1)) :=
      sampleSize_pos_of_posDef_multiSeqScatter hS hT hd
    have hS' : (matrixNormalScatter (fun i ↦ seqInteriorMatrix (barS i))
        (fun i ↦ seqMeanMatrix (barS i)) (fun i ↦ bridgeCovMatrix (T i))).PosDef := by
      rwa [← multiSeqScatter_eq_matrixNormalScatter]
    have hmax := isGlobalMaxOn_matrixNormalMultiLogLik hS' hN
      fun i ↦ bridgeCovMatrix_posDef (hT i)
    rw [isMaxOn_iff]
    intro U hU
    have hmle_pd : (multiSeqCovMLE barS).PosDef := by
      rw [multiSeqCovMLE_eq_matrixNormalCovMLE]
      exact posDef_matrixNormalCovMLE hS' hN
    rw [multiSeqLogLik_eq_matrixNormalMultiLogLik barS hU hT,
      multiSeqLogLik_eq_matrixNormalMultiLogLik barS hmle_pd hT,
      multiSeqCovMLE_eq_matrixNormalCovMLE]
    exact hmax hU

/-- **Uniqueness of `multiSeqCovMLE`**: when `multiSeqScatter barS` is positive definite and
`∀ i, 2 ≤ T i`, any positive-definite maximizer of `multiSeqLogLik barS` over
`{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}` equals `multiSeqCovMLE barS`. -/
theorem eq_multiSeqCovMLE_of_isMaxOn {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hS : (multiSeqScatter barS).PosDef) (hT : ∀ i, 2 ≤ T i)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef)
    (hmax : IsMaxOn (multiSeqLogLik barS) {W : Matrix (Fin d) (Fin d) ℝ | W.PosDef} U) :
    U = multiSeqCovMLE barS := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim U (multiSeqCovMLE barS)
  · have hN : 0 < matrixNormalSampleSize (fun i ↦ Fin (T i - 1)) :=
      sampleSize_pos_of_posDef_multiSeqScatter hS hT hd
    have hS' : (matrixNormalScatter (fun i ↦ seqInteriorMatrix (barS i))
        (fun i ↦ seqMeanMatrix (barS i)) (fun i ↦ bridgeCovMatrix (T i))).PosDef := by
      rwa [← multiSeqScatter_eq_matrixNormalScatter]
    rw [multiSeqCovMLE_eq_matrixNormalCovMLE]
    refine eq_matrixNormalCovMLE_of_isMaxOn hS' hN
      (fun i ↦ bridgeCovMatrix_posDef (hT i)) hU ?_
    rw [isMaxOn_iff]
    intro W hW
    rw [← multiSeqLogLik_eq_matrixNormalMultiLogLik barS hW hT,
      ← multiSeqLogLik_eq_matrixNormalMultiLogLik barS hU hT]
    exact hmax hW

/-- Strict suboptimality of every positive-definite matrix `U ≠ multiSeqCovMLE barS`. -/
theorem multiSeqLogLik_lt_of_ne {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hS : (multiSeqScatter barS).PosDef) (hT : ∀ i, 2 ≤ T i)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hne : U ≠ multiSeqCovMLE barS) :
    multiSeqLogLik barS U < multiSeqLogLik barS (multiSeqCovMLE barS) := by
  refine lt_of_le_of_ne (isGlobalMaxOn_multiSeqLogLik barS hS hT hU) fun heq ↦ hne ?_
  exact eq_multiSeqCovMLE_of_isMaxOn barS hS hT hU fun W hW ↦
    (isGlobalMaxOn_multiSeqLogLik barS hS hT hW).trans_eq heq.symm

/-- **Global optimality of `seqCovMLE`**: when `seqScatter barS` is positive definite and `2 ≤ T`,
`seqCovMLE barS` globally maximizes `seqLogLik barS` over
`{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`. -/
theorem isGlobalMaxOn_seqLogLik {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hS : (seqScatter barS).PosDef) (hT : 2 ≤ T) :
    IsMaxOn (seqLogLik barS) {U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}
      (seqCovMLE barS) := by
  let barS₁ : ∀ _ : Fin 1, Fin (T + 1) → Fin d → ℝ := fun _ ↦ barS
  have hS₁ : (multiSeqScatter barS₁).PosDef := by
    rwa [multiSeqScatter_fin_one]
  have hmax := isGlobalMaxOn_multiSeqLogLik barS₁ hS₁ (fun _ ↦ hT)
  rw [multiSeqCovMLE_fin_one] at hmax
  rw [isMaxOn_iff]
  intro U hU
  have heq1 : seqLogLik barS U = multiSeqLogLik barS₁ U :=
    (multiSeqLogLik_fin_one barS₁ U).symm
  have heq2 : seqLogLik barS (seqCovMLE barS) = multiSeqLogLik barS₁ (seqCovMLE barS) :=
    (multiSeqLogLik_fin_one barS₁ (seqCovMLE barS)).symm
  rw [heq1, heq2]
  exact hmax hU

/-- **Uniqueness of `seqCovMLE`**: when `seqScatter barS` is positive definite and `2 ≤ T`, any
positive-definite maximizer of `seqLogLik barS` over `{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`
equals `seqCovMLE barS`. -/
theorem eq_seqCovMLE_of_isMaxOn {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hS : (seqScatter barS).PosDef) (hT : 2 ≤ T)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef)
    (hmax : IsMaxOn (seqLogLik barS) {W : Matrix (Fin d) (Fin d) ℝ | W.PosDef} U) :
    U = seqCovMLE barS := by
  let barS₁ : ∀ _ : Fin 1, Fin (T + 1) → Fin d → ℝ := fun _ ↦ barS
  have hS₁ : (multiSeqScatter barS₁).PosDef := by
    rwa [multiSeqScatter_fin_one]
  rw [← multiSeqCovMLE_fin_one barS₁]
  refine eq_multiSeqCovMLE_of_isMaxOn barS₁ hS₁ (fun _ ↦ hT) hU ?_
  rw [isMaxOn_iff]
  intro W hW
  rw [multiSeqLogLik_fin_one, multiSeqLogLik_fin_one]
  exact hmax hW

/-- Strict suboptimality of every positive-definite matrix `U ≠ seqCovMLE barS`. -/
theorem seqLogLik_lt_of_ne {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hS : (seqScatter barS).PosDef) (hT : 2 ≤ T)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hne : U ≠ seqCovMLE barS) :
    seqLogLik barS U < seqLogLik barS (seqCovMLE barS) := by
  refine lt_of_le_of_ne (isGlobalMaxOn_seqLogLik barS hS hT hU) fun heq ↦ hne ?_
  exact eq_seqCovMLE_of_isMaxOn barS hS hT hU fun W hW ↦
    (isGlobalMaxOn_seqLogLik barS hS hT hW).trans_eq heq.symm

/-- **Unboundedness of `multiSeqLogLik` on singular scatter matrices**: when `0 < ∑ i, (T_i - 1)`
and `¬ (multiSeqScatter barS).PosDef`, `multiSeqLogLik barS` is unbounded above on
`{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`. -/
theorem not_bddAbove_multiSeqLogLik_of_not_posDef {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hN : 0 < ∑ i : I, (T i - 1)) (hS : ¬ (multiSeqScatter barS).PosDef) (B : ℝ) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, U.PosDef ∧ B < multiSeqLogLik barS U := by
  have hN_real : (0 : ℝ) < ∑ i : I, ((T i - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hN
  let C : ℝ := (d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ)) * Real.log (2 * Real.pi) +
    (d : ℝ) * ∑ i : I, Real.log (bridgeCovMatrix (T i)).det
  obtain ⟨U, hU, hgt⟩ := not_bddAbove_neg_matrixNormalNegLogObj_of_not_posDef
    hN_real (posSemidef_multiSeqScatter barS) hS (2 * B + C)
  refine ⟨U, hU, ?_⟩
  rw [multiSeqLogLik_eq_neg_half_multiSeqNegLogObj, multiSeqNegLogObj_eq_matrixNormalNegLogObj]
  change B < -(1 / 2 : ℝ) * (matrixNormalNegLogObj
    (∑ i : I, ((T i - 1 : ℕ) : ℝ)) (multiSeqScatter barS) U + C)
  linarith

/-- When `0 < ∑ i, (T_i - 1)` and `¬ (multiSeqScatter barS).PosDef`, `multiSeqCovMLE barS` does
not maximize `multiSeqLogLik barS` over `{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`. -/
theorem not_isMaxOn_multiSeqLogLik_of_not_posDef {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (hN : 0 < ∑ i : I, (T i - 1)) (hS : ¬ (multiSeqScatter barS).PosDef) :
    ¬ IsMaxOn (multiSeqLogLik barS) {U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}
        (multiSeqCovMLE barS) := by
  intro hmax
  obtain ⟨U, hU, hgt⟩ := not_bddAbove_multiSeqLogLik_of_not_posDef barS hN hS
    (multiSeqLogLik barS (multiSeqCovMLE barS))
  exact lt_irrefl _ (hgt.trans_le (hmax hU))

/-- **Unboundedness of `seqLogLik` on singular scatter matrices**: when `2 ≤ T` and
`¬ (seqScatter barS).PosDef`, `seqLogLik barS` is unbounded above on
`{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`. -/
theorem not_bddAbove_seqLogLik_of_not_posDef {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hT : 2 ≤ T) (hS : ¬ (seqScatter barS).PosDef) (B : ℝ) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, U.PosDef ∧ B < seqLogLik barS U := by
  let barS₁ : ∀ _ : Fin 1, Fin (T + 1) → Fin d → ℝ := fun _ ↦ barS
  have hN : 0 < ∑ _ : Fin 1, (T - 1) := by
    rw [Fin.sum_univ_one]
    omega
  have hS₁ : ¬ (multiSeqScatter barS₁).PosDef := by
    rwa [multiSeqScatter_fin_one]
  obtain ⟨U, hU, hgt⟩ := not_bddAbove_multiSeqLogLik_of_not_posDef barS₁ hN hS₁ B
  refine ⟨U, hU, ?_⟩
  rwa [← multiSeqLogLik_fin_one barS₁ U]

/-- When `2 ≤ T` and `¬ (seqScatter barS).PosDef`, `seqCovMLE barS` does not maximize
`seqLogLik barS` over `{U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}`. -/
theorem not_isMaxOn_seqLogLik_of_not_posDef {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (hT : 2 ≤ T) (hS : ¬ (seqScatter barS).PosDef) :
    ¬ IsMaxOn (seqLogLik barS) {U : Matrix (Fin d) (Fin d) ℝ | U.PosDef}
        (seqCovMLE barS) := by
  intro hmax
  obtain ⟨U, hU, hgt⟩ :=
    not_bddAbove_seqLogLik_of_not_posDef barS hT hS (seqLogLik barS (seqCovMLE barS))
  exact lt_irrefl _ (hgt.trans_le (hmax hU))

end ScatterAndMLE

/-! ### 2. Singular-Scatter Counterexample and Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma seqCenteredMatrix_two {d : ℕ} (barS : Fin (2 + 1) → Fin d → ℝ) (r : Fin d) :
    seqCenteredMatrix barS r ⟨0, by decide⟩ =
      barS 1 r - (barS 0 r + (1 / 2 : ℝ) * (barS 2 r - barS 0 r)) := by
  simp [seqCenteredMatrix_apply, seqInteriorMatrix_apply, seqMeanMatrix_apply,
    seqMeanAt_apply]

/-- Counterexample showing that without positive definiteness of the scatter matrix, the sample
covariance formula fails to produce a positive-definite maximizer even on a non-degenerate `Fin 1`
trajectory of length `3` in `ℝ²` (`T_0 = 2`, `d = 2`, non-collinear points `![0, 0]`, `![2, 0]`,
`![0, 2]`): `(seqScatter (barS 0)).det = 0`, `¬ (seqCovMLE (barS 0)).PosDef`, `seqCovMLE (barS 0)`
does not maximize `seqLogLik (barS 0)` over `{Σ | Σ.PosDef}`, and `seqLogLik (barS 0)` is
unbounded above on `{Σ : Matrix (Fin 2) (Fin 2) ℝ | Σ.PosDef}`. -/
theorem erratum_thm2_missing_posDef_counterexample :
    ∃ (T : Fin 1 → ℕ) (barS : ∀ i : Fin 1, Fin (T i + 1) → Fin 2 → ℝ),
      2 ≤ T 0 ∧
      1 ≤ (2 : ℕ) ∧
      barS 0 0 = ![0, 0] ∧
      barS 0 1 = ![2, 0] ∧
      barS 0 2 = ![0, 2] ∧
      seqCenteredMatrix (barS 0) ≠ 0 ∧
      seqScatter (barS 0) ≠ 0 ∧
      (seqScatter (barS 0)).PosSemidef ∧
      (seqScatter (barS 0)).det = 0 ∧
      ¬ (seqScatter (barS 0)).PosDef ∧
      ¬ (seqCovMLE (barS 0)).PosDef ∧
      ¬ (multiSeqCovMLE barS).PosDef ∧
      ¬ IsMaxOn (seqLogLik (barS 0)) {U : Matrix (Fin 2) (Fin 2) ℝ | U.PosDef}
          (seqCovMLE (barS 0)) ∧
      ¬ IsMaxOn (multiSeqLogLik barS) {U : Matrix (Fin 2) (Fin 2) ℝ | U.PosDef}
          (multiSeqCovMLE barS) ∧
      (∀ B : ℝ, ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U.PosDef ∧ B < seqLogLik (barS 0) U) ∧
      (∀ B : ℝ, ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U.PosDef ∧ B < multiSeqLogLik barS U) := by
  let barS₀ : Fin (2 + 1) → Fin 2 → ℝ := fun t ↦
    if t.1 = 0 then ![0, 0] else if t.1 = 1 then ![2, 0] else ![0, 2]
  let T : Fin 1 → ℕ := fun _ ↦ 2
  let barS : ∀ i : Fin 1, Fin (T i + 1) → Fin 2 → ℝ := fun _ ↦ barS₀
  have hb0 : barS₀ 0 = ![0, 0] := by simp [barS₀]
  have hb1 : barS₀ 1 = ![2, 0] := by simp [barS₀]
  have hb2 : barS₀ 2 = ![0, 2] := by simp [barS₀]
  have hcent0 : seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ = 2 := by
    rw [seqCenteredMatrix_two]
    simp [hb0, hb1, hb2]
  have hcent1 : seqCenteredMatrix barS₀ 1 ⟨0, by decide⟩ = -1 := by
    rw [seqCenteredMatrix_two]
    simp [hb0, hb1, hb2]
  have hcent_ne : seqCenteredMatrix barS₀ ≠ 0 := by
    intro h0
    have hval : seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ = 0 :=
      congrFun (congrFun h0 0) ⟨0, by decide⟩
    rw [hcent0] at hval
    norm_num at hval
  have hS_ne : seqScatter barS₀ ≠ 0 := by
    intro h0
    have h00 : seqScatter barS₀ 0 0 = 0 := congrFun (congrFun h0 0) 0
    rw [seqScatter_eq_mul_bridgePrecisionMatrix barS₀ (by decide : 2 ≤ 2),
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply] at h00
    have hp00 : bridgePrecisionMatrix 2 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 := by
      simp [bridgePrecisionMatrix_apply]
    change (seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ *
        bridgePrecisionMatrix 2 ⟨0, by decide⟩ ⟨0, by decide⟩) *
      seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ = 0 at h00
    rw [hcent0, hp00] at h00
    norm_num at h00
  have hS_psd : (seqScatter barS₀).PosSemidef := posSemidef_seqScatter barS₀
  have hS_not_pd : ¬ (seqScatter barS₀).PosDef := by
    rw [posDef_seqScatter_iff barS₀ (by decide : 2 ≤ 2)]
    intro hspan
    have hv := hspan ![1, 2] fun j ↦ by
      fin_cases j
      rw [Fin.sum_univ_two]
      change (1 : ℝ) * seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ +
        (2 : ℝ) * seqCenteredMatrix barS₀ 1 ⟨0, by decide⟩ = 0
      rw [hcent0, hcent1]
      ring
    have hv0 := congrFun hv 0
    norm_num at hv0
  have hS_det : (seqScatter barS₀).det = 0 := by
    by_contra hne
    exact hS_not_pd (hS_psd.posDef_iff_det_ne_zero.mpr hne)
  have hmle_eq : seqCovMLE barS₀ = seqScatter barS₀ := by
    simp [seqCovMLE_def]
  have hmle_not_pd : ¬ (seqCovMLE barS₀).PosDef := by
    rwa [hmle_eq]
  have hmulti_mle_not_pd : ¬ (multiSeqCovMLE barS).PosDef := by
    rwa [multiSeqCovMLE_fin_one]
  have hN : 0 < ∑ i : Fin 1, (T i - 1) := by
    rw [Fin.sum_univ_one]
    simp [T]
  have hS_multi_not_pd : ¬ (multiSeqScatter barS).PosDef := by
    rwa [multiSeqScatter_fin_one]
  refine ⟨T, barS, by decide, by decide, hb0, hb1, hb2, hcent_ne, hS_ne, hS_psd,
    hS_det, hS_not_pd, hmle_not_pd, hmulti_mle_not_pd,
    not_isMaxOn_seqLogLik_of_not_posDef barS₀ (by decide) hS_not_pd,
    not_isMaxOn_multiSeqLogLik_of_not_posDef barS hN hS_multi_not_pd,
    not_bddAbove_seqLogLik_of_not_posDef barS₀ (by decide) hS_not_pd,
    not_bddAbove_multiSeqLogLik_of_not_posDef barS hN hS_multi_not_pd⟩

/-- **Concrete `Fin 2` non-vacuity witness**: two discrete Brownian bridge trajectories of length
`3` in `ℝ²` (`T = fun _ : Fin 2 ↦ 2`, `d = 2`) with orthogonal centered residuals `![1, 0]` and
`![0, 1]` yield positive-definite pooled scatter `multiSeqScatter barS` and covariance MLE
`multiSeqCovMLE barS`, satisfy Fréchet stationarity
`fderiv ℝ (multiSeqNegLogObj barS) (multiSeqCovMLE barS) = 0`, and uniquely maximize
`multiSeqLogLik barS` over `{Σ : Matrix (Fin 2) (Fin 2) ℝ | Σ.PosDef}`. -/
theorem exists_fin2_multiSeqCovMLE_witness :
    ∃ (T : Fin 2 → ℕ) (barS : ∀ i : Fin 2, Fin (T i + 1) → Fin 2 → ℝ),
      (∀ i, 2 ≤ T i) ∧
      0 < ∑ i : Fin 2, (T i - 1) ∧
      (multiSeqScatter barS).PosDef ∧
      (multiSeqCovMLE barS).PosDef ∧
      fderiv ℝ (multiSeqNegLogObj barS) (multiSeqCovMLE barS) = 0 ∧
      IsMaxOn (multiSeqLogLik barS) {U : Matrix (Fin 2) (Fin 2) ℝ | U.PosDef}
        (multiSeqCovMLE barS) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℝ, U.PosDef →
        IsMaxOn (multiSeqLogLik barS) {W : Matrix (Fin 2) (Fin 2) ℝ | W.PosDef} U →
        U = multiSeqCovMLE barS) := by
  let barS₀ : Fin (2 + 1) → Fin 2 → ℝ := fun t ↦ if t.1 = 1 then ![1, 0] else ![0, 0]
  let barS₁ : Fin (2 + 1) → Fin 2 → ℝ := fun t ↦ if t.1 = 1 then ![0, 1] else ![0, 0]
  let T : Fin 2 → ℕ := fun _ ↦ 2
  let barS : ∀ i : Fin 2, Fin (T i + 1) → Fin 2 → ℝ := fun i ↦ if i = 0 then barS₀ else barS₁
  have hb00 : barS₀ 0 = ![0, 0] := by simp [barS₀]
  have hb01 : barS₀ 1 = ![1, 0] := by simp [barS₀]
  have hb02 : barS₀ 2 = ![0, 0] := by simp [barS₀]
  have hb10 : barS₁ 0 = ![0, 0] := by simp [barS₁]
  have hb11 : barS₁ 1 = ![0, 1] := by simp [barS₁]
  have hb12 : barS₁ 2 = ![0, 0] := by simp [barS₁]
  have hT : ∀ i : Fin 2, 2 ≤ T i := fun _ ↦ le_refl 2
  have hN : 0 < ∑ i : Fin 2, (T i - 1) := by
    rw [Fin.sum_univ_two]
    simp [T]
  have hS : (multiSeqScatter barS).PosDef := by
    rw [posDef_multiSeqScatter_iff barS hT]
    intro v hv
    ext r
    fin_cases r
    · have h0 := hv 0 ⟨0, by decide⟩
      rw [Fin.sum_univ_two] at h0
      have hc00 : seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ = 1 := by
        rw [seqCenteredMatrix_two]; simp [hb00, hb01, hb02]
      have hc01 : seqCenteredMatrix barS₀ 1 ⟨0, by decide⟩ = 0 := by
        rw [seqCenteredMatrix_two]; simp [hb00, hb01, hb02]
      change v 0 * seqCenteredMatrix barS₀ 0 ⟨0, by decide⟩ +
        v 1 * seqCenteredMatrix barS₀ 1 ⟨0, by decide⟩ = 0 at h0
      rw [hc00, hc01, mul_one, mul_zero, add_zero] at h0
      exact h0
    · have h1 := hv 1 ⟨0, by decide⟩
      rw [Fin.sum_univ_two] at h1
      have hc10 : seqCenteredMatrix barS₁ 0 ⟨0, by decide⟩ = 0 := by
        rw [seqCenteredMatrix_two]; simp [hb10, hb11, hb12]
      have hc11 : seqCenteredMatrix barS₁ 1 ⟨0, by decide⟩ = 1 := by
        rw [seqCenteredMatrix_two]; simp [hb10, hb11, hb12]
      change v 0 * seqCenteredMatrix barS₁ 0 ⟨0, by decide⟩ +
        v 1 * seqCenteredMatrix barS₁ 1 ⟨0, by decide⟩ = 0 at h1
      rw [hc10, hc11, mul_zero, mul_one, zero_add] at h1
      exact h1
  have hmle_pd : (multiSeqCovMLE barS).PosDef := posDef_multiSeqCovMLE barS hS hN
  have hfderiv : fderiv ℝ (multiSeqNegLogObj barS) (multiSeqCovMLE barS) = 0 :=
    (fderiv_multiSeqNegLogObj_eq_zero_iff barS hN hmle_pd).mpr rfl
  exact ⟨T, barS, hT, hN, hS, hmle_pd, hfderiv,
    isGlobalMaxOn_multiSeqLogLik barS hS hT,
    fun U hU hmax ↦ eq_multiSeqCovMLE_of_isMaxOn barS hS hT hU hmax⟩

end CounterexampleAndWitness

end Papers.arxiv_2405_17764

end
