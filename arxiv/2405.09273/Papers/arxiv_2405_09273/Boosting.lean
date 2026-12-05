module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, João Vitor Pamplona,
   "Fair Generalized Linear Mixed Models", arXiv:2405.09273 (v1),
   https://arxiv.org/abs/2405.09273. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GeneralizedLinear.LogisticLink
public import PaperLib.Statistics.GeneralizedLinear.PosteriorCurvature
public import Papers.arxiv_2405_09273.Defs
public import Papers.arxiv_2405_09273.Metrics
public import Papers.arxiv_2405_09273.Objectives

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Componentwise PQL Boosting, Posterior Curvature, and Algorithm 1 for Fair GLMMs

Penalized quasi-likelihood (PQL) working weights, canonical logistic link weight cancellation,
componentwise pseudo-Fisher matrices `FP_r`, fairness-penalized final Hessians `\mathcal{FH}_r`
and score vectors `\mathcal{FS}_r`, BIC model selection with hat-matrix trace invariance,
block pseudo-Fisher posterior curvatures `V_i`, empirical-Bayes variance-component updates
`Q^{(l)}`, and single-step updates of Algorithm 1 for Jan Pablo Burgard and João Vitor Pamplona,
*Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`).

## Main declarations

- **Linear predictor and PQL weight cancellation**: `StratifiedSample.linearPredictor`,
  `StratifiedSample.linearPredictor_eq_fullDesignMatrix_mulVec`, `StratifiedSample.pqlWeight`,
  `StratifiedSample.pqlWeight_eq_logitDerivDiag`, `StratifiedSample.pqlWeight_eq_logitCovDiag`,
  `StratifiedSample.pqlWeight_posDef`.
- **Componentwise penalty, pseudo-Fisher, final Hessian, and final score**: `compPenaltyMatrix`,
  `compPenaltyMatrix_posSemidef`, `StratifiedSample.compPseudoFisher`,
  `StratifiedSample.compFinalHessian`, `StratifiedSample.compFinalHessian_posDef`,
  `StratifiedSample.compFinalHessian_posDef_of_compDesignMatrix_inj`,
  `StratifiedSample.isUnit_compFinalHessian`, `StratifiedSample.compScore`,
  `StratifiedSample.compScore_eq`, `StratifiedSample.compFinalScore`,
  `StratifiedSample.compFinalScore_eq`.
- **BIC direction selection and hat-matrix trace invariance**: `StratifiedSample.quasiLogLik`,
  `fairGLMMBIC`, `exists_min_fairGLMMBIC`, `transformedHatMatrix`,
  `trace_transformedHatMatrix_eq`, `one_sub_boostingHatMatrix_succ`.
- **Full pseudo-Fisher blocks, posterior curvature, and variance-component update**:
  `StratifiedSample.clusterRandomPrecision`, `StratifiedSample.clusterCrossInfo`,
  `StratifiedSample.marginalFixedFisher`, `StratifiedSample.posteriorCurvatureScalar`,
  `StratifiedSample.posteriorCurvatureScalar_eq_inv_block`,
  `StratifiedSample.varianceComponentUpdate`, `StratifiedSample.varianceComponentUpdate_pos`.
- **Algorithm 1 step update and non-degenerate witnesses**: `StratifiedSample.compNewtonStep`,
  `StratifiedSample.applyCompUpdate`, `StratifiedSample.applyCompUpdate_linearPredictor_eq`,
  `sampleTwoStrata_compFinalHessian_posDef`, `sampleTwoStrata_varianceComponentUpdate_pos`.

## Source correspondence

Anchored to `arXiv:2405.09273v1`:
- `chapter1.tex` (Section 2.4, `\label{FP}`–`\label{ALGO1}`): `compPenaltyMatrix`,
  `compPseudoFisher`, `compFinalHessian`, `pqlWeight`, `compScore`, `compFinalScore`,
  `quasiLogLik`, `fairGLMMBIC`, `exists_min_fairGLMMBIC`, `transformedHatMatrix`,
  `trace_transformedHatMatrix_eq`, `one_sub_boostingHatMatrix_succ`, `clusterRandomPrecision`,
  `clusterCrossInfo`, `marginalFixedFisher`, `posteriorCurvatureScalar`,
  `posteriorCurvatureScalar_eq_inv_block`, `varianceComponentUpdate`,
  `varianceComponentUpdate_pos`, `compNewtonStep`, `applyCompUpdate`.

## Formalization notes

- In `chapter1.tex` (Section 2.4, display for `\Omega(\mu_r^{(l)})`), the Bernoulli cross-entropy
  term is printed as `(1 - y_{ij})(1 - \log(\mu_{ij}))` instead of
  `(1 - y_{ij})\log(1 - \mu_{ij})`; `StratifiedSample.quasiLogLik` uses the standard Bernoulli
  quasi-log-likelihood.
- In `chapter1.tex` (Section 2.4, display for `\tilde{H}_r^{(l)}`), the fairness penalty inside
  the inverse is printed as `\rho \|a^\top \delta_r^{(l)}\|^2_2` instead of the rank-one matrix
  `\rho a_r^\top a_r` of `\mathcal{FH}_r`.
- Real division and logarithm in `fairGLMMBIC` and `varianceComponentUpdate` are totalized cleanly
  when `n = 0`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_09273

namespace ProbabilityTheory
export PaperLib.Statistics.GeneralizedLinear (
  logisticLink logisticLink_eq_sigmoid
  logitDerivDiag logitCovDiag logitDerivDiag_eq_logitCovDiag isUnit_logitDerivDiag
  pqlWeightMatrix pqlWeightMatrix_apply pqlWeightMatrix_eq_logitDerivDiag pqlWeightMatrix_posDef
  pqlPseudoFisher fairPqlHessian fairPqlHessian_def fairPqlHessian_posDef_of_injective
  vecMulVec_posSemidef pqlScore pqlScore_eq_of_eq_diag
  hatMatrix one_sub_hatMatrix_succ
  fullMixedPseudoFisher fixedEffectsSchur fixedEffectsSchur_finOne_eq
  posteriorCurvature_eq_inv_block
  scalarSchurComplement scalarSchurComplement_apply
  scalarPosteriorCurvature scalarPosteriorCurvature_eq_posteriorCurvature
  scalarVarianceUpdate scalarVarianceUpdate_pos)
end ProbabilityTheory

/-! ### 1. Linear Predictor and PQL Weight Cancellation -/

section LinearPredictorAndWeights

/-- Mixed linear predictor `\eta_{ij} = \beta_0 + \langle x^{ij}, \beta \rangle + b_i`. -/
noncomputable def StratifiedSample.linearPredictor {n p : ℕ} (S : StratifiedSample n p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ :=
  fun q ↦ β₀ + inner ℝ (S.fixedCovariates q.1 q.2) β + b q.1

/-- Definitional expansion of `StratifiedSample.linearPredictor`. -/
theorem StratifiedSample.linearPredictor_def {n p : ℕ} (S : StratifiedSample n p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    S.linearPredictor β₀ β b =
      fun q ↦ β₀ + inner ℝ (S.fixedCovariates q.1 q.2) β + b q.1 := rfl

@[simp, grind =]
theorem StratifiedSample.linearPredictor_apply {n p : ℕ} (S : StratifiedSample n p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n))
    (q : Σ i : Fin n, Fin (S.clusterSize i)) :
    S.linearPredictor β₀ β b q = β₀ + inner ℝ (S.fixedCovariates q.1 q.2) β + b q.1 := rfl

/-- `S.linearPredictor β₀ β b` equals `S.fullDesignMatrix *ᵥ packCombinedParam β₀ β b`. -/
theorem StratifiedSample.linearPredictor_eq_fullDesignMatrix_mulVec {n p : ℕ}
    (S : StratifiedSample n p) (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    S.linearPredictor β₀ β b =
      S.fullDesignMatrix *ᵥ WithLp.ofLp (packCombinedParam β₀ β b) := by
  ext q
  rw [linearPredictor_apply, fullDesignMatrix_mulVec]

/-- Canonical logistic PQL working weight matrix `W(\eta) = D(\eta) \Sigma(\eta)^{-1} D(\eta)^\top`
indexed by stratified observations `(i, j)`. -/
noncomputable def StratifiedSample.pqlWeight {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Σ i : Fin n, Fin (S.clusterSize i)) ℝ :=
  ProbabilityTheory.pqlWeightMatrix η

@[simp, grind =]
theorem StratifiedSample.pqlWeight_apply {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ)
    (q₁ q₂ : Σ i : Fin n, Fin (S.clusterSize i)) :
    S.pqlWeight η q₁ q₂ =
      if q₁ = q₂ then Real.sigmoid (η q₁) * (1 - Real.sigmoid (η q₁)) else 0 :=
  ProbabilityTheory.pqlWeightMatrix_apply η q₁ q₂

/-- Canonical-link PQL weight cancellation `S.pqlWeight η = logitDerivDiag η`
(`D(\eta) = \Sigma(\eta)`). -/
theorem StratifiedSample.pqlWeight_eq_logitDerivDiag {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) :
    S.pqlWeight η = ProbabilityTheory.logitDerivDiag η :=
  ProbabilityTheory.pqlWeightMatrix_eq_logitDerivDiag η

/-- Canonical-link PQL weight identity `S.pqlWeight η = logitCovDiag η`. -/
theorem StratifiedSample.pqlWeight_eq_logitCovDiag {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) :
    S.pqlWeight η = ProbabilityTheory.logitCovDiag η := by
  rw [pqlWeight_eq_logitDerivDiag, ProbabilityTheory.logitDerivDiag_eq_logitCovDiag]

/-- When `0 < S.totalSize`, `S.pqlWeight η` is positive definite for every linear predictor `η`. -/
theorem StratifiedSample.pqlWeight_posDef {n p : ℕ} (S : StratifiedSample n p)
    (hN : 0 < S.totalSize) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) :
    (S.pqlWeight η).PosDef := by
  have : Nonempty (Σ i : Fin n, Fin (S.clusterSize i)) := ⟨S.obsEquiv.symm ⟨0, hN⟩⟩
  exact ProbabilityTheory.pqlWeightMatrix_posDef η

end LinearPredictorAndWeights

/-! ### 2. Componentwise Penalty, Pseudo-Fisher, Final Hessian, and Final Score -/

section ComponentwisePQL

/-- Componentwise random-effect ridge penalty matrix
`K = \mathrm{diag}(0, 0, Q^{-1}, \dots, Q^{-1}) \in \mathbb{R}^{(2+n) \times (2+n)}`. -/
noncomputable def compPenaltyMatrix (n : ℕ) (Q : ℝ) : Matrix (Fin (2 + n)) (Fin (2 + n)) ℝ :=
  Matrix.diagonal fun k ↦ if k.val < 2 then 0 else Q⁻¹

/-- Definitional expansion of `compPenaltyMatrix`. -/
theorem compPenaltyMatrix_def (n : ℕ) (Q : ℝ) :
    compPenaltyMatrix n Q = Matrix.diagonal fun k ↦ if k.val < 2 then 0 else Q⁻¹ := rfl

@[simp, grind =]
theorem compPenaltyMatrix_apply (n : ℕ) (Q : ℝ) (j k : Fin (2 + n)) :
    compPenaltyMatrix n Q j k = if j = k then (if j.val < 2 then 0 else Q⁻¹) else 0 := by
  rw [compPenaltyMatrix_def, Matrix.diagonal_apply]

/-- When `0 ≤ Q`, `compPenaltyMatrix n Q` is positive semidefinite. -/
theorem compPenaltyMatrix_posSemidef (n : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    (compPenaltyMatrix n Q).PosSemidef := by
  rw [compPenaltyMatrix_def]
  refine Matrix.PosSemidef.diagonal fun k ↦ ?_
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr hQ

/-- Componentwise PQL pseudo-Fisher information matrix `FP_r = A_r^\top W(\eta) A_r + K`. -/
noncomputable def StratifiedSample.compPseudoFisher {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q : ℝ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℝ :=
  ProbabilityTheory.pqlPseudoFisher (S.compFullDesignMatrix r) (S.pqlWeight η)
    (compPenaltyMatrix n Q)

/-- Componentwise fairness-penalized final Hessian
`\mathcal{FH}_r = A_r^\top W(\eta) A_r + K + \rho a_r a_r^\top`. -/
noncomputable def StratifiedSample.compFinalHessian {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q ρ : ℝ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℝ :=
  ProbabilityTheory.fairPqlHessian (S.compFullDesignMatrix r) (S.pqlWeight η)
    (compPenaltyMatrix n Q) ρ (WithLp.ofLp (compFairnessPenaltyVec S r))

/-- When `0 < S.totalSize`, `0 ≤ Q`, `0 ≤ ρ`, and `(S.compFullDesignMatrix r).mulVec` is
injective, `S.compFinalHessian r η Q ρ` is positive definite. -/
theorem StratifiedSample.compFinalHessian_posDef {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) {Q ρ : ℝ}
    (hN : 0 < S.totalSize) (hQ : 0 ≤ Q) (hρ : 0 ≤ ρ)
    (hA : Function.Injective (S.compFullDesignMatrix r).mulVec) :
    (S.compFinalHessian r η Q ρ).PosDef :=
  ProbabilityTheory.fairPqlHessian_posDef_of_injective
    (S.pqlWeight_posDef hN η) (compPenaltyMatrix_posSemidef n hQ) hA hρ _

/-- Invertibility (`IsUnit`) of `S.compFinalHessian r η Q ρ` when `0 < S.totalSize`, `0 ≤ Q`,
`0 ≤ ρ`, and `(S.compFullDesignMatrix r).mulVec` is injective. -/
theorem StratifiedSample.isUnit_compFinalHessian {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) {Q ρ : ℝ}
    (hN : 0 < S.totalSize) (hQ : 0 ≤ Q) (hρ : 0 ≤ ρ)
    (hA : Function.Injective (S.compFullDesignMatrix r).mulVec) :
    IsUnit (S.compFinalHessian r η Q ρ) :=
  (S.compFinalHessian_posDef r η hN hQ hρ hA).isUnit

/-- Positive definiteness of `S.compFinalHessian r η Q ρ` when `0 < S.totalSize`, `0 < Q`, `0 ≤ ρ`,
and the 2-column fixed-effects design matrix `(S.compDesignMatrix r).mulVec` is injective. -/
theorem StratifiedSample.compFinalHessian_posDef_of_compDesignMatrix_inj {n p : ℕ}
    (S : StratifiedSample n p) (r : Fin p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) {Q ρ : ℝ}
    (hN : 0 < S.totalSize) (hQ : 0 < Q) (hρ : 0 ≤ ρ)
    (hX : Function.Injective (S.compDesignMatrix r).mulVec) :
    (S.compFinalHessian r η Q ρ).PosDef := by
  have hW : (S.pqlWeight η).PosDef := S.pqlWeight_posDef hN η
  have hK : (compPenaltyMatrix n Q).PosSemidef := compPenaltyMatrix_posSemidef n hQ.le
  have hR : (ρ • Matrix.vecMulVec (WithLp.ofLp (compFairnessPenaltyVec S r))
      (WithLp.ofLp (compFairnessPenaltyVec S r))).PosSemidef :=
    (ProbabilityTheory.vecMulVec_posSemidef _).smul hρ
  have hAWA : ((S.compFullDesignMatrix r)ᵀ * S.pqlWeight η *
      S.compFullDesignMatrix r).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.posSemidef.conjTranspose_mul_mul_same (S.compFullDesignMatrix r)
  have hSymm : (S.compFinalHessian r η Q ρ).IsHermitian :=
    ((hAWA.add hK).add hR).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun v hv ↦ ?_
  have hq1 :
      v ⬝ᵥ (((S.compFullDesignMatrix r)ᵀ * S.pqlWeight η *
          S.compFullDesignMatrix r) *ᵥ v) =
        (S.compFullDesignMatrix r *ᵥ v) ⬝ᵥ
          (S.pqlWeight η *ᵥ (S.compFullDesignMatrix r *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hq3 :
      v ⬝ᵥ ((ρ • Matrix.vecMulVec (WithLp.ofLp (compFairnessPenaltyVec S r))
          (WithLp.ofLp (compFairnessPenaltyVec S r))) *ᵥ v) =
        ρ * (dotProduct (WithLp.ofLp (compFairnessPenaltyVec S r)) v) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hv_quad :
      star v ⬝ᵥ (S.compFinalHessian r η Q ρ *ᵥ v) =
        star (S.compFullDesignMatrix r *ᵥ v) ⬝ᵥ
            (S.pqlWeight η *ᵥ (S.compFullDesignMatrix r *ᵥ v)) +
          star v ⬝ᵥ (compPenaltyMatrix n Q *ᵥ v) +
          ρ * (dotProduct (WithLp.ofLp (compFairnessPenaltyVec S r)) v) ^ 2 := by
    simp only [star_trivial, StratifiedSample.compFinalHessian,
      ProbabilityTheory.fairPqlHessian_def, Matrix.add_mulVec, dotProduct_add, hq1, hq3]
  have h1 : 0 ≤ star (S.compFullDesignMatrix r *ᵥ v) ⬝ᵥ
      (S.pqlWeight η *ᵥ (S.compFullDesignMatrix r *ᵥ v)) :=
    hW.posSemidef.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ star v ⬝ᵥ (compPenaltyMatrix n Q *ᵥ v) := hK.dotProduct_mulVec_nonneg v
  have h3 : 0 ≤ ρ * (dotProduct (WithLp.ofLp (compFairnessPenaltyVec S r)) v) ^ 2 := by
    positivity
  rw [hv_quad]
  by_contra! hle
  have h1_zero : star (S.compFullDesignMatrix r *ᵥ v) ⬝ᵥ
      (S.pqlWeight η *ᵥ (S.compFullDesignMatrix r *ᵥ v)) = 0 := by linarith
  have h2_zero : star v ⬝ᵥ (compPenaltyMatrix n Q *ᵥ v) = 0 := by linarith
  have hAv : S.compFullDesignMatrix r *ᵥ v = 0 := by
    by_contra hne
    linarith [hW.dotProduct_mulVec_pos hne]
  have hv_re : ∀ i : Fin n, v (Fin.natAdd 2 i) = 0 := by
    have hsum :
        star v ⬝ᵥ (compPenaltyMatrix n Q *ᵥ v) =
          Q⁻¹ * ∑ i : Fin n, (v (Fin.natAdd 2 i)) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, compPenaltyMatrix_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Fin.sum_univ_add, Fin.sum_univ_two, Finset.mul_sum]
      simp only [Fin.val_castAdd, Fin.isValue, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, mul_zero,
        Fin.val_one, Nat.one_lt_ofNat, add_zero, Fin.val_natAdd,
        show ∀ i : Fin n, ¬(2 + i.val < 2) from fun _ ↦ by omega, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum] at h2_zero
    have hsq_sum : ∑ i : Fin n, (v (Fin.natAdd 2 i)) ^ 2 = 0 :=
      (mul_eq_zero.mp h2_zero).resolve_left (inv_pos.mpr hQ).ne'
    intro i
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsq_sum i (Finset.mem_univ i))
  let u : Fin 2 → ℝ := ![v ⟨0, by omega⟩, v ⟨1, by omega⟩]
  have hXu : S.compDesignMatrix r *ᵥ u = 0 := by
    ext row
    have hrow := congrFun hAv row
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two] at hrow
    have htail : (∑ i : Fin n,
        S.compFullDesignMatrix r row (Fin.natAdd 2 i) * v (Fin.natAdd 2 i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hv_re i, mul_zero]
    rw [htail, add_zero, StratifiedSample.compFullDesignMatrix_apply,
      StratifiedSample.compFullDesignMatrix_apply] at hrow
    simp only [Fin.val_castAdd, Fin.isValue, Fin.val_zero, ↓reduceDIte, one_mul, Fin.val_one,
      one_ne_zero] at hrow
    have hc0 : Fin.castAdd n (0 : Fin 2) = ⟨0, by omega⟩ := rfl
    have hc1 : Fin.castAdd n (1 : Fin 2) = ⟨1, by omega⟩ := rfl
    rw [hc0, hc1] at hrow
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
    simpa [u, StratifiedSample.compDesignMatrix_apply] using hrow
  have hu_zero : u = 0 := hX (hXu.trans (Matrix.mulVec_zero _).symm)
  apply hv
  ext k
  by_cases h0 : k.val = 0
  · exact (congrArg v (Fin.ext h0)).trans (congrFun hu_zero 0)
  · by_cases h1 : k.val = 1
    · exact (congrArg v (Fin.ext h1)).trans (congrFun hu_zero 1)
    · have hk : k = Fin.natAdd 2 ⟨k.val - 2, by omega⟩ := by ext; simp; omega
      rw [hk]
      exact hv_re ⟨k.val - 2, by omega⟩

/-- Componentwise PQL score vector
`s_r = A_r^\top W(\eta) D(\eta)^{-1} (y - \mu(\eta)) - K \delta_r`. -/
noncomputable def StratifiedSample.compScore {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q : ℝ)
    (δr : EuclideanSpace ℝ (Fin (2 + n))) : Fin (2 + n) → ℝ :=
  ProbabilityTheory.pqlScore (S.compFullDesignMatrix r) (S.pqlWeight η)
    (ProbabilityTheory.logitDerivDiag η) (compPenaltyMatrix n Q)
    (fun q ↦ S.response q.1 q.2) (fun q ↦ ProbabilityTheory.logisticLink (η q))
    (WithLp.ofLp δr)

/-- Canonical logistic link score cancellation
`S.compScore r η Q δr = (S.compFullDesignMatrix r)ᵀ *ᵥ (y - \mu(\eta)) - K \delta_r`. -/
theorem StratifiedSample.compScore_eq {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q : ℝ)
    (δr : EuclideanSpace ℝ (Fin (2 + n))) :
    S.compScore r η Q δr =
      (S.compFullDesignMatrix r)ᵀ *ᵥ
        ((fun q ↦ S.response q.1 q.2) - (fun q ↦ ProbabilityTheory.logisticLink (η q))) -
        compPenaltyMatrix n Q *ᵥ WithLp.ofLp δr :=
  ProbabilityTheory.pqlScore_eq_of_eq_diag (S.compFullDesignMatrix r)
    (S.pqlWeight_eq_logitDerivDiag η) (ProbabilityTheory.isUnit_logitDerivDiag η)
    (compPenaltyMatrix n Q) _ _ _

/-- Componentwise fairness-penalized final score vector
`\mathcal{FS}_r = s_r - \rho \langle a_r, \delta_r \rangle a_r`. -/
noncomputable def StratifiedSample.compFinalScore {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q ρ : ℝ)
    (δr : EuclideanSpace ℝ (Fin (2 + n))) : Fin (2 + n) → ℝ :=
  S.compScore r η Q δr -
    (ρ * inner ℝ (compFairnessPenaltyVec S r) δr) • WithLp.ofLp (compFairnessPenaltyVec S r)

/-- Expanded canonical-link formula for `S.compFinalScore r η Q ρ δr`. -/
theorem StratifiedSample.compFinalScore_eq {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q ρ : ℝ)
    (δr : EuclideanSpace ℝ (Fin (2 + n))) :
    S.compFinalScore r η Q ρ δr =
      (S.compFullDesignMatrix r)ᵀ *ᵥ
        ((fun q ↦ S.response q.1 q.2) - (fun q ↦ ProbabilityTheory.logisticLink (η q))) -
        compPenaltyMatrix n Q *ᵥ WithLp.ofLp δr -
        (ρ * inner ℝ (compFairnessPenaltyVec S r) δr) •
          WithLp.ofLp (compFairnessPenaltyVec S r) := by
  rw [compFinalScore, compScore_eq]

end ComponentwisePQL

/-! ### 3. BIC Selection Criterion and Hat-Matrix Trace Invariance -/

section BICAndHatMatrix

/-- Fairness-penalized Bernoulli quasi-log-likelihood `\Omega(\mu, \delta)` entering the Fair
GLMM BIC criterion. -/
noncomputable def StratifiedSample.quasiLogLik {n p : ℕ} (S : StratifiedSample n p)
    (ρ : ℝ) (μ : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ)
    (δ : EuclideanSpace ℝ (Fin (1 + p + n))) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
    (S.response i j * Real.log (μ ⟨i, j⟩) +
      (1 - S.response i j) * Real.log (1 - μ ⟨i, j⟩))) -
    ρ * (inner ℝ (fairnessPenaltyVec S) δ) ^ 2

/-- Bayesian Information Criterion `BIC = -2 \Omega + 2 \mathrm{tr}(H) \log n` for
componentwise Fair GLMM boosting direction selection. -/
noncomputable def fairGLMMBIC (n : ℕ) (Ω traceH : ℝ) : ℝ :=
  -2 * Ω + 2 * traceH * Real.log (n : ℝ)

/-- Existence of a coordinate index `j : Fin p` minimizing `bic : Fin p → ℝ` whenever `0 < p`. -/
theorem exists_min_fairGLMMBIC {p : ℕ} (hp : 0 < p) (bic : Fin p → ℝ) :
    ∃ j : Fin p, ∀ r : Fin p, bic j ≤ bic r := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ bic hne
  exact ⟨j, fun r ↦ hj r (Finset.mem_univ r)⟩

/-- Transformed componentwise hat matrix
`M_r^{(l)} = \Sigma_l^{1/2} \tilde{H}_r^{(l)} \Sigma_l^{-1/2}`. -/
noncomputable def transformedHatMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sigmaHalf Htilde : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  sigmaHalf * Htilde * sigmaHalf⁻¹

/-- Similarity trace invariance `\mathrm{tr}(M_r^{(l)}) = \mathrm{tr}(\tilde{H}_r^{(l)})`
when `\Sigma_l^{1/2}` is invertible. -/
theorem trace_transformedHatMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sigmaHalf : Matrix ι ι ℝ} (hSigma : IsUnit sigmaHalf) (Htilde : Matrix ι ι ℝ) :
    Matrix.trace (transformedHatMatrix sigmaHalf Htilde) = Matrix.trace Htilde := by
  rw [transformedHatMatrix, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hSigma), Matrix.one_mul]

/-- Multiplicative residual operator recursion
`1 - hatMatrix M (l + 1) = (1 - M (l + 1)) * (1 - hatMatrix M l)`. -/
theorem one_sub_boostingHatMatrix_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ → Matrix ι ι ℝ) (l : ℕ) :
    1 - ProbabilityTheory.hatMatrix M (l + 1) =
      (1 - M (l + 1)) * (1 - ProbabilityTheory.hatMatrix M l) :=
  ProbabilityTheory.one_sub_hatMatrix_succ M l

end BICAndHatMatrix

/-! ### 4. Full Pseudo-Fisher Blocks, Posterior Curvature, and Covariance Update -/

section PosteriorCurvatureAndVarianceUpdate

/-- Cluster-specific random-effect pseudo-Fisher precision
`F_i = \sum_{j=1}^{T_i} w_{ij}(\eta) + Q^{-1} \in \mathbb{R}`. -/
noncomputable def StratifiedSample.clusterRandomPrecision {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q : ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin (S.clusterSize i),
    Real.sigmoid (η ⟨i, j⟩) * (1 - Real.sigmoid (η ⟨i, j⟩))) + Q⁻¹

/-- Strict positivity `0 < S.clusterRandomPrecision η Q i` whenever `0 < Q`. -/
theorem StratifiedSample.clusterRandomPrecision_pos {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) {Q : ℝ} (hQ : 0 < Q) (i : Fin n) :
    0 < S.clusterRandomPrecision η Q i := by
  rw [clusterRandomPrecision]
  have hsum : 0 ≤ ∑ j : Fin (S.clusterSize i),
      Real.sigmoid (η ⟨i, j⟩) * (1 - Real.sigmoid (η ⟨i, j⟩)) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    exact (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))).le
  have hinv : 0 < Q⁻¹ := inv_pos.mpr hQ
  linarith

/-- Cluster-specific fixed-random cross-information vector `\tilde{F}_i \in \mathbb{R}^p` with
`r`-th entry `\sum_{j=1}^{T_i} w_{ij}(\eta) x^{ij}_r`. -/
noncomputable def StratifiedSample.clusterCrossInfo {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (i : Fin n) : Fin p → ℝ :=
  fun r ↦ ∑ j : Fin (S.clusterSize i),
    Real.sigmoid (η ⟨i, j⟩) * (1 - Real.sigmoid (η ⟨i, j⟩)) * S.fixedCovariates i j r

/-- Marginal fixed-effects pseudo-Fisher information matrix
`\hat{F} = \sum_{i=1}^n (X^i)^\top W_i(\eta) X^i \in \mathbb{R}^{p \times p}`. -/
noncomputable def StratifiedSample.marginalFixedFisher {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r s ↦
    ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
      Real.sigmoid (η ⟨i, j⟩) * (1 - Real.sigmoid (η ⟨i, j⟩)) *
        S.fixedCovariates i j r * S.fixedCovariates i j s

/-- Cluster-specific random-intercept posterior curvature `V_i` via `scalarPosteriorCurvature`. -/
noncomputable def StratifiedSample.posteriorCurvatureScalar {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q : ℝ) (i : Fin n) : ℝ :=
  ProbabilityTheory.scalarPosteriorCurvature (S.marginalFixedFisher η)
    (S.clusterCrossInfo η) (S.clusterRandomPrecision η Q) i

/-- Identification of `V_i = S.posteriorCurvatureScalar η Q i` with the
`(Sum.inr ⟨i, 0⟩, Sum.inr ⟨i, 0⟩)` block of `(ProbabilityTheory.fullMixedPseudoFisher ...)⁻¹`. -/
theorem StratifiedSample.posteriorCurvatureScalar_eq_inv_block {n p : ℕ}
    (S : StratifiedSample n p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ)
    {Q : ℝ} (hQ : 0 < Q)
    (hS : IsUnit (ProbabilityTheory.scalarSchurComplement
      (S.marginalFixedFisher η) (S.clusterCrossInfo η) (S.clusterRandomPrecision η Q))) :
    let Ftilde : ∀ _ : Fin n, Matrix (Fin p) (Fin 1) ℝ :=
      fun k ↦ Matrix.replicateCol (Fin 1) (S.clusterCrossInfo η k)
    let F : ∀ _ : Fin n, Matrix (Fin 1) (Fin 1) ℝ :=
      fun k ↦ Matrix.diagonal (fun _ : Fin 1 ↦ S.clusterRandomPrecision η Q k)
    IsUnit (ProbabilityTheory.fullMixedPseudoFisher (S.marginalFixedFisher η) Ftilde F) ∧
      ∀ i : Fin n,
        (ProbabilityTheory.fullMixedPseudoFisher (S.marginalFixedFisher η) Ftilde F)⁻¹
          (Sum.inr ⟨i, (0 : Fin 1)⟩) (Sum.inr ⟨i, (0 : Fin 1)⟩) =
          S.posteriorCurvatureScalar η Q i := by
  intro Ftilde F
  have hF_unit : ∀ k : Fin n, IsUnit (F k) := by
    intro k
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro _
    exact (S.clusterRandomPrecision_pos η hQ k).ne'.isUnit
  have hS_mat :
      IsUnit (ProbabilityTheory.fixedEffectsSchur (S.marginalFixedFisher η) Ftilde F) := by
    rw [ProbabilityTheory.fixedEffectsSchur_finOne_eq]
    exact hS
  obtain ⟨hFull_unit, hFull_inv⟩ :=
    ProbabilityTheory.posteriorCurvature_eq_inv_block
      (S.marginalFixedFisher η) Ftilde hF_unit hS_mat
  refine ⟨hFull_unit, fun i ↦ ?_⟩
  rw [hFull_inv i 0 0, posteriorCurvatureScalar,
    ProbabilityTheory.scalarPosteriorCurvature_eq_posteriorCurvature]

/-- Empirical-Bayes random-effect variance-component update
`Q^{(l)} = \frac{1}{n} \sum_{i=1}^n (V_i^{(l)} + (b_i^{(l)})^2)`. -/
noncomputable def StratifiedSample.varianceComponentUpdate {n p : ℕ} (S : StratifiedSample n p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ProbabilityTheory.scalarVarianceUpdate n (S.marginalFixedFisher η)
    (S.clusterCrossInfo η) (S.clusterRandomPrecision η Q) (WithLp.ofLp b)

/-- Strict positivity `0 < S.varianceComponentUpdate η Q b` whenever `0 < n`, `0 < Q`, and
`scalarSchurComplement` is positive definite. -/
theorem StratifiedSample.varianceComponentUpdate_pos {n p : ℕ} (S : StratifiedSample n p)
    (hn : 0 < n) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (hS : (ProbabilityTheory.scalarSchurComplement
      (S.marginalFixedFisher η) (S.clusterCrossInfo η)
      (S.clusterRandomPrecision η Q)).PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    0 < S.varianceComponentUpdate η Q b :=
  ProbabilityTheory.scalarVarianceUpdate_pos n hn (S.marginalFixedFisher η)
    (S.clusterCrossInfo η) (WithLp.ofLp b) (S.clusterRandomPrecision_pos η hQ) hS

end PosteriorCurvatureAndVarianceUpdate

/-! ### 5. Algorithm 1 Single-Step Update and Non-Degenerate Witnesses -/

section AlgorithmOneAndWitnesses

/-- Componentwise Newton direction
`\delta_r^{(l)} = (\mathcal{FH}_r^{(l-1)})^{-1} (\mathcal{FS}_r^{(l-1)}) \in \mathbb{R}^{2+n}`
in Step (1)(i) of Algorithm 1. -/
noncomputable def StratifiedSample.compNewtonStep {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) (Q ρ : ℝ)
    (δr : EuclideanSpace ℝ (Fin (2 + n))) : EuclideanSpace ℝ (Fin (2 + n)) :=
  WithLp.toLp 2 ((S.compFinalHessian r η Q ρ)⁻¹ *ᵥ S.compFinalScore r η Q ρ δr)

/-- When `S.compFinalHessian r η Q ρ` is invertible, `S.compNewtonStep r η Q ρ δr` solves
`\mathcal{FH}_r \delta_r^{(l)} = \mathcal{FS}_r`. -/
theorem StratifiedSample.compFinalHessian_mulVec_compNewtonStep {n p : ℕ}
    (S : StratifiedSample n p) (r : Fin p)
    (η : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ) {Q ρ : ℝ}
    (hH : IsUnit (S.compFinalHessian r η Q ρ))
    (δr : EuclideanSpace ℝ (Fin (2 + n))) :
    S.compFinalHessian r η Q ρ *ᵥ WithLp.ofLp (S.compNewtonStep r η Q ρ δr) =
      S.compFinalScore r η Q ρ δr := by
  have hdet : IsUnit (S.compFinalHessian r η Q ρ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  rw [compNewtonStep, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Single componentwise Fair GLMM boosting update (Step (1)(iii) & Step (2) of Algorithm 1)
along coordinate `j : Fin p` with step vector `\delta^* = (\beta_0^*, \beta_j^*, b^*)`. -/
noncomputable def StratifiedSample.applyCompUpdate {n p : ℕ} (S : StratifiedSample n p)
    (st : BoostingState n p S.totalSize) (j : Fin p)
    (δj : EuclideanSpace ℝ (Fin (2 + n))) : BoostingState n p S.totalSize :=
  let β₀' : ℝ := st.β₀ + δj ⟨0, by omega⟩
  let β' : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun r : Fin p ↦ st.β r + if r = j then δj ⟨1, by omega⟩ else 0
  let b' : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ st.b i + δj (Fin.natAdd 2 i)
  let ηStrat : (Σ i : Fin n, Fin (S.clusterSize i)) → ℝ := S.linearPredictor β₀' β' b'
  let η' : Fin S.totalSize → ℝ := fun l ↦ ηStrat (S.obsEquiv.symm l)
  let μ' : Fin S.totalSize → ℝ := fun l ↦ ProbabilityTheory.logisticLink (η' l)
  let Q' : ℝ := S.varianceComponentUpdate ηStrat st.Q b'
  ⟨β₀', β', b', μ', η', Q'⟩

private theorem StratifiedSample.packCombinedParam_applyCompUpdate {n p : ℕ}
    (S : StratifiedSample n p) (st : BoostingState n p S.totalSize) (j : Fin p)
    (δj : EuclideanSpace ℝ (Fin (2 + n))) :
    packCombinedParam (S.applyCompUpdate st j δj).β₀
        (S.applyCompUpdate st j δj).β (S.applyCompUpdate st j δj).b =
      packCombinedParam st.β₀ st.β st.b + embedCompParam j δj := by
  ext k
  rw [PiLp.add_apply, packCombinedParam_apply, packCombinedParam_apply, embedCompParam_def,
    packCombinedParam_apply, applyCompUpdate]
  dsimp only
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val < 1 + p
    · simp [h0, h1]
    · simp only [h0, h1, ↓reduceDIte]

/-- Updating parameters along coordinate `j` with step `δj` advances the mixed linear predictor
by `S.compFullDesignMatrix j *ᵥ δj`. -/
theorem StratifiedSample.applyCompUpdate_linearPredictor_eq {n p : ℕ}
    (S : StratifiedSample n p) (st : BoostingState n p S.totalSize) (j : Fin p)
    (δj : EuclideanSpace ℝ (Fin (2 + n))) :
    S.linearPredictor (S.applyCompUpdate st j δj).β₀
        (S.applyCompUpdate st j δj).β (S.applyCompUpdate st j δj).b =
      S.linearPredictor st.β₀ st.β st.b + S.compFullDesignMatrix j *ᵥ WithLp.ofLp δj := by
  rw [linearPredictor_eq_fullDesignMatrix_mulVec, linearPredictor_eq_fullDesignMatrix_mulVec,
    packCombinedParam_applyCompUpdate, WithLp.ofLp_add, Matrix.mulVec_add,
    compFullDesignMatrix_mulVec_eq_fullDesignMatrix_embedCompParam]

private lemma sampleTwoStrata_sum_cluster (i : Fin 2)
    (f : Fin (sampleTwoStrata.clusterSize i) → ℝ) :
    ∑ j : Fin (sampleTwoStrata.clusterSize i), f j =
      f ⟨0, by rw [sampleTwoStrata_clusterSize]; decide⟩ +
        f ⟨1, by rw [sampleTwoStrata_clusterSize]; decide⟩ := by
  have h : (∑ j : Fin (sampleTwoStrata.clusterSize i), f j) =
      ∑ j : Fin 2, f (Fin.cast (sampleTwoStrata_clusterSize i).symm j) :=
    Fintype.sum_equiv (Fin.castOrderIso (sampleTwoStrata_clusterSize i)).toEquiv _ _
      fun j ↦ by congr 1
  rw [h, Fin.sum_univ_two]
  rfl

/-- Non-degenerate witness on `sampleTwoStrata`: for every covariate `r : Fin 2`, linear
predictor `η`, variance `Q > 0`, and fairness penalty `ρ ≥ 0`, `sampleTwoStrata.compFinalHessian`
is positive definite. -/
theorem sampleTwoStrata_compFinalHessian_posDef (r : Fin 2)
    (η : (Σ i : Fin 2, Fin (sampleTwoStrata.clusterSize i)) → ℝ)
    {Q ρ : ℝ} (hQ : 0 < Q) (hρ : 0 ≤ ρ) :
    (sampleTwoStrata.compFinalHessian r η Q ρ).PosDef := by
  have hN : 0 < sampleTwoStrata.totalSize := by
    rw [sampleTwoStrata_totalSize]
    norm_num
  refine sampleTwoStrata.compFinalHessian_posDef_of_compDesignMatrix_inj r η hN hQ hρ ?_
  intro u v huv
  have h00 := congrFun huv ⟨0, ⟨0, by rw [sampleTwoStrata_clusterSize]; decide⟩⟩
  have h01 := congrFun huv ⟨0, ⟨1, by rw [sampleTwoStrata_clusterSize]; decide⟩⟩
  have h10 := congrFun huv ⟨1, ⟨0, by rw [sampleTwoStrata_clusterSize]; decide⟩⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, StratifiedSample.compDesignMatrix_apply,
    sampleTwoStrata_fixedCovariates, PiLp.toLp_apply, Fin.isValue] at h00 h01 h10
  ext j
  fin_cases r <;> fin_cases j <;> dsimp <;> simp at h00 h01 h10 <;> linarith

/-- Non-degenerate witness on `sampleTwoStrata`: at `η = 0`, `Q = 2`, and
`b = WithLp.toLp 2 ![1 / 2, -1 / 2]`, `0 < sampleTwoStrata.varianceComponentUpdate 0 2 b`. -/
theorem sampleTwoStrata_varianceComponentUpdate_pos :
    0 < sampleTwoStrata.varianceComponentUpdate 0 2 (WithLp.toLp 2 ![1 / 2, -1 / 2]) := by
  have hsig : Real.sigmoid 0 * (1 - Real.sigmoid 0) = 1 / 4 := by
    rw [Real.sigmoid_zero]
    norm_num
  have hF : ∀ i : Fin 2, sampleTwoStrata.clusterRandomPrecision 0 2 i = 1 := fun i ↦ by
    rw [StratifiedSample.clusterRandomPrecision, sampleTwoStrata_sum_cluster]
    simp only [Pi.zero_apply, hsig]
    norm_num
  have hFt0 : sampleTwoStrata.clusterCrossInfo 0 0 = ![1 / 4, 1 / 4] := by
    ext r
    rw [StratifiedSample.clusterCrossInfo, sampleTwoStrata_sum_cluster]
    simp only [Pi.zero_apply, hsig, sampleTwoStrata_fixedCovariates, PiLp.toLp_apply]
    fin_cases r <;> simp
  have hFt1 : sampleTwoStrata.clusterCrossInfo 0 1 = ![1 / 2, 1 / 2] := by
    ext r
    rw [StratifiedSample.clusterCrossInfo, sampleTwoStrata_sum_cluster]
    simp only [Pi.zero_apply, hsig, sampleTwoStrata_fixedCovariates, PiLp.toLp_apply]
    fin_cases r <;> simp <;> norm_num
  have hFhat : sampleTwoStrata.marginalFixedFisher 0 =
      Matrix.of ![![5 / 4, 1 / 2], ![1 / 2, 3 / 4]] := by
    ext r s
    rw [StratifiedSample.marginalFixedFisher, Matrix.of_apply, Fin.sum_univ_two,
      sampleTwoStrata_sum_cluster 0, sampleTwoStrata_sum_cluster 1]
    simp only [Pi.zero_apply, hsig, sampleTwoStrata_fixedCovariates, PiLp.toLp_apply]
    fin_cases r <;> fin_cases s <;> simp <;> norm_num
  have hSchur_eq :
      ProbabilityTheory.scalarSchurComplement (sampleTwoStrata.marginalFixedFisher 0)
        (sampleTwoStrata.clusterCrossInfo 0) (sampleTwoStrata.clusterRandomPrecision 0 2) =
      Matrix.of ![![15 / 16, 3 / 16], ![3 / 16, 7 / 16]] := by
    ext r s
    rw [ProbabilityTheory.scalarSchurComplement_apply, Fin.sum_univ_two, hFhat, hF 0, hF 1,
      hFt0, hFt1]
    fin_cases r <;> fin_cases s <;> simp <;> norm_num
  have hSchur_posDef :
      (ProbabilityTheory.scalarSchurComplement (sampleTwoStrata.marginalFixedFisher 0)
        (sampleTwoStrata.clusterCrossInfo 0)
        (sampleTwoStrata.clusterRandomPrecision 0 2)).PosDef := by
    rw [hSchur_eq]
    have hHerm : (Matrix.of ![![(15 / 16 : ℝ), 3 / 16], ![3 / 16, 7 / 16]]).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext r s
      fin_cases r <;> fin_cases s <;> simp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hquad :
        star x ⬝ᵥ (Matrix.of ![![(15 / 16 : ℝ), 3 / 16], ![3 / 16, 7 / 16]] *ᵥ x) =
          (1 / 16 : ℝ) * ((3 * x 0 + x 1) ^ 2 + 6 * (x 0) ^ 2 + 6 * (x 1) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hsq0 : 0 ≤ (3 * x 0 + x 1) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext j
      fin_cases j <;> simp [hboth.1, hboth.2]
    rcases hne with hx0 | hx1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      linarith
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      linarith
  exact sampleTwoStrata.varianceComponentUpdate_pos (by norm_num) 0 (by norm_num) hSchur_posDef _

end AlgorithmOneAndWitnesses

end Papers.arxiv_2405_09273
