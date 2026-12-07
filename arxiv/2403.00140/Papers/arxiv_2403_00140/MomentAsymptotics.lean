module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v4),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.AppendixTheorems
public import Papers.arxiv_2403_00140.SampleMoments

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Method-of-Moments Consistency and Asymptotic Normality

This module proves the Section 4 asymptotic theory for the method-of-moments estimators
`momentBetaEst` and `momentSigmaSqEst` (`\label{lem:mm_consist}`,
and `\label{hyp:sampling_rate}`) in Polina Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot,
*"Bootstrap inference for linear regression between variables that are never jointly observed:
application in in vivo experiments"*, `arXiv:2403.00140v4`, under standard Lean axioms.

## Main declarations

- Smoothness and Fréchet differentiation of `momentMap`:
  `Papers.arxiv_2403_00140.continuousAt_momentMap`,
  `Papers.arxiv_2403_00140.momentMapJacobian`,
  `Papers.arxiv_2403_00140.hasFDerivAt_momentMap_packed`,
  `Papers.arxiv_2403_00140.contDiffAt_momentMap_packed`.
- Consistency:
  `Papers.arxiv_2403_00140.ae_tendsto_momentBetaEst`,
  `Papers.arxiv_2403_00140.mm_consist_beta`,
  `Papers.arxiv_2403_00140.mm_consist_beta_unweighted`,
  `Papers.arxiv_2403_00140.ae_tendsto_momentSigmaSqEst`,
  `Papers.arxiv_2403_00140.mm_consist_sigmaSq`,
  `Papers.arxiv_2403_00140.ae_tendsto_mm_consist`,
  `Papers.arxiv_2403_00140.mm_consist`,
  `Papers.arxiv_2403_00140.mm_consist_equal`.
- Asymptotic normality and positive definiteness:
  `Papers.arxiv_2403_00140.momentAsympCov`,
  `Papers.arxiv_2403_00140.posSemidef_momentAsympCov`,
  `Papers.arxiv_2403_00140.posDef_momentAsympCov`,
  `Papers.arxiv_2403_00140.prop_mm_asympt_norm`.
- Generalized sampling rates:
  `Papers.arxiv_2403_00140.jointMeanCovMatrixRates`,
  `Papers.arxiv_2403_00140.momentAsympCovRates`,
  `Papers.arxiv_2403_00140.posSemidef_momentAsympCovRates`,
  `Papers.arxiv_2403_00140.posDef_momentAsympCovRates`,
  `Papers.arxiv_2403_00140.sampling_rate_bounds_of_samplingRates`,
  `Papers.arxiv_2403_00140.momentBetaEst_tendstoInDistribution_of_samplingRates`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v4`).

- `\label{lem:mm_consist}` (`Vivo_LR_11-24.tex:235-241, 559-573`): `ae_tendsto_momentBetaEst`,
  `mm_consist_beta`, `mm_consist_beta_unweighted`, `ae_tendsto_momentSigmaSqEst`,
  `mm_consist_sigmaSq`, `ae_tendsto_mm_consist`, `mm_consist`, `mm_consist_equal`.
- `\label{prop:mm_asympt_norm}` (`Vivo_LR_11-24.tex:250-259, 634-658`): `momentAsympCov`,
  `posSemidef_momentAsympCov`, `posDef_momentAsympCov`, `prop_mm_asympt_norm`.
- `\label{hyp:sampling_rate}` (`Vivo_LR_11-24.tex:261-268`): `jointMeanCovMatrixRates`,
  `momentAsympCovRates`, `posSemidef_momentAsympCovRates`, `posDef_momentAsympCovRates`,
  `sampling_rate_bounds_of_samplingRates`, `momentBetaEst_tendstoInDistribution_of_samplingRates`.

## Formalization Notes

- In `\label{lem:mm_consist}` (`Vivo_LR_11-24.tex:238-241, 571-573`), convergence in probability of
  the residual-variance estimator `momentSigmaSqEst` requires matched asymptotic cohort proportions
  `∀ k, Tendsto (fun m ↦ cohortWeights (nx m) k - cohortWeights (ny m) k) atTop (𝓝 0)` because
  the pooled estimators `pooledSampleVarY` and `pooledSampleCovX` weight group moments by the
  empirical cohort shares `cohortWeights ny` and `cohortWeights nx` respectively; when these
  cohort shares mismatch asymptotically, `momentSigmaSqEst` converges to an offset limit even as
  `minSampleSize → ∞`. Meanwhile `momentBetaEst` requires only `Integrable X P` and
  `minSampleSize → ∞`.
- In `\label{hyp:sampling_rate}` (`Vivo_LR_11-24.tex:261-268`), bounded ratio conditions
  `c ≤ max / min ≤ C` alone do not guarantee convergence to a single limiting Gaussian law when the
  relative group proportions oscillate asymptotically; converging asymptotic sampling rates
  `nx m k / (m + 1) → rx k > 0` and `ny m k / (m + 1) → ry k > 0` yield both the bounded ratio
  property and convergence in distribution to `multivariateGaussian 0 (momentAsympCovRates ...)`.
  The necessity of both conditions is witnessed in `MomentCounterexamples.lean`.
- In `posDef_momentAsympCov` and `posDef_momentAsympCovRates`, strict positive definiteness
  requires non-degenerate noise `0 < Var[ε; P]`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section MomentMapContinuityAndDerivative

private lemma continuousAt_matrix_inv_of_det_ne_zero {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    (hdet : A₀.det ≠ 0) : ContinuousAt (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) A₀ := by
  have hev : ∀ᶠ A : Matrix (Fin m) (Fin m) ℝ in 𝓝 A₀, A⁻¹ = A.det⁻¹ • A.adjugate :=
    ((continuous_id.matrix_det.continuousAt).eventually_ne hdet).mono fun _ _ ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (((continuous_id.matrix_det.continuousAt).inv₀ hdet).smul
    continuous_id.matrix_adjugate.continuousAt).congr (hev.mono fun _ h ↦ h.symm)

private lemma continuous_augDesignMatrix {d K : ℕ} :
    Continuous (augDesignMatrix (d := d) (K := K)) :=
  continuous_matrix fun k j ↦ Fin.cases
    (by simpa [augDesignMatrix_apply_zero] using continuous_const)
    (fun i ↦ by
      simpa [augDesignMatrix_apply_succ, Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_apply k)) j

private lemma continuous_weightedGram {d K : ℕ} (w : Fin K → ℝ) :
    Continuous (weightedGram w (d := d) (K := K)) := by
  rw [show weightedGram w (d := d) (K := K) =
      fun μX ↦ (augDesignMatrix μX)ᵀ * Matrix.diagonal w * augDesignMatrix μX from
    funext (weightedGram_def w)]
  exact (continuous_augDesignMatrix.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_augDesignMatrix

private noncomputable def momentMatrix {d K : ℕ} (w : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin K) ℝ :=
  (weightedGram w μX)⁻¹ * (augDesignMatrix μX)ᵀ * Matrix.diagonal w

private lemma continuousAt_momentMatrix {d K : ℕ} (w : Fin K → ℝ)
    {μX₀ : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k)
    (hRank : HasFullDesignRank μX₀) : ContinuousAt (momentMatrix w) μX₀ := by
  have hinv := (continuousAt_matrix_inv_of_det_ne_zero
    (isUnit_det_weightedGram_of_hasFullDesignRank hw hRank).ne_zero).comp
    (continuous_weightedGram w).continuousAt
  exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp₂
    ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp₂ hinv
      continuous_augDesignMatrix.matrix_transpose.continuousAt) continuousAt_const

private lemma momentMap_eq_momentMatrix_mulVec {d K : ℕ} (w : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY : Fin K → ℝ) :
    momentMap w μX μY = WithLp.toLp 2 (momentMatrix w μX *ᵥ μY) := by
  rw [momentMap_def, momentMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma contDiff_matrix_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContDiff ℝ 2 fun x ↦ A x i j) : ContDiff ℝ 2 fun x ↦ (A x).det := by
  rw [show (fun x ↦ (A x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A x (σ i) i from funext fun x ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hA (σ i) i)

private lemma contDiff_matrix_adjugate_of_entries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContDiff ℝ 2 fun x ↦ A x i j) (i j : Fin m) :
    ContDiff ℝ 2 fun x ↦ (A x).adjugate i j := by
  rw [show (fun x ↦ (A x).adjugate i j) = fun x ↦ ((A x).updateRow j (Pi.single i 1)).det from
    funext fun x ↦ Matrix.adjugate_apply _ _ _]
  refine contDiff_matrix_det_of_entries fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simpa only [Matrix.updateRow_self] using contDiff_const
  · simpa only [Matrix.updateRow_ne hr] using hA r c

/-- `C²` smoothness of the packed moment map
`z ↦ momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2`
at any point `packGroupMeans μX₀ μY₀` with strictly positive weights `w k > 0` and full column
rank `HasFullDesignRank μX₀`. -/
theorem contDiffAt_momentMap_packed {d K : ℕ} {w : Fin K → ℝ}
    {μX₀ : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k)
    (hRank : HasFullDesignRank μX₀) (μY₀ : Fin K → ℝ) :
    ContDiffAt ℝ 2
      (fun z : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) ↦
        momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2)
      (packGroupMeans μX₀ μY₀) := by
  let E := EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K); let z₀ : E := packGroupMeans μX₀ μY₀
  let M (z : E) := augDesignMatrix ((packGroupMeansCLE d K).symm z).1
  let G (z : E) := weightedGram w ((packGroupMeansCLE d K).symm z).1
  have hM (k : Fin K) (j : Fin (d + 1)) : ContDiff ℝ 2 fun z ↦ M z k j := Fin.cases
    (by simp only [M, augDesignMatrix_apply_zero]; exact contDiff_const) (fun i ↦ by
      let p : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, i⟩)
      exact (show (fun z : E ↦ M z k i.succ) = p from funext fun z ↦ by
        simp [M, augDesignMatrix_apply_succ, p]; rfl) ▸ p.contDiff) j
  have hG (r c : Fin (d + 1)) : ContDiff ℝ 2 fun z ↦ G z r c :=
    (show (fun z ↦ G z r c) = fun z ↦ ∑ k : Fin K, M z k r * w k * M z k c from funext fun z ↦ by
      simp [G, M, weightedGram_def, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, mul_assoc]) ▸ ContDiff.sum fun k _ ↦
      ((hM k r).mul contDiff_const).mul (hM k c)
  have hdet_s : ContDiff ℝ 2 fun z ↦ (G z).det := contDiff_matrix_det_of_entries hG
  have hdet₀ : (G z₀).det ≠ 0 := by
    dsimp only [G]; rw [show ((packGroupMeansCLE d K).symm z₀).1 = μX₀ by simp [z₀]]
    exact (isUnit_det_weightedGram_of_hasFullDesignRank hw hRank).ne_zero
  let rhs (z : E) (j : Fin (d + 1)) : ℝ := ∑ k : Fin K, M z k j * (w k * z (Sum.inr k))
  have hrhs_s (j : Fin (d + 1)) : ContDiff ℝ 2 fun z ↦ rhs z j := ContDiff.sum fun k _ ↦
    (hM k j).mul (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k) : E →L[ℝ] ℝ).contDiff)
  let cramer (z : E) (i : Fin (d + 1)) : ℝ :=
    (G z).det⁻¹ * ∑ j : Fin (d + 1), (G z).adjugate i j * rhs z j
  have hcramer : ContDiffAt ℝ 2 cramer z₀ := contDiffAt_pi.mpr fun i ↦
    ((hdet_s.contDiffAt).inv hdet₀).mul (ContDiff.sum fun j _ ↦
      (contDiff_matrix_adjugate_of_entries hG i j).mul (hrhs_s j)).contDiffAt
  let toLpCLM : (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toLinearMap
      cont := PiLp.continuous_toLp 2 _ }
  refine (toLpCLM.contDiff.contDiffAt.comp z₀ hcramer).congr_of_eventuallyEq ?_
  filter_upwards [(hdet_s.continuous.continuousAt).eventually_ne hdet₀] with z _
  ext i; rw [momentMap_def]
  have hinv_z : (G z)⁻¹ = (G z).det⁻¹ • (G z).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hdiag : Matrix.diagonal w *ᵥ ((packGroupMeansCLE d K).symm z).2 =
      fun k ↦ w k * z (Sum.inr k) := funext fun k ↦ by simp [Matrix.mulVec_diagonal]
  change ((G z)⁻¹ *ᵥ ((M z)ᵀ *ᵥ (Matrix.diagonal w *ᵥ ((packGroupMeansCLE d K).symm z).2))) i =
    cramer z i
  rw [hinv_z, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hdiag]
  simp only [cramer, rhs, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
    packGroupMeansCLE_symm_apply]

/-- Continuity of `momentMap w` at any `(μX₀, μY₀)` satisfying full column rank `HasFullDesignRank`
when all group weights `w k` are strictly positive. -/
theorem continuousAt_momentMap {d K : ℕ} {w : Fin K → ℝ}
    {μX₀ : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k)
    (hRank : HasFullDesignRank μX₀) (μY₀ : Fin K → ℝ) :
    ContinuousAt
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ momentMap w p.1 p.2)
      (μX₀, μY₀) := by
  have hc := ((contDiffAt_momentMap_packed hw hRank μY₀).continuousAt).comp_of_eq
    ((packGroupMeansCLE d K).continuous.continuousAt (x := (μX₀, μY₀)))
    (packGroupMeansCLE_apply (μX₀, μY₀))
  rw [Function.comp_def] at hc; simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc

/-- Explicit `(d + 1) × (K * d + K)` Jacobian matrix of the packed moment map
`z ↦ momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2`
evaluated at `(μX₀, β)` where `augDesignMatrix μX₀ *ᵥ β.ofLp = μY₀`. -/
noncomputable def momentMapJacobian {d K : ℕ} (w : Fin K → ℝ)
    (μX₀ : Fin K → EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    Matrix (Fin (d + 1)) ((Σ _ : Fin K, Fin d) ⊕ Fin K) ℝ :=
  Matrix.of fun i s ↦ Sum.elim
    (fun p : Σ _ : Fin K, Fin d ↦
      -((weightedGram w μX₀)⁻¹ * (augDesignMatrix μX₀)ᵀ * Matrix.diagonal w) i p.1 *
        slopeVec β p.2)
    (fun k : Fin K ↦
      ((weightedGram w μX₀)⁻¹ * (augDesignMatrix μX₀)ᵀ * Matrix.diagonal w) i k) s

/-- Defining formula for `momentMapJacobian`. -/
lemma momentMapJacobian_def {d K : ℕ} (w : Fin K → ℝ)
    (μX₀ : Fin K → EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    momentMapJacobian w μX₀ β =
      Matrix.of fun i s ↦ Sum.elim
        (fun p : Σ _ : Fin K, Fin d ↦
          -((weightedGram w μX₀)⁻¹ * (augDesignMatrix μX₀)ᵀ * Matrix.diagonal w) i p.1 *
            slopeVec β p.2)
        (fun k : Fin K ↦
          ((weightedGram w μX₀)⁻¹ * (augDesignMatrix μX₀)ᵀ * Matrix.diagonal w) i k) s := by rfl

/-- Entrywise evaluation formula for `momentMapJacobian`. -/
@[simp]
lemma momentMapJacobian_apply {d K : ℕ} (w : Fin K → ℝ)
    (μX₀ : Fin K → EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin (d + 1)) (s : (Σ _ : Fin K, Fin d) ⊕ Fin K) :
    momentMapJacobian w μX₀ β i s =
      Sum.elim
        (fun p : Σ _ : Fin K, Fin d ↦
          -((weightedGram w μX₀)⁻¹ * (augDesignMatrix μX₀)ᵀ * Matrix.diagonal w) i p.1 *
            slopeVec β p.2)
        (fun k : Fin K ↦
          ((weightedGram w μX₀)⁻¹ * (augDesignMatrix μX₀)ᵀ * Matrix.diagonal w) i k) s := by rfl

private lemma momentMap_add_sub_beta {d K : ℕ} (w : Fin K → ℝ)
    {μX₀ hX : Fin K → EuclideanSpace ℝ (Fin d)} {μY₀ hY : Fin K → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))} (hβ : augDesignMatrix μX₀ *ᵥ β.ofLp = μY₀)
    (hdet : IsUnit (weightedGram w (μX₀ + hX)).det) :
    momentMap w (μX₀ + hX) (μY₀ + hY) - β =
      WithLp.toLp 2 (momentMatrix w (μX₀ + hX) *ᵥ fun k ↦ hY k - ⟪slopeVec β, hX k⟫_ℝ) := by
  have hmul : momentMatrix w (μX₀ + hX) *ᵥ (augDesignMatrix (μX₀ + hX) *ᵥ β.ofLp) = β.ofLp := by
    rw [Matrix.mulVec_mulVec, momentMatrix, Matrix.mul_assoc _ (Matrix.diagonal w),
      Matrix.mul_assoc, ← Matrix.mul_assoc (augDesignMatrix (μX₀ + hX))ᵀ, ← weightedGram_def,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hdiff : (μY₀ + hY) - augDesignMatrix (μX₀ + hX) *ᵥ β.ofLp =
      fun k ↦ hY k - ⟪slopeVec β, hX k⟫_ℝ := by
    ext k; rw [Pi.sub_apply, Pi.add_apply, ← hβ, augDesignMatrix_mulVec_ofLp_apply,
      augDesignMatrix_mulVec_ofLp_apply, Pi.add_apply, inner_add_right]; ring
  rw [momentMap_eq_momentMatrix_mulVec]; ext i; simp only [PiLp.sub_apply]
  rw [← congrFun hmul i, ← Pi.sub_apply, ← Matrix.mulVec_sub, hdiff]

private lemma norm_euclid_le_sum_abs {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ∑ i : Fin m, |x i| :=
  le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2]; simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |x i|)
        fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Fréchet differentiability of the packed moment map
`z ↦ momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2`
at any point `(μX₀, μY₀)` satisfying `HasFullDesignRank μX₀` and `augDesignMatrix μX₀ *ᵥ β.ofLp =
μY₀` under strictly positive group weights `w k > 0`. -/
theorem hasFDerivAt_momentMap_packed_of_mulVec {d K : ℕ} {w : Fin K → ℝ}
    {μX₀ : Fin K → EuclideanSpace ℝ (Fin d)} {μY₀ : Fin K → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))} (hw : ∀ k, 0 < w k)
    (hRank : HasFullDesignRank μX₀) (hβ : augDesignMatrix μX₀ *ᵥ β.ofLp = μY₀) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) ↦
        momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2)
      (LinearMap.toContinuousLinearMap (momentMapJacobian w μX₀ β).toEuclideanLin)
      (packGroupMeans μX₀ μY₀) := by
  let E := EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)
  let g (z : E) := momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2
  let L := LinearMap.toContinuousLinearMap (momentMapJacobian w μX₀ β).toEuclideanLin
  let z₀ : E := packGroupMeans μX₀ μY₀
  have hz₀_symm : (packGroupMeansCLE d K).symm z₀ = (μX₀, μY₀) := by simp [z₀]
  have hgz₀ : g z₀ = β := sub_eq_zero.mp <| by
    dsimp only [g]; rw [hz₀_symm]
    have h0 := momentMap_add_sub_beta w (hX := 0) (hY := 0) hβ
      (by simpa using isUnit_det_weightedGram_of_hasFullDesignRank hw hRank)
    rw [add_zero, add_zero] at h0; exact h0.trans (by ext i; simp [Matrix.mulVec, dotProduct])
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let Δ (h : E) (k : Fin K) : ℝ :=
    h (Sum.inr k) - ⟪slopeVec β, WithLp.toLp 2 fun j ↦ h (Sum.inl ⟨k, j⟩)⟫_ℝ
  have hL_eq (h : E) : L h = WithLp.toLp 2 (momentMatrix w μX₀ *ᵥ Δ h) := by
    ext i; simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, momentMatrix, Fintype.sum_sum_type, Fintype.sum_sigma, momentMapJacobian_apply,
      Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Δ]; rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, mul_sub,
      Finset.mul_sum]; rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hΔ_bound (h : E) (k : Fin K) : |Δ h k| ≤ (1 + ‖slopeVec β‖) * ‖h‖ := by
    let xk : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ h (Sum.inl ⟨k, j⟩)
    have hxk : ‖xk‖ ≤ ‖h‖ := le_of_sq_le_sq (by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sigma]
      exact (Finset.single_le_sum (f := fun k' ↦ ∑ j : Fin d, ‖h (Sum.inl ⟨k', j⟩)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (norm_nonneg h)
    exact (abs_sub _ _).trans ((add_le_add (by simpa using PiLp.norm_apply_le h (Sum.inr k))
      ((abs_real_inner_le_norm (slopeVec β) xk).trans
        (mul_le_mul_of_nonneg_left hxk (norm_nonneg _)))).trans_eq (by ring))
  have hadd_cont : ContinuousAt (fun h : E ↦ μX₀ + ((packGroupMeansCLE d K).symm h).1) 0 :=
    (continuous_const.add
      (continuous_fst.comp (packGroupMeansCLE d K).symm.continuous)).continuousAt
  have hadd0 : μX₀ + ((packGroupMeansCLE d K).symm (0 : E)).1 = μX₀ := by ext k j; simp
  have hev_det : ∀ᶠ h : E in 𝓝 0,
      IsUnit (weightedGram w (μX₀ + ((packGroupMeansCLE d K).symm h).1)).det :=
    (((continuous_weightedGram w).matrix_det.continuousAt.comp_of_eq hadd_cont hadd0).eventually_ne
      (by change (weightedGram w (μX₀ + ((packGroupMeansCLE d K).symm 0).1)).det ≠ 0
          rw [hadd0]; exact (isUnit_det_weightedGram_of_hasFullDesignRank hw hRank).ne_zero)).mono
      fun _ hh ↦ isUnit_iff_ne_zero.mpr hh
  let C : ℝ := 1 + ‖slopeVec β‖; let denom : ℝ := ((d + 1 : ℕ) : ℝ) * (max (K : ℝ) 1) * C
  have hev_entry : ∀ᶠ h : E in 𝓝 0, ∀ (i : Fin (d + 1)) (k : Fin K),
      |momentMatrix w (μX₀ + ((packGroupMeansCLE d K).symm h).1) i k - momentMatrix w μX₀ i k| ≤
        c / denom := eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ by
    have hc_ik := (((continuous_id (X := Matrix (Fin (d + 1)) (Fin K) ℝ)).matrix_elem i
      k).continuousAt.comp (continuousAt_momentMatrix w hw hRank)).comp_of_eq hadd_cont hadd0
    exact (Metric.tendsto_nhds.mp hc_ik (c / denom) (by positivity)).mono fun h hh ↦ by
      change dist (momentMatrix w (μX₀ + ((packGroupMeansCLE d K).symm h).1) i k)
        (momentMatrix w (μX₀ + ((packGroupMeansCLE d K).symm 0).1) i k) < c / denom at hh
      rw [hadd0, Real.dist_eq] at hh; exact hh.le
  filter_upwards [hev_det, hev_entry] with h hdet_h hentry_h
  have hdiff_g : g (z₀ + h) - g z₀ = WithLp.toLp 2
      (momentMatrix w (μX₀ + ((packGroupMeansCLE d K).symm h).1) *ᵥ Δ h) := by
    have hp : (packGroupMeansCLE d K).symm (z₀ + h) =
        (μX₀ + ((packGroupMeansCLE d K).symm h).1, μY₀ + ((packGroupMeansCLE d K).symm h).2) := by
      rw [map_add, hz₀_symm]; rfl
    change momentMap w ((packGroupMeansCLE d K).symm (z₀ + h)).1
        ((packGroupMeansCLE d K).symm (z₀ + h)).2 - g z₀ = _
    rw [hgz₀, hp]; dsimp only
    rw [← show (fun k ↦ ((packGroupMeansCLE d K).symm h).2 k -
        ⟪slopeVec β, ((packGroupMeansCLE d K).symm h).1 k⟫_ℝ) = Δ h from
      funext fun k ↦ by simp [Δ]]
    exact momentMap_add_sub_beta w hβ hdet_h
  change ‖g (z₀ + h) + -g z₀ - L h‖ ≤ c * ‖h‖
  rw [← sub_eq_add_neg, show g (z₀ + h) - g z₀ - L h = WithLp.toLp 2
      ((momentMatrix w (μX₀ + ((packGroupMeansCLE d K).symm h).1) - momentMatrix w μX₀) *ᵥ Δ h)
    from by rw [hdiff_g, hL_eq]; ext i; simp only [PiLp.sub_apply, Matrix.sub_mulVec, Pi.sub_apply]]
  refine (norm_euclid_le_sum_abs _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ : Fin (d + 1) ↦ ∑ _ : Fin K, (c / denom) * (C * ‖h‖)) fun i _ ↦ ?_) ?_)
  · simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hentry_h i k) (hΔ_bound h k) (abs_nonneg _) (by positivity))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Nat.cast_nonneg _)).trans_eq (by
        have ⟨hCp, hdp⟩ : 0 < C ∧ 0 < denom := ⟨by positivity, by positivity⟩
        dsimp only [denom]; field_simp [hdp.ne', hCp.ne'])

/-- Fréchet differentiability of the packed moment map at the population conditional means
`(condMeanX P X G, condMeanY P Y G)` under a grouped linear regression model, `Integrable X P`,
`HasFullDesignRank (condMeanX P X G)`, and strictly positive weights `w k > 0`. -/
theorem hasFDerivAt_momentMap_packed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) ↦
        momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2)
      (LinearMap.toContinuousLinearMap
        (momentMapJacobian w (condMeanX P X G) β).toEuclideanLin)
      (packGroupMeans (condMeanX P X G) (condMeanY P Y G)) :=
  hasFDerivAt_momentMap_packed_of_mulVec hw hRank (augDesignMatrix_mulVec_beta h hX)

end MomentMapContinuityAndDerivative

section MethodOfMomentsConsistency

private lemma quadFormSymm_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadFormSymm A v = ∑ r : Fin d, ∑ c : Fin d, v r * v c * A r c := by
  rw [quadFormSymm_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma continuous_joinParam {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ ↦ joinParam p.1 p.2) := by
  simp_rw [joinParam_def]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    Fin.lastCases (by simpa only [Fin.snoc_last] using continuous_snd) (fun j ↦ by
      simp only [Fin.snoc_castSucc]
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_fst : Continuous (Prod.fst : EuclideanSpace ℝ (Fin (d + 1)) × ℝ → _))
      rw [Function.comp_def] at hc; exact hc) i)

/-- Strong consistency of the weighted method-of-moments regression estimator `momentBetaEst` as
`minSampleSize (nx m) (ny m) → ∞` under `Integrable X P` and `HasFullDesignRank`. -/
theorem ae_tendsto_momentBetaEst {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs}
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {nx ny : ℕ → Fin K → ℕ} (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    ∀ᵐ ω ∂Ps, Tendsto (fun m ↦ momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
      atTop (𝓝 β) := by
  filter_upwards [ae_tendsto_sampleGroupMeanX h hX hsamp hmin,
    ae_tendsto_sampleGroupMeanY h hX hsamp hmin] with ω hμX hμY
  have hcomp := (continuousAt_momentMap hw hRank (condMeanY P Y G)).tendsto.comp
    (hμX.prodMk_nhds hμY)
  rw [Function.comp_def, ← mm_ident_beta_weighted h hX hRank hw] at hcomp
  simpa only [momentBetaEst_def] using hcomp

/-- Consistency in probability (`\label{lem:mm_consist}`, regression coefficient part) of
`momentBetaEst` as `minSampleSize (nx m) (ny m) → ∞` under `Integrable X P` and
`HasFullDesignRank`. -/
theorem mm_consist_beta {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {nx ny : ℕ → Fin K → ℕ} (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    TendstoInMeasure Ps
      (fun m ω ↦ momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
      atTop (fun _ ↦ β) :=
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  tendstoInMeasure_of_tendsto_ae
    (fun m ↦ (measurable_momentBetaEst_prefix hs.1 hs.2.1 w (nx m) (ny m)).aestronglyMeasurable)
    (ae_tendsto_momentBetaEst h hX hRank hsamp hw hmin)

/-- Consistency in probability of the unweighted moment estimator
`unweightedMomentMap` as `minSampleSize (nx m) (ny m) → ∞`. -/
theorem mm_consist_beta_unweighted {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop) :
    TendstoInMeasure Ps
      (fun m ω ↦ unweightedMomentMap (sampleGroupMeanX (prefixX Xs (nx m) ω))
        (sampleGroupMeanY (prefixY Ys (ny m) ω))) atTop (fun _ ↦ β) :=
  have hw : ∀ k : Fin K, 0 < uniformGroupWeights K k := fun _ ↦ by
    rw [uniformGroupWeights_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))
  by simpa only [momentBetaEst_def, momentMap_uniformGroupWeights_of_pos (NeZero.pos K)] using
    mm_consist_beta h hX hRank hsamp hw hmin

private lemma cohortWeights_le_one {K : ℕ} (n : Fin K → ℕ) (k : Fin K) :
    cohortWeights n k ≤ 1 := by
  rcases Nat.eq_zero_or_pos (totalObs n) with h0 | hpos
  · rw [cohortWeights_apply, h0, Nat.cast_zero, div_zero]; exact zero_le_one
  · exact (Finset.single_le_sum (fun j _ ↦ cohortWeights_nonneg n j)
      (Finset.mem_univ k)).trans_eq (sum_cohortWeights_eq_one hpos)

private lemma weightedPopVarY_eq_sub_of_sum_eq_one {K : ℕ} {q : Fin K → ℝ}
    (hq : ∑ k : Fin K, q k = 1) (μY σYSq : Fin K → ℝ) :
    weightedPopVarY q μY σYSq = (∑ k : Fin K, q k * σYSq k) +
      (∑ k : Fin K, q k * (μY k) ^ 2) - (∑ k : Fin K, q k * μY k) ^ 2 := by
  rw [weightedPopVarY_apply, weightedMean1D_apply]; set M := ∑ k : Fin K, q k * μY k
  simp_rw [show ∀ k, q k * (μY k - M) ^ 2 = q k * (μY k) ^ 2 - 2 * M * (q k * μY k) +
    M ^ 2 * q k from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hq]; change _ + (_ - 2 * M * M + M ^ 2 * 1) = _; ring

private lemma weightedPopCovX_eq_sub_of_sum_eq_one {d K : ℕ} {q : Fin K → ℝ}
    (hq : ∑ k : Fin K, q k = 1) (μX : Fin K → EuclideanSpace ℝ (Fin d))
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (r c : Fin d) :
    weightedPopCovX q μX ΓX r c = (∑ k : Fin K, q k * ΓX k r c) +
      (∑ k : Fin K, q k * (μX k r * μX k c)) -
        (∑ k : Fin K, q k * μX k r) * (∑ k : Fin K, q k * μX k c) := by
  rw [weightedPopCovX_apply]
  have hc (a : Fin d) : (∑ j : Fin K, q j • μX j) a = ∑ j : Fin K, q j * μX j a := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [smul_eq_mul]
  rw [hc r, hc c]; set Mr := ∑ j : Fin K, q j * μX j r; set Mc := ∑ j : Fin K, q j * μX j c
  simp_rw [show ∀ k, q k * (μX k r - Mr) * (μX k c - Mc) = q k * (μX k r * μX k c) -
    Mc * (q k * μX k r) - Mr * (q k * μX k c) + Mr * Mc * q k from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq]
  change _ + (_ - Mc * Mr - Mr * Mc + Mr * Mc * 1) = _; ring

private lemma abs_sum_weight_mul_le {K : ℕ} {q x : Fin K → ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∀ k, q k ≤ 1) : |∑ k : Fin K, q k * x k| ≤ ∑ k : Fin K, |x k| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul, abs_of_nonneg (hq0 k)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hq1 k) (abs_nonneg _))

private lemma tendsto_weighted_mul_sub {K : ℕ} {q₁ q₂ : ℕ → Fin K → ℝ}
    {u : ℕ → Fin K → ℝ} {u₀ : Fin K → ℝ} (hq₁_nn : ∀ m k, 0 ≤ q₁ m k)
    (hq₁_le : ∀ m k, q₁ m k ≤ 1) (hq_d : ∀ k, Tendsto (fun m ↦ q₁ m k - q₂ m k) atTop (𝓝 0))
    (hu : ∀ k, Tendsto (fun m ↦ u m k) atTop (𝓝 (u₀ k))) :
    Tendsto (fun m ↦ (∑ k : Fin K, q₁ m k * u m k) - ∑ k : Fin K, q₂ m k * u₀ k)
      atTop (𝓝 0) := by
  rw [show (fun m ↦ (∑ k : Fin K, q₁ m k * u m k) - ∑ k : Fin K, q₂ m k * u₀ k) =
      fun m ↦ ∑ k : Fin K, (q₁ m k * (u m k - u₀ k) + (q₁ m k - q₂ m k) * u₀ k) from
    funext fun m ↦ by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have ht := tendsto_finsetSum Finset.univ fun k _ ↦ by
    have h1 : Tendsto (fun m ↦ q₁ m k * (u m k - u₀ k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_) (by simpa only [Real.norm_eq_abs, sub_self,
        abs_zero] using ((hu k).sub (tendsto_const_nhds (x := u₀ k))).norm)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq₁_nn m k)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hq₁_le m k)
    simpa only [add_zero, zero_mul] using h1.add ((hq_d k).mul_const (u₀ k))
  rwa [Finset.sum_const_zero] at ht

private lemma tendsto_weighted_prod_sub {K : ℕ} {q₁ q₂ : ℕ → Fin K → ℝ}
    {a b : ℕ → Fin K → ℝ} {a₀ b₀ : Fin K → ℝ}
    (hq₁_nn : ∀ m k, 0 ≤ q₁ m k) (hq₁_le : ∀ m k, q₁ m k ≤ 1)
    (hq₂_nn : ∀ m k, 0 ≤ q₂ m k) (hq₂_le : ∀ m k, q₂ m k ≤ 1)
    (hq_d : ∀ k, Tendsto (fun m ↦ q₁ m k - q₂ m k) atTop (𝓝 0))
    (ha : ∀ k, Tendsto (fun m ↦ a m k) atTop (𝓝 (a₀ k)))
    (hb : ∀ k, Tendsto (fun m ↦ b m k) atTop (𝓝 (b₀ k))) :
    Tendsto (fun m ↦ (∑ k : Fin K, q₁ m k * a m k) * (∑ k : Fin K, q₁ m k * b m k) -
      (∑ k : Fin K, q₂ m k * a₀ k) * (∑ k : Fin K, q₂ m k * b₀ k)) atTop (𝓝 0) := by
  let A₁ m := ∑ k : Fin K, q₁ m k * a m k; let A₂ m := ∑ k : Fin K, q₂ m k * a₀ k
  let B₁ m := ∑ k : Fin K, q₁ m k * b m k; let B₂ m := ∑ k : Fin K, q₂ m k * b₀ k
  let Mb : ℝ := (∑ k : Fin K, |b₀ k|) + 1
  have hMb : ∀ᶠ m in atTop, ‖(A₁ m - A₂ m) * B₁ m‖ ≤ ‖A₁ m - A₂ m‖ * Mb :=
    ((tendsto_finsetSum Finset.univ fun k _ ↦ (hb k).abs).eventually
      (gt_mem_nhds (lt_add_one _))).mono fun m hm ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sum_weight_mul_le (hq₁_nn m) (hq₁_le m)).trans hm.le) (abs_nonneg _)
  have ht1 : Tendsto (fun m ↦ (A₁ m - A₂ m) * B₁ m) atTop (𝓝 0) :=
    squeeze_zero_norm' hMb (by simpa only [norm_zero, zero_mul] using
      (tendsto_weighted_mul_sub hq₁_nn hq₁_le hq_d ha).norm.mul_const Mb)
  have ht2 : Tendsto (fun m ↦ A₂ m * (B₁ m - B₂ m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) (by simpa only [norm_zero, mul_zero] using
      (tendsto_weighted_mul_sub hq₁_nn hq₁_le hq_d hb).norm.const_mul (∑ k : Fin K, |a₀ k|))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_sum_weight_mul_le (hq₂_nn m) (hq₂_le m)) (abs_nonneg _)
  rw [show (fun m ↦ A₁ m * B₁ m - A₂ m * B₂ m) =
      fun m ↦ (A₁ m - A₂ m) * B₁ m + A₂ m * (B₁ m - B₂ m) from funext fun m ↦ by ring]
  simpa only [add_zero] using ht1.add ht2

/-- Strong consistency of the method-of-moments residual-variance estimator `momentSigmaSqEst` as
`minSampleSize (nx m) (ny m) → ∞` under matched asymptotic cohort proportions
`cohortWeights (nx m) k - cohortWeights (ny m) k → 0`. -/
theorem ae_tendsto_momentSigmaSqEst {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {nx ny : ℕ → Fin K → ℕ} (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (hq : ∀ k, Tendsto (fun m ↦ cohortWeights (nx m) k - cohortWeights (ny m) k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂Ps, Tendsto
      (fun m ↦ momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
      atTop (𝓝 (Var[ε; P])) := by
  have hX_int := hX.integrable one_le_two
  have hpos_obs : ∀ᶠ m in atTop, 0 < totalObs (nx m) ∧ 0 < totalObs (ny m) :=
    (hmin.eventually (eventually_ge_atTop 1)).mono fun m hm ↦ let k₀ : Fin K := ⟨0, NeZero.pos K⟩
      ⟨(hm.trans (minSampleSize_le_nx _ _ k₀)).trans
          (totalObs_apply (nx m) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k₀)),
       (hm.trans (minSampleSize_le_ny _ _ k₀)).trans
          (totalObs_apply (ny m) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k₀))⟩
  filter_upwards [ae_tendsto_sampleGroupMeanX h hX_int hsamp hmin,
    ae_tendsto_sampleGroupMeanY h hX_int hsamp hmin, ae_tendsto_sampleGroupVarY h hX hsamp hmin,
    ae_tendsto_sampleGroupCovX h hX hsamp hmin,
    ae_tendsto_momentBetaEst h hX_int hRank hsamp hw hmin] with ω hμX hμY hσY hΓX hβ
  let qx m := cohortWeights (nx m); let qy m := cohortWeights (ny m)
  have hqx_nn m k := cohortWeights_nonneg (nx m) k; have hqx_le m k := cohortWeights_le_one (nx m) k
  have hqy_nn m k := cohortWeights_nonneg (ny m) k; have hqy_le m k := cohortWeights_le_one (ny m) k
  have hqy0 k : Tendsto (fun m ↦ qy m k - qy m k) atTop (𝓝 0) := by
    simpa only [sub_self] using tendsto_const_nhds
  let μXm m := sampleGroupMeanX (prefixX Xs (nx m) ω)
  let μYm m := sampleGroupMeanY (prefixY Ys (ny m) ω)
  let Am m := weightedPopCovX (qx m) (μXm m) (sampleGroupCovX (prefixX Xs (nx m) ω))
  let A₀m m := weightedPopCovX (qy m) (condMeanX P X G) (condCovX P X G)
  have hvarY_diff : Tendsto (fun m ↦
      weightedPopVarY (qy m) (μYm m) (sampleGroupVarY (prefixY Ys (ny m) ω)) -
        weightedPopVarY (qy m) (condMeanY P Y G) (condVarY P Y G)) atTop (𝓝 0) := by
    simpa only [add_zero, sub_zero] using (((tendsto_weighted_mul_sub hqy_nn hqy_le hqy0
      (tendsto_pi_nhds.mp hσY)).add (tendsto_weighted_mul_sub hqy_nn hqy_le hqy0 fun k ↦
        (tendsto_pi_nhds.mp hμY k).pow 2)).sub (tendsto_weighted_prod_sub hqy_nn hqy_le hqy_nn
          hqy_le hqy0 (tendsto_pi_nhds.mp hμY) (tendsto_pi_nhds.mp hμY))).congr'
      (hpos_obs.mono fun m ⟨_, hny⟩ ↦ by
        have hsy := sum_cohortWeights_eq_one hny
        rw [weightedPopVarY_eq_sub_of_sum_eq_one hsy, weightedPopVarY_eq_sub_of_sum_eq_one hsy]
        simp only [sq]; ring)
  have hcovX_diff (r c : Fin d) : Tendsto (fun m ↦ Am m r c - A₀m m r c) atTop (𝓝 0) := by
    have hμXc a k : Tendsto (fun m ↦ μXm m k a) atTop (𝓝 (condMeanX P X G k a)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.tendsto _).comp (tendsto_pi_nhds.mp hμX k)
    simpa only [add_zero, sub_zero] using (((tendsto_weighted_mul_sub hqx_nn hqx_le hq fun k ↦
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hΓX k) r) c).add
      (tendsto_weighted_mul_sub hqx_nn hqx_le hq fun k ↦ (hμXc r k).mul (hμXc c k))).sub
      (tendsto_weighted_prod_sub hqx_nn hqx_le hqy_nn hqy_le hq (hμXc r) (hμXc c))).congr'
      (hpos_obs.mono fun m ⟨hnx, hny⟩ ↦ by
        dsimp only [Am, A₀m]
        rw [weightedPopCovX_eq_sub_of_sum_eq_one (sum_cohortWeights_eq_one hnx),
          weightedPopCovX_eq_sub_of_sum_eq_one (sum_cohortWeights_eq_one hny)]; ring)
  have hquad_diff : Tendsto (fun m ↦
      quadFormSymm (Am m) (slopeVec (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)))
        - quadFormSymm (A₀m m) (slopeVec β)) atTop (𝓝 0) := by
    let bm m := slopeVec (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
    have hb_coord (r : Fin d) : Tendsto (fun m ↦ bm m r) atTop (𝓝 (slopeVec β r)) := by
      simp_rw [bm, slopeVec_apply]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) r.succ).continuous.tendsto _).comp hβ
    rw [show (fun m ↦ quadFormSymm (Am m) (bm m) - quadFormSymm (A₀m m) (slopeVec β)) =
        fun m ↦ ∑ r : Fin d, ∑ c : Fin d, (bm m r * bm m c * (Am m r c - A₀m m r c) +
          (bm m r * bm m c - slopeVec β r * slopeVec β c) * A₀m m r c) from funext fun m ↦ by
      rw [quadFormSymm_eq_sum, quadFormSymm_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring]
    have ht := tendsto_finsetSum Finset.univ fun r _ ↦ tendsto_finsetSum Finset.univ fun c _ ↦ by
      let M : ℝ := (∑ k : Fin K, |condCovX P X G k r c|) +
        (∑ k : Fin K, |condMeanX P X G k r * condMeanX P X G k c|) +
        (∑ k : Fin K, |condMeanX P X G k r|) * (∑ k : Fin K, |condMeanX P X G k c|)
      have hM : ∀ᶠ m in atTop, ‖(bm m r * bm m c - slopeVec β r * slopeVec β c) * A₀m m r c‖ ≤
          ‖bm m r * bm m c - slopeVec β r * slopeVec β c‖ * M := hpos_obs.mono fun m ⟨_, hny⟩ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_
          (abs_nonneg _)
        dsimp only [A₀m]
        rw [weightedPopCovX_eq_sub_of_sum_eq_one (sum_cohortWeights_eq_one hny)]
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (abs_sum_weight_mul_le (hqy_nn m) (hqy_le m))
          (abs_sum_weight_mul_le (hqy_nn m) (hqy_le m)))) ?_)
        rw [abs_mul]; exact mul_le_mul (abs_sum_weight_mul_le (hqy_nn m) (hqy_le m))
          (abs_sum_weight_mul_le (hqy_nn m) (hqy_le m)) (abs_nonneg _) (by positivity)
      simpa only [mul_zero, add_zero] using
        (((hb_coord r).mul (hb_coord c)).mul (hcovX_diff r c)).add (squeeze_zero_norm' hM (by
          simpa only [sub_self, norm_zero, zero_mul] using (((hb_coord r).mul
            (hb_coord c)).sub
              (tendsto_const_nhds (x := slopeVec β r * slopeVec β c))).norm.mul_const M))
    simp_rw [Finset.sum_const_zero] at ht; exact ht
  have hdiff_zero : Tendsto (fun m ↦
      momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - Var[ε; P])
      atTop (𝓝 0) := by
    simpa only [sub_zero] using (hvarY_diff.sub hquad_diff).congr'
      (hpos_obs.mono fun m ⟨hnx, hny⟩ ↦ by
        rw [momentSigmaSqEst_def, sigmaSqFromMoments_apply,
          pooledSampleVarY_eq_weightedPopVarY hny, pooledSampleCovX_eq_weightedPopCovX hnx,
          ← sigmaSqFromMoments_weightedPop h hX (sum_cohortWeights_eq_one hny),
          sigmaSqFromMoments_apply]; ring)
  simpa using hdiff_zero.add_const (Var[ε; P])

/-- Consistency in probability (`\label{lem:mm_consist}`, residual-variance part) of
`momentSigmaSqEst` as `minSampleSize (nx m) (ny m) → ∞` under matched asymptotic cohort
proportions. -/
theorem mm_consist_sigmaSq {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {nx ny : ℕ → Fin K → ℕ} (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (hq : ∀ k, Tendsto (fun m ↦ cohortWeights (nx m) k - cohortWeights (ny m) k) atTop (𝓝 0)) :
    TendstoInMeasure Ps
      (fun m ω ↦ momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
      atTop (fun _ ↦ Var[ε; P]) :=
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  tendstoInMeasure_of_tendsto_ae
    (fun m ↦ (measurable_momentSigmaSqEst_prefix hs.1 hs.2.1 w (nx m) (ny m)).aestronglyMeasurable)
    (ae_tendsto_momentSigmaSqEst h hX hRank hsamp hw hmin hq)

/-- Joint strong consistency of
`(momentBetaEst, momentSigmaSqEst)` as `minSampleSize (nx m) (ny m) → ∞` under matched
asymptotic cohort proportions. -/
theorem ae_tendsto_mm_consist {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {nx ny : ℕ → Fin K → ℕ} (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (hq : ∀ k, Tendsto (fun m ↦ cohortWeights (nx m) k - cohortWeights (ny m) k) atTop (𝓝 0)) :
    ∀ᵐ ω ∂Ps, Tendsto
      (fun m ↦ joinParam (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
        (momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)))
      atTop (𝓝 (joinParam β (Var[ε; P]))) := by
  filter_upwards [ae_tendsto_momentBetaEst h (hX.integrable one_le_two) hRank hsamp hw hmin,
    ae_tendsto_momentSigmaSqEst h hX hRank hsamp hw hmin hq] with ω hβ hσ
  have hc := continuous_joinParam.continuousAt.tendsto.comp (hβ.prodMk_nhds hσ)
  rw [Function.comp_def] at hc; exact hc

/-- Joint consistency in probability of
`joinParam (momentBetaEst ...) (momentSigmaSqEst ...)` as `minSampleSize (nx m) (ny m) → ∞`
under matched asymptotic cohort proportions. -/
theorem mm_consist {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} [NeZero K] {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {nx ny : ℕ → Fin K → ℕ} (hmin : Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop)
    (hq : ∀ k, Tendsto (fun m ↦ cohortWeights (nx m) k - cohortWeights (ny m) k) atTop (𝓝 0)) :
    TendstoInMeasure Ps
      (fun m ω ↦ joinParam (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω))
        (momentSigmaSqEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω)))
      atTop (fun _ ↦ joinParam β (Var[ε; P])) :=
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  tendstoInMeasure_of_tendsto_ae (fun m ↦ (continuous_joinParam.measurable.comp
    ((measurable_momentBetaEst_prefix hs.1 hs.2.1 w (nx m) (ny m)).prodMk
      (measurable_momentSigmaSqEst_prefix hs.1 hs.2.1 w (nx m) (ny m)))).aestronglyMeasurable)
    (ae_tendsto_mm_consist h hX hRank hsamp hw hmin hq)

/-- Balanced equal-sample-size specialization (`n + 1` observations per group and cohort) of
`mm_consist`, where cohort proportions match automatically. -/
theorem mm_consist_equal {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G))
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) :
    TendstoInMeasure Ps
      (fun n ω ↦ joinParam
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))
        (momentSigmaSqEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω)))
      atTop (fun _ ↦ joinParam β (Var[ε; P])) := by
  have : NeZero K := ⟨by have := le_of_hasFullDesignRank hRank; omega⟩
  exact mm_consist h hX hRank hsamp hw
    (by simpa only [show (fun m ↦ minSampleSize (fun _ : Fin K ↦ m + 1) (fun _ : Fin K ↦ m + 1)) =
        fun m ↦ m + 1 from funext fun m ↦ by rw [minSampleSize_def, Finset.inf'_const, min_self]]
      using tendsto_add_atTop_nat 1)
    (fun _ ↦ by simpa only [sub_self] using tendsto_const_nhds)

end MethodOfMomentsConsistency

section MethodOfMomentsAsymptoticNormality

/-- Asymptotic covariance matrix $\boldsymbol{\Gamma}_{\beta_M} = \mathbf{J}_\theta
\boldsymbol{\Gamma}_\mu \mathbf{J}_\theta^\top$ of the method-of-moments estimator
$\widehat{\boldsymbol{\beta}}^M$ under balanced cohort sampling. -/
noncomputable def momentAsympCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (w : Fin K → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  momentMapJacobian w (condMeanX P X G) β * jointMeanCovMatrix P X Y G *
    (momentMapJacobian w (condMeanX P X G) β)ᵀ

/-- Defining formula for `momentAsympCov`. -/
lemma momentAsympCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (w : Fin K → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    momentAsympCov P X Y G w β =
      momentMapJacobian w (condMeanX P X G) β * jointMeanCovMatrix P X Y G *
        (momentMapJacobian w (condMeanX P X G) β)ᵀ := by rfl

/-- Positive semidefiniteness of `momentAsympCov P X Y G w β` under a grouped linear regression
model with square-integrable covariates `X`. -/
theorem posSemidef_momentAsympCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (w : Fin K → ℝ) :
    (momentAsympCov P X Y G w β).PosSemidef := by
  rw [momentAsympCov_def]; exact posSemidef_mul_mul_transpose (posSemidef_jointMeanCovMatrix h hX) _

private lemma posSemidef_condCovX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) :
    (condCovX P X G k).PosSemidef := by
  have hX_m := (isGroupedLinearModel_iff.mp h).1
  have := isProbabilityMeasure_cond_group h k; rw [condCovX_apply]
  exact TauCeti.posSemidef_covMatrix _
    ((memLp_map_measure_iff aestronglyMeasurable_id hX_m.aemeasurable).mpr (memLp_X_cond h hX k))

private lemma var_le_condVarY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) :
    Var[ε; P] ≤ condVarY P Y G k := by
  have hX_m := (isGroupedLinearModel_iff.mp h).1
  have := isProbabilityMeasure_cond_group h k
  have hmap : MemLp id 2 ((P[|G ⁻¹' {k}]).map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_m.aemeasurable).mpr (memLp_X_cond h hX k)
  rw [condVarY_eq h hX k]
  have hq : 0 ≤ quadFormSymm (condCovX P X G k) (slopeVec β) := by
    rw [condCovX_apply, quadFormSymm_apply, ← TauCeti.covarianceBilin_eq_covMatrix _ hmap]
    exact covarianceBilin_self_nonneg _
  linarith

private lemma posDef_momentJac_fromBlocks {d K : ℕ} {w : Fin K → ℝ}
    {μX : Fin K → EuclideanSpace ℝ (Fin d)} (hw : ∀ k, 0 < w k) (hRank : HasFullDesignRank μX)
    (β : EuclideanSpace ℝ (Fin (d + 1))) {ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hΓ : ∀ k, (ΓX k).PosSemidef) {vY : Fin K → ℝ} (hvY : ∀ k, 0 < vY k) :
    (momentMapJacobian w μX β *
      Matrix.fromBlocks (Matrix.blockDiagonal' ΓX) 0 0 (Matrix.diagonal vY) *
      (momentMapJacobian w μX β)ᵀ).PosDef := by
  let J := momentMapJacobian w μX β
  let S := Matrix.fromBlocks (Matrix.blockDiagonal' ΓX) 0 0 (Matrix.diagonal vY)
  have hS := posSemidef_fromBlocks_zero (posSemidef_blockDiagonal' hΓ)
    (Matrix.PosSemidef.diagonal fun k ↦ (hvY k).le)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_mul_mul_transpose hS J).isHermitian
    fun u hu ↦ ?_
  let v := Jᵀ *ᵥ u; let vX := v ∘ Sum.inl; let vY_vec := v ∘ Sum.inr
  rw [show star u ⬝ᵥ (J * S * Jᵀ) *ᵥ u = v ⬝ᵥ S *ᵥ v by
    simp only [star_trivial, v]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]]
  have hM_mul : (augDesignMatrix μX)ᵀ *ᵥ vY_vec = u := by
    have hmul : momentMatrix w μX * augDesignMatrix μX = 1 := by
      rw [momentMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (augDesignMatrix μX)ᵀ, ← weightedGram_def,
        Matrix.nonsing_inv_mul _ (isUnit_det_weightedGram_of_hasFullDesignRank hw hRank)]
    rw [show vY_vec = (momentMatrix w μX)ᵀ *ᵥ u from funext fun k ↦ by
        simp [vY_vec, v, Matrix.mulVec, dotProduct, J, momentMatrix],
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul, Matrix.transpose_one, Matrix.one_mulVec]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (show vY_vec ≠ 0 from fun h0 ↦
    hu (by rw [h0, Matrix.mulVec_zero] at hM_mul; exact hM_mul.symm))
  have hform : v ⬝ᵥ S *ᵥ v =
      vX ⬝ᵥ (Matrix.blockDiagonal' ΓX *ᵥ vX) + ∑ k : Fin K, vY k * (vY_vec k) ^ 2 := by
    conv_lhs => rw [show v = Sum.elim vX vY_vec from by ext (p | k) <;> rfl]
    simp only [S, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_diagonal]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by dsimp [vX, vY_vec]; ring)
  rw [hform]
  exact add_pos_of_nonneg_of_pos (by simpa only [star_trivial] using
      (posSemidef_blockDiagonal' hΓ).dotProduct_mulVec_nonneg vX)
    (Finset.sum_pos' (fun k _ ↦ mul_nonneg (hvY k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hvY k₀) (sq_pos_of_ne_zero hk₀)⟩)

/-- Strict positive definiteness of `momentAsympCov P X Y G w β` under `HasFullDesignRank`,
strictly positive weights `w k > 0`, square-integrable covariates `X`, and non-degenerate residual
variance `0 < Var[ε; P]`. -/
theorem posDef_momentAsympCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    (hVar : 0 < Var[ε; P]) :
    (momentAsympCov P X Y G w β).PosDef := by
  rw [momentAsympCov_def, jointMeanCovMatrix_def]
  exact posDef_momentJac_fromBlocks hw hRank β (posSemidef_condCovX h hX)
    fun k ↦ lt_of_lt_of_le hVar (var_le_condVarY h hX k)

private lemma momentBetaEst_delta_of_pack_clt
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : Integrable X P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {nx ny : ℕ → Fin K → ℕ}
    {S : Matrix ((Σ _ : Fin K, Fin d) ⊕ Fin K) ((Σ _ : Fin K, Fin d) ⊕ Fin K) ℝ}
    (hS : S.PosSemidef)
    (hclt : TendstoInDistribution
      (fun (m : ℕ) ω ↦ √((m : ℝ) + 1) •
        (packGroupMeans (sampleGroupMeanX (prefixX Xs (nx m) ω))
            (sampleGroupMeanY (prefixY Ys (ny m) ω)) -
          packGroupMeans (condMeanX P X G) (condMeanY P Y G)))
      atTop (id : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) → _) (fun _ ↦ Ps)
      (multivariateGaussian 0 S))
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 1))}
    (hW : HasLaw W (multivariateGaussian 0
      (momentMapJacobian w (condMeanX P X G) β * S *
        (momentMapJacobian w (condMeanX P X G) β)ᵀ)) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √((m : ℝ) + 1) •
        (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - β))
      atTop W (fun _ ↦ Ps) P' := by
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let z₀ := packGroupMeans (condMeanX P X G) (condMeanY P Y G)
  let g : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ momentMap w ((packGroupMeansCLE d K).symm z).1 ((packGroupMeansCLE d K).symm z).2
  let TStar m ω := packGroupMeans (sampleGroupMeanX (prefixX Xs (nx m) ω))
    (sampleGroupMeanY (prefixY Ys (ny m) ω))
  have hsymm a b : (packGroupMeansCLE d K).symm (packGroupMeans a b) = (a, b) := by
    rw [← packGroupMeansCLE_apply (a, b)]; exact (packGroupMeansCLE d K).symm_apply_apply (a, b)
  have hc2 : ContDiffAt ℝ 2 g z₀ := contDiffAt_momentMap_packed hw hRank (condMeanY P Y G)
  have hdelta := tendstoInDistribution_delta_moving_center hS tendsto_const_nhds hclt HasLaw.id
    (fun m ↦ by
      rw [show (fun ω ↦ g (TStar m ω)) = fun ω ↦ momentBetaEst w (prefixX Xs (nx m) ω)
          (prefixY Ys (ny m) ω) from funext fun ω ↦ by
        dsimp only [g, TStar]; rw [hsymm, momentBetaEst_def]]
      exact (measurable_momentBetaEst_prefix hs.1 hs.2.1 w _ _).aemeasurable)
    ((hc2.eventually (by decide)).mono fun _ hx ↦ hx.differentiableAt (by decide))
    (hc2.fderiv_right (m := 1) (by decide)).continuousAt
    (hasFDerivAt_momentMap_packed h hX hRank hw).fderiv hW
  rwa [← show (fun (m : ℕ) ω ↦ √((m : ℝ) + 1) • (g (TStar m ω) - g z₀)) = fun (m : ℕ) ω ↦
      √((m : ℝ) + 1) • (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - β) from
    funext fun m ↦ funext fun ω ↦ by
      dsimp only [g, TStar, z₀]; rw [hsymm, hsymm, momentBetaEst_def,
        ← mm_ident_beta_weighted h hX hRank hw]]

/-- **Asymptotic normality of the method-of-moments estimator**:
under a grouped linear regression model, `MemLp X 2 P`, `HasFullDesignRank`, and strictly positive
weights `w k > 0`, `√(n + 1) • (momentBetaEst ... - β)` converges in distribution to
`multivariateGaussian 0 (momentAsympCov P X Y G w β)`. -/
theorem prop_mm_asympt_norm
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K} {ε : Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 1))}
    (hW : HasLaw W (multivariateGaussian 0 (momentAsympCov P X Y G w β)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) •
        (momentBetaEst w (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) - β))
      atTop W (fun _ ↦ Ps) P' :=
  momentBetaEst_delta_of_pack_clt h (hX.integrable one_le_two) hRank hw hsamp
    (posSemidef_jointMeanCovMatrix h hX)
    (sample_groupMeans_tendstoInDistribution_multivariateGaussian h hX hsamp
      (HasLaw.id (μ := multivariateGaussian 0 (jointMeanCovMatrix P X Y G))))
    (by simpa only [momentAsympCov_def] using hW)

end MethodOfMomentsAsymptoticNormality

section GeneralizedSamplingRates

/-- Asymptotic covariance matrix $\boldsymbol{\Gamma}_\mu(r_x, r_y)$ of packed sample group means
under generalized sampling rates $n_x^k(m) / (m + 1) \to r_{x,k} > 0$ and
$n_y^k(m) / (m + 1) \to r_{y,k} > 0$. -/
noncomputable def jointMeanCovMatrixRates {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (rx ry : Fin K → ℝ) :
    Matrix ((Σ _ : Fin K, Fin d) ⊕ Fin K) ((Σ _ : Fin K, Fin d) ⊕ Fin K) ℝ :=
  Matrix.fromBlocks (Matrix.blockDiagonal' fun k ↦ (rx k)⁻¹ • condCovX P X G k) 0 0
    (Matrix.diagonal fun k ↦ (ry k)⁻¹ * condVarY P Y G k)

/-- Defining formula for `jointMeanCovMatrixRates`. -/
lemma jointMeanCovMatrixRates_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (rx ry : Fin K → ℝ) :
    jointMeanCovMatrixRates P X Y G rx ry = Matrix.fromBlocks
      (Matrix.blockDiagonal' fun k ↦ (rx k)⁻¹ • condCovX P X G k) 0 0
      (Matrix.diagonal fun k ↦ (ry k)⁻¹ * condVarY P Y G k) := by rfl

/-- Asymptotic covariance matrix of $\sqrt{m + 1}(\widehat{\boldsymbol{\beta}}^M -
\boldsymbol{\beta})$ under generalized sampling rates `(rx, ry)`. -/
noncomputable def momentAsympCovRates {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (w rx ry : Fin K → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  momentMapJacobian w (condMeanX P X G) β * jointMeanCovMatrixRates P X Y G rx ry *
    (momentMapJacobian w (condMeanX P X G) β)ᵀ

/-- Defining formula for `momentAsympCovRates`. -/
lemma momentAsympCovRates_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d K : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (w rx ry : Fin K → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1))) :
    momentAsympCovRates P X Y G w rx ry β =
      momentMapJacobian w (condMeanX P X G) β * jointMeanCovMatrixRates P X Y G rx ry *
        (momentMapJacobian w (condMeanX P X G) β)ᵀ := by rfl

private lemma posSemidef_jointMeanCovMatrixRates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    {rx ry : Fin K → ℝ} (hrx : ∀ k, 0 ≤ rx k) (hry : ∀ k, 0 ≤ ry k) :
    (jointMeanCovMatrixRates P X Y G rx ry).PosSemidef := by
  rw [jointMeanCovMatrixRates_def]
  exact posSemidef_fromBlocks_zero
    (posSemidef_blockDiagonal' fun k ↦ (posSemidef_condCovX h hX k).smul (inv_nonneg.mpr (hrx k)))
    (Matrix.PosSemidef.diagonal fun k ↦ mul_nonneg (inv_nonneg.mpr (hry k))
      (condVarY_apply P Y G k ▸ variance_nonneg _ _))

/-- Positive semidefiniteness of `momentAsympCovRates` for nonnegative sampling rates. -/
theorem posSemidef_momentAsympCovRates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (w : Fin K → ℝ)
    {rx ry : Fin K → ℝ} (hrx : ∀ k, 0 ≤ rx k) (hry : ∀ k, 0 ≤ ry k) :
    (momentAsympCovRates P X Y G w rx ry β).PosSemidef := by
  rw [momentAsympCovRates_def]
  exact posSemidef_mul_mul_transpose (posSemidef_jointMeanCovMatrixRates h hX hrx hry) _

/-- Strict positive definiteness of `momentAsympCovRates` under `HasFullDesignRank`,
strictly positive weights `w k > 0`, strictly positive sampling rates `rx k, ry k > 0`,
square-integrable covariates `X`, and non-degenerate residual variance `0 < Var[ε; P]`. -/
theorem posDef_momentAsympCovRates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w rx ry : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hrx : ∀ k, 0 < rx k) (hry : ∀ k, 0 < ry k)
    (hVar : 0 < Var[ε; P]) :
    (momentAsympCovRates P X Y G w rx ry β).PosDef := by
  rw [momentAsympCovRates_def, jointMeanCovMatrixRates_def]
  exact posDef_momentJac_fromBlocks hw hRank β
    (fun k ↦ (posSemidef_condCovX h hX k).smul (inv_nonneg.mpr (hrx k).le))
    (fun k ↦ mul_pos (inv_pos.mpr (hry k)) (lt_of_lt_of_le hVar (var_le_condVarY h hX k)))

private lemma eventually_rate_bounds {K : ℕ} {n : ℕ → Fin K → ℕ} {r : Fin K → ℝ}
    (hr_pos : ∀ k, 0 < r k) (rMin rMax : ℝ) (hr_min : ∀ k, rMin ≤ r k) (hr_max : ∀ k, r k ≤ rMax)
    (hr : ∀ k, Tendsto (fun m ↦ (n m k : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (r k))) :
    ∀ᶠ (m : ℕ) in atTop, ∀ k : Fin K,
      (rMin / 2) * ((m : ℝ) + 1) ≤ (n m k : ℝ) ∧ (n m k : ℝ) ≤ (2 * rMax) * ((m : ℝ) + 1) := by
  rw [eventually_all]; intro k
  filter_upwards [(hr k).eventually (Ioo_mem_nhds (half_lt_self (hr_pos k))
    (lt_add_of_pos_left _ (hr_pos k)))] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hr_min k) zero_le_two)
      hm_pos.le).trans ((le_div_iff₀ hm_pos).mp hm.1.le),
    ((div_le_iff₀ hm_pos).mp hm.2.le).trans
      (mul_le_mul_of_nonneg_right (by linarith [hr_max k]) hm_pos.le)⟩

/-- Converging positive sampling rates `nx m k / (m + 1) → rx k > 0` and
`ny m k / (m + 1) → ry k > 0` imply both `minSampleSize (nx m) (ny m) → ∞` and the eventual
bounded-ratio condition `\eqref{hyp:sampling_rate}`. -/
theorem sampling_rate_bounds_of_samplingRates {K : ℕ} [NeZero K]
    {nx ny : ℕ → Fin K → ℕ} {rx ry : Fin K → ℝ}
    (hrx_pos : ∀ k, 0 < rx k) (hry_pos : ∀ k, 0 < ry k)
    (hrx : ∀ k, Tendsto (fun m ↦ (nx m k : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (rx k)))
    (hry : ∀ k, Tendsto (fun m ↦ (ny m k : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (ry k))) :
    Tendsto (fun m ↦ minSampleSize (nx m) (ny m)) atTop atTop ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ m in atTop,
        c ≤ ((max (Finset.univ.sup' Finset.univ_nonempty (nx m))
              (Finset.univ.sup' Finset.univ_nonempty (ny m)) : ℕ) : ℝ) /
            (minSampleSize (nx m) (ny m) : ℝ) ∧
        ((max (Finset.univ.sup' Finset.univ_nonempty (nx m))
              (Finset.univ.sup' Finset.univ_nonempty (ny m)) : ℕ) : ℝ) /
            (minSampleSize (nx m) (ny m) : ℝ) ≤ C := by
  let rMin := min (Finset.univ.inf' Finset.univ_nonempty rx)
    (Finset.univ.inf' Finset.univ_nonempty ry)
  let rMax := max (Finset.univ.sup' Finset.univ_nonempty rx)
    (Finset.univ.sup' Finset.univ_nonempty ry)
  have hrMin_pos : 0 < rMin := lt_min
    (by obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty rx
        exact hk ▸ hrx_pos k)
    (by obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ry
        exact hk ▸ hry_pos k)
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  have hrMin_le : rMin ≤ rMax := ((min_le_left _ _).trans (Finset.inf'_le rx
    (Finset.mem_univ k₀))).trans ((Finset.le_sup' rx (Finset.mem_univ k₀)).trans (le_max_left _ _))
  have hrMax_nn : 0 ≤ rMax := hrMin_pos.le.trans hrMin_le
  have hbx := eventually_rate_bounds hrx_pos rMin rMax
    (fun k ↦ (min_le_left _ _).trans (Finset.inf'_le rx (Finset.mem_univ k)))
    (fun k ↦ (Finset.le_sup' rx (Finset.mem_univ k)).trans (le_max_left _ _)) hrx
  have hby := eventually_rate_bounds hry_pos rMin rMax
    (fun k ↦ (min_le_right _ _).trans (Finset.inf'_le ry (Finset.mem_univ k)))
    (fun k ↦ (Finset.le_sup' ry (Finset.mem_univ k)).trans (le_max_right _ _)) hry
  have hev_min : ∀ᶠ (m : ℕ) in atTop,
      (rMin / 2) * ((m : ℝ) + 1) ≤ (minSampleSize (nx m) (ny m) : ℝ) := by
    filter_upwards [hbx, hby] with m hmx hmy; rw [minSampleSize_def]
    rcases min_cases (Finset.univ.inf' Finset.univ_nonempty (nx m))
        (Finset.univ.inf' Finset.univ_nonempty (ny m)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (nx m)
      rw [hm, hk]; exact (hmx k).1
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (ny m)
      rw [hm, hk]; exact (hmy k).1
  refine ⟨tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop hev_min
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (half_pos hrMin_pos))),
    1, 4 * rMax / rMin, zero_lt_one, (one_le_div hrMin_pos).mpr (by linarith), ?_⟩
  filter_upwards [hbx, hby, hev_min] with m hmx hmy hmin_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlb_pos : 0 < (rMin / 2) * ((m : ℝ) + 1) := mul_pos (half_pos hrMin_pos) hm_pos
  have hmax_hi : ((max (Finset.univ.sup' Finset.univ_nonempty (nx m))
      (Finset.univ.sup' Finset.univ_nonempty (ny m)) : ℕ) : ℝ) ≤ (2 * rMax) * ((m : ℝ) + 1) := by
    rcases max_cases (Finset.univ.sup' Finset.univ_nonempty (nx m))
        (Finset.univ.sup' Finset.univ_nonempty (ny m)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (nx m)
      rw [hm, hk]; exact (hmx k).2
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ny m)
      rw [hm, hk]; exact (hmy k).2
  refine ⟨(one_le_div (lt_of_lt_of_le hlb_pos hmin_lo)).mpr (Nat.cast_le.mpr
      ((minSampleSize_le_nx _ _ k₀).trans ((Finset.le_sup' _ (Finset.mem_univ k₀)).trans
        (le_max_left _ _)))),
    (div_le_div₀ (mul_nonneg (mul_nonneg zero_le_two hrMax_nn) hm_pos.le)
      hmax_hi hlb_pos hmin_lo).trans_eq (by field_simp [hrMin_pos.ne', hm_pos.ne']; ring)⟩

private lemma measurable_seq_finiteMean_gen {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {f : α → EuclideanSpace ℝ ι} (hf : Measurable f) (n : ℕ) :
    Measurable (fun seq : ℕ → α ↦ TauCeti.finiteMean ℝ (fun i : Fin n ↦ f (seq i.1))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  exact (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
    hf.comp (measurable_pi_apply i.1)).const_smul ((n : ℝ)⁻¹)

private lemma tendstoInDistribution_cohortStat_pi_rates
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {Ps : Measure Ωs} [IsProbabilityMeasure Ps] {K : ℕ} {α ιZ : Type*}
    [MeasurableSpace α] [Fintype ιZ] [DecidableEq ιZ]
    {Z : Ω → α} {μZ : Fin K → Measure Ω} (hZ_meas : Measurable Z)
    {Zs : Fin K → ℕ → Ωs → α} (hZs_meas : ∀ k i, Measurable (Zs k i))
    (hZs_indep : ∀ k, iIndepFun (Zs k) Ps) (hZs_law : ∀ k i, HasLaw (Zs k i) ((μZ k).map Z) Ps)
    {fZ : Fin K → α → EuclideanSpace ℝ ιZ} (hfZ_meas : ∀ k, Measurable (fZ k))
    (hfZ_Lp : ∀ k, MemLp (fun ω ↦ fZ k (Z ω)) 2 (μZ k))
    {n : ℕ → Fin K → ℕ} {r : Fin K → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr : ∀ k, Tendsto (fun m ↦ (n m k : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (r k))) :
    TendstoInDistribution
      (fun (m : ℕ) (ωZ : Fin K → ℕ → α) ↦ WithLp.toLp 2 fun p : Σ _ : Fin K, ιZ ↦
        √((m : ℝ) + 1) *
          (TauCeti.finiteMean ℝ (fun i : Fin (n m p.1) ↦ fZ p.1 (ωZ p.1 i.1)) p.2 -
            (∫ ω', fZ p.1 (Z ω') ∂(μZ p.1)) p.2))
      atTop (id : EuclideanSpace ℝ (Σ _ : Fin K, ιZ) → EuclideanSpace ℝ (Σ _ : Fin K, ιZ))
      (fun _ ↦ Measure.pi fun k ↦ Ps.map (fun ω i ↦ Zs k i ω))
      (multivariateGaussian 0 (Matrix.blockDiagonal' fun k ↦
        (r k)⁻¹ • TauCeti.covMatrix ((μZ k).map fun ω ↦ fZ k (Z ω)))) := by
  have _ k : IsProbabilityMeasure (μZ k) := ⟨by
    have h1 := congrArg (· Set.univ) (hZs_law k 0).map_eq.symm
    rw [Measure.map_apply hZ_meas .univ, Measure.map_apply (hZs_meas k 0) .univ,
      Set.preimage_univ, Set.preimage_univ] at h1; exact h1.trans measure_univ⟩
  let covf k := TauCeti.covMatrix ((μZ k).map fun ω ↦ fZ k (Z ω)); let covr k := (r k)⁻¹ • covf k
  let seqM k : Measurable (fun (ω : Ωs) (i : ℕ) ↦ Zs k i ω) := measurable_pi_iff.mpr (hZs_meas k)
  let μk k := Ps.map (fun ω i ↦ Zs k i ω)
  have _ k : IsProbabilityMeasure (μk k) :=
    (Measure.isProbabilityMeasure_map_iff (seqM k).aemeasurable).mpr inferInstance
  let S (k : Fin K) (m : ℕ) (seq : ℕ → α) : EuclideanSpace ℝ ιZ :=
    √((m : ℝ) + 1) • (TauCeti.finiteMean ℝ (fun i : Fin (n m k) ↦ fZ k (seq i.1)) -
      ∫ ω', fZ k (Z ω') ∂(μZ k))
  have hS_m k (m : ℕ) : Measurable (S k m) :=
    ((measurable_seq_finiteMean_gen (hfZ_meas k) (n m k)).sub_const _).const_smul
      (√((m : ℝ) + 1))
  have hclt k : TendstoInDistribution (S k) atTop
      (id : EuclideanSpace ℝ ιZ → EuclideanSpace ℝ ιZ) (fun _ ↦ μk k)
      (multivariateGaussian 0 (covr k)) := by
    let W : ℕ → Ωs → EuclideanSpace ℝ ιZ := fun i ω ↦ fZ k (Zs k i ω)
    have hcov_eq : TauCeti.covMatrix (Ps.map (W 0)) = covf k := by
      simp only [covf]; congr 1; change Ps.map (fZ k ∘ Zs k 0) = (μZ k).map (fZ k ∘ Z)
      rw [← Measure.map_map (hfZ_meas k) (hZs_meas k 0), ← Measure.map_map (hfZ_meas k) hZ_meas,
        (hZs_law k 0).map_eq]
    have hmean_eq : ∫ ω', W 0 ω' ∂Ps = ∫ ω', fZ k (Z ω') ∂(μZ k) := by
      rw [← integral_map (hZs_meas k 0).aemeasurable (hfZ_meas k).aestronglyMeasurable,
        (hZs_law k 0).map_eq, integral_map hZ_meas.aemeasurable (hfZ_meas k).aestronglyMeasurable]
    have hn_top : Tendsto (fun m ↦ n m k) atTop atTop := tendsto_natCast_atTop_iff.mp
      (tendsto_atTop_mono' atTop ((hr k).eventually (lt_mem_nhds (half_lt_self (hr_pos k))) |>.mono
          fun m hm ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hm.le)
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (half_pos (hr_pos k))))
    have hclt0 := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      ((hZs_indep k).comp (fun _ z ↦ fZ k z) (fun _ ↦ hfZ_meas k))
      (fun i ↦ ⟨((hfZ_meas k).comp (hZs_meas k i)).aemeasurable,
        ((hfZ_meas k).comp (hZs_meas k 0)).aemeasurable, by
        change Ps.map (fZ k ∘ Zs k i) = Ps.map (fZ k ∘ Zs k 0)
        rw [← Measure.map_map (hfZ_meas k) (hZs_meas k i), ← Measure.map_map (hfZ_meas k)
          (hZs_meas k 0), (hZs_law k i).map_eq, (hZs_law k 0).map_eq]⟩)
      ((memLp_map_measure_iff (hfZ_meas k).aestronglyMeasurable (hZs_meas k 0).aemeasurable).mp
        ((hZs_law k 0).map_eq ▸ (memLp_map_measure_iff (hfZ_meas k).aestronglyMeasurable
          hZ_meas.aemeasurable).mpr (hfZ_Lp k)))
      (hcov_eq ▸ HasLaw.id (μ := multivariateGaussian 0 (covf k)))
    have hT : TendstoInDistribution (fun m ω ↦ (√(n m k : ℝ))⁻¹ •
        (∑ i ∈ Finset.range (n m k), W i ω - (n m k : ℝ) • ∫ ω', W 0 ω' ∂Ps)) atTop
        (id : EuclideanSpace ℝ ιZ → EuclideanSpace ℝ ιZ) (fun _ ↦ Ps)
        (multivariateGaussian 0 (covf k)) := hcov_eq ▸ ⟨fun m ↦ hclt0.forall_aemeasurable (n m k),
      hclt0.aemeasurable_limit, hclt0.tendsto.comp hn_top⟩
    let s (m : ℕ) : ℝ := √(((m : ℝ) + 1) / (n m k : ℝ))
    have h_sl := hT.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := √((r k)⁻¹))
      (g := fun p : EuclideanSpace ℝ ιZ × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst)
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ tendsto_const_nhds.congr'
        ((Metric.tendsto_nhds.mp (((hr k).inv₀ (hr_pos k).ne').sqrt.congr fun m ↦
          congrArg Real.sqrt (inv_div (n m k : ℝ) ((m : ℝ) + 1))) ε hε).mono fun m hm ↦ by
            dsimp only; rw [Set.eq_empty_of_forall_notMem
              (s := {ω : Ωs | ε ≤ dist (s m) (√((r k)⁻¹))}) fun _ hge ↦ not_lt_of_ge hge hm,
              measureReal_empty])
    have heq : ∀ᶠ m in atTop, ∀ ω, s m • ((√(n m k : ℝ))⁻¹ •
        (∑ i ∈ Finset.range (n m k), W i ω - (n m k : ℝ) • ∫ ω', W 0 ω' ∂Ps)) =
        S k m (fun i ↦ Zs k i ω) := by
      filter_upwards [hn_top.eventually (eventually_ge_atTop 1)] with m hm ω; ext a
      have hpos : (0 : ℝ) < (n m k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      simp only [S, W, s, hmean_eq, PiLp.smul_apply, PiLp.sub_apply, finiteMean_apply,
        Fintype.card_fin, smul_eq_mul, ← Fin.sum_univ_eq_sum_range, WithLp.ofLp_sum,
        Finset.sum_apply]
      rw [Real.sqrt_div (by positivity)]; field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
      rw [Real.sq_sqrt hpos.le]
    have hshift := h_sl.congr' (fun m ↦ ((hS_m k m).comp (seqM k)).aemeasurable)
      (heq.mono fun _ hm ↦ Filter.Eventually.of_forall hm) (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hpm : (⟨(multivariateGaussian 0 (covf k)).map (fun z ↦ √((r k)⁻¹) • z),
          (Measure.isProbabilityMeasure_map_iff hshift.aemeasurable_limit).mpr inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ιZ)) =
        ⟨(multivariateGaussian 0 (covr k)).map id, inferInstance⟩ := Subtype.ext (by
      simpa only [zero_add, smul_zero, Real.sq_sqrt (inv_nonneg.mpr (hr_pos k).le), Measure.map_id]
        using TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ιZ)
          (posSemidef_covMatrix_map (hfZ_Lp k)) 0 (√((r k)⁻¹)))
    exact ⟨fun m ↦ (hS_m k m).aemeasurable, aemeasurable_id,
      (hpm ▸ hshift.tendsto).congr fun m ↦ Subtype.ext (Measure.map_map (hS_m k m) (seqM k)).symm⟩
  have hpi := tendstoInDistribution_pi_multivariateGaussian
    (fun k ↦ (posSemidef_covMatrix_map (hfZ_Lp k)).smul (inv_nonneg.mpr (hr_pos k).le)) hclt
    (fun k ↦ HasLaw.id (μ := multivariateGaussian 0 (covr k)))
    (HasLaw.id (μ := multivariateGaussian (WithLp.toLp 2 fun _ : Σ _ : Fin K, ιZ ↦ 0)
      (Matrix.blockDiagonal' covr)))
  rwa [← show (fun (m : ℕ) (ωZ : Fin K → ℕ → α) ↦ WithLp.toLp 2 fun p : Σ _ : Fin K, ιZ ↦
        S p.1 m (ωZ p.1) p.2) = fun (m : ℕ) (ωZ : Fin K → ℕ → α) ↦ WithLp.toLp 2 fun p ↦
      √((m : ℝ) + 1) *
        (TauCeti.finiteMean ℝ (fun i : Fin (n m p.1) ↦ fZ p.1 (ωZ p.1 i.1)) p.2 -
          (∫ ω', fZ p.1 (Z ω') ∂(μZ p.1)) p.2) from by ext m ωZ p; simp [S, smul_eq_mul],
    ← show (WithLp.toLp 2 fun _ : Σ _ : Fin K, ιZ ↦ (0 : ℝ)) = 0 from by ext p; rfl]

/-- **Asymptotic normality under generalized sampling rates**:
if `nx m k / (m + 1) → rx k > 0` and `ny m k / (m + 1) → ry k > 0`, then
`√(m + 1) • (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - β)` converges in
distribution to `multivariateGaussian 0 (momentAsympCovRates P X Y G w rx ry β)`. -/
theorem momentBetaEst_tendstoInDistribution_of_samplingRates
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys)
    {nx ny : ℕ → Fin K → ℕ} {rx ry : Fin K → ℝ}
    (hrx_pos : ∀ k, 0 < rx k) (hry_pos : ∀ k, 0 < ry k)
    (hrx : ∀ k, Tendsto (fun m ↦ (nx m k : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (rx k)))
    (hry : ∀ k, Tendsto (fun m ↦ (ny m k : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (ry k)))
    {W : Ω' → EuclideanSpace ℝ (Fin (d + 1))}
    (hW : HasLaw W (multivariateGaussian 0 (momentAsympCovRates P X Y G w rx ry β)) P') :
    TendstoInDistribution
      (fun (m : ℕ) ω ↦ √((m : ℝ) + 1) •
        (momentBetaEst w (prefixX Xs (nx m) ω) (prefixY Ys (ny m) ω) - β))
      atTop W (fun _ ↦ Ps) P' := by
  obtain ⟨hX_meas, hY_meas, _, _, _, _, _, _, _⟩ := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let fY : Fin K → ℝ → EuclideanSpace ℝ Unit := fun _ y ↦ WithLp.toLp 2 fun _ : Unit ↦ y
  have hfY_m k : Measurable (fY k) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hfX_Lp k : MemLp (fun ω ↦ id (X ω)) 2 (P[|G ⁻¹' {k}]) := memLp_X_cond h hX k
  have hfY_Lp k : MemLp (fun ω ↦ fY k (Y ω)) 2 (P[|G ⁻¹' {k}]) := by
    let emb : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single () (1 : ℝ))
    rw [show (fun ω ↦ fY k (Y ω)) = fun ω ↦ emb (Y ω) from funext fun ω ↦ by ext u; simp [fY, emb]]
    exact emb.comp_memLp' (memLp_Y_cond h hX k)
  let covX k := (rx k)⁻¹ • TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ id (X ω))
  let covY k := (ry k)⁻¹ • TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ fY k (Y ω))
  let S₀ := Matrix.fromBlocks (Matrix.blockDiagonal' covX) 0 0 (Matrix.blockDiagonal' covY)
  have hS₀_pos : S₀.PosSemidef := posSemidef_fromBlocks_zero
    (posSemidef_blockDiagonal' fun k ↦ (posSemidef_covMatrix_map (hfX_Lp k)).smul
      (inv_nonneg.mpr (hrx_pos k).le))
    (posSemidef_blockDiagonal' fun k ↦ (posSemidef_covMatrix_map (hfY_Lp k)).smul
      (inv_nonneg.mpr (hry_pos k).le))
  let seqX k : Measurable (fun (ω : Ωs) (i : ℕ) ↦ Xs k i ω) := measurable_pi_iff.mpr (hs.1 k)
  let seqY k : Measurable (fun (ω : Ωs) (i : ℕ) ↦ Ys k i ω) := measurable_pi_iff.mpr (hs.2.1 k)
  let μXk k := Ps.map (fun ω i ↦ Xs k i ω); let μYk k := Ps.map (fun ω i ↦ Ys k i ω)
  have _ k : IsProbabilityMeasure (μXk k) :=
    (Measure.isProbabilityMeasure_map_iff (seqX k).aemeasurable).mpr inferInstance
  have _ k : IsProbabilityMeasure (μYk k) :=
    (Measure.isProbabilityMeasure_map_iff (seqY k).aemeasurable).mpr inferInstance
  have h0_elim : (WithLp.toLp 2 (Sum.elim (0 : EuclideanSpace ℝ (Σ _ : Fin K, Fin d)).ofLp
      (0 : EuclideanSpace ℝ (Σ _ : Fin K, Unit)).ofLp) :
      EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Unit))) = 0 := by ext (p | q) <;> rfl
  let idx : (Σ _ : Fin K, Fin d) ⊕ Fin K → (Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Unit) :=
    Sum.elim Sum.inl fun k ↦ Sum.inr ⟨k, ()⟩
  let reidx : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ (Σ _ : Fin K, Unit)) →
      EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K) := fun z ↦ WithLp.toLp 2 fun u ↦ z (idx u)
  have hreidx_c : Continuous reidx := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) (idx u)).continuous)
  have htd := (tendstoInDistribution_prod_multivariateGaussian
    (posSemidef_blockDiagonal' fun k ↦ (posSemidef_covMatrix_map (hfX_Lp k)).smul
      (inv_nonneg.mpr (hrx_pos k).le))
    (posSemidef_blockDiagonal' fun k ↦ (posSemidef_covMatrix_map (hfY_Lp k)).smul
      (inv_nonneg.mpr (hry_pos k).le))
    (tendstoInDistribution_cohortStat_pi_rates hX_meas hs.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
      (fun _ ↦ measurable_id) hfX_Lp hrx_pos hrx)
    (tendstoInDistribution_cohortStat_pi_rates hY_meas hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      hfY_m hfY_Lp hry_pos hry)
    (HasLaw.id (μ := multivariateGaussian 0 (Matrix.blockDiagonal' covX)))
    (HasLaw.id (μ := multivariateGaussian 0 (Matrix.blockDiagonal' covY)))
    (h0_elim ▸ HasLaw.id (μ := multivariateGaussian 0 S₀))).continuous_comp hreidx_c
  rw [h0_elim] at htd
  let φX : Ωs → Fin K → ℕ → EuclideanSpace ℝ (Fin d) := fun ω k i ↦ Xs k i ω
  let φY : Ωs → Fin K → ℕ → ℝ := fun ω k i ↦ Ys k i ω
  have hφX_m : Measurable φX := measurable_pi_iff.mpr seqX
  have hφY_m : Measurable φY := measurable_pi_iff.mpr seqY
  have hmap_prod : Ps.map (fun ω ↦ (φX ω, φY ω)) = (Measure.pi μXk).prod (Measure.pi μYk) := by
    rw [← (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (seqX k).aemeasurable).mp hs.2.2.2.1,
      ← (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (seqY k).aemeasurable).mp hs.2.2.2.2.1]
    exact (indepFun_iff_map_prod_eq_prod_map_map hφX_m.aemeasurable hφY_m.aemeasurable).mp
      hs.2.2.1
  let stat (m : ℕ) (p : (Fin K → ℕ → EuclideanSpace ℝ (Fin d)) × (Fin K → ℕ → ℝ)) :=
    reidx (WithLp.toLp 2 (Sum.elim
      (fun q : Σ _ : Fin K, Fin d ↦ √((m : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (nx m q.1) ↦ p.1 q.1 i.1) q.2 -
          (∫ ω', id (X ω') ∂(P[|G ⁻¹' {q.1}])) q.2))
      (fun q : Σ _ : Fin K, Unit ↦ √((m : ℝ) + 1) * (TauCeti.finiteMean ℝ
        (fun i : Fin (ny m q.1) ↦ fY q.1 (p.2 q.1 i.1)) q.2 -
          (∫ ω', fY q.1 (Y ω') ∂(P[|G ⁻¹' {q.1}])) q.2))))
  have hstat_m m : Measurable (stat m) :=
    hreidx_c.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr
      fun | Sum.inl ⟨k, j⟩ => (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
          ((measurable_seq_finiteMean_gen measurable_id (nx m k)).comp
            ((measurable_pi_apply k).comp measurable_fst))).sub_const _).const_mul _
          | Sum.inr ⟨k, j⟩ => (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
          ((measurable_seq_finiteMean_gen (hfY_m k) (ny m k)).comp
            ((measurable_pi_apply k).comp measurable_snd))).sub_const _).const_mul _))
  have hmap_law : (multivariateGaussian 0 S₀).map (reidx ∘ id) =
      multivariateGaussian 0 (jointMeanCovMatrixRates P X Y G rx ry) := by
    rw [Function.comp_id, TauCeti.Probability.map_comp_multivariateGaussian 0 hS₀_pos idx]
    have hsub_eq : S₀.submatrix idx idx = jointMeanCovMatrixRates P X Y G rx ry := by
      ext u v; rcases u with ⟨k₁, j₁⟩ | k₁ <;> rcases v with ⟨k₂, j₂⟩ | k₂
      · rcases eq_or_ne k₁ k₂ with rfl | hk <;> simp [S₀, idx, covX, condCovX_apply,
          jointMeanCovMatrixRates_def, Matrix.blockDiagonal'_apply, *]
      · simp [S₀, idx, jointMeanCovMatrixRates_def]
      · simp [S₀, idx, jointMeanCovMatrixRates_def]
      · rcases eq_or_ne k₁ k₂ with rfl | hk
        · have := isProbabilityMeasure_cond_group h k₁
          have hcov_Y : TauCeti.covMatrix ((P[|G ⁻¹' {k₁}]).map fun ω ↦ fY k₁ (Y ω)) () () =
              condVarY P Y G k₁ := by
            rw [covMatrix_map_apply (hfY_Lp k₁) () (), condVarY_apply]
            exact covariance_self hY_meas.aemeasurable
          simp only [S₀, idx, Matrix.submatrix_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
            Matrix.blockDiagonal'_apply, dite_true, cast_eq, covY, Matrix.smul_apply, smul_eq_mul,
            jointMeanCovMatrixRates_def, Matrix.diagonal_apply, ↓reduceIte, hcov_Y]
        · simp [S₀, idx, jointMeanCovMatrixRates_def, Matrix.blockDiagonal'_apply, hk]
    rw [show (WithLp.toLp 2 fun k ↦ (0 : EuclideanSpace ℝ _) (idx k)) =
        (0 : EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K)) from by ext u; rfl, hsub_eq]
  have hcomp_stat : (fun (m : ℕ) ω ↦ stat m (φX ω, φY ω)) = fun (m : ℕ) ω ↦ √((m : ℝ) + 1) •
      (packGroupMeans (sampleGroupMeanX (prefixX Xs (nx m) ω))
          (sampleGroupMeanY (prefixY Ys (ny m) ω)) -
        packGroupMeans (condMeanX P X G) (condMeanY P Y G)) := by
    ext m ω u; rcases u with ⟨k, j⟩ | k
    · simp [stat, reidx, idx, φX, condMeanX_apply, prefixX_apply, finiteMean_apply, smul_eq_mul]
    · have := isProbabilityMeasure_cond_group h k
      have heval_int : (∫ ω', fY k (Y ω') ∂(P[|G ⁻¹' {k}])) () = condMeanY P Y G k := by
        rw [condMeanY_apply]; simpa [fY] using ((EuclideanSpace.proj (𝕜 := ℝ)
          ()).integral_comp_comm ((hfY_Lp k).integrable one_le_two)).symm
      simp [stat, reidx, idx, fY, φY, heval_int, prefixY_apply, finiteMean_apply, smul_eq_mul]
  have hlim : (⟨(multivariateGaussian 0 S₀).map (reidx ∘ id),
      (Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ((Σ _ : Fin K, Fin d) ⊕ Fin K))) =
      ⟨(multivariateGaussian 0 (jointMeanCovMatrixRates P X Y G rx ry)).map id,
        inferInstance⟩ := Subtype.ext (hmap_law.trans Measure.map_id.symm)
  refine momentBetaEst_delta_of_pack_clt h (hX.integrable one_le_two) hRank hw hsamp
    (posSemidef_jointMeanCovMatrixRates h hX (fun k ↦ (hrx_pos k).le) (fun k ↦ (hry_pos k).le))
    (by rw [← hcomp_stat]; exact ⟨fun m ↦ ((hstat_m m).comp (hφX_m.prodMk hφY_m)).aemeasurable,
      aemeasurable_id, (hlim ▸ htd.tendsto).congr fun m ↦ Subtype.ext (by
        dsimp only [ProbabilityMeasure.coe_mk]; rw [← hmap_prod]
        change Measure.map (stat m) (Measure.map (fun ω ↦ (φX ω, φY ω)) Ps) = _
        rw [Measure.map_map (hstat_m m) (hφX_m.prodMk hφY_m)]; rfl)⟩)
    (by simpa only [momentAsympCovRates_def] using hW)

end GeneralizedSamplingRates

end Papers.arxiv_2403_00140
