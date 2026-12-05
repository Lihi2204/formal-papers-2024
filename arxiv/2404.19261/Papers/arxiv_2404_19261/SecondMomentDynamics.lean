module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.KernelNormSpectral
public import Papers.arxiv_2404_19261.MinibatchMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Integration

/-!
# Linearized Residual Second-Moment Dynamics and Diagonal Restriction

Formalizes Section 2.2, Section 2.3 (diagonal restriction Eq. (8)), and Appendix A.2 of
Atish Agarwala and Jeffrey Pennington, *High dimensional analysis reveals conservative sharpening
and a stochastic edge of stability* (`arXiv:2404.19261v1`), proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2404_19261.linearSgdResidualSeq_memLp`,
  `Papers.arxiv_2404_19261.linearSgdResidualSeq_outer_integrable`,
  `Papers.arxiv_2404_19261.residualSecondMoment`: $L^2(\mu)$ regularity of linearized SGD
  residuals, second-moment matrix $\mathbb{E}[\mathbf{z}_t \mathbf{z}_t^\top]$, symmetry, and
  positive semidefiniteness.
- `Papers.arxiv_2404_19261.covDynamicsOp_one_step_of_indep`,
  `Papers.arxiv_2404_19261.residualSecondMoment_succ`,
  `Papers.arxiv_2404_19261.covDynamicsOp_one_step_dim_one`,
  `residualSecondMoment_succ_dim_one`: Eq. (7) for $D \ge 2$ and its $D = 1$ specialization.
- `Papers.arxiv_2404_19261.covDynamicsOp_fullBatch`,
  `Papers.arxiv_2404_19261.residualSecondMoment_fullBatch_eq`,
  `Papers.arxiv_2404_19261.fullBatch_secondMoment_tendsto_zero_iff`: full-batch second-moment
  evolution and impossibility of a full-batch S-EOS distinct from deterministic EOS.
- `Papers.arxiv_2404_19261.rotatedSecondMoment`,
  `Papers.arxiv_2404_19261.eigenCovTensor`,
  `Papers.arxiv_2404_19261.rotated_covDynamicsOp_eq_eigenCovTensor`,
  `Papers.arxiv_2404_19261.diagCovOperator`,
  `Papers.arxiv_2404_19261.diagCovOperator_diagonal_mulVec`,
  `Papers.arxiv_2404_19261.diagCovOperator_conj_posDiag`,
  `Papers.arxiv_2404_19261.normalizedDiagVec_diagonal_nonzero`,
  `Papers.arxiv_2404_19261.normalizedDiagVec_diagCovOperator_eq`: eigenbasis rotation
  $\mathbf{S}_t = \mathbf{V}^\top \mathbb{E}[\mathbf{z}_t \mathbf{z}_t^\top] \mathbf{V}$,
  4-index operator $\mathbf{T}_{\mu\nu,\beta\gamma}$, diagonal restriction $\mathbf{D}$, and
  pseudoinverse conjugation yielding Eq. (8).

## Source correspondence

- Section 2.2 (`sgd_eos.tex:462-489`): Eq. (7) and full-batch
  impossibility of S-EOS.
- Section 2.3 & Appendix A.2 (`sgd_eos.tex:490-528`, `sgd_eos.tex:1260-1336`): derivation of
  second-moment dynamics, rotated covariance $\mathbf{S}_t$, 4-index tensor $\mathbf{T}$,
  diagonal matrix $\mathbf{D}$, and Eq. (8).
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

/-! ### Residual $L^2(\mu)$ regularity and second-moment trajectory -/

private lemma linearSgdResidualSeq_bound {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (z₀ : Fin D → ℝ) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω (i : Fin D), ‖linearSgdResidualSeq η B J Pseq z₀ t ω i‖ ≤ C := by
  induction t with
  | zero =>
    refine ⟨∑ j : Fin D, ‖z₀ j‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun ω i ↦ ?_⟩
    rw [linearSgdResidualSeq_zero]
    exact Finset.single_le_sum (f := fun j ↦ ‖z₀ j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  | succ t ih =>
    rcases ih with ⟨C, hC0, hC⟩
    let M : ℝ := ∑ a : Fin D, ∑ j : Fin D, ‖(J * Jᵀ) a j‖
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨C + ‖η / (B : ℝ)‖ * (M * ((D : ℝ) * C)), by positivity, fun ω i ↦ ?_⟩
    rw [linearSgdResidualSeq_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    set zt := linearSgdResidualSeq η B J Pseq z₀ t ω
    have hmul : ‖((J * Jᵀ * Pseq t ω) *ᵥ zt) i‖ ≤ M * ((D : ℝ) * C) := by
      have hcoord : ((J * Jᵀ * Pseq t ω) *ᵥ zt) i =
          ∑ j : Fin D, (J * Jᵀ) i j * (Pseq t ω *ᵥ zt) j := by
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hcoord]
      have hstep : ‖∑ j : Fin D, (J * Jᵀ) i j * (Pseq t ω *ᵥ zt) j‖ ≤
          ∑ j : Fin D, ‖(J * Jᵀ) i j‖ * ((D : ℝ) * C) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hPvec : ‖(Pseq t ω *ᵥ zt) j‖ ≤ (D : ℝ) * C := by
          change ‖∑ k : Fin D, Pseq t ω j k * zt k‖ ≤ (D : ℝ) * C
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ k : Fin D, ‖Pseq t ω j k * zt k‖
                = ∑ k : Fin D, ‖Pseq t ω j k‖ * ‖zt k‖ := by simp_rw [norm_mul]
            _ ≤ ∑ _k : Fin D, (1 : ℝ) * C := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
                (isUniformMinibatchSeq_entry_norm_le_one hP t ω j k) (hC ω k) (norm_nonneg _)
                zero_le_one
            _ = (D : ℝ) * C := by simp
        exact hPvec
      refine hstep.trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg D) hC0)
      exact Finset.single_le_sum (f := fun a ↦ ∑ j : Fin D, ‖(J * Jᵀ) a j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc
      ‖zt i - (η / (B : ℝ)) * ((J * Jᵀ * Pseq t ω) *ᵥ zt) i‖
          ≤ ‖zt i‖ + ‖(η / (B : ℝ)) * ((J * Jᵀ * Pseq t ω) *ᵥ zt) i‖ := norm_sub_le _ _
      _ = ‖zt i‖ + ‖η / (B : ℝ)‖ * ‖((J * Jᵀ * Pseq t ω) *ᵥ zt) i‖ := by rw [norm_mul]
      _ ≤ C + ‖η / (B : ℝ)‖ * (M * ((D : ℝ) * C)) :=
        add_le_add (hC ω i) (mul_le_mul_of_nonneg_left hmul (norm_nonneg _))

/-- Each coordinate of the linearized minibatch SGD residual `linearSgdResidualSeq` lies in
$L^2(\mu)$. -/
theorem linearSgdResidualSeq_memLp {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (z₀ : Fin D → ℝ) (t : ℕ) (i : Fin D) :
    MemLp (fun ω ↦ linearSgdResidualSeq η B J Pseq z₀ t ω i) 2 μ := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  obtain ⟨C, _, hC⟩ := linearSgdResidualSeq_bound hP η J z₀ t
  have hmeas : Measurable fun ω ↦ linearSgdResidualSeq η B J Pseq z₀ t ω i :=
    (linearSgdResidualSeq_measurable hP η J z₀ t).eval
  have htop : MemLp (fun ω ↦ linearSgdResidualSeq η B J Pseq z₀ t ω i) ⊤ μ :=
    memLp_top_of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ hC ω i)
  exact htop.mono_exponent (by simp)

/-- All pairwise coordinate products $(\mathbf{z}_t)_i (\mathbf{z}_t)_j$ of the linearized
residual are $\mu$-integrable. -/
theorem linearSgdResidualSeq_outer_integrable {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (z₀ : Fin D → ℝ) (t : ℕ) (i j : Fin D) :
    Integrable (fun ω ↦
      linearSgdResidualSeq η B J Pseq z₀ t ω i *
        linearSgdResidualSeq η B J Pseq z₀ t ω j) μ :=
  (linearSgdResidualSeq_memLp hP η J z₀ t i).integrable_mul
    (linearSgdResidualSeq_memLp hP η J z₀ t j)

/-- Residual second-moment matrix $\boldsymbol{\Sigma}_t = \mathbb{E}[\mathbf{z}_t
\mathbf{z}_t^\top]$ at iteration $t$. -/
noncomputable def residualSecondMoment {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ)
    (μ : Measure Ω) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i *
      linearSgdResidualSeq η B J Pseq z₀ t ω j ∂μ

theorem residualSecondMoment_def {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ)
    (μ : Measure Ω) :
    residualSecondMoment η B J Pseq z₀ t μ =
      Matrix.of fun i j ↦
        ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i *
          linearSgdResidualSeq η B J Pseq z₀ t ω j ∂μ := by rfl

@[simp]
theorem residualSecondMoment_apply {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ)
    (μ : Measure Ω) (i j : Fin D) :
    residualSecondMoment η B J Pseq z₀ t μ i j =
      ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i *
        linearSgdResidualSeq η B J Pseq z₀ t ω j ∂μ := by rfl

/-- At $t = 0$ on a probability space, the residual second moment is the rank-one outer product
$\mathbf{z}_0 \mathbf{z}_0^\top$. -/
theorem residualSecondMoment_zero {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    residualSecondMoment η B J Pseq z₀ 0 μ = Matrix.vecMulVec z₀ z₀ := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- The residual second-moment matrix is symmetric. -/
theorem residualSecondMoment_isHermitian {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ)
    (μ : Measure Ω) :
    (residualSecondMoment η B J Pseq z₀ t μ).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- The residual second-moment matrix $\mathbb{E}[\mathbf{z}_t \mathbf{z}_t^\top]$ is positive
semidefinite. -/
theorem residualSecondMoment_posSemidef {D P B : ℕ} (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} {μ : Measure Ω}
    (hP : IsUniformMinibatchSeq B μ Pseq) (z₀ : Fin D → ℝ) (t : ℕ) :
    (residualSecondMoment η B J Pseq z₀ t μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (residualSecondMoment_isHermitian η B J Pseq z₀ t μ) fun v ↦ ?_
  have hInt : ∀ i j : Fin D, Integrable (fun ω ↦
      (v i * v j) * (linearSgdResidualSeq η B J Pseq z₀ t ω i *
        linearSgdResidualSeq η B J Pseq z₀ t ω j)) μ := fun i j ↦
    (linearSgdResidualSeq_outer_integrable hP η J z₀ t i j).const_mul _
  have hquad : star v ⬝ᵥ (residualSecondMoment η B J Pseq z₀ t μ *ᵥ v) =
      ∫ ω, (∑ i : Fin D, v i * linearSgdResidualSeq η B J Pseq z₀ t ω i) ^ 2 ∂μ := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, residualSecondMoment_apply, Finset.mul_sum]
    have hsum1 : ∀ i : Fin D,
        ∑ j : Fin D, v i * ((∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i *
            linearSgdResidualSeq η B J Pseq z₀ t ω j ∂μ) * v j) =
          ∫ ω, ∑ j : Fin D, (v i * v j) * (linearSgdResidualSeq η B J Pseq z₀ t ω i *
            linearSgdResidualSeq η B J Pseq z₀ t ω j) ∂μ := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hInt i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      ring
    simp_rw [hsum1]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected full-dataset MSE loss equals $\frac{1}{2D}\mathrm{tr}(\boldsymbol{\Sigma}_t)$
(`sgd_eos.tex:482`). -/
theorem expected_mseLoss_eq_trace_residualSecondMoment {D P B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ)
    (f₀ yTr : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ θInit : Fin P → ℝ)
    (t : ℕ) :
    ∫ ω, mseLoss (linearizedModel f₀ J θ₀) yTr
        (linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω) ∂μ =
      (1 / (2 * (D : ℝ))) *
        (residualSecondMoment η B J Pseq (linearizedModel f₀ J θ₀ θInit - yTr) t μ).trace := by
  let z₀ := linearizedModel f₀ J θ₀ θInit - yTr
  have hint : ∀ i : Fin D, Integrable (fun ω ↦
      linearSgdResidualSeq η B J Pseq z₀ t ω i *
        linearSgdResidualSeq η B J Pseq z₀ t ω i) μ :=
    fun i ↦ linearSgdResidualSeq_outer_integrable hP η J z₀ t i i
  have hpoint : ∀ ω, mseLoss (linearizedModel f₀ J θ₀) yTr
      (linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω) =
        (1 / (2 * (D : ℝ))) * ∑ i : Fin D,
          linearSgdResidualSeq η B J Pseq z₀ t ω i *
            linearSgdResidualSeq η B J Pseq z₀ t ω i := fun ω ↦ by
    rw [mseLoss_apply, linearSgdParamSeq_residual_closure]
    rfl
  simp_rw [hpoint, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  rfl

/-! ### Eq. (7) and $D = 1$ specialization -/

private lemma covDynamicsOp_one_step_of_indep_aux {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 1 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {z : Ω → Fin D → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ) (t : ℕ) (hInd : IndepFun (Pseq t) z μ) :
    (Matrix.of fun i j ↦
        ∫ ω, (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) i *
          (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) j ∂μ) =
      covDynamicsOp η B (empiricalNTK J) (Matrix.of fun i j ↦ ∫ ω, z ω i * z ω j ∂μ) := by
  let G : Matrix (Fin D) (Fin D) ℝ := J * Jᵀ
  let Z : Ω → Matrix (Fin D) (Fin D) ℝ := fun ω ↦ Matrix.vecMulVec (z ω) (z ω)
  let covMat : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, Z ω i j ∂μ
  have hG_symm : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hP_symm : ∀ ω, (Pseq t ω)ᵀ = Pseq t ω := fun ω ↦ by
    rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
    rw [hPS t ω, minibatchDiagMatrix_transpose]
  have hZ_int : ∀ a b, Integrable (fun ω ↦ Z ω a b) μ := fun a b ↦
    (hz a).integrable_mul (hz b)
  have hZ_meas : ∀ a b, AEStronglyMeasurable (fun ω ↦ Z ω a b) μ := fun a b ↦
    (hZ_int a b).aestronglyMeasurable
  have hInd_Z : IndepFun (Pseq t) Z μ := by
    have hvec_meas : Measurable (fun v : Fin D → ℝ ↦ Matrix.vecMulVec v v) :=
      Matrix.measurable_iff.mpr fun a b ↦ (measurable_pi_apply a).mul (measurable_pi_apply b)
    exact hInd.comp measurable_id hvec_meas
  have hcovMat_symm : covMatᵀ = covMat := by
    ext a b
    simp [covMat, Z, Matrix.vecMulVec_apply, mul_comm]
  have hPZ_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * Z ω) a b) μ := fun a b ↦
    integrable_minibatchDiagMatrix_mul_entry hP t hZ_int a b
  have hPZP_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * Z ω * Pseq t ω) a b) μ := fun a b ↦
    integrable_minibatchDiagMatrix_mul_mul_entry hP t t hZ_int a b
  have hGPZ_int : ∀ a b, Integrable (fun ω ↦ (G * (Pseq t ω * Z ω)) a b) μ := fun a b ↦ by
    have hsum : ∀ ω, (G * (Pseq t ω * Z ω)) a b =
        ∑ k : Fin D, G a k * (Pseq t ω * Z ω) k b := fun _ ↦ Matrix.mul_apply
    simp_rw [hsum]
    exact integrable_finsetSum _ fun k _ ↦ (hPZ_int k b).const_mul _
  have hGPZ_int_val : ∀ a b,
      ∫ ω, (G * (Pseq t ω * Z ω)) a b ∂μ = batchFraction B D * (G * covMat) a b := fun a b ↦ by
    have hsum : ∀ ω, (G * (Pseq t ω * Z ω)) a b =
        ∑ k : Fin D, G a k * (Pseq t ω * Z ω) k b := fun _ ↦ Matrix.mul_apply
    simp_rw [hsum]
    rw [integral_finsetSum _ fun k _ ↦ (hPZ_int k b).const_mul _]
    have hterm : ∀ k : Fin D, ∫ ω, G a k * (Pseq t ω * Z ω) k b ∂μ =
        batchFraction B D * (G a k * covMat k b) := fun k ↦ by
      rw [integral_const_mul, integral_minibatchDiagMatrix_mul_of_indep hP t hZ_meas hInd_Z k b]
      simp only [covMat, Matrix.of_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Matrix.mul_apply]
  have hGPZPG_int : ∀ i j,
      Integrable (fun ω ↦ (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j) μ := fun i j ↦ by
    have hsum : ∀ ω, (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j =
        ∑ b : Fin D, (∑ a : Fin D, G i a * (Pseq t ω * Z ω * Pseq t ω) a b) * G b j :=
      fun _ ↦ by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Matrix.mul_apply]
    simp_rw [hsum]
    exact integrable_finsetSum _ fun b _ ↦
      (integrable_finsetSum _ fun a _ ↦ (hPZP_int a b).const_mul _).mul_const _
  have hGPZPG_int_val : ∀ i j,
      ∫ ω, (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j ∂μ =
        (batchFraction B D * pairBatchFraction B D) * (G * covMat * G) i j +
          (batchFraction B D * (1 - pairBatchFraction B D)) *
            (G * diagPart covMat * G) i j := fun i j ↦ by
    have hsum_eq : ∀ ω, (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j =
        ∑ b : Fin D, ∑ a : Fin D, (G i a * G b j) * (Pseq t ω * Z ω * Pseq t ω) a b := by
      intro ω
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hsum_eq]
    rw [integral_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun a _ ↦ (hPZP_int a b).const_mul _]
    have hinner : ∀ b : Fin D,
        ∫ ω, ∑ a : Fin D, (G i a * G b j) * (Pseq t ω * Z ω * Pseq t ω) a b ∂μ =
          (batchFraction B D * pairBatchFraction B D) *
              (∑ a : Fin D, G i a * covMat a b * G b j) +
            (batchFraction B D * (1 - pairBatchFraction B D)) *
              (∑ a : Fin D, G i a * diagPart covMat a b * G b j) := fun b ↦ by
      rw [integral_finsetSum _ fun a _ ↦ (hPZP_int a b).const_mul _]
      have hterm : ∀ a : Fin D,
          ∫ ω, (G i a * G b j) * (Pseq t ω * Z ω * Pseq t ω) a b ∂μ =
            (batchFraction B D * pairBatchFraction B D) * (G i a * covMat a b * G b j) +
              (batchFraction B D * (1 - pairBatchFraction B D)) *
                (G i a * diagPart covMat a b * G b j) := fun a ↦ by
        rw [integral_const_mul,
          integral_minibatchDiagMatrix_mul_self_entry_of_indep hP t hZ_meas hInd_Z a b]
        change (G i a * G b j) * ((batchFraction B D * pairBatchFraction B D) * covMat a b +
            (batchFraction B D * (1 - pairBatchFraction B D)) * diagPart covMat a b) = _
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    · congr 1
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
  have hpoint : ∀ ω i j,
      (z ω - (η / (B : ℝ)) • ((G * Pseq t ω) *ᵥ z ω)) i *
          (z ω - (η / (B : ℝ)) • ((G * Pseq t ω) *ᵥ z ω)) j =
        Z ω i j - (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) i j -
          (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) j i +
          (η / (B : ℝ)) ^ 2 * (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j := by
    intro ω i j
    have h1 : ((G * Pseq t ω) *ᵥ z ω) i * z ω j = (G * (Pseq t ω * Z ω)) i j := by
      have hm := congrFun (congrFun (Matrix.mul_vecMulVec (G * Pseq t ω) (z ω) (z ω)) i) j
      simpa [Z, Matrix.vecMulVec_apply, Matrix.mul_assoc] using hm.symm
    have h2 : z ω i * ((G * Pseq t ω) *ᵥ z ω) j = (G * (Pseq t ω * Z ω)) j i := by
      have hm := congrFun (congrFun (Matrix.mul_vecMulVec (G * Pseq t ω) (z ω) (z ω)) j) i
      simpa [Z, Matrix.vecMulVec_apply, Matrix.mul_assoc, mul_comm] using hm.symm
    have h3 : ((G * Pseq t ω) *ᵥ z ω) i * ((G * Pseq t ω) *ᵥ z ω) j =
        (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j := by
      have hm1 := Matrix.mul_vecMulVec (G * Pseq t ω) (z ω) ((G * Pseq t ω) *ᵥ z ω)
      have hm2 := Matrix.vecMulVec_mul (z ω) (z ω) (G * Pseq t ω)ᵀ
      rw [Matrix.vecMul_transpose] at hm2
      have hm : Matrix.vecMulVec ((G * Pseq t ω) *ᵥ z ω) ((G * Pseq t ω) *ᵥ z ω) =
          G * (Pseq t ω * Z ω * Pseq t ω) * G := by
        calc
          Matrix.vecMulVec ((G * Pseq t ω) *ᵥ z ω) ((G * Pseq t ω) *ᵥ z ω)
              = (G * Pseq t ω) * Matrix.vecMulVec (z ω) ((G * Pseq t ω) *ᵥ z ω) := hm1.symm
          _ = (G * Pseq t ω) * (Z ω * (G * Pseq t ω)ᵀ) := by rw [hm2]
          _ = (G * Pseq t ω) * (Z ω * (Pseq t ω * G)) := by
            rw [Matrix.transpose_mul, hP_symm ω, hG_symm]
          _ = G * (Pseq t ω * Z ω * Pseq t ω) * G := by simp only [Matrix.mul_assoc]
      have hij := congrFun (congrFun hm i) j
      simpa [Matrix.vecMulVec_apply] using hij
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Z, Matrix.vecMulVec_apply] at h1 h2 h3 ⊢
    calc
      (z ω i - (η / (B : ℝ)) * ((G * Pseq t ω) *ᵥ z ω) i) *
          (z ω j - (η / (B : ℝ)) * ((G * Pseq t ω) *ᵥ z ω) j)
          = z ω i * z ω j - (η / (B : ℝ)) * (((G * Pseq t ω) *ᵥ z ω) i * z ω j) -
              (η / (B : ℝ)) * (z ω i * ((G * Pseq t ω) *ᵥ z ω) j) +
              (η / (B : ℝ)) ^ 2 * (((G * Pseq t ω) *ᵥ z ω) i * ((G * Pseq t ω) *ᵥ z ω) j) := by
        ring
      _ = z ω i * z ω j - (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) i j -
            (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) j i +
            (η / (B : ℝ)) ^ 2 * (G * (Pseq t ω * Z ω * Pseq t ω) * G) i j := by
        rw [h1, h2, h3]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_ntk : G = (D : ℝ) • empiricalNTK J := by
    rw [empiricalNTK_def, smul_smul, mul_one_div_cancel hDne, one_smul]
  have hGS_T : (G * covMat)ᵀ = covMat * G := by
    rw [Matrix.transpose_mul, hG_symm, hcovMat_symm]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.of_apply]
  change (∫ ω, (z ω - (η / (B : ℝ)) • ((G * Pseq t ω) *ᵥ z ω)) i *
      (z ω - (η / (B : ℝ)) • ((G * Pseq t ω) *ᵥ z ω)) j ∂μ) =
    covDynamicsOp η B (empiricalNTK J) covMat i j
  simp_rw [hpoint _ i j]
  have hint12 : Integrable (fun ω ↦
      Z ω i j - (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) i j) μ :=
    (hZ_int i j).sub ((hGPZ_int i j).const_mul _)
  have hint123 : Integrable (fun ω ↦
      Z ω i j - (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) i j -
        (η / (B : ℝ)) * (G * (Pseq t ω * Z ω)) j i) μ :=
    hint12.sub ((hGPZ_int j i).const_mul _)
  rw [integral_add hint123 ((hGPZPG_int i j).const_mul _),
    integral_sub hint12 ((hGPZ_int j i).const_mul _),
    integral_sub (hZ_int i j) ((hGPZ_int i j).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hGPZ_int_val i j, hGPZ_int_val j i, hGPZPG_int_val i j]
  have hGcov_sym : (G * covMat) j i = (covMat * G) i j := by
    rw [← hGS_T, Matrix.transpose_apply]
  have h_emp_GS : (G * covMat) i j = (D : ℝ) * (empiricalNTK J * covMat) i j := by
    rw [hG_ntk, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have h_emp_SG : (covMat * G) i j = (D : ℝ) * (covMat * empiricalNTK J) i j := by
    rw [hG_ntk, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have h_emp_GSG : (G * covMat * G) i j =
      (D : ℝ) ^ 2 * (empiricalNTK J * covMat * empiricalNTK J) i j := by
    rw [hG_ntk, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have h_emp_GdiagG : (G * diagPart covMat * G) i j =
      (D : ℝ) ^ 2 * (empiricalNTK J * diagPart covMat * empiricalNTK J) i j := by
    rw [hG_ntk, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hGcov_sym, h_emp_GS, h_emp_SG, h_emp_GSG, h_emp_GdiagG]
  change covMat i j -
      (η / (B : ℝ)) * (batchFraction B D * ((D : ℝ) * (empiricalNTK J * covMat) i j)) -
      (η / (B : ℝ)) * (batchFraction B D * ((D : ℝ) * (covMat * empiricalNTK J) i j)) +
      (η / (B : ℝ)) ^ 2 * ((batchFraction B D * pairBatchFraction B D) *
          ((D : ℝ) ^ 2 * (empiricalNTK J * covMat * empiricalNTK J) i j) +
        (batchFraction B D * (1 - pairBatchFraction B D)) *
          ((D : ℝ) ^ 2 * (empiricalNTK J * diagPart covMat * empiricalNTK J) i j)) =
    covDynamicsOp η B (empiricalNTK J) covMat i j
  rw [covDynamicsOp_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, batchFraction_def]
  field_simp [hBne, hDne]
  ring

/-- General one-step second-moment update (`sgd_eos.tex:470-475, 1277-1281`) for any random
residual vector `z` in $L^2(\mu)$ independent of `Pseq t` when $1 \le B$ and $2 \le D$. -/
theorem covDynamicsOp_one_step_of_indep {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 2 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {z : Ω → Fin D → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ) (t : ℕ) (hInd : IndepFun (Pseq t) z μ) :
    (Matrix.of fun i j ↦
        ∫ ω, (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) i *
          (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) j ∂μ) =
      covDynamicsOp η B (empiricalNTK J) (Matrix.of fun i j ↦ ∫ ω, z ω i * z ω j ∂μ) :=
  covDynamicsOp_one_step_of_indep_aux hP hB (by omega) η J hz t hInd

/-- Eq. (7): for $1 \le B$ and $2 \le D$, the residual second-moment
matrix evolves under the linear operator `covDynamicsOp`. -/
theorem residualSecondMoment_succ {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (hD : 2 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) :
    residualSecondMoment η B J Pseq z₀ (t + 1) μ =
      covDynamicsOp η B (empiricalNTK J) (residualSecondMoment η B J Pseq z₀ t μ) := by
  rw [residualSecondMoment_def]
  simp_rw [linearSgdResidualSeq_succ]
  exact covDynamicsOp_one_step_of_indep hP hB hD η J
    (linearSgdResidualSeq_memLp hP η J z₀ t) t
    (linearSgdResidualSeq_indepFun_next hP η J z₀ t)

/-- One-dimensional ($D = 1$) specialization of the second-moment operator at $B = 1$. -/
theorem covDynamicsOp_dim_one (η : ℝ) (Θ covMat : Matrix (Fin 1) (Fin 1) ℝ) :
    covDynamicsOp η 1 Θ covMat = (1 - η • Θ) * covMat * (1 - η • Θ) := by
  have hdiag : diagPart covMat = covMat := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [diagPart_apply_same]
  rw [covDynamicsOp_def, hdiag, batchFraction_self one_ne_zero]
  simp only [inv_one, mul_one, pairBatchFraction_one_left, zero_mul, sub_zero, one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma integral_minibatchDiagMatrix_mul_self_dim_one_of_indep {B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (t : ℕ) {M : Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hM_meas : AEStronglyMeasurable (fun ω ↦ M ω 0 0) μ) (hInd : IndepFun (Pseq t) M μ)
    (i j : Fin 1) :
    ∫ ω, (Pseq t ω * M ω * Pseq t ω) i j ∂μ = batchFraction B 1 * ∫ ω, M ω 0 0 ∂μ := by
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  have hpoint : ∀ ω, (Pseq t ω * M ω * Pseq t ω) 0 0 =
      (Pseq t ω * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Pseq t ω) 0 0 * M ω 0 0 := fun ω ↦ by
    simp only [Matrix.mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  simp_rw [hpoint]
  have hmeas_P : AEStronglyMeasurable
      (fun ω ↦ (Pseq t ω * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Pseq t ω) 0 0) μ := by
    have hmeas1 : Measurable fun A : Matrix (Fin 1) (Fin 1) ℝ ↦
        (A * (1 : Matrix (Fin 1) (Fin 1) ℝ) * A) 0 0 := by
      simp only [Matrix.mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact (Matrix.measurable_apply (i := 0) (j := 0)).mul
        (Matrix.measurable_apply (i := 0) (j := 0))
    exact (hmeas1.comp (isUniformMinibatchSeq_measurable hP t)).aestronglyMeasurable
  have hInd_entry : IndepFun
      (fun ω ↦ (Pseq t ω * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Pseq t ω) 0 0)
      (fun ω ↦ M ω 0 0) μ := by
    have hm1 : Measurable fun A : Matrix (Fin 1) (Fin 1) ℝ ↦
        (A * (1 : Matrix (Fin 1) (Fin 1) ℝ) * A) 0 0 := by
      simp only [Matrix.mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact (Matrix.measurable_apply (i := 0) (j := 0)).mul
        (Matrix.measurable_apply (i := 0) (j := 0))
    exact hInd.comp hm1 (Matrix.measurable_apply (i := 0) (j := 0))
  rw [hInd_entry.integral_fun_mul_eq_mul_integral hmeas_P hM_meas]
  have hdet := congrFun (congrFun
    (integral_minibatchDiagMatrix_mul_self_dim_one hP t (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) 0
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdet
  simp only [Matrix.mul_one]
  rw [hdet]

/-- One-dimensional ($D = 1$) one-step second-moment update via
`integral_minibatchDiagMatrix_mul_self_dim_one`. -/
theorem covDynamicsOp_one_step_dim_one {P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin 1) (Fin P) ℝ) {z : Ω → Fin 1 → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ) (t : ℕ) (hInd : IndepFun (Pseq t) z μ) :
    (Matrix.of fun i j ↦
        ∫ ω, (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) i *
          (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) j ∂μ) =
      covDynamicsOp η B (empiricalNTK J) (Matrix.of fun i j ↦ ∫ ω, z ω i * z ω j ∂μ) := by
  have hB_le : B ≤ 1 := isUniformMinibatchSeq_le_dim hP
  have hBeq : B = 1 := by omega
  subst hBeq
  let G : Matrix (Fin 1) (Fin 1) ℝ := J * Jᵀ
  let Z : Ω → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦ Matrix.vecMulVec (z ω) (z ω)
  let covMat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ ∫ ω, Z ω i j ∂μ
  have hZ_int : ∀ a b, Integrable (fun ω ↦ Z ω a b) μ := fun a b ↦
    (hz a).integrable_mul (hz b)
  have hZ_meas : ∀ a b, AEStronglyMeasurable (fun ω ↦ Z ω a b) μ := fun a b ↦
    (hZ_int a b).aestronglyMeasurable
  have hInd_Z : IndepFun (Pseq t) Z μ := by
    have hvec_meas : Measurable (fun v : Fin 1 → ℝ ↦ Matrix.vecMulVec v v) :=
      Matrix.measurable_iff.mpr fun a b ↦ (measurable_pi_apply a).mul (measurable_pi_apply b)
    exact hInd.comp measurable_id hvec_meas
  have hPZ_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * Z ω) a b) μ := fun a b ↦
    integrable_minibatchDiagMatrix_mul_entry hP t hZ_int a b
  have hPZP_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * Z ω * Pseq t ω) a b) μ := fun a b ↦
    integrable_minibatchDiagMatrix_mul_mul_entry hP t t hZ_int a b
  rw [covDynamicsOp_dim_one]
  refine Matrix.ext fun i j ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  rw [Matrix.of_apply]
  have hpoint : ∀ ω,
      (z ω - (η / (1 : ℕ)) • ((G * Pseq t ω) *ᵥ z ω)) 0 *
          (z ω - (η / (1 : ℕ)) • ((G * Pseq t ω) *ᵥ z ω)) 0 =
        Z ω 0 0 - 2 * η * (G 0 0 * (Pseq t ω * Z ω) 0 0) +
          η ^ 2 * (G 0 0 ^ 2 * (Pseq t ω * Z ω * Pseq t ω) 0 0) := fun ω ↦ by
    have hP00 : ((G * Pseq t ω) *ᵥ z ω) 0 = G 0 0 * Pseq t ω 0 0 * z ω 0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hPZ00 : (Pseq t ω * Z ω) 0 0 = Pseq t ω 0 0 * (z ω 0 * z ω 0) := by
      simp [Z, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hPZP00 : (Pseq t ω * Z ω * Pseq t ω) 0 0 =
        Pseq t ω 0 0 * (z ω 0 * z ω 0) * Pseq t ω 0 0 := by
      simp [Z, Matrix.mul_apply, Matrix.vecMulVec_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, div_one, Z,
      Matrix.vecMulVec_apply, hP00, hPZ00, hPZP00]
    ring
  change (∫ ω, (z ω - (η / (1 : ℕ)) • ((G * Pseq t ω) *ᵥ z ω)) 0 *
      (z ω - (η / (1 : ℕ)) • ((G * Pseq t ω) *ᵥ z ω)) 0 ∂μ) =
    ((1 - η • empiricalNTK J) * covMat * (1 - η • empiricalNTK J)) 0 0
  simp_rw [hpoint]
  have hint1 : Integrable (fun ω ↦ 2 * η * (G 0 0 * (Pseq t ω * Z ω) 0 0)) μ :=
    ((hPZ_int 0 0).const_mul _).const_mul _
  have hint01 : Integrable (fun ω ↦
      Z ω 0 0 - 2 * η * (G 0 0 * (Pseq t ω * Z ω) 0 0)) μ :=
    (hZ_int 0 0).sub hint1
  have hint2 : Integrable (fun ω ↦ η ^ 2 * (G 0 0 ^ 2 * (Pseq t ω * Z ω * Pseq t ω) 0 0)) μ :=
    ((hPZP_int 0 0).const_mul _).const_mul _
  rw [integral_add hint01 hint2, integral_sub (hZ_int 0 0) hint1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_minibatchDiagMatrix_mul_of_indep hP t hZ_meas hInd_Z 0 0,
    integral_minibatchDiagMatrix_mul_self_dim_one_of_indep hP t (hZ_meas 0 0) hInd_Z 0 0,
    batchFraction_self one_ne_zero]
  have hΘ_eq : (empiricalNTK J) 0 0 = G 0 0 := by
    simp [empiricalNTK_apply, G]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hΘ_eq]
  change (∫ ω, Z ω 0 0 ∂μ) - 2 * η * (G 0 0 * (1 * ∫ ω, Z ω 0 0 ∂μ)) +
      η ^ 2 * (G 0 0 ^ 2 * (1 * ∫ ω, Z ω 0 0 ∂μ)) =
    (1 - η * G 0 0) * (covMat 0 0) * (1 - η * G 0 0)
  have hcov00 : covMat 0 0 = ∫ ω, Z ω 0 0 ∂μ := rfl
  rw [hcov00]
  ring

/-- One-dimensional ($D = 1$) second-moment trajectory update for `residualSecondMoment`. -/
theorem residualSecondMoment_succ_dim_one {P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin 1) (Fin P) ℝ) (z₀ : Fin 1 → ℝ) (t : ℕ) :
    residualSecondMoment η B J Pseq z₀ (t + 1) μ =
      covDynamicsOp η B (empiricalNTK J) (residualSecondMoment η B J Pseq z₀ t μ) := by
  rw [residualSecondMoment_def]
  simp_rw [linearSgdResidualSeq_succ]
  exact covDynamicsOp_one_step_dim_one hP hB η J
    (linearSgdResidualSeq_memLp hP η J z₀ t) t
    (linearSgdResidualSeq_indepFun_next hP η J z₀ t)

/-! ### Full-batch second-moment evolution and impossibility of full-batch S-EOS -/

/-- At full batch ($B = D \ge 2$), `covDynamicsOp` reduces to the deterministic congruence
$(\mathbf{I} - \eta\boldsymbol{\Theta})\boldsymbol{\Sigma}
(\mathbf{I} - \eta\boldsymbol{\Theta})$. -/
theorem covDynamicsOp_fullBatch {D : ℕ} (hD : 2 ≤ D) (η : ℝ)
    (Θ covMat : Matrix (Fin D) (Fin D) ℝ) :
    covDynamicsOp η D Θ covMat = (1 - η • Θ) * covMat * (1 - η • Θ) := by
  rw [covDynamicsOp_def, batchFraction_self (by omega), pairBatchFraction_self hD]
  simp only [inv_one, mul_one, one_mul, sub_self, zero_mul, zero_smul, add_zero]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Closed form for the full-batch ($B = D \ge 2$) residual second moment at step $t$. -/
theorem residualSecondMoment_fullBatch_eq {D P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq D μ Pseq) (hD : 2 ≤ D) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) :
    residualSecondMoment η D J Pseq z₀ t μ =
      (1 - η • empiricalNTK J) ^ t * Matrix.vecMulVec z₀ z₀ *
        (1 - η • empiricalNTK J) ^ t := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  induction t with
  | zero =>
    rw [residualSecondMoment_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ t ih =>
    rw [residualSecondMoment_succ hP (by omega) hD, covDynamicsOp_fullBatch hD, ih]
    let M : Matrix (Fin D) (Fin D) ℝ := 1 - η • empiricalNTK J
    calc
      M * (M ^ t * Matrix.vecMulVec z₀ z₀ * M ^ t) * M
          = (M * M ^ t) * Matrix.vecMulVec z₀ z₀ * (M ^ t * M) := by
        simp only [Matrix.mul_assoc]
      _ = M ^ (t + 1) * Matrix.vecMulVec z₀ z₀ * M ^ (t + 1) := by
        rw [← pow_succ', ← pow_succ]

/-- Impossibility of full-batch S-EOS (`sgd_eos.tex:484-486`): when $B = D \ge 2$ and
$\hat{\boldsymbol{\Theta}} \succ 0$ with $\eta > 0$, $\mathbb{E}[\mathbf{z}_t\mathbf{z}_t^\top]
\to \mathbf{0}$ for all $\mathbf{z}_0$ if and only if $\eta \max\lambda[\hat{\boldsymbol{\Theta}}]
< 2$ (the deterministic EOS condition). -/
theorem fullBatch_secondMoment_tendsto_zero_iff {D P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq D μ Pseq) (hD : 2 ≤ D) {η : ℝ} (hη : 0 < η)
    {J : Matrix (Fin D) (Fin P) ℝ} (hΘ : (empiricalNTK J).PosDef) :
    (∀ z₀ : Fin D → ℝ,
        Tendsto (fun t ↦ residualSecondMoment η D J Pseq z₀ t μ) atTop (𝓝 0)) ↔
      η * maxEigenvalue (empiricalNTK J) < 2 := by
  let M : Matrix (Fin D) (Fin D) ℝ := 1 - η • empiricalNTK J
  have hM_symm : Mᵀ = M := by
    have hΘ_symm : (empiricalNTK J)ᵀ = empiricalNTK J := hΘ.isHermitian.eq
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hΘ_symm]
  have hM_eq : ∀ z₀ t, residualSecondMoment η D J Pseq z₀ t μ =
      Matrix.vecMulVec (M ^ t *ᵥ z₀) (M ^ t *ᵥ z₀) := fun z₀ t ↦ by
    rw [residualSecondMoment_fullBatch_eq hP hD]
    change M ^ t * Matrix.vecMulVec z₀ z₀ * M ^ t =
      Matrix.vecMulVec (M ^ t *ᵥ z₀) (M ^ t *ᵥ z₀)
    have hMt_symm : (M ^ t)ᵀ = M ^ t := by
      rw [Matrix.transpose_pow, hM_symm]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hMt_symm]
  simp_rw [hM_eq]
  rw [← deterministicEOS_iff hΘ hη]
  constructor
  · intro h z₀
    have hz := h z₀
    rw [tendsto_pi_nhds]
    intro i
    have hii : Tendsto (fun t : ℕ ↦ (Matrix.vecMulVec (M ^ t *ᵥ z₀) (M ^ t *ᵥ z₀)) i i)
        atTop (𝓝 0) := by
      have h1 := (tendsto_pi_nhds.mp hz) i
      exact (tendsto_pi_nhds.mp h1) i
    simp only [Matrix.vecMulVec_apply, ← sq] at hii
    have hsqrt : Tendsto (fun t : ℕ ↦ √‖(M ^ t *ᵥ z₀) i ^ 2‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hii).sqrt
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs]
  · intro h z₀
    have hz := h z₀
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hi := (tendsto_pi_nhds.mp hz) i
    have hj := (tendsto_pi_nhds.mp hz) j
    simpa [Matrix.vecMulVec_apply] using hi.mul hj

/-! ### Rotated covariance $\mathbf{S}_t$, 4-index tensor $\mathbf{T}$, and Eq. (8) -/

/-- Eigenbasis-rotated second-moment matrix $\mathbf{S} = \mathbf{V}^\top \boldsymbol{\Sigma}
\mathbf{V}$. -/
def rotatedSecondMoment {n : Type*} [Fintype n] (V covMat : Matrix n n ℝ) : Matrix n n ℝ :=
  Vᵀ * covMat * V

theorem rotatedSecondMoment_def {n : Type*} [Fintype n] (V covMat : Matrix n n ℝ) :
    rotatedSecondMoment V covMat = Vᵀ * covMat * V := by rfl

@[simp]
theorem rotatedSecondMoment_apply {n : Type*} [Fintype n] (V covMat : Matrix n n ℝ) (i j : n) :
    rotatedSecondMoment V covMat i j = (Vᵀ * covMat * V) i j := by rfl

/-- The rotated covariance preserves symmetry. -/
theorem rotatedSecondMoment_isHermitian {n : Type*} [Fintype n] (V : Matrix n n ℝ)
    {covMat : Matrix n n ℝ} (hcov : covMat.IsHermitian) :
    (rotatedSecondMoment V covMat).IsHermitian := by
  have hcovT : covMatᵀ = covMat := hcov.eq
  change (Vᵀ * covMat * V)ᴴ = Vᵀ * covMat * V
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hcovT, Matrix.mul_assoc]

/-- The rotated covariance preserves positive semidefiniteness. -/
theorem rotatedSecondMoment_posSemidef {n : Type*} [Fintype n] (V : Matrix n n ℝ)
    {covMat : Matrix n n ℝ} (hcov : covMat.PosSemidef) :
    (rotatedSecondMoment V covMat).PosSemidef := by
  simpa [rotatedSecondMoment_def] using hcov.conjTranspose_mul_mul_same V

/-- 4-index linear second-moment evolution operator $\mathbf{T}_{\mu\nu,\beta\gamma}$ in the
NTK eigenbasis (`sgd_eos.tex:1311`). -/
noncomputable def eigenCovTensor {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ) (μ ν β γ : Fin D) : ℝ :=
  (if μ = β ∧ ν = γ then
      1 - η * (lam μ + lam ν) +
        pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam ν
    else 0) +
    ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) *
      η ^ 2 * lam μ * lam ν * ∑ α : Fin D, V α β * V α γ * V α μ * V α ν

theorem eigenCovTensor_def {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ) (μ ν β γ : Fin D) :
    eigenCovTensor η B V lam μ ν β γ =
      (if μ = β ∧ ν = γ then
          1 - η * (lam μ + lam ν) +
            pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam ν
        else 0) +
        ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) *
          η ^ 2 * lam μ * lam ν * ∑ α : Fin D, V α β * V α γ * V α μ * V α ν := by rfl

@[simp]
theorem eigenCovTensor_apply {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) (lam : Fin D → ℝ) (μ ν β γ : Fin D) :
    eigenCovTensor η B V lam μ ν β γ =
      (if μ = β ∧ ν = γ then
          1 - η * (lam μ + lam ν) +
            pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam ν
        else 0) +
        ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) *
          η ^ 2 * lam μ * lam ν * ∑ α : Fin D, V α β * V α γ * V α μ * V α ν := by rfl

/-- Exact eigenbasis representation of `covDynamicsOp` (`sgd_eos.tex:1296-1313`): when
$\boldsymbol{\Theta} = \mathbf{V}\boldsymbol{\Lambda}\mathbf{V}^\top$ with
$\mathbf{V}^\top \mathbf{V} = \mathbf{I}$,
$(\mathbf{V}^\top \mathbf{T}(\boldsymbol{\Sigma})\mathbf{V})_{\mu\nu} =
\sum_{\beta,\gamma} \mathbf{T}_{\mu\nu,\beta\gamma} (\mathbf{V}^\top\boldsymbol{\Sigma}
\mathbf{V})_{\beta\gamma}$. -/
theorem rotated_covDynamicsOp_eq_eigenCovTensor {D : ℕ} (η : ℝ) (B : ℕ)
    {Θ V covMat : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hΘ : Θ = V * Matrix.diagonal lam * Vᵀ) (hV : Vᵀ * V = 1) (μ ν : Fin D) :
    (rotatedSecondMoment V (covDynamicsOp η B Θ covMat)) μ ν =
      ∑ β : Fin D, ∑ γ : Fin D,
        eigenCovTensor η B V lam μ ν β γ * (rotatedSecondMoment V covMat) β γ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin D))).mp hV
  let Λ : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal lam
  let S : Matrix (Fin D) (Fin D) ℝ := rotatedSecondMoment V covMat
  have hΘ_conj : Vᵀ * Θ * V = Λ := by
    rw [hΘ]
    calc
      Vᵀ * (V * Λ * Vᵀ) * V = (Vᵀ * V) * Λ * (Vᵀ * V) := by
        simp only [Matrix.mul_assoc]
      _ = Λ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hcov_recon : V * S * Vᵀ = covMat := by
    calc
      V * S * Vᵀ = (V * Vᵀ) * covMat * (V * Vᵀ) := by
        simp only [S, rotatedSecondMoment_def, Matrix.mul_assoc]
      _ = covMat := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
  have h1 : Vᵀ * (Θ * covMat) * V = Λ * S := by
    calc
      Vᵀ * (Θ * covMat) * V = Vᵀ * (Θ * ((V * Vᵀ) * covMat)) * V := by
        rw [hVVt, Matrix.one_mul]
      _ = (Vᵀ * Θ * V) * (Vᵀ * covMat * V) := by simp only [Matrix.mul_assoc]
      _ = Λ * S := by rw [hΘ_conj]; rfl
  have h2 : Vᵀ * (covMat * Θ) * V = S * Λ := by
    calc
      Vᵀ * (covMat * Θ) * V = Vᵀ * (covMat * ((V * Vᵀ) * Θ)) * V := by
        rw [hVVt, Matrix.one_mul]
      _ = (Vᵀ * covMat * V) * (Vᵀ * Θ * V) := by simp only [Matrix.mul_assoc]
      _ = S * Λ := by rw [hΘ_conj]; rfl
  have h3 : Vᵀ * (Θ * covMat * Θ) * V = Λ * S * Λ := by
    calc
      Vᵀ * (Θ * covMat * Θ) * V
          = Vᵀ * (Θ * (V * Vᵀ) * covMat * (V * Vᵀ) * Θ) * V := by
        rw [hVVt, Matrix.mul_one, Matrix.mul_one]
      _ = (Vᵀ * Θ * V) * (Vᵀ * covMat * V) * (Vᵀ * Θ * V) := by
        simp only [Matrix.mul_assoc]
      _ = Λ * S * Λ := by rw [hΘ_conj]; rfl
  have h4 : Vᵀ * (Θ * diagPart covMat * Θ) * V =
      Λ * (Vᵀ * diagPart (V * S * Vᵀ) * V) * Λ := by
    rw [hcov_recon]
    calc
      Vᵀ * (Θ * diagPart covMat * Θ) * V
          = Vᵀ * (Θ * (V * Vᵀ) * diagPart covMat * (V * Vᵀ) * Θ) * V := by
        rw [hVVt, Matrix.mul_one, Matrix.mul_one]
      _ = (Vᵀ * Θ * V) * (Vᵀ * diagPart covMat * V) * (Vᵀ * Θ * V) := by
        simp only [Matrix.mul_assoc]
      _ = Λ * (Vᵀ * diagPart covMat * V) * Λ := by rw [hΘ_conj]
  have hrot : rotatedSecondMoment V (covDynamicsOp η B Θ covMat) =
      S - η • (Λ * S + S * Λ) +
        (pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2) • (Λ * S * Λ) +
        (((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) * η ^ 2) •
          (Λ * (Vᵀ * diagPart (V * S * Vᵀ) * V) * Λ) := by
    rw [rotatedSecondMoment_def, covDynamicsOp_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [← rotatedSecondMoment_def V covMat, h1, h2, h3, h4]
  have hdiag_term : (Λ * (Vᵀ * diagPart (V * S * Vᵀ) * V) * Λ) μ ν =
      ∑ β : Fin D, ∑ γ : Fin D,
        (lam μ * lam ν * ∑ α : Fin D, V α β * V α γ * V α μ * V α ν) * S β γ := by
    have hD_diag : (Vᵀ * diagPart (V * S * Vᵀ) * V) μ ν =
        ∑ α : Fin D, V α μ * (V * S * Vᵀ) α α * V α ν := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc
        ∑ x : Fin D, (∑ α : Fin D, V α μ * diagPart (V * S * Vᵀ) α x) * V x ν
            = ∑ x : Fin D, (V x μ * (V * S * Vᵀ) x x) * V x ν := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp [diagPart_apply_same]
          · intro α _ hαx
            simp [diagPart_apply_of_ne _ hαx]
          · intro hx
            exact absurd (Finset.mem_univ x) hx
        _ = ∑ α : Fin D, V α μ * (V * S * Vᵀ) α α * V α ν := by rfl
    have hVSV_diag : ∀ α : Fin D,
        (V * S * Vᵀ) α α = ∑ β : Fin D, ∑ γ : Fin D, (V α β * V α γ) * S β γ := fun α ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    have hinner : ∀ α : Fin D,
        lam μ * (V α μ * (∑ β : Fin D, ∑ γ : Fin D, (V α β * V α γ) * S β γ) * V α ν) *
          lam ν =
          ∑ β : Fin D, ∑ γ : Fin D,
            (lam μ * lam ν * (V α β * V α γ * V α μ * V α ν)) * S β γ := fun α ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [show (Λ * (Vᵀ * diagPart (V * S * Vᵀ) * V) * Λ) μ ν =
        lam μ * (Vᵀ * diagPart (V * S * Vᵀ) * V) μ ν * lam ν by
      simp [Λ, Matrix.diagonal_mul, Matrix.mul_diagonal]]
    rw [hD_diag]
    simp_rw [hVSV_diag]
    calc
      lam μ * (∑ α : Fin D, V α μ * (∑ β : Fin D, ∑ γ : Fin D, (V α β * V α γ) * S β γ) *
          V α ν) * lam ν
          = ∑ α : Fin D, ∑ β : Fin D, ∑ γ : Fin D,
              (lam μ * lam ν * (V α β * V α γ * V α μ * V α ν)) * S β γ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦ hinner α
      _ = ∑ β : Fin D, ∑ α : Fin D, ∑ γ : Fin D,
            (lam μ * lam ν * (V α β * V α γ * V α μ * V α ν)) * S β γ := Finset.sum_comm
      _ = ∑ β : Fin D, ∑ γ : Fin D, ∑ α : Fin D,
            (lam μ * lam ν * (V α β * V α γ * V α μ * V α ν)) * S β γ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ β : Fin D, ∑ γ : Fin D,
            (lam μ * lam ν * ∑ α : Fin D, V α β * V α γ * V α μ * V α ν) * S β γ := by
        refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hS_sum : (1 - η * (lam μ + lam ν) +
      pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam ν) * S μ ν =
      ∑ β : Fin D, ∑ γ : Fin D, (if μ = β ∧ ν = γ then
        1 - η * (lam μ + lam ν) +
          pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam ν
        else 0) * S β γ := by
    rw [Finset.sum_eq_single μ]
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro γ _ hγ; simp [hγ.symm]
      · intro hν; exact absurd (Finset.mem_univ ν) hν
    · intro β _ hβ
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      simp [hβ.symm]
    · intro hμ; exact absurd (Finset.mem_univ μ) hμ
  rw [hrot]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hdiag_term]
  have hΛS : (Λ * S) μ ν = lam μ * S μ ν := by simp [Λ, Matrix.diagonal_mul]
  have hSΛ : (S * Λ) μ ν = S μ ν * lam ν := by simp [Λ, Matrix.mul_diagonal]
  have hΛSΛ : (Λ * S * Λ) μ ν = lam μ * lam ν * S μ ν := by
    simp [Λ, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [hΛS, hSΛ, hΛSΛ]
  have hcomb : S μ ν - η * (lam μ * S μ ν + S μ ν * lam ν) +
      pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * (lam μ * lam ν * S μ ν) =
      (1 - η * (lam μ + lam ν) +
        pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam ν) * S μ ν := by ring
  rw [hcomb, hS_sum]
  simp only [eigenCovTensor_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Diagonal covariance evolution matrix $\mathbf{D}$ governing the diagonal entries
$\mathbf{p}_t = \mathrm{diag}(\mathbf{S}_t)$ (`sgd_eos.tex:1322`). -/
noncomputable def diagCovOperator {D : ℕ} (η : ℝ) (B : ℕ)
    (V Λ : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (1 - η • Λ) ^ 2 + (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) • (η ^ 2 • Λ ^ 2) +
    ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) •
      (η ^ 2 • (Λ ^ 2 * modeCouplingMatrix V))

theorem diagCovOperator_def {D : ℕ} (η : ℝ) (B : ℕ)
    (V Λ : Matrix (Fin D) (Fin D) ℝ) :
    diagCovOperator η B V Λ =
      (1 - η • Λ) ^ 2 + (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) • (η ^ 2 • Λ ^ 2) +
        ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) •
          (η ^ 2 • (Λ ^ 2 * modeCouplingMatrix V)) := by rfl

/-- Coordinatewise action of `diagCovOperator` matches the diagonal restriction
$\sum_\beta \mathbf{T}_{\mu\mu,\beta\beta} p_\beta$ (`sgd_eos.tex:1318-1322`). -/
theorem diagCovOperator_diagonal_mulVec {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) (lam p : Fin D → ℝ) (μ : Fin D) :
    (diagCovOperator η B V (Matrix.diagonal lam) *ᵥ p) μ =
      ∑ β : Fin D, eigenCovTensor η B V lam μ μ β β * p β := by
  let Λ : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal lam
  have h1 : (1 - η • Λ) ^ 2 = Matrix.diagonal fun α ↦ (1 - η * lam α) ^ 2 := by
    have hsub : 1 - η • Λ = Matrix.diagonal fun α ↦ 1 - η * lam α := by
      ext a b
      by_cases hab : a = b <;> simp [Λ, hab]
    rw [hsub, sq, Matrix.diagonal_mul_diagonal]
    simp_rw [← sq]
  have h2 : Λ ^ 2 = Matrix.diagonal fun α ↦ (lam α) ^ 2 := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    simp_rw [← sq]
  have h_lhs : (diagCovOperator η B V Λ *ᵥ p) μ =
      ((1 - η * lam μ) ^ 2 +
        (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) * (η ^ 2 * (lam μ) ^ 2)) * p μ +
        ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) *
          (η ^ 2 * ((lam μ) ^ 2 * ∑ β : Fin D, modeCouplingMatrix V μ β * p β)) := by
    rw [diagCovOperator_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h1, h2,
      ← Matrix.mulVec_mulVec p (Matrix.diagonal fun α ↦ (lam α) ^ 2) (modeCouplingMatrix V)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    change (1 - η * lam μ) ^ 2 * p μ +
        (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) * (η ^ 2 * (lam μ ^ 2 * p μ)) +
        ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) *
          (η ^ 2 * (lam μ ^ 2 * ∑ β : Fin D, modeCouplingMatrix V μ β * p β)) = _
    ring
  have h_rhs_diag :
      ∑ β : Fin D, (if μ = β ∧ μ = β then
        1 - η * (lam μ + lam μ) +
          pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 * lam μ * lam μ else 0) * p β =
        ((1 - η * lam μ) ^ 2 +
          (pairBatchFraction B D * (batchFraction B D)⁻¹ - 1) * (η ^ 2 * (lam μ) ^ 2)) * p μ := by
    rw [Finset.sum_eq_single μ]
    · simp only [true_and, ↓reduceIte]
      ring
    · intro β _ hβ
      simp [hβ.symm]
    · intro hμ
      exact absurd (Finset.mem_univ μ) hμ
  rw [h_lhs]
  simp only [eigenCovTensor_apply, add_mul, Finset.sum_add_distrib]
  rw [h_rhs_diag]
  congr 1
  · ring
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [modeCouplingMatrix_apply]
    have hsum_α : ∑ α : Fin D, (V α μ) ^ 2 * (V α β) ^ 2 =
        ∑ α : Fin D, V α β * V α β * V α μ * V α μ :=
      Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hsum_α]
    ring

/-- Similarity conjugation of `diagCovOperator` by an invertible diagonal eigenvalue matrix
$\boldsymbol{\Lambda}$ yields $\mathbf{A} + \mathbf{B}$ (`sgd_eos.tex:1325-1332`). -/
theorem diagCovOperator_conj_posDiag {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) {Λ : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hΛ : Λ = Matrix.diagonal lam) (hlam : ∀ i, lam i ≠ 0) :
    Λ⁻¹ * diagCovOperator η B V Λ * Λ =
      detDiagMatrix η B Λ + stochDiagMatrix η B Λ (modeCouplingMatrix V) := by
  have hinv : Λ⁻¹ = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hΛ, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hlam i)]
    · simp [hij]
  have hinv_mul : Λ⁻¹ * Λ = 1 := by
    rw [hinv, hΛ, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hlam i)]
    · simp [hij]
  have hcomm_one_sub : (1 - η • Λ) ^ 2 * Λ = Λ * (1 - η • Λ) ^ 2 := by
    have hcomm : Commute (1 - η • Λ) Λ :=
      (Commute.one_left Λ).sub_left ((Commute.refl Λ).smul_left η)
    exact (hcomm.pow_left 2).eq
  have h1 : Λ⁻¹ * (1 - η • Λ) ^ 2 * Λ = (1 - η • Λ) ^ 2 := by
    calc
      Λ⁻¹ * (1 - η • Λ) ^ 2 * Λ = Λ⁻¹ * ((1 - η • Λ) ^ 2 * Λ) := by rw [Matrix.mul_assoc]
      _ = (Λ⁻¹ * Λ) * (1 - η • Λ) ^ 2 := by rw [hcomm_one_sub, ← Matrix.mul_assoc]
      _ = (1 - η • Λ) ^ 2 := by rw [hinv_mul, Matrix.one_mul]
  have h2 : Λ⁻¹ * (Λ ^ 2) * Λ = Λ ^ 2 := by
    calc
      Λ⁻¹ * (Λ ^ 2) * Λ = (Λ⁻¹ * Λ) * (Λ * Λ) := by
        rw [sq]; simp only [Matrix.mul_assoc]
      _ = Λ ^ 2 := by rw [hinv_mul, Matrix.one_mul, sq]
  have h3 : Λ⁻¹ * (Λ ^ 2 * modeCouplingMatrix V) * Λ = Λ * modeCouplingMatrix V * Λ := by
    calc
      Λ⁻¹ * (Λ ^ 2 * modeCouplingMatrix V) * Λ
          = (Λ⁻¹ * Λ) * Λ * modeCouplingMatrix V * Λ := by
        rw [sq]; simp only [Matrix.mul_assoc]
      _ = Λ * modeCouplingMatrix V * Λ := by rw [hinv_mul, Matrix.one_mul]
  rw [diagCovOperator_def, detDiagMatrix_def, stochDiagMatrix_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, h2, h3]
  simp_rw [smul_smul]

/-- For an invertible diagonal matrix $\boldsymbol{\Lambda} = \mathrm{diag}(\lambda)$, its
Moore-Penrose pseudoinverse equals the diagonal matrix of coordinatewise reciprocals. -/
theorem normalizedDiagVec_diagonal_nonzero {D : ℕ} (lam : Fin D → ℝ)
    (hlam : ∀ i, lam i ≠ 0) :
    (Matrix.diagonal lam).pinv = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
  let Λ : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal lam
  let G : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal fun i ↦ (lam i)⁻¹
  have hΛG : Λ * G = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hlam i)]
    · simp [hij]
  have hGΛ : G * Λ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hlam i)]
    · simp [hij]
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse (A := Λ) (G := G)).mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hΛG, Matrix.one_mul]
  · rw [hGΛ, Matrix.one_mul]
  · rw [hΛG]; exact Matrix.isHermitian_one
  · rw [hGΛ]; exact Matrix.isHermitian_one

/-- Eq. (8) (`\label{eq:pvec_volt}`, one-step operator identity): when $\boldsymbol{\Lambda} =
\mathrm{diag}(\lambda)$ has nonzero diagonal entries, the normalized diagonal vector satisfies
$\boldsymbol{\Lambda}^+(\mathbf{D}\mathbf{p}) = (\mathbf{A} + \mathbf{B})
(\boldsymbol{\Lambda}^+\mathbf{p})$. -/
theorem normalizedDiagVec_diagCovOperator_eq {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) {Λ : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hΛ : Λ = Matrix.diagonal lam) (hlam : ∀ i, lam i ≠ 0) (p : Fin D → ℝ) :
    normalizedDiagVec Λ (diagCovOperator η B V Λ *ᵥ p) =
      (detDiagMatrix η B Λ + stochDiagMatrix η B Λ (modeCouplingMatrix V)) *ᵥ
        normalizedDiagVec Λ p := by
  have hpinv : Λ.pinv = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
    rw [hΛ]; exact normalizedDiagVec_diagonal_nonzero lam hlam
  have hinv : Λ⁻¹ = Λ.pinv := by
    rw [hpinv]
    refine Matrix.inv_eq_right_inv ?_
    rw [hΛ, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hlam i)]
    · simp [hij]
  have hΛ_pinv : Λ * Λ.pinv = 1 := by
    rw [hpinv, hΛ, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hlam i)]
    · simp [hij]
  rw [normalizedDiagVec_apply, normalizedDiagVec_apply,
    ← diagCovOperator_conj_posDiag η B V hΛ hlam, hinv]
  calc
    Λ.pinv *ᵥ (diagCovOperator η B V Λ *ᵥ p)
        = (Λ.pinv * diagCovOperator η B V Λ) *ᵥ ((Λ * Λ.pinv) *ᵥ p) := by
      rw [hΛ_pinv, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    _ = (Λ.pinv * diagCovOperator η B V Λ * Λ) *ᵥ (Λ.pinv *ᵥ p) := by
      simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Eq. (8) (`\label{eq:pvec_volt}`, iterated form): $\boldsymbol{\Lambda}^+
(\mathbf{D}^t \mathbf{p}_0) = (\mathbf{A} + \mathbf{B})^t (\boldsymbol{\Lambda}^+
\mathbf{p}_0)$. -/
theorem normalizedDiagVec_diagCovOperator_iterate {D : ℕ} (η : ℝ) (B : ℕ)
    (V : Matrix (Fin D) (Fin D) ℝ) {Λ : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ}
    (hΛ : Λ = Matrix.diagonal lam) (hlam : ∀ i, lam i ≠ 0) (p₀ : Fin D → ℝ) (t : ℕ) :
    normalizedDiagVec Λ ((diagCovOperator η B V Λ) ^ t *ᵥ p₀) =
      (detDiagMatrix η B Λ + stochDiagMatrix η B Λ (modeCouplingMatrix V)) ^ t *ᵥ
        normalizedDiagVec Λ p₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      normalizedDiagVec_diagCovOperator_eq η B V hΛ hlam, ih]

end Papers.arxiv_2404_19261
