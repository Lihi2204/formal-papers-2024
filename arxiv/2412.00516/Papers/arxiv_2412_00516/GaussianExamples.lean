module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2412_00516.Defs
public import Papers.arxiv_2412_00516.MatrixJoinMeet
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.PosSemidefProjection
import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.Optimality
import PaperLib.Probability.ConvexOrder.Coupling
import PaperLib.Probability.ConvexOrder.Dilation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2412_00516.ConvexOrderPrelim
import Papers.arxiv_2412_00516.MainTheorems
import Papers.arxiv_2412_00516.TwoConvexDuality
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Centered Gaussian Optimality and Non-Commuting Counterexamples

Subsection 4.2 and the non-commuting Gaussian counterexamples for *Kantorovich-Rubinstein duality
theory for the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under
standard Lean axioms (building on `MatrixJoinMeet`):

1. **General centered Gaussian optimality**: for all $M, N \in \mathcal{S}^{d \times d}_+$, the
   quadratic potential `gaussianOptPotential` ($u(x) = \frac{1}{2}\langle x, S x\rangle$) attains
   `hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = ot3Value μ ν = (1 / 2 : ℝ) * ‖N - M‖_*`,
   $\overline{\rho} = \mathcal{N}(0, M \vee N)$ belongs to `ConvexDominantSet μ ν` and attains
   `minVarValue μ ν = (M ∨ N).trace`, every minimal-variance dominant has covariance matrix
   $M \vee N$, and optimal three-plans with third marginal $\mathcal{N}(0, M \vee N)$ and explicit
   Gaussian martingale marginals exist.
2. **Commuting Gaussian coupling & non-commuting counterexamples**: when `Commute M N`,
   $(M \wedge N)$ and the block covariance matrix $G = \begin{bmatrix} M & M \wedge N \\ M \wedge N
   & N \end{bmatrix}$ are positive semidefinite and induce an explicit Gaussian optimal three-plan;
   on `Fin 2`, an explicit strictly positive definite non-commuting pair
   `(erratum3MatM, erratum3MatN)` refutes positive semidefiniteness of `M ∧ N` and of `G`.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.2 `\label{ex:Gaussian}` (lines 1374–1470): `gaussianOptPotential`,
  `gradient_gaussianOptPotential`, `hasOneLipGrad_gaussianOptPotential`,
  `midpointGradTarget_gaussianOptPotential`, `gaussian_hessianKR_ot3_minVar_optimality`,
  `posSemidef_matrixMeet_of_commute`, `posSemidef_fromBlocks_matrixMeet_of_commute`,
  `commuting_gaussian_explicit_threePlan_optimal`, `not_posSemidef_matrixMeet_erratum3`,
  `not_posSemidef_blockCov_erratum3`, `not_exists_gaussian_blockCov_erratum3`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. General Centered Gaussian Optimality (Non-Commuting Included) -/

section GeneralGaussianOptimality

/-- Quadratic potential $u(x) = \frac{1}{2}\langle x, S x \rangle$ associated with the spectral
sign matrix $S = P_+ - P_-$ of $N - M$. -/
noncomputable def gaussianOptPotential {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 : ℝ)⁻¹ * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralSignMatrix M N) x⟫

/-- Definitional unfolding of `gaussianOptPotential`. -/
lemma gaussianOptPotential_def {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianOptPotential M N x =
      (2 : ℝ)⁻¹ * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralSignMatrix M N) x⟫ := by rfl

private lemma hasFDerivAt_quadratic {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ)⁻¹ * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hT_sym : ∀ u v : E, ⟪T u, v⟫ = ⟪u, T v⟫ := fun u v ↦ by
    have h1 := ContinuousLinearMap.adjoint_inner_left T v u
    rwa [Matrix.adjoint_toEuclideanCLM A, Matrix.conjTranspose_eq_transpose_of_trivial,
      hA.eq] at h1
  have hfd_in : HasFDerivAt (fun y : E ↦ ⟪y, T y⟫)
      (fderivInnerCLM ℝ (x, T x) ∘SL (ContinuousLinearMap.id ℝ E).prod T) x :=
    HasFDerivAt.inner ℝ (hasFDerivAt_id x) (T.hasFDerivAt (x := x))
  refine (hfd_in.const_mul (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul]
  rw [toDual_apply_apply, ← hT_sym x v, real_inner_comm v (T x)]
  ring

/-- Gradient of `gaussianOptPotential M N`: $\nabla u(x) = (P_+ - P_-) x$ for symmetric $M, N$. -/
theorem gradient_gaussianOptPotential {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianOptPotential M N) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralSignMatrix M N) x :=
  HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_quadratic (spectralSignMatrix_props hM hN).1 x))

/-- `gaussianOptPotential M N` satisfies `MeasureTheory.HasOneLipGrad` for symmetric $M, N$. -/
theorem hasOneLipGrad_gaussianOptPotential {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    MeasureTheory.HasOneLipGrad (gaussianOptPotential M N) := by
  let S := spectralSignMatrix M N
  have hS_props := spectralSignMatrix_props hM hN
  have hT_iso : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S v‖ = ‖v‖ := fun v ↦ by
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
    have hT_adj : ContinuousLinearMap.adjoint T = T := by
      dsimp [T]; rw [Matrix.adjoint_toEuclideanCLM S, Matrix.conjTranspose_eq_transpose_of_trivial,
        hS_props.1.eq]
    have hTT : T (T v) = v := by
      ext i
      simp only [T, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      change (S *ᵥ (S *ᵥ v.ofLp)) i = v.ofLp i
      rw [Matrix.mulVec_mulVec, hS_props.2.1, Matrix.one_mulVec]
    have hsq : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_left T v (T v), hT_adj, hTT]
    nlinarith [norm_nonneg (T v), norm_nonneg v]
  refine MeasureTheory.hasOneLipGrad_iff.mpr ⟨?_, ?_⟩
  · unfold gaussianOptPotential
    exact contDiff_const.mul
      (ContDiff.inner ℝ contDiff_id (Matrix.toEuclideanCLM (𝕜 := ℝ) S).contDiff)
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [gradient_gaussianOptPotential hM hN x, gradient_gaussianOptPotential hM hN y,
      NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, hT_iso (x - y)]

private lemma split_by_spectralProj {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    x = Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNonneg M N) x +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNeg M N) x := by
  have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by simp
  conv_lhs => rw [← h0, (spectralProjNonneg_add_neg hM hN).symm]
  ext i
  simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]

/-- Midpoint-gradient target for `gaussianOptPotential M N`: $z_u(x, y) = P_- x + P_+ y$. -/
theorem midpointGradTarget_gaussianOptPotential {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (x y : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.midpointGradTarget (gaussianOptPotential M N) x y =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNeg M N) x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNonneg M N) y := by
  have hsub_clm : ∀ z : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralSignMatrix M N) z =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNonneg M N) z -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNeg M N) z := fun z ↦ by
    ext i
    simp [spectralSignMatrix_def, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  rw [MeasureTheory.midpointGradTarget_apply, gradient_gaussianOptPotential hM hN x,
    gradient_gaussianOptPotential hM hN y, hsub_clm x, hsub_clm y]
  nth_rw 1 [split_by_spectralProj hM hN x, split_by_spectralProj hM hN y]
  module

private lemma measureVariance_multivariateGaussian_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    measureVariance (multivariateGaussian 0 S) = S.trace := by
  have hmean : ∫ x : EuclideanSpace ℝ (Fin d), x ∂multivariateGaussian 0 S = 0 :=
    integral_id_multivariateGaussian
  rw [measureVariance_def, measureMean_def, hmean]
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian 0 S) IsGaussian.memLp_two_id 0
  rwa [hmean, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at hcov

private lemma eval_ofMeasure_quadratic_multivariateGaussian {d : ℕ}
    {M N A : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (FirstOrderLoad.ofMeasure (multivariateGaussian 0 M) (multivariateGaussian 0 N)).eval
        (fun x ↦ (2 : ℝ)⁻¹ * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫) =
      (1 / 2 : ℝ) * (A * (N - M)).trace := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫
  have hf_int : ∀ η : Measure E, MemLp (id : E → E) 2 η → Integrable f η := fun η hη ↦ by
    have hcont : Continuous f :=
      continuous_const.mul (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous)
    refine Integrable.mono'
      (Integrable.const_mul (hη.integrable_norm_pow two_ne_zero)
        ((2 : ℝ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖))
      hcont.aestronglyMeasurable (ae_of_all η fun x ↦ ?_)
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫|
        ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x)
            (norm_nonneg _)
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖x‖ ^ 2 := by ring
  have hint_eq : ∀ {S : Matrix (Fin d) (Fin d) ℝ}, S.PosSemidef →
      ∫ x : E, f x ∂multivariateGaussian 0 S = (1 / 2 : ℝ) * (A * S).trace := fun {S} hS ↦ by
    have hcov := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      (multivariateGaussian 0 S) IsGaussian.memLp_two_id A
    simp only [integral_id_multivariateGaussian, sub_zero,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at hcov
    have hswitch : (∫ x : E, f x ∂multivariateGaussian 0 S) =
        (2 : ℝ)⁻¹ * ∫ x : E, ⟪A.toEuclideanLin x, x⟫ ∂multivariateGaussian 0 S := by
      rw [show (fun x ↦ f x) = fun x ↦ (2 : ℝ)⁻¹ * ⟪A.toEuclideanLin x, x⟫ from funext fun x ↦ by
        dsimp [f]; rw [Matrix.toEuclideanCLM_apply, real_inner_comm], integral_const_mul]
    rw [hswitch, hcov]; ring
  rw [FirstOrderLoad.eval_ofMeasure (hf_int _ IsGaussian.memLp_two_id)
      (hf_int _ IsGaussian.memLp_two_id), hint_eq hN, hint_eq hM, Matrix.mul_sub, Matrix.trace_sub]
  ring

private lemma le_covMatrix_of_convexOrder {d : ℕ}
    {μ ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hρ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ)
    (hcx : ConvexOrder μ ρ) :
    TauCeti.covMatrix μ ≤ TauCeti.covMatrix ρ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm_eq : measureMean μ = measureMean ρ := measureMean_eq_of_convexOrder hcx
  let m : E := measureMean μ
  have hm_μ : ∫ x : E, x ∂μ = m := by rw [← measureMean_def]
  have hm_ρ : ∫ x : E, x ∂ρ = m := by rw [← measureMean_def, ← hm_eq]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp
      (TauCeti.isHermitian_covMatrix ρ)).sub (Matrix.isHermitian_iff_isSymm.mp
      (TauCeti.isHermitian_covMatrix μ)))) fun w ↦ ?_
  let v : E := WithLp.toLp 2 w
  let f : E → ℝ := fun x ↦ ⟪v, x - m⟫ ^ 2
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp [f]
    have hlin : (a • x + b • y) - m = a • (x - m) + b • (y - m) := by
      calc (a • x + b • y) - m = (a • x + b • y) - (a + b) • m := by rw [hab, one_smul]
        _ = a • (x - m) + b • (y - m) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hsq : a * b * (⟪v, x - m⟫ - ⟪v, y - m⟫) ^ 2 ≥ 0 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * ⟪v, x - m⟫ ^ 2 + b * ⟪v, y - m⟫ ^ 2 -
        (a * ⟪v, x - m⟫ + b * ⟪v, y - m⟫) ^ 2 =
        a * b * (⟪v, x - m⟫ - ⟪v, y - m⟫) ^ 2 by
      calc _ = (a + b) * (a * ⟪v, x - m⟫ ^ 2 + b * ⟪v, y - m⟫ ^ 2) -
          (a * ⟪v, x - m⟫ + b * ⟪v, y - m⟫) ^ 2 := by rw [hab, one_mul]
        _ = _ := by ring]⟩
  have hf_int : ∀ {η : Measure E} [IsFiniteMeasure η], MemLp (id : E → E) 2 η → Integrable f η :=
    fun {η} _ hη ↦ by
      have hlin : MemLp (fun x : E ↦ ⟪v, x - m⟫) 2 η :=
        ((hη.sub (memLp_const m)).norm.const_mul ‖v‖).mono'
          (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable
          (ae_of_all η fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      exact (hlin.integrable_mul hlin).congr (ae_of_all η fun x ↦ (sq _).symm)
  have hle := hcx.integral_le hf_conv
    ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2)
    (hf_int hμ) (hf_int hρ)
  have hcov_quad : ∀ {η : Measure E} [IsProbabilityMeasure η],
      MemLp (id : E → E) 2 η → ∫ x : E, x ∂η = m →
      ∫ x : E, f x ∂η = w ⬝ᵥ (TauCeti.covMatrix η *ᵥ w) := fun {η} _ hη hmη ↦ by
    have hbil := TauCeti.covarianceBilin_eq_covMatrix η hη v v
    have hmean0 : ∫ x : E, ⟪v, x⟫ ∂η = ⟪v, m⟫ := by
      simpa only [innerSL_apply_apply, id_eq, hmη] using
        (innerSL ℝ v).integral_comp_comm (hη.integrable one_le_two)
    have haemeas : AEMeasurable (fun x : E ↦ ⟪v, x⟫) η :=
      ((innerSL ℝ v).integrable_comp (hη.integrable one_le_two)).aestronglyMeasurable.aemeasurable
    rw [covarianceBilin_apply_eq_cov hη v v, covariance_self haemeas,
      variance_eq_integral haemeas, hmean0] at hbil
    have hquad : ⟪v, (TauCeti.covMatrix η).toEuclideanLin v⟫ =
        w ⬝ᵥ (TauCeti.covMatrix η *ᵥ w) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [Matrix.toLpLin_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    rw [show f = fun x : E ↦ (⟪v, x⟫ - ⟪v, m⟫) ^ 2 from funext fun x ↦ by
      dsimp [f]; rw [inner_sub_right], hbil, hquad]
  rw [hcov_quad hμ hm_μ, hcov_quad hρ hm_ρ] at hle
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using hle

/-- **General centered Gaussian optimality (Theorem for Example 4.2 & Remark 4.2)**:
for any positive semidefinite matrices $M, N \in \mathcal{S}^{d \times d}_+$ (not necessarily
commuting), with $\mu = \mathcal{N}(0, M)$, $\nu = \mathcal{N}(0, N)$,
$\overline{\rho} = \mathcal{N}(0, M \vee N)$, and $u = \text{gaussianOptPotential } M\, N$:
1. `HasOneLipGrad u` and `(FirstOrderLoad.ofMeasure μ ν).eval u = hessianKRValue (...) =
   ot3Value μ ν = (1 / 2 : ℝ) * ‖N - M‖_*`;
2. $\overline{\rho} \in \mathcal{A}(\mu, \nu)$ and `measureVariance ρ̄ = minVarValue μ ν =
   (M ∨ N).trace`;
3. every minimal-variance dominant $\rho \in \mathcal{A}(\mu, \nu)$ has covariance matrix
   `TauCeti.covMatrix ρ = M ∨ N`;
4. there exists an optimal equilibrium three-plan $\pi \in \Sigma(\mu, \nu)$ with third marginal
   $\overline{\rho}$, `threePointCost π = ot3Value μ ν`, and $\pi$-a.e. midpoint condition
   $z = P_- x + P_+ y$;
5. explicit Gaussian martingale couplings $(\mathrm{Id}, \mathrm{Id} + \xi_+)$ from $\mu$ to
   $\overline{\rho}$ and $(\mathrm{Id}, \mathrm{Id} + \xi_-)$ from $\nu$ to $\overline{\rho}$
   exist with increment laws $\mathcal{N}(0, (N - M)_+)$ and $\mathcal{N}(0, (M - N)_+)$. -/
theorem gaussian_hessianKR_ot3_minVar_optimality {d : ℕ}
    {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    let hMs := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    let hNs := Matrix.isHermitian_iff_isSymm.mp hN.isHermitian
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) M
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) N
    let ρbar := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (matrixJoin M N hMs hNs)
    let u := gaussianOptPotential M N
    MeasureTheory.HasOneLipGrad u ∧
      (FirstOrderLoad.ofMeasure μ ν).eval u = hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = (1 / 2 : ℝ) * Matrix.nuclearNorm (N - M) ∧
      ot3Value μ ν = (1 / 2 : ℝ) * Matrix.nuclearNorm (N - M) ∧
      ρbar ∈ ConvexDominantSet μ ν ∧
      measureVariance ρbar = minVarValue μ ν ∧
      minVarValue μ ν = (matrixJoin M N hMs hNs).trace ∧
      (∀ ρ ∈ ConvexDominantSet μ ν, measureVariance ρ = minVarValue μ ν →
        TauCeti.covMatrix ρ = matrixJoin M N hMs hNs) ∧
      (∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
        π.map (fun p ↦ p.2.2) = ρbar ∧
        MeasureTheory.threePointCost π = ot3Value μ ν ∧
        ∀ᵐ p ∂π, p.2.2 =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNeg M N) p.1 +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNonneg M N) p.2.1) ∧
      (∃ γ₁₃ γ₂₃ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IsMartingaleCouplingMeasure γ₁₃ μ ρbar ∧
        ProbabilityTheory.IsMartingaleCouplingMeasure γ₂₃ ν ρbar ∧
        γ₁₃ = μ ⊗ₘ ProbabilityTheory.incrementKernel
          (multivariateGaussian 0 (posSemidefPartSymm (hNs.sub hMs))) ∧
        γ₂₃ = ν ⊗ₘ ProbabilityTheory.incrementKernel
          (multivariateGaussian 0 (posSemidefPartSymm (hMs.sub hNs)))) := by
  intro hMs hNs μ ν ρbar u
  let E := EuclideanSpace ℝ (Fin d)
  have hμ_lp : MemLp (id : E → E) 2 μ := IsGaussian.memLp_two_id
  have hν_lp : MemLp (id : E → E) 2 ν := IsGaussian.memLp_two_id
  have hmean : measureMean μ = measureMean ν := by
    rw [measureMean_def, measureMean_def, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian]
  have hu_lip : MeasureTheory.HasOneLipGrad u := hasOneLipGrad_gaussianOptPotential hMs hNs
  have hS_props := spectralSignMatrix_props hMs hNs
  have heval_u : (FirstOrderLoad.ofMeasure μ ν).eval u =
      (1 / 2 : ℝ) * Matrix.nuclearNorm (N - M) := by
    change (FirstOrderLoad.ofMeasure μ ν).eval
      (fun x ↦ (2 : ℝ)⁻¹ * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralSignMatrix M N) x⟫) = _
    rw [eval_ofMeasure_quadratic_multivariateGaussian hM hN, hS_props.2.2.2.2]
  have hjoin_psd : (matrixJoin M N hMs hNs).PosSemidef := posSemidef_matrixJoin hM hNs
  have hρbar_lp : MemLp (id : E → E) 2 ρbar := IsGaussian.memLp_two_id
  have hρbar_mem : ρbar ∈ ConvexDominantSet μ ν :=
    mem_convexDominantSet_iff.mpr ⟨inferInstance, hρbar_lp,
      convexOrder_multivariateGaussian_zero_of_sub_posSemidef hM
        (Matrix.le_iff.mp (le_matrixJoin_left hMs hNs)),
      convexOrder_multivariateGaussian_zero_of_sub_posSemidef hN
        (Matrix.le_iff.mp (le_matrixJoin_right hMs hNs))⟩
  have hvar_μ : measureVariance μ = M.trace := measureVariance_multivariateGaussian_zero hM
  have hvar_ν : measureVariance ν = N.trace := measureVariance_multivariateGaussian_zero hN
  have hvar_ρbar : measureVariance ρbar = (matrixJoin M N hMs hNs).trace :=
    measureVariance_multivariateGaussian_zero hjoin_psd
  have hminVar_le : minVarValue μ ν ≤ (matrixJoin M N hMs hNs).trace := by
    rw [minVarValue_def, ← hvar_ρbar]
    exact csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact measureVariance_nonneg η⟩
      ⟨ρbar, hρbar_mem, rfl⟩
  have heval_le_kr : (FirstOrderLoad.ofMeasure μ ν).eval u ≤
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν) := by
    rw [hessianKRValue_def]
    refine le_csSup ⟨zolotarev2Dist μ ν, fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_⟩ ⟨u, hu_lip, rfl⟩
    rw [FirstOrderLoad.eval_ofMeasure (hv.integrable hμ_lp) (hv.integrable hν_lp)]
    exact MeasureTheory.integral_sub_le_zolotarev2Dist hv
      (MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq hμ_lp hν_lp hmean)
  have hbridge := hessianKRValue_eq_minVarValue_sub hμ_lp hν_lp hmean
  have htr_id := trace_add_trace_add_nuclearNorm_eq hMs hNs
  have hkr_eq : hessianKRValue (FirstOrderLoad.ofMeasure μ ν) =
      (1 / 2 : ℝ) * Matrix.nuclearNorm (N - M) := by linarith
  have heval_opt : (FirstOrderLoad.ofMeasure μ ν).eval u =
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν) := by linarith
  have hot_eq : ot3Value μ ν = (1 / 2 : ℝ) * Matrix.nuclearNorm (N - M) :=
    (hessianKRValue_ofMeasure_eq_ot3Value hμ_lp hν_lp hmean).symm.trans hkr_eq
  have hminVar_eq : minVarValue μ ν = (matrixJoin M N hMs hNs).trace := by linarith
  have hρbar_opt : measureVariance ρbar = minVarValue μ ν := by linarith
  have hcov_uniq : ∀ ρ ∈ ConvexDominantSet μ ν, measureVariance ρ = minVarValue μ ν →
      TauCeti.covMatrix ρ = matrixJoin M N hMs hNs := fun ρ hρ hρ_min ↦ by
    obtain ⟨_, hρ_lp, hμρ, hνρ⟩ := mem_convexDominantSet_iff.mp hρ
    have hm_ρ : ∫ x : E, x ∂ρ = 0 := by
      have hm := (measureMean_eq_of_convexOrder hμρ).symm
      rwa [measureMean_def, measureMean_def, integral_id_multivariateGaussian] at hm
    have hvar_ρ_tr : (TauCeti.covMatrix ρ).trace = (matrixJoin M N hMs hNs).trace := by
      have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        ρ hρ_lp 0
      rw [hm_ρ, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hcov
      have hvar_def : measureVariance ρ = ∫ x : E, ‖x - 0‖ ^ 2 ∂ρ := by
        rw [measureVariance_def, measureMean_def, hm_ρ]
      linarith
    exact (trace_matrixJoin_le_and_eq_iff hM hN (TauCeti.posSemidef_covMatrix ρ hρ_lp)
      (by rw [← TauCeti.Probability.covMatrix_multivariateGaussian 0 hM]
          exact le_covMatrix_of_convexOrder hμ_lp hρ_lp hμρ)
      (by rw [← TauCeti.Probability.covMatrix_multivariateGaussian 0 hN]
          exact le_covMatrix_of_convexOrder hν_lp hρ_lp hνρ)).2.mp hvar_ρ_tr
  obtain ⟨π, hπ, hπ_trd, hπ_opt⟩ :=
    exists_optimal_threePlan_of_minVar_minimizer hμ_lp hν_lp hρbar_mem hρbar_opt
  have hae_mid : ∀ᵐ p ∂π, p.2.2 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNeg M N) p.1 +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNonneg M N) p.2.1 := by
    have hkr_z2 := hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ_lp hν_lp hmean
    have hot_z2 := (hessianKRValue_ofMeasure_eq_ot3Value hμ_lp hν_lp hmean).symm.trans hkr_z2
    have hpi_eq := ((MeasureTheory.isOptimal_threePlan_and_hasOneLipGrad_iff hπ hu_lip).mp
      ⟨hπ_opt.trans hot_z2, by
        rw [← FirstOrderLoad.eval_ofMeasure (hu_lip.integrable hμ_lp) (hu_lip.integrable hν_lp)]
        exact heval_opt.trans hkr_z2⟩).1
    have hproj12_meas : Measurable (fun p : E × E × E ↦ (p.1, p.2.1)) := by fun_prop
    have hS_cont : Continuous (fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2)) :=
      continuous_fst.prodMk (continuous_snd.prodMk
        (MeasureTheory.continuous_midpointGradTarget hu_lip))
    let A : Set (E × E × E) := { p | p.2.2 = midpointGradTarget u p.1 p.2.1 }
    have hA_closed : IsClosed A :=
      isClosed_eq (continuous_snd.comp continuous_snd)
        ((MeasureTheory.continuous_midpointGradTarget hu_lip).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hπ_univ : π A = 1 := by
      have := hπ.isProbabilityMeasure
      conv_lhs => rw [hpi_eq]
      rw [Measure.map_apply hS_cont.measurable hA_closed.measurableSet,
        show (fun q : E × E ↦ (q.1, q.2, midpointGradTarget u q.1 q.2)) ⁻¹' A =
          Set.univ by ext q; simp only [Set.mem_preimage, Set.mem_univ, iff_true, A]; rfl,
        Measure.map_apply hproj12_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hae0 : ∀ᵐ p ∂π, p.2.2 = midpointGradTarget u p.1 p.2.1 := ae_iff.mpr (by
      have := hπ.isProbabilityMeasure
      change π Aᶜ = 0
      rw [measure_compl hA_closed.measurableSet (measure_ne_top π _), hπ_univ, measure_univ,
        tsub_self])
    exact hae0.mono fun p hp ↦ hp.trans (midpointGradTarget_gaussianOptPotential hMs hNs p.1 p.2.1)
  let P1 := posSemidefPartSymm (hNs.sub hMs)
  let P2 := posSemidefPartSymm (hMs.sub hNs)
  let η₁ := multivariateGaussian (0 : E) P1
  let η₂ := multivariateGaussian (0 : E) P2
  have hcomp₁ : ProbabilityTheory.incrementKernel η₁ ∘ₘ μ = ρbar := by
    rw [ProbabilityTheory.comp_incrementKernel_eq, ← Measure.conv,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hM
        (posSemidef_posSemidefPartSymm (hNs.sub hMs)), add_zero, ← matrixJoin_def M N hMs hNs]
  have hcomp₂ : ProbabilityTheory.incrementKernel η₂ ∘ₘ ν = ρbar := by
    rw [ProbabilityTheory.comp_incrementKernel_eq, ← Measure.conv,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hN
        (posSemidef_posSemidefPartSymm (hMs.sub hNs)), add_zero,
      ← matrixJoin_eq_add_sub_pos M N hMs hNs]
  have hγ₁₃ : ProbabilityTheory.IsMartingaleCouplingMeasure
      (μ ⊗ₘ ProbabilityTheory.incrementKernel η₁) μ ρbar := by
    rw [← hcomp₁]
    exact ProbabilityTheory.isMartingaleCouplingMeasure_compProd
      (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, IsGaussian.integrable_id⟩) _
      (fun x ↦ (ProbabilityTheory.isDilationKernel_incrementKernel IsGaussian.integrable_id
        integral_id_multivariateGaussian).integral_id_eq x)
      (by rw [hcomp₁]; exact IsGaussian.integrable_id)
  have hγ₂₃ : ProbabilityTheory.IsMartingaleCouplingMeasure
      (ν ⊗ₘ ProbabilityTheory.incrementKernel η₂) ν ρbar := by
    rw [← hcomp₂]
    exact ProbabilityTheory.isMartingaleCouplingMeasure_compProd
      (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, IsGaussian.integrable_id⟩) _
      (fun y ↦ (ProbabilityTheory.isDilationKernel_incrementKernel IsGaussian.integrable_id
        integral_id_multivariateGaussian).integral_id_eq y)
      (by rw [hcomp₂]; exact IsGaussian.integrable_id)
  exact ⟨hu_lip, heval_opt, hkr_eq, hot_eq, hρbar_mem, hρbar_opt, hminVar_eq, hcov_uniq,
    ⟨π, hπ, hπ_trd, hπ_opt, hae_mid⟩,
    ⟨μ ⊗ₘ ProbabilityTheory.incrementKernel η₁, ν ⊗ₘ ProbabilityTheory.incrementKernel η₂,
      hγ₁₃, hγ₂₃, rfl, rfl⟩⟩

end GeneralGaussianOptimality

/-! ### 2. Commuting Gaussian Case & Explicit Jointly Gaussian 3-Plan -/

section CommutingGaussian

/-- Under `Commute M N`, `matrixMeet M N` is positive semidefinite for positive semidefinite
matrices $M, N \in \mathcal{S}^{d \times d}_+$. -/
theorem posSemidef_matrixMeet_of_commute {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hcomm : Commute M N) :
    let hMs := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    let hNs := Matrix.isHermitian_iff_isSymm.mp hN.isHermitian
    (matrixMeet M N hMs hNs).PosSemidef := by
  intro hMs hNs
  let Pplus := spectralProjNonneg M N
  let Pminus := spectralProjNeg M N
  have hPM : Commute Pplus M := by
    dsimp [Pplus]; rw [spectralProjNonneg_def]
    exact (hcomm.symm.sub_left (Commute.refl M)).cfc_real _
  have hPN : Commute Pminus N := by
    dsimp [Pminus]; rw [spectralProjNeg_def]
    exact ((Commute.refl N).sub_left hcomm).cfc_real _
  have hmeet_eq : matrixMeet M N hMs hNs = Pplus * M * Pplus + Pminus * N * Pminus := by
    rw [matrixMeet_eq_mul_proj hMs hNs, hPM.eq, hPN.eq, Matrix.mul_assoc M, Matrix.mul_assoc N,
      spectralProjNonneg_mul_self hMs hNs, spectralProjNeg_mul_self hMs hNs]
  rw [hmeet_eq]
  have hPplusH : Pplusᴴ = Pplus := (spectralProjNonneg_isHermitian M N).eq
  have hPminusH : Pminusᴴ = Pminus := (spectralProjNeg_isHermitian M N).eq
  exact Matrix.PosSemidef.add
    (by simpa only [hPplusH] using hM.mul_mul_conjTranspose_same Pplus)
    (by simpa only [hPminusH] using hN.mul_mul_conjTranspose_same Pminus)

private lemma block_diag_fromBlocks_posSemidef {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P (0 : Matrix (Fin d) (Fin d) ℝ) 0 Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hP.isHermitian, rfl, rfl, hQ.isHermitian⟩) fun z ↦ ?_
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  have hdot : star z ⬝ᵥ Sum.elim (P *ᵥ (z ∘ Sum.inl)) (Q *ᵥ (z ∘ Sum.inr)) =
      star (z ∘ Sum.inl) ⬝ᵥ (P *ᵥ (z ∘ Sum.inl)) +
        star (z ∘ Sum.inr) ⬝ᵥ (Q *ᵥ (z ∘ Sum.inr)) := by simp [dotProduct]
  rw [hdot]; exact add_nonneg (hP.dotProduct_mulVec_nonneg _) (hQ.dotProduct_mulVec_nonneg _)

/-- Under `Commute M N`, the $2d \times 2d$ block covariance matrix
`Matrix.fromBlocks M (M ∧ N) (M ∧ N) N` is positive semidefinite. -/
theorem posSemidef_fromBlocks_matrixMeet_of_commute {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hcomm : Commute M N) :
    let hMs := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    let hNs := Matrix.isHermitian_iff_isSymm.mp hN.isHermitian
    (Matrix.fromBlocks M (matrixMeet M N hMs hNs) (matrixMeet M N hMs hNs) N).PosSemidef := by
  intro hMs hNs
  let C := matrixMeet M N hMs hNs
  let P1 := posSemidefPartSymm (hNs.sub hMs); let P2 := posSemidefPartSymm (hMs.sub hNs)
  have hC_psd : C.PosSemidef := posSemidef_matrixMeet_of_commute hM hN hcomm
  have h1 : (Matrix.fromBlocks C C C C).PosSemidef := by
    let U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 1 0
    have hU_eq : U * Matrix.fromBlocks C 0 0 0 * Uᴴ = Matrix.fromBlocks C C C C := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [U, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [← hU_eq]
    exact (block_diag_fromBlocks_posSemidef C 0 hC_psd
      Matrix.PosSemidef.zero).mul_mul_conjTranspose_same U
  have h2 := block_diag_fromBlocks_posSemidef P2 P1
    (posSemidef_posSemidefPartSymm (hMs.sub hNs)) (posSemidef_posSemidefPartSymm (hNs.sub hMs))
  rw [show Matrix.fromBlocks M C C N = Matrix.fromBlocks C C C C + Matrix.fromBlocks P2 0 0 P1 by
    rw [Matrix.fromBlocks_add, show C + P2 = M by dsimp [C, P2]; rw [matrixMeet_def]; abel,
      show C + P1 = N by dsimp [C, P1]; rw [matrixMeet_eq_sub_pos M N hMs hNs]; abel, add_zero]]
  exact h1.add h2

private lemma sumEquivProd_fst_snd_mul_affine {d : ℕ}
    {G : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hG : G.PosSemidef) :
    let E2 := EuclideanSpace ℝ (Fin d ⊕ Fin d)
    let μ2 := multivariateGaussian (0 : E2) G
    (μ2.map (fun q ↦ (EuclideanSpace.sumEquivProd q).1) =
        multivariateGaussian 0 (G.submatrix Sum.inl Sum.inl)) ∧
      (μ2.map (fun q ↦ (EuclideanSpace.sumEquivProd q).2) =
        multivariateGaussian 0 (G.submatrix Sum.inr Sum.inr)) := by
  intro E2 μ2
  let L1 : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.of fun i k ↦
    Sum.casesOn k (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0)
  let L2 : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.of fun i k ↦
    Sum.casesOn k (fun _ ↦ 0) (fun j ↦ if i = j then 1 else 0)
  have hL1 : ∀ q : E2, (EuclideanSpace.sumEquivProd q).1 = L1.toEuclideanLin q + 0 := fun q ↦ by
    rw [add_zero]; ext i
    simp [L1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      EuclideanSpace.sumEquivProd]
  have hL2 : ∀ q : E2, (EuclideanSpace.sumEquivProd q).2 = L2.toEuclideanLin q + 0 := fun q ↦ by
    rw [add_zero]; ext i
    simp [L2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      EuclideanSpace.sumEquivProd]
  refine ⟨?_, ?_⟩
  · rw [show (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).1) = fun q ↦ L1.toEuclideanLin q + 0
        from funext hL1,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hG L1 0, map_zero, add_zero]
    congr 1; ext i j; simp [L1, Matrix.mul_apply, Fintype.sum_sum_type]
  · rw [show (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).2) = fun q ↦ L2.toEuclideanLin q + 0
        from funext hL2,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hG L2 0, map_zero, add_zero]
    congr 1; ext i j; simp [L2, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma map_add_prod_eq_compProd_incrementKernel {d : ℕ}
    (μ η : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsProbabilityMeasure η] :
    (μ.prod η).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.1 + p.2)) =
      μ ⊗ₘ ProbabilityTheory.incrementKernel η := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop : Measurable fun p :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.1 + p.2))),
    Measure.compProd_apply hs]
  refine lintegral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [ProbabilityTheory.incrementKernel_apply]
  have hm : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply (measurable_const_add x) hm]
  rfl

private lemma compProd_incrementKernel_of_blockGaussian {d : ℕ}
    {M P : Matrix (Fin d) (Fin d) ℝ} {G : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hG : G.PosSemidef) (_hM : M.PosSemidef) (_hP : P.PosSemidef)
    (A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
    (hΦ_lin : ∀ q, A.toEuclideanLin q = Φ q)
    (hAG : A * G * Aᵀ = Matrix.fromBlocks M 0 0 P)
    (hΦ_fst : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) G).map
      (fun q ↦ (EuclideanSpace.sumEquivProd (Φ q)).1) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) M)
    {proj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hproj_meas : Measurable proj)
    (hcomp_eq : proj ∘ EuclideanSpace.sumEquivProd =
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.1 + p.2)) ∘
        EuclideanSpace.sumEquivProd ∘ Φ) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) G).map
        EuclideanSpace.sumEquivProd).map proj =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) M ⊗ₘ
        ProbabilityTheory.incrementKernel
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) := by
  let E := EuclideanSpace ℝ (Fin d); let E2 := EuclideanSpace ℝ (Fin d ⊕ Fin d)
  let μ2 := multivariateGaussian (0 : E2) G
  let μ := multivariateGaussian (0 : E) M; let η := multivariateGaussian (0 : E) P
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun q ↦ A.toEuclideanLin q from funext fun q ↦ (hΦ_lin q).symm]; fun_prop
  have hS_meas : Measurable (EuclideanSpace.sumEquivProd : E2 → E × E) := by fun_prop
  have hG1_psd : (Matrix.fromBlocks M 0 0 P).PosSemidef := by
    rw [← hAG, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact hG.mul_mul_conjTranspose_same A
  have hΦ_law : μ2.map Φ = multivariateGaussian (0 : E2) (Matrix.fromBlocks M 0 0 P) := by
    rw [show Φ = fun q ↦ (A.toEuclideanLin q + 0) from funext fun q ↦ by rw [add_zero, hΦ_lin q],
      TauCeti.Probability.map_affine_multivariateGaussian 0 hG A 0, map_zero, add_zero, hAG]
  have hind : IndepFun (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).1)
      (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).2) (μ2.map Φ) := by
    rw [hΦ_law]
    exact (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hG1_psd).mpr
      (by ext i j; simp)
  have hfst : (μ2.map Φ).map (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).1) = μ := by
    rw [Measure.map_map (by fun_prop) hΦ_meas]; exact hΦ_fst
  have hsnd : (μ2.map Φ).map (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).2) = η := by
    have hsub : (Matrix.fromBlocks M (0 : Matrix (Fin d) (Fin d) ℝ) 0 P).submatrix
        Sum.inr Sum.inr = P := by ext i j; simp
    rw [hΦ_law, (sumEquivProd_fst_snd_mul_affine hG1_psd).2, hsub]
  have hmap_SΦ : (μ2.map Φ).map EuclideanSpace.sumEquivProd = μ.prod η := by
    have h1 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (by fun_prop : Measurable fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).1).aemeasurable
      (by fun_prop : Measurable fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).2).aemeasurable).mp
      hind
    rwa [hfst, hsnd] at h1
  calc (μ2.map EuclideanSpace.sumEquivProd).map proj
      = μ2.map (proj ∘ EuclideanSpace.sumEquivProd) := Measure.map_map hproj_meas hS_meas
    _ = μ2.map (((fun p : E × E ↦ (p.1, p.1 + p.2)) ∘ EuclideanSpace.sumEquivProd) ∘ Φ) := by
        rw [hcomp_eq]; rfl
    _ = (μ2.map Φ).map ((fun p : E × E ↦ (p.1, p.1 + p.2)) ∘ EuclideanSpace.sumEquivProd) :=
        (Measure.map_map (by fun_prop) hΦ_meas).symm
    _ = ((μ2.map Φ).map EuclideanSpace.sumEquivProd).map (fun p : E × E ↦ (p.1, p.1 + p.2)) :=
        (Measure.map_map (by fun_prop) hS_meas).symm
    _ = μ ⊗ₘ ProbabilityTheory.incrementKernel η := by
        rw [hmap_SΦ, map_add_prod_eq_compProd_incrementKernel]

/-- **Commuting Gaussian explicit optimal 3-plan**: when `Commute M N` and
$M, N \in \mathcal{S}^{d \times d}_+$, the bivariate Gaussian $\gamma = \mathcal{N}(0, G)$ with
covariance $G = \begin{bmatrix} M & M \wedge N \\ M \wedge N & N \end{bmatrix}$ pushes forward
under $(x, y) \mapsto (x, y, P_- x + P_+ y)$ to an optimal equilibrium three-plan
$\pi \in \Sigma(\mu, \nu)$ attaining `ot3Value μ ν` with third marginal $\mathcal{N}(0, M \vee N)$
and marginal couplings $\pi_{1,3}, \pi_{2,3}$ matching the independent Gaussian increments. -/
theorem commuting_gaussian_explicit_threePlan_optimal {d : ℕ}
    {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hcomm : Commute M N) :
    let hMs := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    let hNs := Matrix.isHermitian_iff_isSymm.mp hN.isHermitian
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) M
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) N
    let G := Matrix.fromBlocks M (matrixMeet M N hMs hNs) (matrixMeet M N hMs hNs) N
    let γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) G).map
        EuclideanSpace.sumEquivProd
    let π := γ.map fun q ↦ (q.1, q.2,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNeg M N) q.1 +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (spectralProjNonneg M N) q.2)
    G.PosSemidef ∧
      MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
      π.map (fun p ↦ p.2.2) = multivariateGaussian 0 (matrixJoin M N hMs hNs) ∧
      MeasureTheory.threePointCost π = ot3Value μ ν ∧
      (FirstOrderLoad.ofMeasure μ ν).eval (gaussianOptPotential M N) =
        hessianKRValue (FirstOrderLoad.ofMeasure μ ν) := by
  intro hMs hNs μ ν G γ π
  let E := EuclideanSpace ℝ (Fin d); let E2 := EuclideanSpace ℝ (Fin d ⊕ Fin d)
  have hG_psd : G.PosSemidef := posSemidef_fromBlocks_matrixMeet_of_commute hM hN hcomm
  let C := matrixMeet M N hMs hNs
  let Pplus := spectralProjNonneg M N; let Pminus := spectralProjNeg M N
  have hC_sym : C.IsSymm := isSymm_matrixMeet hMs hNs
  have hPplus_sym : Pplus.IsSymm := isSymm_spectralProjNonneg M N
  have hPminus_sym : Pminus.IsSymm := isSymm_spectralProjNeg M N
  let μ2 := multivariateGaussian (0 : E2) G
  have hμ2_fst : (μ2.map (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).1)) = μ :=
    (sumEquivProd_fst_snd_mul_affine hG_psd).1
  have hμ2_snd : (μ2.map (fun q : E2 ↦ (EuclideanSpace.sumEquivProd q).2)) = ν :=
    (sumEquivProd_fst_snd_mul_affine hG_psd).2
  have hT_cont : Continuous (fun q : E × E ↦
      (q.1, q.2, Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus q.1 +
        Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus q.2)) := by fun_prop
  have hT_meas := hT_cont.measurable
  have hS_meas : Measurable (EuclideanSpace.sumEquivProd : E2 → E × E) := by fun_prop
  let P1 := posSemidefPartSymm (hNs.sub hMs); let P2 := posSemidefPartSymm (hMs.sub hNs)
  have hP1_psd : P1.PosSemidef := posSemidef_posSemidefPartSymm (hNs.sub hMs)
  have hP2_psd : P2.PosSemidef := posSemidef_posSemidefPartSymm (hMs.sub hNs)
  let η₁ : Measure E := multivariateGaussian (0 : E) P1
  let η₂ : Measure E := multivariateGaussian (0 : E) P2
  let ρbar : Measure E := multivariateGaussian (0 : E) (matrixJoin M N hMs hNs)
  let Φ₁ : E2 → E2 := fun q ↦ (EuclideanSpace.sumEquivProd).symm ((EuclideanSpace.sumEquivProd q).1,
    Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus
      ((EuclideanSpace.sumEquivProd q).2 - (EuclideanSpace.sumEquivProd q).1))
  let A₁ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 (-Pplus) Pplus
  have hA₁_app : ∀ q : E2, A₁.toEuclideanLin q = Φ₁ q := fun q ↦ by
    apply EuclideanSpace.sumEquivProd.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]; ext i
    · simp [A₁, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, EuclideanSpace.sumEquivProd,
        Matrix.mulVec, dotProduct]
    · simp only [A₁, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, EuclideanSpace.sumEquivProd,
        Matrix.toEuclideanCLM_apply, Matrix.neg_mulVec, Matrix.mulVec, dotProduct, PiLp.sub_apply]
      change -(∑ x, Pplus i x * q.ofLp (Sum.inl x)) + ∑ x, Pplus i x * q.ofLp (Sum.inr x) =
        ∑ x, Pplus i x * (q.ofLp (Sum.inr x) - q.ofLp (Sum.inl x))
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hCPp : C * Pplus = M * Pplus := matrixMeet_mul_spectralProjNonneg hMs hNs
  have hPpC : Pplus * C = Pplus * M := by
    have ht := congrArg Matrix.transpose hCPp
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hPplus_sym.eq, hC_sym.eq, hMs.eq] at ht
  have hA₁G : A₁ * G * A₁ᵀ = Matrix.fromBlocks M 0 0 P1 := by
    have hPpM_eq : Pplus * (N - M) * Pplus = P1 := by
      rw [spectralProjNonneg_mul_sub hMs hNs, ← sub_mul_spectralProjNonneg hMs hNs,
        Matrix.mul_assoc, spectralProjNonneg_mul_self hMs hNs]
      exact sub_mul_spectralProjNonneg hMs hNs
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
      hPplus_sym.eq, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    · rw [hCPp, neg_add_cancel]
    · rw [hPpC, neg_add_cancel]
    · rw [← hPpM_eq, hPpC, Matrix.mul_sub]; noncomm_ring
  have hπ₁₃_comp : π.map (fun p ↦ (p.1, p.2.2)) = μ ⊗ₘ ProbabilityTheory.incrementKernel η₁ := by
    have hcomp_eq : (fun q : E × E ↦ (q.1, Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus q.2)) ∘ EuclideanSpace.sumEquivProd =
        (fun p : E × E ↦ (p.1, p.1 + p.2)) ∘ EuclideanSpace.sumEquivProd ∘ Φ₁ := by
      funext q; simp only [Function.comp_apply, Φ₁, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext rfl ?_
      have hq1 : (EuclideanSpace.sumEquivProd q).1 =
          Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).1 +
            Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).1 :=
        split_by_spectralProj hMs hNs _
      rw [map_sub]
      calc Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).1 +
            Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).2
          = (Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).1 +
              Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).1) +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).2 -
                Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).1) := by
              module
        _ = (EuclideanSpace.sumEquivProd q).1 +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).2 -
                Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).1) := by
              rw [← hq1]
    rw [show π.map (fun p ↦ (p.1, p.2.2)) =
        γ.map (fun q : E × E ↦ (q.1, Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus q.2)) from Measure.map_map (by fun_prop) hT_meas]
    exact compProd_incrementKernel_of_blockGaussian hG_psd hM hP1_psd A₁ Φ₁ hA₁_app hA₁G
      (by simp only [Φ₁, ContinuousLinearEquiv.apply_symm_apply]; exact hμ2_fst)
      (by fun_prop) hcomp_eq
  let Φ₂ : E2 → E2 := fun q ↦ (EuclideanSpace.sumEquivProd).symm ((EuclideanSpace.sumEquivProd q).2,
    Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus
      ((EuclideanSpace.sumEquivProd q).1 - (EuclideanSpace.sumEquivProd q).2))
  let A₂ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 0 1 Pminus (-Pminus)
  have hA₂_app : ∀ q : E2, A₂.toEuclideanLin q = Φ₂ q := fun q ↦ by
    apply EuclideanSpace.sumEquivProd.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]; ext i
    · simp [A₂, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, EuclideanSpace.sumEquivProd,
        Matrix.mulVec, dotProduct]
    · simp only [A₂, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, EuclideanSpace.sumEquivProd,
        Matrix.toEuclideanCLM_apply, Matrix.neg_mulVec, Matrix.mulVec, dotProduct, PiLp.sub_apply]
      change ∑ x, Pminus i x * q.ofLp (Sum.inl x) + -(∑ x, Pminus i x * q.ofLp (Sum.inr x)) =
        ∑ x, Pminus i x * (q.ofLp (Sum.inl x) - q.ofLp (Sum.inr x))
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hCPm : C * Pminus = N * Pminus := matrixMeet_mul_spectralProjNeg hMs hNs
  have hPmC : Pminus * C = Pminus * N := by
    have ht := congrArg Matrix.transpose hCPm
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hPminus_sym.eq, hC_sym.eq, hNs.eq] at ht
  have hA₂G : A₂ * G * A₂ᵀ = Matrix.fromBlocks N 0 0 P2 := by
    have hPmN_eq : Pminus * (M - N) * Pminus = P2 := by
      rw [spectralProjNeg_mul_sub hMs hNs, ← sub_mul_spectralProjNeg hMs hNs,
        Matrix.mul_assoc, spectralProjNeg_mul_self hMs hNs]
      exact sub_mul_spectralProjNeg hMs hNs
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
      hPminus_sym.eq, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    · rw [hCPm, add_neg_cancel]
    · rw [hPmC, add_neg_cancel]
    · rw [← hPmN_eq, hPmC, Matrix.mul_sub]; noncomm_ring
  have hπ₂₃_comp : π.map (fun p ↦ (p.2.1, p.2.2)) = ν ⊗ₘ ProbabilityTheory.incrementKernel η₂ := by
    have hcomp_eq : (fun q : E × E ↦ (q.2, Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus q.2)) ∘ EuclideanSpace.sumEquivProd =
        (fun p : E × E ↦ (p.1, p.1 + p.2)) ∘ EuclideanSpace.sumEquivProd ∘ Φ₂ := by
      funext q
      simp only [Function.comp_apply, Φ₂, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext rfl ?_
      have hq2 : (EuclideanSpace.sumEquivProd q).2 =
          Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).2 +
            Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).2 :=
        split_by_spectralProj hMs hNs _
      rw [map_sub]
      calc Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).1 +
            Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).2
          = (Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus (EuclideanSpace.sumEquivProd q).2 +
              Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).2) +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).1 -
                Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).2) := by
              module
        _ = (EuclideanSpace.sumEquivProd q).2 +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).1 -
                Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus (EuclideanSpace.sumEquivProd q).2) := by
              rw [← hq2]
    rw [show π.map (fun p ↦ (p.2.1, p.2.2)) =
        γ.map (fun q : E × E ↦ (q.2, Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus q.2)) from Measure.map_map (by fun_prop) hT_meas]
    exact compProd_incrementKernel_of_blockGaussian hG_psd hN hP2_psd A₂ Φ₂ hA₂_app hA₂G
      (by simp only [Φ₂, ContinuousLinearEquiv.apply_symm_apply]; exact hμ2_snd)
      (by fun_prop) hcomp_eq
  have hcomp₁ : ProbabilityTheory.incrementKernel η₁ ∘ₘ μ = ρbar := by
    rw [ProbabilityTheory.comp_incrementKernel_eq, ← Measure.conv,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hM hP1_psd, add_zero,
      ← matrixJoin_def M N hMs hNs]
  have hcomp₂ : ProbabilityTheory.incrementKernel η₂ ∘ₘ ν = ρbar := by
    rw [ProbabilityTheory.comp_incrementKernel_eq, ← Measure.conv,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hN hP2_psd, add_zero,
      ← matrixJoin_eq_add_sub_pos M N hMs hNs]
  have hπ_trd : π.map (fun p ↦ p.2.2) = ρbar := by
    rw [show (fun p : E × E × E ↦ p.2.2) = Prod.snd ∘ fun p : E × E × E ↦ (p.1, p.2.2) from rfl,
      ← Measure.map_map measurable_snd (by fun_prop), hπ₁₃_comp]
    change (μ ⊗ₘ ProbabilityTheory.incrementKernel η₁).snd = ρbar
    rw [Measure.snd_compProd, hcomp₁]
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance)
  have hπ_lp : MemLp (id : E × E × E → E × E × E) 2 π := by
    let CL : E2 →L[ℝ] E × E × E :=
      ((ContinuousLinearMap.fst ℝ E E).comp
          EuclideanSpace.sumEquivProd.toContinuousLinearMap).prod
        (((ContinuousLinearMap.snd ℝ E E).comp
            EuclideanSpace.sumEquivProd.toContinuousLinearMap).prod
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) Pminus).comp
              ((ContinuousLinearMap.fst ℝ E E).comp
                EuclideanSpace.sumEquivProd.toContinuousLinearMap) +
            (Matrix.toEuclideanCLM (𝕜 := ℝ) Pplus).comp
              ((ContinuousLinearMap.snd ℝ E E).comp
                EuclideanSpace.sumEquivProd.toContinuousLinearMap)))
    rw [show π = μ2.map CL from by dsimp [π, γ, μ2]; rw [Measure.map_map hT_meas hS_meas]; rfl]
    refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      CL.continuous.measurable.aemeasurable).mpr ?_
    rw [Function.id_comp]; exact CL.comp_memLp' IsGaussian.memLp_two_id
  have hγ₁₃ : ProbabilityTheory.IsMartingaleCouplingMeasure (π.map fun p ↦ (p.1, p.2.2)) μ ρbar :=
    by
    rw [hπ₁₃_comp, ← hcomp₁]
    exact ProbabilityTheory.isMartingaleCouplingMeasure_compProd
      (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, IsGaussian.integrable_id⟩) _
      (fun x ↦ (ProbabilityTheory.isDilationKernel_incrementKernel IsGaussian.integrable_id
        integral_id_multivariateGaussian).integral_id_eq x)
      (by rw [hcomp₁]; exact IsGaussian.integrable_id)
  have hγ₂₃ : ProbabilityTheory.IsMartingaleCouplingMeasure (π.map fun p ↦ (p.2.1, p.2.2)) ν ρbar :=
    by
    rw [hπ₂₃_comp, ← hcomp₂]
    exact ProbabilityTheory.isMartingaleCouplingMeasure_compProd
      (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, IsGaussian.integrable_id⟩) _
      (fun y ↦ (ProbabilityTheory.isDilationKernel_incrementKernel IsGaussian.integrable_id
        integral_id_multivariateGaussian).integral_id_eq y)
      (by rw [hcomp₂]; exact IsGaussian.integrable_id)
  have hπ_eq : MeasureTheory.IsEquilibriumThreePlan π μ ν :=
    (isEquilibriumThreePlan_iff_martingale_marginals hπ_lp hπ_trd).mpr ⟨hγ₁₃, hγ₂₃⟩
  have hgen := gaussian_hessianKR_ot3_minVar_optimality hM hN
  exact ⟨hG_psd, hπ_eq, hπ_trd,
    (threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue hπ_eq).mpr
      (hπ_trd ▸ hgen.2.2.2.2.2.1), hgen.2.1⟩

end CommutingGaussian

/-! ### 3. Non-Commuting Strictly Positive Definite Counterexamples (`Fin 2`) -/

section NonCommutingCounterexamples

/-- First covariance matrix in the non-commuting Gaussian counterexample on `Fin 2`:
`M = [[51/10, 0], [0, 1/10]]`, which is symmetric and strictly positive definite. -/
noncomputable def erratum3MatM : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (51 / 10 : ℝ) else if i = 1 ∧ j = 1 then (1 / 10 : ℝ) else 0

/-- Second covariance matrix in the non-commuting Gaussian counterexample on `Fin 2`:
`N = [[51/10, 6], [6, 91/10]]`, which is symmetric and strictly positive definite. -/
noncomputable def erratum3MatN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (51 / 10 : ℝ)
    else if i = 1 ∧ j = 1 then (91 / 10 : ℝ)
    else (6 : ℝ)

/-- Symmetry of `erratum3MatM`. -/
lemma isSymm_erratum3MatM : erratum3MatM.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratum3MatM]

/-- Symmetry of `erratum3MatN`. -/
lemma isSymm_erratum3MatN : erratum3MatN.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratum3MatN]

/-- `erratum3MatM` is strictly positive definite (hence positive semidefinite). -/
theorem posDef_erratum3MatM : erratum3MatM.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_erratum3MatM) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (erratum3MatM *ᵥ x) =
      (51 / 10 : ℝ) * x 0 ^ 2 + (1 / 10 : ℝ) * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, erratum3MatM]; ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- `erratum3MatN` is strictly positive definite (hence positive semidefinite). -/
theorem posDef_erratum3MatN : erratum3MatN.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_erratum3MatN) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (erratum3MatN *ᵥ x) =
      (3 / 170 : ℝ) * (17 * x 0 + 20 * x 1) ^ 2 + (347 / 170 : ℝ) * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, erratum3MatN]; ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rcases hne with h0 | h1
  · by_cases hx1 : x 1 = 0
    · rw [hx1]; nlinarith [sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (17 * x 0 + 20 * x 1), sq_pos_of_ne_zero hx1]
  · nlinarith [sq_nonneg (17 * x 0 + 20 * x 1), sq_pos_of_ne_zero h1]

private lemma posSemidefPartSymm_erratum3_diff :
    posSemidefPartSymm (isSymm_erratum3MatM.sub isSymm_erratum3MatN) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (12 / 5 : ℝ)
        else if i = 1 ∧ j = 1 then (3 / 5 : ℝ)
        else (-6 / 5 : ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := erratum3MatM - erratum3MatN
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (12 / 5 : ℝ)
    else if i = 1 ∧ j = 1 then (3 / 5 : ℝ)
    else (-6 / 5 : ℝ)
  have hA_herm : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_erratum3MatM.sub isSymm_erratum3MatN)
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else -1)
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
  have hv₁ : A.toEuclideanLin v₁ = (3 : ℝ) • v₁ := by
    ext i; fin_cases i <;>
    · simp [A, v₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, erratum3MatM, erratum3MatN]; norm_num
  have hv₂ : A.toEuclideanLin v₂ = (-12 : ℝ) • v₂ := by
    ext i; fin_cases i <;>
    · simp [A, v₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, erratum3MatM, erratum3MatN]; norm_num
  have hp₁ : (posSemidefPartSymm (isSymm_erratum3MatM.sub isSymm_erratum3MatN)).toEuclideanLin v₁ =
      B.toEuclideanLin v₁ := by
    rw [posSemidefPartSymm_eq_isHermitian_posSemidefPart,
      hA_herm.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul hv₁]
    ext i; fin_cases i <;>
    · simp [B, v₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hp₂ : (posSemidefPartSymm (isSymm_erratum3MatM.sub isSymm_erratum3MatN)).toEuclideanLin v₂ =
      B.toEuclideanLin v₂ := by
    have hB0 : B.toEuclideanLin v₂ = 0 := by
      ext i; fin_cases i <;>
      · simp [B, v₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [posSemidefPartSymm_eq_isHermitian_posSemidefPart,
      hA_herm.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul hv₂, hB0]
    change (max (-12 : ℝ) 0 : ℝ) • v₂ = 0
    rw [show (max (-12 : ℝ) 0 : ℝ) = 0 by norm_num, zero_smul]
  refine Matrix.toEuclideanLin.injective
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i ↦ ?_)
  have he0 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 =
      (2 / 5 : ℝ) • v₁ + (1 / 5 : ℝ) • v₂ := by
    ext k; fin_cases k <;> simp [v₁, v₂] <;> norm_num
  have he1 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 =
      (-1 / 5 : ℝ) • v₁ + (2 / 5 : ℝ) • v₂ := by
    ext k; fin_cases k <;> simp [v₁, v₂] <;> norm_num
  fin_cases i
  · change _ = _; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, he0, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, hp₁, hp₂]
  · change _ = _; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, he1, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, hp₁, hp₂]

/-- The matrix meet `matrixMeet erratum3MatM erratum3MatN` equals `[[27/10, 6/5], [6/5, -1/2]]`. -/
lemma matrixMeet_erratum3_eq :
    matrixMeet erratum3MatM erratum3MatN isSymm_erratum3MatM isSymm_erratum3MatN =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (27 / 10 : ℝ)
        else if i = 1 ∧ j = 1 then (-1 / 2 : ℝ)
        else (6 / 5 : ℝ) := by
  rw [matrixMeet_def, posSemidefPartSymm_erratum3_diff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [erratum3MatM] <;> norm_num

/-- **Non-commuting counterexample (non-PSD meet)**: `erratum3MatM` and `erratum3MatN` are strictly
positive definite on `Fin 2`, yet `matrixMeet erratum3MatM erratum3MatN` is NOT positive
semidefinite (its `(1, 1)` entry is `-1 / 2 < 0`). -/
theorem not_posSemidef_matrixMeet_erratum3 :
    erratum3MatM.PosDef ∧ erratum3MatN.PosDef ∧
      ¬ (matrixMeet erratum3MatM erratum3MatN
        isSymm_erratum3MatM isSymm_erratum3MatN).PosSemidef := by
  refine ⟨posDef_erratum3MatM, posDef_erratum3MatN, fun hpsd ↦ ?_⟩
  have h11 : 0 ≤ matrixMeet erratum3MatM erratum3MatN isSymm_erratum3MatM isSymm_erratum3MatN 1 1 :=
    hpsd.diag_nonneg
  rw [matrixMeet_erratum3_eq] at h11; simp at h11; norm_num at h11

/-- **Non-commuting counterexample (non-PSD block covariance)**: `erratum3MatM` and `erratum3MatN`
are strictly positive definite on `Fin 2`, yet the $4 \times 4$ block matrix
`Matrix.fromBlocks erratum3MatM (M ∧ N) (M ∧ N) erratum3MatN` is NOT positive semidefinite
(evaluating its quadratic form on `Sum.elim (0, -5) (1, 0)` yields `-22 / 5 < 0`). -/
theorem not_posSemidef_blockCov_erratum3 :
    let C := matrixMeet erratum3MatM erratum3MatN isSymm_erratum3MatM isSymm_erratum3MatN
    erratum3MatM.PosDef ∧ erratum3MatN.PosDef ∧
      ¬ (Matrix.fromBlocks erratum3MatM C C erratum3MatN).PosSemidef := by
  intro C
  refine ⟨posDef_erratum3MatM, posDef_erratum3MatN, fun hpsd ↦ ?_⟩
  let z : Fin 2 ⊕ Fin 2 → ℝ :=
    Sum.elim (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else -5)
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hnonneg := hpsd.dotProduct_mulVec_nonneg z
  have hval : star z ⬝ᵥ (Matrix.fromBlocks erratum3MatM C C erratum3MatN *ᵥ z) = (-22 / 5 : ℝ) := by
    dsimp [C]
    rw [matrixMeet_erratum3_eq]
    simp only [z, star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, erratum3MatM, erratum3MatN]
    norm_num
  rw [hval] at hnonneg; norm_num at hnonneg

/-- **Non-commuting counterexample consequence (no joint probability measure with block covariance
`G`)**: no finite second-moment probability measure on `EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)` can have
covariance matrix equal to `Matrix.fromBlocks erratum3MatM (M ∧ N) (M ∧ N) erratum3MatN`, refuting
unconditional admissibility of $\mathcal{N}(0, G)$ without commutativity. -/
theorem not_exists_gaussian_blockCov_erratum3 :
    let C := matrixMeet erratum3MatM erratum3MatN isSymm_erratum3MatM isSymm_erratum3MatN
    let G := Matrix.fromBlocks erratum3MatM C C erratum3MatN
    ¬ ∃ (γ : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))),
      IsProbabilityMeasure γ ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) 2 γ ∧
      TauCeti.covMatrix γ = G := by
  intro C G ⟨γ, _, hγ_lp, hcov⟩
  have hpsd : G.PosSemidef := by rw [← hcov]; exact TauCeti.posSemidef_covMatrix γ hγ_lp
  exact not_posSemidef_blockCov_erratum3.2.2 hpsd

end NonCommutingCounterexamples

end Papers.arxiv_2412_00516
