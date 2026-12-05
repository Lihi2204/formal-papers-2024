module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.ToeplitzWhittle
public import Mathlib.Probability.HasLaw

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Whittle Pseudo-MLE Laws and Asymptotic Second-Order Correctness

Formalization of Section 2.3.1 (`\label{rem_whittle_ML}`) of Kirch, Meier, Meyer, and Tang
(`arXiv:2409.16207v1`), proved under standard Lean axioms:

- Exact Gaussian laws of the Whittle pseudo-MLE `whittlePMLE X f₀` under both `whittleLinearLaw`
  and `trueObsLaw` (`\label{eq_cov_true}`, `hasLaw_whittlePMLE_whittleLinearLaw`,
  `hasLaw_whittlePMLE_trueObsLaw`).
- Non-asymptotic and asymptotic Frobenius bounds for total variation distance between same-mean
  multivariate Gaussians (`\label{eq_second_order}`,
  `tvDistHalf_multivariateGaussian_le_of_frobenius`,
  `tendsto_tvDistHalf_multivariateGaussian_of_frobenius`).
- Frequency-to-time covariance difference identity (`freqDesign_transpose_mul_cov_diff_eq`),
  one-parameter `1 × 1` reductions (`fin_one_inv`, `posDef_fin_one`, `tendsto_fin_one_matrix`,
  `forstnerMiddle_fin_one_apply`, `frobenius_fin_one_eq`,
  `whittleAsympCov_inv_mul_truePMLECov_sub_one`), equivalence between `\eqref{eq_second_order}`
  and `\eqref{eq_asym_equiv}` (`eq_second_order_iff_eq_asym_equiv_one_param`), and sufficient `ℓ¹`
  frequency-design criterion (`tendsto_eq_asym_equiv_of_l1_freqDesign_isLittleO`,
  `tendsto_secondOrder_of_l1`).

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - L340–374 (`\label{rem_whittle_ML}`, `\label{eq_cov_true}`, `\label{eq_second_order}`,
    `\label{eq_asym_equiv}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Whittle Pseudo-MLE Laws and Second-Order Correctness (`rem_whittle_ML`) -/

private theorem transpose_eq_h {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

private theorem toEuclideanLin_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]; rfl

private theorem fin_one_mul (A B : Matrix (Fin 1) (Fin 1) ℝ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

/-- Entrywise inversion of a `1 × 1` positive-definite matrix. -/
theorem fin_one_inv {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul M
      ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)) 0) 0
    simpa only [fin_one_mul, Matrix.one_apply_eq] using h

private theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have := Measure.isFiniteMeasure_map μ f; have := Measure.isFiniteMeasure_map ν f
  refine ENNReal.toReal_mono (etvDist_ne_top μ ν) ?_
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun A hA ↦ ?_) <;>
    rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  · exact le_iSup₂ (f := fun B _ ↦ μ B - ν B) (f ⁻¹' A) (hf hA)
  · exact le_iSup₂ (f := fun B _ ↦ ν B - μ B) (f ⁻¹' A) (hf hA)

private theorem mulVec_inj_freqDesign {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X.rank = r) : Function.Injective (freqDesign X).mulVec := fun u v huv ↦ by
  apply (Matrix.rank_eq_card_iff_mulVec_injective X).mp (by simpa using hX)
  simpa only [freqDesign_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    transpose_mul_realDFTMatrix, Matrix.one_mul, Matrix.one_mulVec] using
    congrArg (realDFTMatrix n)ᵀ.mulVec huv

private theorem whittleDiag_inv_mul {n : ℕ} {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    (whittleDiag n f)⁻¹ * whittleDiag n f = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (whittleDiag_posDef n hf).isUnit)

/-- Positive definiteness of `S_n(f) = \tilde X_nᵀ D_n(f)⁻¹ \tilde X_n`. -/
theorem posDef_whittlePrecision {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} (hX : X.rank = r)
    {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) : (whittlePrecision X f).PosDef := by
  rw [whittlePrecision_def]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (whittleDiag_posDef n hf).inv.conjTranspose_mul_mul_same (mulVec_inj_freqDesign hX)

/-- Positive definiteness of `V_{W;n}(f) = S_n(f)⁻¹`. -/
theorem posDef_whittleAsympCov {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} (hX : X.rank = r)
    {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) : (whittleAsympCov X f).PosDef := by
  rw [whittleAsympCov_def]; exact (posDef_whittlePrecision hX hf).inv

private theorem whittleAsympCov_mul_precision {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X.rank = r) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) :
    whittleAsympCov X f * whittlePrecision X f = 1 := by
  rw [whittleAsympCov_def]; exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_whittlePrecision hX hf).isUnit)

/-- Positive definiteness of `freqTrueCov n f₀` when `f₀ > 0` on `[0, π]`. -/
theorem posDef_freqTrueCov (n : ℕ) {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    (freqTrueCov n f₀).PosDef := by
  have hinj : Function.Injective (realDFTMatrix n)ᵀ.mulVec := fun u v huv ↦ by
    simpa only [Matrix.mulVec_mulVec, realDFTMatrix_mul_transpose, Matrix.one_mulVec] using
      congrArg (realDFTMatrix n).mulVec huv
  rw [freqTrueCov_def]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using
    (posDef_trueInnovationCov n hf₀).conjTranspose_mul_mul_same hinj

/-- Positive definiteness of `V_{0;n}` when `X.rank = r` and `f₀ > 0`. -/
theorem posDef_truePMLECov {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} (hX : X.rank = r)
    {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) : (truePMLECov X f₀).PosDef := by
  set L := (whittleDiag n f₀)⁻¹ * freqDesign X * whittleAsympCov X f₀
  have hL_inj : Function.Injective L.mulVec := fun u v huv ↦ by
    simp only [L, ← Matrix.mulVec_mulVec] at huv
    exact (posDef_whittleAsympCov hX hf₀).mulVec_injective
      ((mulVec_inj_freqDesign hX) ((whittleDiag_posDef n hf₀).inv.mulVec_injective huv))
  have hLT : Lᵀ = whittleAsympCov X f₀ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ := by
    simp only [L, Matrix.transpose_mul,
      transpose_eq_h (posDef_whittleAsympCov hX hf₀).isHermitian,
      transpose_eq_h (whittleDiag_posDef n hf₀).inv.isHermitian, Matrix.mul_assoc]
  rw [show truePMLECov X f₀ = Lᵀ * freqTrueCov n f₀ * L by
    rw [truePMLECov_def, hLT]; simp only [L, Matrix.mul_assoc]]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_freqTrueCov n hf₀).conjTranspose_mul_mul_same hL_inj

private theorem hasLaw_whittlePMLE_gauss {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X.rank = r) (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun}
    (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) {S0 : Matrix (Fin n) (Fin n) ℝ} (hS0 : S0.PosSemidef)
    {V : Matrix (Fin r) (Fin r) ℝ}
    (hV : (whittleAsympCov X f₀ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹) *
      (realDFTMatrix n * S0 * (realDFTMatrix n)ᵀ) *
      ((whittleDiag n f₀)⁻¹ * freqDesign X * whittleAsympCov X f₀) = V) :
    HasLaw (whittlePMLE X f₀) (multivariateGaussian θ₀ V)
      (multivariateGaussian (X.toEuclideanLin θ₀) S0) := by
  set B := whittleAsympCov X f₀ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹
  set A := B * realDFTMatrix n
  have hlin : whittlePMLE X f₀ = A.toEuclideanLin := by
    ext z i; rw [whittlePMLE_apply, freqObs_apply, ← toEuclideanLin_mul]
  refine ⟨by rw [hlin]; exact
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable, ?_⟩
  have hAX : A * X = 1 := by
    rw [show A * X = whittleAsympCov X f₀ * ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ *
      (realDFTMatrix n * X)) by simp only [A, B, Matrix.mul_assoc],
      ← freqDesign_def, ← whittlePrecision_def, whittleAsympCov_mul_precision hX hf₀]
  have hmean : A.toEuclideanLin (X.toEuclideanLin θ₀) + 0 = θ₀ := by
    rw [← toEuclideanLin_mul, hAX, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, add_zero]
  have hBT : Bᵀ = (whittleDiag n f₀)⁻¹ * freqDesign X * whittleAsympCov X f₀ := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_eq_h (posDef_whittleAsympCov hX hf₀).isHermitian,
      transpose_eq_h (whittleDiag_posDef n hf₀).inv.isHermitian, Matrix.mul_assoc]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian (X.toEuclideanLin θ₀) hS0 A 0
  rw [hmean, show A * S0 * Aᵀ = V by
    rw [show A * S0 * Aᵀ = B * (realDFTMatrix n * S0 * (realDFTMatrix n)ᵀ) * Bᵀ by
      simp only [A, Matrix.transpose_mul, Matrix.mul_assoc], hBT]; exact hV] at hmap
  simpa only [hlin, add_zero] using hmap

/-- Under `whittleLinearLaw`, the Whittle pseudo-MLE has exact law `N_r(θ₀, V_{W;n}(f₀))`. -/
theorem hasLaw_whittlePMLE_whittleLinearLaw {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X.rank = r) (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun}
    (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    HasLaw (whittlePMLE X f₀) (multivariateGaussian θ₀ (whittleAsympCov X f₀))
      (whittleLinearLaw X θ₀ f₀) := by
  rw [whittleLinearLaw_def]
  refine hasLaw_whittlePMLE_gauss hX θ₀ hf₀ (whittleTimeCov_posDef n hf₀).posSemidef ?_
  rw [show (whittleAsympCov X f₀ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹) *
      (realDFTMatrix n * ((realDFTMatrix n)ᵀ * whittleDiag n f₀ * realDFTMatrix n) *
        (realDFTMatrix n)ᵀ) * ((whittleDiag n f₀)⁻¹ * freqDesign X * whittleAsympCov X f₀) =
      whittleAsympCov X f₀ * ((freqDesign X)ᵀ * ((whittleDiag n f₀)⁻¹ *
        ((realDFTMatrix n * (realDFTMatrix n)ᵀ) * whittleDiag n f₀ *
          (realDFTMatrix n * (realDFTMatrix n)ᵀ)) * (whittleDiag n f₀)⁻¹) * freqDesign X) *
      whittleAsympCov X f₀ by simp only [Matrix.mul_assoc],
    realDFTMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one, whittleDiag_inv_mul hf₀,
    Matrix.one_mul, ← whittlePrecision_def, whittleAsympCov_mul_precision hX hf₀, Matrix.one_mul]

/-- Under `trueObsLaw`, `\hat θ_n(f₀)` has exact law `N_r(θ₀, V_{0;n})` (`\label{eq_cov_true}`). -/
theorem hasLaw_whittlePMLE_trueObsLaw {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} (hX : X.rank = r)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    HasLaw (whittlePMLE X f₀) (multivariateGaussian θ₀ (truePMLECov X f₀))
      (trueObsLaw X θ₀ f₀) := by
  rw [trueObsLaw_def]
  refine hasLaw_whittlePMLE_gauss hX θ₀ hf₀ (posDef_trueInnovationCov n hf₀).posSemidef ?_
  rw [← freqTrueCov_def, truePMLECov_def]; simp only [Matrix.mul_assoc]

section FrobeniusTV
open scoped Matrix.Norms.Frobenius

private theorem frob_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private theorem frob_sub_one_eigs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (∑ i : ι, ∑ j : ι, ((M - 1) i j) ^ 2) = ∑ k : ι, (hM.eigenvalues k - 1) ^ 2 := by
  rw [← frob_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    show (M - 1)ᵀ * (M - 1) = M ^ 2 - 2 • M + 1 by
      rw [transpose_eq_h (hM.sub Matrix.isHermitian_one), sq, two_smul]; noncomm_ring,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, nsmul_eq_mul,
    Nat.cast_ofNat, Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hM 2,
    Matrix.IsHermitian.trace_eq_sum_eigenvalues hM]
  simp only [RCLike.ofReal_real_eq_id, id_eq, sub_sq, one_pow, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]

private theorem eig_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Matrix.isHermitian_one : (1 : Matrix ι ι ℝ).IsHermitian).eigenvalues i = 1 := by
  have hI : (1 : Matrix ι ι ℝ).IsHermitian := Matrix.isHermitian_one
  have hne : (hI.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have h1 := hI.eigenvectorBasis.norm_eq_one i
    rw [show hI.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  exact (smul_left_injective ℝ hne (by
    simpa only [one_smul, Matrix.one_mulVec] using hI.mulVec_eigenvectorBasis i)).symm

/-- Non-asymptotic TV bound for same-mean Gaussians when
`‖V_W^{-1/2} V_0 V_W^{-1/2} - I‖_F ≤ 1/2`. -/
theorem tvDistHalf_multivariateGaussian_le_of_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {VW V0 : Matrix ι ι ℝ} (hVW : VW.PosDef) (hV0 : V0.PosDef)
    (hsmall : Real.sqrt (∑ i : ι, ∑ j : ι,
      (((CFC.sqrt VW)⁻¹ * V0 * (CFC.sqrt VW)⁻¹ - 1) i j) ^ 2) ≤ 1 / 2) :
    tvDistHalf (multivariateGaussian μ VW) (multivariateGaussian μ V0) ≤
      Real.sqrt 3 * Real.sqrt (∑ i : ι, ∑ j : ι,
        (((CFC.sqrt VW)⁻¹ * V0 * (CFC.sqrt VW)⁻¹ - 1) i j) ^ 2) := by
  set S := CFC.sqrt VW; set A := S⁻¹ * V0 * S⁻¹
  have hA_def : A = S⁻¹ * V0 * S⁻¹ := rfl
  have hS_u : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hVW.isStrictlyPositive.isUnit_cfcSqrt VW)
  have hST : Sᵀ = S :=
    transpose_eq_h (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg VW)).isHermitian
  have hSinv_T : (S⁻¹)ᵀ = S⁻¹ := (Matrix.inv_eq_right_inv <| by
    have h1 : S * (S⁻¹)ᵀ = Sᵀ * (S⁻¹)ᵀ :=
      congrArg (fun M : Matrix ι ι ℝ ↦ M * (S⁻¹)ᵀ) hST.symm
    rw [h1, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul S hS_u,
      Matrix.transpose_one]).symm
  have hSinv_inj : Function.Injective S⁻¹.mulVec := fun u v huv ↦ by
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS_u, Matrix.one_mulVec] using
      congrArg S.mulVec huv
  have hA_pd : A.PosDef := by
    rw [show A = (S⁻¹)ᴴ * V0 * S⁻¹ by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_T]]
    exact hV0.conjTranspose_mul_mul_same hSinv_inj
  have hSAST : S * A * Sᵀ = V0 := by
    rw [hST, hA_def, show S * (S⁻¹ * V0 * S⁻¹) * S = (S * S⁻¹) * V0 * (S⁻¹ * S) by
      simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv S hS_u, Matrix.nonsing_inv_mul S hS_u,
      Matrix.one_mul, Matrix.mul_one]
  have hmap : ∀ {M : Matrix ι ι ℝ}, M.PosSemidef →
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) M).map (fun y ↦ S.toEuclideanLin y + μ) =
        multivariateGaussian μ (S * M * Sᵀ) := fun hM ↦ by
    simpa only [map_zero, zero_add] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hM S μ
  have htv_le : tvDist (multivariateGaussian μ VW) (multivariateGaussian μ V0) ≤
      tvDist (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) := by
    rw [show VW = S * 1 * Sᵀ by rw [Matrix.mul_one, hST]; exact (CFC.sqrt_mul_sqrt_self VW
        hVW.posSemidef.nonneg).symm,
      ← hmap Matrix.PosDef.one.posSemidef, ← hSAST, ← hmap hA_pd.posSemidef]
    exact tvDist_map_le
      (S.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable _ _
  have heig_bd : ∀ k : ι, 1 / 2 ≤ hA_pd.isHermitian.eigenvalues k ∧
      hA_pd.isHermitian.eigenvalues k ≤ 3 / 2 := fun k ↦ by
    have hsq_le : (hA_pd.isHermitian.eigenvalues k - 1) ^ 2 ≤ (1 / 2) ^ 2 := by
      have hsmall_sq : ∑ i : ι, ∑ j : ι,
          (((CFC.sqrt VW)⁻¹ * V0 * (CFC.sqrt VW)⁻¹ - 1) i j) ^ 2 ≤ (1 / 2) ^ 2 :=
        (Real.sqrt_le_iff.mp hsmall).2
      rw [← hA_def, frob_sub_one_eigs hA_pd.isHermitian] at hsmall_sq
      exact (Finset.single_le_sum (f := fun i ↦ (hA_pd.isHermitian.eigenvalues i - 1) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hsmall_sq
    have habs : |hA_pd.isHermitian.eigenvalues k - 1| ≤ 1 / 2 := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt hsq_le
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hkl : (InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) A)).toReal ≤
      6 * ∑ i : ι, ∑ j : ι, ((A - 1) i j) ^ 2 := by
    have h1 := toReal_klDiv_multivariateGaussian_same_mean_le_frobenius
      (0 : EuclideanSpace ℝ ι) Matrix.PosDef.one hA_pd (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (fun i ↦ by rw [eig_one]; norm_num)
      (fun i ↦ (heig_bd i).1) (fun i ↦ (heig_bd i).2)
    rwa [show (3 / 2 : ℝ) / (2 * (1 / 2 : ℝ) ^ 3) = 6 by norm_num, frob_norm_sq,
      show ∑ i : ι, ∑ j : ι, ((1 - A) i j) ^ 2 = ∑ i : ι, ∑ j : ι, ((A - 1) i j) ^ 2 from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Matrix.sub_apply]; ring] at h1
  have hpinsker : tvDist (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) ^ 2 ≤
      12 * ∑ i : ι, ∑ j : ι, ((A - 1) i j) ^ 2 := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (InformationTheory.klDiv_multivariateGaussian_ne_top Matrix.PosDef.one hA_pd))
      (TauCeti.etvDist_sq_le_two_mul_klDiv
        (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) A))
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hto
    change tvDist _ _ ^ 2 ≤ _ at hto; linarith
  have htv_bd : tvDist (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) ≤
      2 * Real.sqrt 3 * Real.sqrt (∑ i : ι, ∑ j : ι, ((A - 1) i j) ^ 2) := by
    rw [← Real.sqrt_sq tvDist_nonneg]; refine (Real.sqrt_le_sqrt hpinsker).trans_eq ?_
    rw [show 12 * ∑ i : ι, ∑ j : ι, ((A - 1) i j) ^ 2 =
        (2 ^ 2 * 3) * ∑ i : ι, ∑ j : ι, ((A - 1) i j) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  rw [tvDistHalf_apply]
  exact (mul_le_mul_of_nonneg_left (htv_le.trans htv_bd) (by norm_num)).trans_eq (by ring)

end FrobeniusTV

/-- **Asymptotic second-order equivalence (`\label{eq_second_order}`)**: if `V_{W;n}, V_{0;n}` are
eventually positive definite and `‖V_{W;n}^{-1/2} V_{0;n} V_{W;n}^{-1/2} - I‖_F → 0`, then
`δ_TV(N(μ_n, V_{W;n}), N(μ_n, V_{0;n})) → 0`. -/
theorem tendsto_tvDistHalf_multivariateGaussian_of_frobenius
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℕ → EuclideanSpace ℝ ι) (VW V0 : ℕ → Matrix ι ι ℝ)
    (hVW : ∀ᶠ n in atTop, (VW n).PosDef) (hV0 : ∀ᶠ n in atTop, (V0 n).PosDef)
    (hfrob : Tendsto (fun n : ℕ ↦ Real.sqrt (∑ i : ι, ∑ j : ι,
      (((CFC.sqrt (VW n))⁻¹ * V0 n * (CFC.sqrt (VW n))⁻¹ - 1) i j) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      tvDistHalf (multivariateGaussian (μ n) (VW n)) (multivariateGaussian (μ n) (V0 n)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hfrob.const_mul (Real.sqrt 3))
    (Eventually.of_forall fun _ ↦ by
      rw [tvDistHalf_apply]; exact mul_nonneg (by norm_num) tvDist_nonneg)
    ?_
  filter_upwards [hVW, hV0, hfrob.eventually (Metric.ball_mem_nhds (0 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2))] with n hWn h0n hsm
  exact tvDistHalf_multivariateGaussian_le_of_frobenius (μ n) hWn h0n
    (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hsm.le)

/-- **Frequency-to-time covariance difference identity (`\label{eq_asym_equiv}`)**:
`\tilde X_nᵀ D_{n,0}⁻¹ (\tilde Σ_n - D_{n,0}) D_{n,0}⁻¹ \tilde X_n =`
`X_nᵀ (W_n Σ_n W_n - W_n) X_n` where `W_n = F_nᵀ D_{n,0}⁻¹ F_n`. -/
theorem freqDesign_transpose_mul_cov_diff_eq {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * (freqTrueCov n f₀ - whittleDiag n f₀) *
        (whittleDiag n f₀)⁻¹ * freqDesign X =
      Xᵀ * ((realDFTMatrix n)ᵀ * (whittleDiag n f₀)⁻¹ * realDFTMatrix n *
          trueInnovationCov n f₀ *
          ((realDFTMatrix n)ᵀ * (whittleDiag n f₀)⁻¹ * realDFTMatrix n) -
        (realDFTMatrix n)ᵀ * (whittleDiag n f₀)⁻¹ * realDFTMatrix n) * X := by
  set F := realDFTMatrix n; set Dinv := (whittleDiag n f₀)⁻¹
  rw [freqDesign_def, Matrix.transpose_mul, freqTrueCov_def,
    show Xᵀ * Fᵀ * Dinv * (F * trueInnovationCov n f₀ * Fᵀ - whittleDiag n f₀) * Dinv * (F * X) =
      Xᵀ * (Fᵀ * Dinv * F * trueInnovationCov n f₀ * (Fᵀ * Dinv * F) -
        Fᵀ * (Dinv * whittleDiag n f₀ * Dinv) * F) * X by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
    whittleDiag_inv_mul hf₀, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- For `1 × 1` SPD matrices, `(V_W^{-1/2} V_0 V_W^{-1/2} - 1) 0 0 = (V_W 0 0)⁻¹ * V_0 0 0 - 1`. -/
theorem forstnerMiddle_fin_one_apply {VW V0 : Matrix (Fin 1) (Fin 1) ℝ} (hVW : VW.PosDef) :
    ((CFC.sqrt VW)⁻¹ * V0 * (CFC.sqrt VW)⁻¹ - 1) 0 0 = (VW 0 0)⁻¹ * V0 0 0 - 1 := by
  set S := CFC.sqrt VW
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det S).mp (hVW.isStrictlyPositive.isUnit_cfcSqrt VW))
  have hSS_inv : S⁻¹ * S⁻¹ = VW⁻¹ := (Matrix.inv_eq_right_inv <| by
    rw [← CFC.sqrt_mul_sqrt_self VW hVW.posSemidef.nonneg,
      show S * S * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ by simp only [Matrix.mul_assoc],
      hS_inv, Matrix.mul_one, hS_inv]).symm
  rw [Matrix.sub_apply, Matrix.one_apply_eq,
    show (S⁻¹ * V0 * S⁻¹) 0 0 = (S⁻¹ * S⁻¹) 0 0 * V0 0 0 by simp only [fin_one_mul]; ring,
    hSS_inv, fin_one_inv hVW]

/-- Frobenius norm of a `1 × 1` matrix equals `|M 0 0|`. -/
theorem frobenius_fin_one_eq (M : Matrix (Fin 1) (Fin 1) ℝ) :
    Real.sqrt (∑ i : Fin 1, ∑ j : Fin 1, (M i j) ^ 2) = |M 0 0| := by
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs]

/-- Exact one-parameter variance-ratio identity: `V_{W;n}⁻¹ V_{0;n} - 1 =`
`V_{W;n} (\tilde X_nᵀ D_{n,0}⁻¹ (\tilde Σ_n - D_{n,0}) D_{n,0}⁻¹ \tilde X_n)`. -/
theorem whittleAsympCov_inv_mul_truePMLECov_sub_one {n : ℕ} {X : Matrix (Fin n) (Fin 1) ℝ}
    (hX : X.rank = 1) {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    (whittleAsympCov X f₀ 0 0)⁻¹ * truePMLECov X f₀ 0 0 - 1 =
      whittleAsympCov X f₀ 0 0 *
        ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * (freqTrueCov n f₀ - whittleDiag n f₀) *
          (whittleDiag n f₀)⁻¹ * freqDesign X) 0 0 := by
  have hS_pos : 0 < whittlePrecision X f₀ 0 0 := (posDef_whittlePrecision hX hf₀).diag_pos
  have hVW_eq : whittleAsympCov X f₀ 0 0 = (whittlePrecision X f₀ 0 0)⁻¹ := by
    rw [whittleAsympCov_def]; exact fin_one_inv (posDef_whittlePrecision hX hf₀)
  have hV0_eq : truePMLECov X f₀ 0 0 = whittleAsympCov X f₀ 0 0 *
      ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * freqTrueCov n f₀ *
        (whittleDiag n f₀)⁻¹ * freqDesign X) 0 0 * whittleAsympCov X f₀ 0 0 := by
    rw [show truePMLECov X f₀ = whittleAsympCov X f₀ * ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ *
      freqTrueCov n f₀ * (whittleDiag n f₀)⁻¹ * freqDesign X) * whittleAsympCov X f₀ by
      rw [truePMLECov_def]; simp only [Matrix.mul_assoc], fin_one_mul, fin_one_mul]
  have hdiff_mat : (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ *
        (freqTrueCov n f₀ - whittleDiag n f₀) * (whittleDiag n f₀)⁻¹ * freqDesign X =
      (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * freqTrueCov n f₀ *
        (whittleDiag n f₀)⁻¹ * freqDesign X - whittlePrecision X f₀ := by
    rw [show (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * (freqTrueCov n f₀ - whittleDiag n f₀) *
        (whittleDiag n f₀)⁻¹ * freqDesign X =
      (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * freqTrueCov n f₀ * (whittleDiag n f₀)⁻¹ *
        freqDesign X - (freqDesign X)ᵀ * ((whittleDiag n f₀)⁻¹ * whittleDiag n f₀ *
        (whittleDiag n f₀)⁻¹) * freqDesign X by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
      whittleDiag_inv_mul hf₀, Matrix.one_mul, whittlePrecision_def]
  rw [hV0_eq, hdiff_mat, Matrix.sub_apply, hVW_eq]; field_simp [hS_pos.ne']

/-- **One-parameter equivalence between `\eqref{eq_second_order}` and `\eqref{eq_asym_equiv}`**. -/
theorem eq_second_order_iff_eq_asym_equiv_one_param
    {X : (n : ℕ) → Matrix (Fin n) (Fin 1) ℝ} (hX : IsDesignMatrixAssump X)
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a) :
    Tendsto (fun n : ℕ ↦ |(whittleAsympCov (X n) f₀ 0 0)⁻¹ * truePMLECov (X n) f₀ 0 0 - 1|)
        atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ |(1 / (n : ℝ)) *
        ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * (freqTrueCov n f₀ - whittleDiag n f₀) *
          (whittleDiag n f₀)⁻¹ * freqDesign (X n)) 0 0|) atTop (𝓝 0) := by
  obtain ⟨⟨m, M, hm_pos, hmM⟩, _, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  have hM_pos : 0 < M := hm_pos.trans_le ((hmM zeroSpecDom).1.trans (hmM zeroSpecDom).2)
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hm_pos.trans_le (hmM ω).1
  obtain ⟨c, C, hc_pos, hcC, hev⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  have hC_pos : 0 < C := hc_pos.trans_le hcC
  set α : ℕ → ℝ := fun n ↦ (n : ℝ) * whittleAsympCov (X n) f₀ 0 0
  set u : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) *
    ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * (freqTrueCov n f₀ - whittleDiag n f₀) *
      (whittleDiag n f₀)⁻¹ * freqDesign (X n)) 0 0
  set c_lo := (2 * Real.pi * m) / C; set c_hi := (2 * Real.pi * M) / c
  have hc_lo_pos : 0 < c_lo := by positivity
  have hev_rel : ∀ᶠ n : ℕ in atTop,
      (whittleAsympCov (X n) f₀ 0 0)⁻¹ * truePMLECov (X n) f₀ 0 0 - 1 = α n * u n ∧
        c_lo ≤ α n ∧ α n ≤ c_hi := by
    filter_upwards [hev] with n ⟨hn_pos, hrank, _, hmin, hmax⟩
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hH := isHermitian_gram (X n)
    obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨i₁, hi₁⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    have htr : ((X n)ᵀ * X n) 0 0 = hH.eigenvalues 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues
    rw [Subsingleton.elim i₀ 0] at hi₀; rw [Subsingleton.elim i₁ 0] at hi₁
    have hS_eq : whittlePrecision (X n) f₀ 0 0 = ∑ k : Fin n,
        (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ * (freqDesign (X n) k 0) ^ 2 := by
      rw [whittlePrecision_def, whittleDiag_inv n hf₀_pos, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hX_sq : ∑ k : Fin n, (freqDesign (X n) k 0) ^ 2 = ((X n)ᵀ * X n) 0 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using
        congrFun (congrFun (freqDesign_transpose_mul_self (X n)) 0) 0
    have hS_lo : (2 * Real.pi * M)⁻¹ * (c * (n : ℝ)) ≤ whittlePrecision (X n) f₀ 0 0 := by
      refine (mul_le_mul_of_nonneg_left ((htr.trans hi₀) ▸ hmin) (by positivity)).trans ?_
      rw [hS_eq, ← hX_sq, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (by positivity) (hf₀_pos _))
          (mul_le_mul_of_nonneg_left (hmM _).2 (by positivity))) (sq_nonneg _)
    have hS_hi : whittlePrecision (X n) f₀ 0 0 ≤ (2 * Real.pi * m)⁻¹ * (C * (n : ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((htr.trans hi₁) ▸ hmax) (by positivity))
      rw [hS_eq, ← hX_sq, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos (by positivity) hm_pos)
          (mul_le_mul_of_nonneg_left (hmM _).1 (by positivity))) (sq_nonneg _)
    have hS_pos : 0 < whittlePrecision (X n) f₀ 0 0 :=
      (mul_pos (by positivity) (mul_pos hc_pos hnr_pos)).trans_le hS_lo
    have hVW_eq : whittleAsympCov (X n) f₀ 0 0 = (whittlePrecision (X n) f₀ 0 0)⁻¹ := by
      rw [whittleAsympCov_def]; exact fin_one_inv (posDef_whittlePrecision hrank hf₀_pos)
    refine ⟨by rw [whittleAsympCov_inv_mul_truePMLECov_sub_one hrank hf₀_pos]
               dsimp only [α, u]; field_simp [hnr_pos.ne'], ?_, ?_⟩
    · dsimp only [α, c_lo]; rw [hVW_eq, ← div_eq_mul_inv, div_le_div_iff₀ hC_pos hS_pos]
      exact (mul_le_mul_of_nonneg_left hS_hi (by positivity)).trans_eq
        (by field_simp [Real.pi_ne_zero, hm_pos.ne'])
    · dsimp only [α, c_hi]; rw [hVW_eq, ← div_eq_mul_inv, div_le_div_iff₀ hS_pos hc_pos]
      exact (by field_simp [Real.pi_ne_zero, hM_pos.ne'] :
        (n : ℝ) * c = (2 * Real.pi * M) * ((2 * Real.pi * M)⁻¹ * (c * (n : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_left hS_lo (by positivity))
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul c_lo⁻¹)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_,
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul c_hi)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_⟩
  · filter_upwards [hev_rel] with n ⟨heq, hlo, _⟩
    have hα_pos := hc_lo_pos.trans_le hlo
    rw [show |u n| = (α n)⁻¹ * |α n * u n| by
      conv_rhs => rw [abs_mul, abs_of_pos hα_pos, inv_mul_cancel_left₀ hα_pos.ne'], ← heq]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_lo_pos hlo) (abs_nonneg _)
  · filter_upwards [hev_rel] with n ⟨heq, hlo, hhi⟩
    rw [heq, abs_mul, abs_of_pos (hc_lo_pos.trans_le hlo)]
    exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)

/-- **Sufficient `ℓ¹` frequency-design criterion (`\label{eq_asym_equiv}`)**: in `r = 1`, if
`IsSpectralModelAssump f₀ a` and `‖\tilde X_n‖₁ / n → 0`, then `\eqref{eq_asym_equiv}` holds. -/
theorem tendsto_eq_asym_equiv_of_l1_freqDesign_isLittleO
    {X : (n : ℕ) → Matrix (Fin n) (Fin 1) ℝ} {f₀ : SpecFun} {a : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a)
    (hl1 : Tendsto (fun n : ℕ ↦ (∑ j : Fin n, |(freqDesign (X n)) j 0|) / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ |(1 / (n : ℝ)) *
      ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * (freqTrueCov n f₀ - whittleDiag n f₀) *
        (whittleDiag n f₀)⁻¹ * freqDesign (X n)) 0 0|) atTop (𝓝 0) := by
  obtain ⟨⟨m, _, hm_pos, hmM⟩, _, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hm_pos.trans_le (hmM ω).1
  obtain ⟨C, _, hC⟩ := exists_pos_abs_freqTrueCov_sub_whittleDiag_le hf₀
  set K := C / (2 * Real.pi * m) ^ 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_pow two_ne_zero, mul_zero] using (hl1.pow 2).const_mul K)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn_pos
  have : NeZero n := ⟨hn_pos.ne'⟩; have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set xt : Fin n → ℝ := fun j ↦ (freqDesign (X n)) j 0
  set d : Fin n → ℝ := fun j ↦ 2 * Real.pi * f₀ (whittleFreq n j)
  set Δ := freqTrueCov n f₀ - whittleDiag n f₀
  have hL : ∀ i : Fin n, ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹) 0 i = xt i * (d i)⁻¹ :=
    fun i ↦ by rw [whittleDiag_inv n hf₀_pos, Matrix.mul_diagonal]; rfl
  have hR : ∀ j : Fin n, ((whittleDiag n f₀)⁻¹ * freqDesign (X n)) j 0 = (d j)⁻¹ * xt j :=
    fun j ↦ by rw [whittleDiag_inv n hf₀_pos, Matrix.diagonal_mul]
  have hexpand : ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * Δ *
        (whittleDiag n f₀)⁻¹ * freqDesign (X n)) 0 0 =
      ∑ i : Fin n, ∑ j : Fin n, (xt i * (d i)⁻¹) * Δ i j * ((d j)⁻¹ * xt j) := by
    rw [Matrix.mul_assoc ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * Δ), Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
    rw [Matrix.mul_apply, hR j, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hL i]
  have hd_inv : ∀ k : Fin n, |(d k)⁻¹| ≤ (2 * Real.pi * m)⁻¹ := fun k ↦ by
    rw [abs_of_pos (inv_pos.mpr (mul_pos (by positivity) (hf₀_pos _)))]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hmM _).1 (by positivity))
  have hsum_le : |((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * Δ *
        (whittleDiag n f₀)⁻¹ * freqDesign (X n)) 0 0| ≤
      (C / ((2 * Real.pi * m) ^ 2 * (n : ℝ))) * (∑ j : Fin n, |xt j|) ^ 2 := by
    rw [hexpand]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          simp only [abs_mul]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hd_inv i) (abs_nonneg _))
            (hC n i j) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (hd_inv j) (abs_nonneg _)) (by positivity)
            (by positivity)).trans_eq ?_)
    simp_rw [show ∀ i j : Fin n, (|xt i| * (2 * Real.pi * m)⁻¹) * (C / (n : ℝ)) *
        ((2 * Real.pi * m)⁻¹ * |xt j|) =
        (C / ((2 * Real.pi * m) ^ 2 * (n : ℝ))) * (|xt i| * |xt j|) by intro i j; ring,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hnr_pos)]
  exact (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hnr_pos.le)).trans_eq
    (by dsimp only [K]; ring)

/-- One-parameter second-order TV convergence under the `ℓ¹` frequency-design criterion. -/
theorem tendsto_secondOrder_of_l1
    {X : (n : ℕ) → Matrix (Fin n) (Fin 1) ℝ} (hX : IsDesignMatrixAssump X)
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a)
    (hl1 : Tendsto (fun n : ℕ ↦ (∑ j : Fin n, |(freqDesign (X n)) j 0|) / (n : ℝ))
      atTop (𝓝 0)) (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun n : ℕ ↦ tvDistHalf
      (multivariateGaussian θ₀ (whittleAsympCov (X n) f₀))
      (multivariateGaussian θ₀ (truePMLECov (X n) f₀))) atTop (𝓝 0) := by
  obtain ⟨⟨m, _, hm_pos, hmM⟩, _, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hm_pos.trans_le (hmM ω).1
  have hrank : ∀ᶠ n : ℕ in atTop, (X n).rank = 1 :=
    (isDesignMatrixAssump_iff_eventually_bounds.mp hX).choose_spec.choose_spec.2.2.mono
      fun _ hn ↦ hn.2.1
  refine tendsto_tvDistHalf_multivariateGaussian_of_frobenius (fun _ ↦ θ₀)
    (fun n ↦ whittleAsympCov (X n) f₀) (fun n ↦ truePMLECov (X n) f₀)
    (hrank.mono fun _ h ↦ posDef_whittleAsympCov h hf₀_pos)
    (hrank.mono fun _ h ↦ posDef_truePMLECov h hf₀_pos)
    (((eq_second_order_iff_eq_asym_equiv_one_param hX hf₀).mpr
      (tendsto_eq_asym_equiv_of_l1_freqDesign_isLittleO hf₀ hl1)).congr'
      (hrank.mono fun n hn ↦ by
        dsimp only; rw [frobenius_fin_one_eq,
          forstnerMiddle_fin_one_apply (posDef_whittleAsympCov hn hf₀_pos)]))

/-- Positive definiteness of a `1 × 1` real matrix from strict positivity of its `(0, 0)` entry. -/
theorem posDef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : 0 < M 0 0) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp) fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by rw [Subsingleton.elim i 0, h]; rfl)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show v 0 * (M 0 0 * v 0) = M 0 0 * v 0 ^ 2 by ring]; positivity

/-- Entrywise convergence implies matrix convergence for sequences of `1 × 1` real matrices. -/
theorem tendsto_fin_one_matrix {F : ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    {M : Matrix (Fin 1) (Fin 1) ℝ} (h : Tendsto (fun n ↦ F n 0 0) atTop (𝓝 (M 0 0))) :
    Tendsto F atTop (𝓝 M) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simpa only [Subsingleton.elim i 0, Subsingleton.elim j 0] using h

end Papers.arxiv_2409_16207
