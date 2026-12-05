module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Statistics.Bayesian.UniversalKriging
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel

/-!
# Gaussian Correlation Kernels and Deterministic Universal Kriging (`arXiv:2402.10936v1`)

Formalization of Section 2 (deterministic Universal Kriging, lines 114–161) of
J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías,
*Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging*
(`aa_R_manuscript_clean.tex`, `arXiv:2402.10936v1`).

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* Kernels & decay: `gaussianCorrelation`, `anisotropicGaussianCorrelation`,
  `gaussianCorrelationMatrix`, `anisotropicGaussianCorrelationMatrix`, `gaussianCrossCorrVec`,
  `extrinsicCovMatrix`, `tendsto_gaussianCorrelation_atTop_zero`,
  `tendsto_gaussianCorrelation_of_tendsto_norm`, `tendsto_gaussianCorrelation_cocompact_zero`.
* Positivity & strict PD: `isStrictlyPosDef_gaussianCorrelation`,
  `posSemidef_gaussianCorrelationMatrix`, `posDef_gaussianCorrelationMatrix`,
  `posDef_extrinsicCovMatrix`, `not_posSemidef_gaussianCorrelation_of_neg`,
  `posSemidef_anisotropicGaussianCorrelationMatrix`,
  `isStrictlyPosDef_anisotropicGaussianCorrelation`, `posDef_anisotropicGaussianCorrelationMatrix`.
* Likelihood, MLE & predictor: `detKrigingLikelihood`, `concentratedKrigingObj`, `detKrigingU`,
  `detKrigingPred`, `detKrigingMSE`, `detKrigingLikelihood_le_at_gls`,
  `detKrigingLikelihood_eq_at_gls_iff`,
  `detKrigingLikelihood_at_gls_eq_rpow_concentratedKrigingObj`,
  `detKrigingLikelihood_at_gls_le_iff_concentratedKrigingObj_le`, `detKrigingPred_eq_krigingMean`,
  `detKrigingMSE_eq_krigingVariance`, `detKrigingPred_at_site`, `detKrigingMSE_at_site`,
  `detKrigingMSE_gaussianCorrelation_nonneg`.
* Witnesses (`M = 2`): `exists_noncollinear_affine_kriging_witness`,
  `exists_triPts_subtrend_pos_witness`, `exists_pos_concentratedKrigingObj_affine_witness`.

## Source correspondence

Section 2 (`lines 114–161`) of `aa_R_manuscript_clean.tex`:
* `\label{Krig1}`, `\label{esti_Z}` (`lines 118–128`): `gaussianCorrelation`,
  `anisotropicGaussianCorrelation`, `gaussianCorrelationMatrix`, `extrinsicCovMatrix`,
  `tendsto_gaussianCorrelation_atTop_zero`, `tendsto_gaussianCorrelation_cocompact_zero`,
  `posDef_gaussianCorrelationMatrix`, `posDef_extrinsicCovMatrix`.
* `\label{lk}`, `\label{MLCV}` (`lines 132–147`): `detKrigingLikelihood`,
  `detKrigingLikelihood_pos`, `log_detKrigingLikelihood`, `detKrigingLikelihood_le_at_gls`,
  `detKrigingLikelihood_eq_at_gls_iff`, `concentratedKrigingObj`,
  `detKrigingLikelihood_at_gls_eq_rpow_concentratedKrigingObj`,
  `detKrigingLikelihood_at_gls_le_iff_concentratedKrigingObj_le`.
* `\label{kriging_pred}` (`lines 151–160`): `gaussianCrossCorrVec`, `detKrigingU`,
  `detKrigingPred`, `detKrigingMSE`, `detKrigingPred_eq_krigingMean`,
  `detKrigingMSE_eq_krigingVariance`, `detKrigingPred_at_site`, `detKrigingMSE_at_site`,
  `detKrigingMSE_gaussianCorrelation_nonneg`.

## Formalization Notes

None.

## Formalization notes

* Line 122 refers informally to $\sigma$ as "the process variance", whereas `\label{esti_Z}`
  (line 125) and `\label{lk}` (line 133) use $\sigma^2$; `\label{calibrar}` (line 140) and
  `\label{MLCV}` (line 146) write $\bs{\beta}$ in place of $\hat{\bs{\beta}}(\hat{\bs{\theta}})$.
* Strict positive definiteness and profile likelihood calibration make explicit the standing
  regularity conditions $\theta > 0$, injective design sites, full-column-rank $F$, $k > 0$, and
  positive GLS residual quadratic form (`concentratedKrigingObj_triPts_eq_zero` when $k = s$).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2402_10936

/-! ### 1. Gaussian Correlation Kernels and Matrices -/

section Radial
/-- Decay to $0$ of $d \mapsto \exp(-\theta d^2)$ as $d \to +\infty$ for $\theta > 0$. -/
theorem tendsto_gaussianCorrelation_atTop_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun d : ℝ ↦ Real.exp (-θ * d ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun d : ℝ ↦ d ^ 2) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_id |>.congr (fun d ↦ (sq d).symm)
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_const_nhds (x := -θ)).neg_mul_atTop (neg_lt_zero.mpr hθ) hsq)
end Radial

section ScalarKernels
variable {M : ℕ}

/-- Isotropic Gaussian auto-correlation kernel $\exp(-\theta \|x - x'\|^2)$ on $\mathbb{R}^M$. -/
noncomputable def gaussianCorrelation (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin M)) : ℝ :=
  Real.exp (-θ * ‖x - x'‖ ^ 2)
lemma gaussianCorrelation_def (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    gaussianCorrelation θ x x' = Real.exp (-θ * ‖x - x'‖ ^ 2) := rfl
/-- Diagonal normalization $\mathbf{R}(0; \theta) = 1$. -/
@[simp, grind =]
theorem gaussianCorrelation_self_eq_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    gaussianCorrelation θ x x = 1 := by simp [gaussianCorrelation_def]
/-- Strict positivity of `gaussianCorrelation`. -/
theorem gaussianCorrelation_pos (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    0 < gaussianCorrelation θ x x' := Real.exp_pos _
/-- Upper bound $\mathbf{R}(|x - x'|; \theta) \le 1$ when $\theta \ge 0$. -/
theorem gaussianCorrelation_le_one {θ : ℝ} (hθ : 0 ≤ θ) (x x' : EuclideanSpace ℝ (Fin M)) :
    gaussianCorrelation θ x x' ≤ 1 := by
  rw [gaussianCorrelation_def, Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - x'‖]
/-- Symmetry of `gaussianCorrelation`. -/
theorem gaussianCorrelation_symm (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    gaussianCorrelation θ x x' = gaussianCorrelation θ x' x := by
  simp only [gaussianCorrelation_def, norm_sub_rev]
/-- Decay of `gaussianCorrelation` to $0$ along any filter with $\|u_i - v_i\| \to +\infty$. -/
theorem tendsto_gaussianCorrelation_of_tendsto_norm {α : Type*} {l : Filter α} {θ : ℝ}
    (hθ : 0 < θ) {u v : α → EuclideanSpace ℝ (Fin M)}
    (hnorm : Tendsto (fun i ↦ ‖u i - v i‖) l atTop) :
    Tendsto (fun i ↦ gaussianCorrelation θ (u i) (v i)) l (𝓝 0) :=
  (tendsto_gaussianCorrelation_atTop_zero hθ).comp hnorm
/-- Decay of `gaussianCorrelation θ · x₀` to $0$ on `cocompact` for $\theta > 0$. -/
theorem tendsto_gaussianCorrelation_cocompact_zero {θ : ℝ} (hθ : 0 < θ)
    (x₀ : EuclideanSpace ℝ (Fin M)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin M) ↦ gaussianCorrelation θ x x₀)
      (cocompact (EuclideanSpace ℝ (Fin M))) (𝓝 0) := by
  refine tendsto_gaussianCorrelation_of_tendsto_norm hθ ?_
  have hadd := tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin M)) |>.atTop_add
    (tendsto_const_nhds (x := -‖x₀‖))
  exact tendsto_atTop_mono (fun x ↦ by linarith [norm_sub_norm_le x x₀]) hadd

/-- Anisotropic Gaussian kernel $\exp(-\sum_{m=1}^M \theta_m (x_m - x'_m)^2)$ on $\mathbb{R}^M$. -/
noncomputable def anisotropicGaussianCorrelation (θ : Fin M → ℝ)
    (x x' : EuclideanSpace ℝ (Fin M)) : ℝ :=
  Real.exp (-∑ m : Fin M, θ m * (x m - x' m) ^ 2)
lemma anisotropicGaussianCorrelation_def (θ : Fin M → ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    anisotropicGaussianCorrelation θ x x' = Real.exp (-∑ m : Fin M, θ m * (x m - x' m) ^ 2) := rfl
/-- Diagonal normalization for `anisotropicGaussianCorrelation`. -/
@[simp, grind =]
theorem anisotropicGaussianCorrelation_self_eq_one (θ : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    anisotropicGaussianCorrelation θ x x = 1 := by simp [anisotropicGaussianCorrelation_def]
/-- Strict positivity of `anisotropicGaussianCorrelation`. -/
theorem anisotropicGaussianCorrelation_pos (θ : Fin M → ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    0 < anisotropicGaussianCorrelation θ x x' := Real.exp_pos _
/-- Upper bound $\mathbf{R}(x, x'; \theta) \le 1$ when $\theta_m \ge 0$ for all $m$. -/
theorem anisotropicGaussianCorrelation_le_one {θ : Fin M → ℝ} (hθ : ∀ m, 0 ≤ θ m)
    (x x' : EuclideanSpace ℝ (Fin M)) : anisotropicGaussianCorrelation θ x x' ≤ 1 := by
  rw [anisotropicGaussianCorrelation_def, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hθ m) (sq_nonneg _)
/-- Symmetry of `anisotropicGaussianCorrelation`. -/
theorem anisotropicGaussianCorrelation_symm (θ : Fin M → ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    anisotropicGaussianCorrelation θ x x' = anisotropicGaussianCorrelation θ x' x := by
  rw [anisotropicGaussianCorrelation_def, anisotropicGaussianCorrelation_def]
  congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [sub_sq_comm]
/-- Isotropic `gaussianCorrelation θ` equals `anisotropicGaussianCorrelation (fun _ ↦ θ)`. -/
theorem gaussianCorrelation_eq_anisotropic (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin M)) :
    gaussianCorrelation θ x x' = anisotropicGaussianCorrelation (fun _ ↦ θ) x x' := by
  rw [gaussianCorrelation_def, anisotropicGaussianCorrelation_def, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
end ScalarKernels

section MatrixKernels
variable {M k : ℕ}

/-- $k \times k$ isotropic Gaussian correlation matrix $\mathbf{R}$ at sites `pts`. -/
noncomputable def gaussianCorrelationMatrix (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ gaussianCorrelation θ (pts i) (pts j)
lemma gaussianCorrelationMatrix_def (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ) :
    gaussianCorrelationMatrix pts θ = Matrix.of fun i j ↦ gaussianCorrelation θ (pts i) (pts j) :=
  rfl
@[simp, grind =]
lemma gaussianCorrelationMatrix_apply (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (θ : ℝ) (i j : Fin k) :
    gaussianCorrelationMatrix pts θ i j = gaussianCorrelation θ (pts i) (pts j) := rfl
/-- Symmetry of `gaussianCorrelationMatrix`. -/
theorem gaussianCorrelationMatrix_isSymm (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ) :
    (gaussianCorrelationMatrix pts θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussianCorrelationMatrix_apply, gaussianCorrelation_symm]
/-- Unit diagonal of `gaussianCorrelationMatrix`. -/
theorem gaussianCorrelationMatrix_diag (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ)
    (i : Fin k) : gaussianCorrelationMatrix pts θ i i = 1 := by simp

/-- $k \times k$ anisotropic Gaussian correlation matrix at sites `pts`. -/
noncomputable def anisotropicGaussianCorrelationMatrix (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (θ : Fin M → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ anisotropicGaussianCorrelation θ (pts i) (pts j)
lemma anisotropicGaussianCorrelationMatrix_def (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (θ : Fin M → ℝ) :
    anisotropicGaussianCorrelationMatrix pts θ =
      Matrix.of fun i j ↦ anisotropicGaussianCorrelation θ (pts i) (pts j) := rfl
@[simp, grind =]
lemma anisotropicGaussianCorrelationMatrix_apply (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (θ : Fin M → ℝ) (i j : Fin k) :
    anisotropicGaussianCorrelationMatrix pts θ i j =
      anisotropicGaussianCorrelation θ (pts i) (pts j) := rfl
/-- Symmetry of `anisotropicGaussianCorrelationMatrix`. -/
theorem anisotropicGaussianCorrelationMatrix_isSymm (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (θ : Fin M → ℝ) : (anisotropicGaussianCorrelationMatrix pts θ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, anisotropicGaussianCorrelationMatrix_apply,
    anisotropicGaussianCorrelation_symm]
/-- Identification of `gaussianCorrelationMatrix` with constant-parameter
`anisotropicGaussianCorrelationMatrix`. -/
theorem gaussianCorrelationMatrix_eq_anisotropic (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ) :
    gaussianCorrelationMatrix pts θ = anisotropicGaussianCorrelationMatrix pts (fun _ ↦ θ) := by
  ext i j
  simp only [gaussianCorrelationMatrix_apply, anisotropicGaussianCorrelationMatrix_apply,
    gaussianCorrelation_eq_anisotropic]
/-- Cross-correlation vector $\mathbf{r}(x)$ with $r_i(x) = \mathbf{R}(|x - x^{(i)}|; \theta)$. -/
noncomputable def gaussianCrossCorrVec (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin M)) : Fin k → ℝ :=
  fun i ↦ gaussianCorrelation θ x (pts i)
lemma gaussianCrossCorrVec_def (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    gaussianCrossCorrVec pts θ x = fun i ↦ gaussianCorrelation θ x (pts i) := rfl
@[simp, grind =]
lemma gaussianCrossCorrVec_apply (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin M)) (i : Fin k) :
    gaussianCrossCorrVec pts θ x i = gaussianCorrelation θ x (pts i) := rfl
/-- At site `pts i`, `gaussianCrossCorrVec` equals column `i` of `gaussianCorrelationMatrix`. -/
theorem gaussianCrossCorrVec_eq_col (pts : Fin k → EuclideanSpace ℝ (Fin M)) (θ : ℝ) (i : Fin k) :
    gaussianCrossCorrVec pts θ (pts i) = (gaussianCorrelationMatrix pts θ).col i := by
  ext j
  simp only [gaussianCrossCorrVec_apply, Matrix.col_apply, gaussianCorrelationMatrix_apply,
    gaussianCorrelation_symm]
/-- Extrinsic covariance matrix $\Sigma_{\mathcal{Z}} = \sigma^2 \mathbf{R}$. -/
noncomputable def extrinsicCovMatrix (σSq θ : ℝ)
    (pts : Fin k → EuclideanSpace ℝ (Fin M)) : Matrix (Fin k) (Fin k) ℝ :=
  σSq • gaussianCorrelationMatrix pts θ
lemma extrinsicCovMatrix_def (σSq θ : ℝ) (pts : Fin k → EuclideanSpace ℝ (Fin M)) :
    extrinsicCovMatrix σSq θ pts = σSq • gaussianCorrelationMatrix pts θ := rfl
@[simp, grind =]
lemma extrinsicCovMatrix_apply (σSq θ : ℝ) (pts : Fin k → EuclideanSpace ℝ (Fin M))
    (i j : Fin k) :
    extrinsicCovMatrix σSq θ pts i j = σSq * gaussianCorrelation θ (pts i) (pts j) := rfl
/-- Symmetry of `extrinsicCovMatrix`. -/
theorem extrinsicCovMatrix_isSymm (σSq θ : ℝ) (pts : Fin k → EuclideanSpace ℝ (Fin M)) :
    (extrinsicCovMatrix σSq θ pts).IsSymm := by
  rw [extrinsicCovMatrix_def, Matrix.IsSymm, Matrix.transpose_smul,
    (gaussianCorrelationMatrix_isSymm pts θ).eq]
end MatrixKernels

/-! ### 2. Strict Positive Definiteness of Isotropic and Anisotropic Gaussian Kernels -/

section PosDef
private lemma isOpenPosMeasure_gaussianReal_std :
    Measure.IsOpenPosMeasure (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ne_eq,
    withDensity_apply_eq_zero (measurable_gaussianPDF 0 1)]
  have hsupp : {x : ℝ | gaussianPDF 0 1 x ≠ 0} = Set.univ := by
    ext x; simp [(gaussianPDF_pos 0 one_ne_zero x).ne']
  rw [hsupp, Set.univ_inter]; exact hU.measure_ne_zero volume hUne
private lemma isOpenPosMeasure_stdGaussian {M : ℕ} :
    Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin M))) := by
  have hcoord : ∀ _ : Fin M, Measure.IsOpenPosMeasure (gaussianReal (0 : ℝ) 1) :=
    fun _ ↦ isOpenPosMeasure_gaussianReal_std
  have hcont : Continuous (WithLp.toLp 2 : (Fin M → ℝ) → EuclideanSpace ℝ (Fin M)) := by fun_prop
  have hmap := hcont.isOpenPosMeasure_map (μ := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)
    (WithLp.toLp_surjective 2)
  rwa [ProbabilityTheory.map_pi_eq_stdGaussian] at hmap

/-- Strict positive definiteness of `gaussianCorrelation θ` for $\theta > 0$. -/
theorem isStrictlyPosDef_gaussianCorrelation {M : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Matrix.IsStrictlyPosDef (gaussianCorrelation (M := M) θ) := by
  have hopen : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin M))) :=
    isOpenPosMeasure_stdGaussian
  have hcf := TauCeti.isStrictlyPositiveDefiniteSub_charFun (stdGaussian (EuclideanSpace ℝ (Fin M)))
  have hscaled := hcf.comp_smul_of_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity) :
    Real.sqrt (2 * θ) ≠ 0)
  have heq : (fun v : EuclideanSpace ℝ (Fin M) ↦
      charFun (stdGaussian (EuclideanSpace ℝ (Fin M))) (Real.sqrt (2 * θ) • v)) =
      fun v ↦ ((Real.exp (-θ * ‖v‖ ^ 2) : ℝ) : ℂ) := by
    ext v; rw [TauCeti.charFun_stdGaussian_sqrt_smul hθ.le v, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [heq, TauCeti.isStrictlyPositiveDefiniteSub_iff] at hscaled
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hscaled

/-- Positive semidefiniteness of `gaussianCorrelationMatrix` for $\theta \ge 0$. -/
theorem posSemidef_gaussianCorrelationMatrix {M k : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin M)) {θ : ℝ} (hθ : 0 ≤ θ) :
    (gaussianCorrelationMatrix pts θ).PosSemidef := by
  have heq : gaussianCorrelationMatrix pts θ =
      Matrix.of fun i j : Fin k ↦ Real.exp (-(θ * ‖pts i - pts j‖ ^ 2)) := by
    ext i j
    simp only [gaussianCorrelationMatrix_apply, gaussianCorrelation_def, Matrix.of_apply, neg_mul]
  exact heq ▸ Matrix.posSemidef_rexp_neg_mul_sq_norm_comp pts hθ
/-- Strict positive definiteness of `gaussianCorrelationMatrix` for $\theta > 0$ and injective
`pts`. -/
theorem posDef_gaussianCorrelationMatrix {M k : ℕ}
    {pts : Fin k → EuclideanSpace ℝ (Fin M)} (hpts : Function.Injective pts)
    {θ : ℝ} (hθ : 0 < θ) : (gaussianCorrelationMatrix pts θ).PosDef :=
  (isStrictlyPosDef_gaussianCorrelation hθ).posDef_submatrix hpts
/-- Positive semidefiniteness of `extrinsicCovMatrix` when $\sigma^2 \ge 0$ and $\theta \ge 0$. -/
theorem posSemidef_extrinsicCovMatrix {M k : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin M)) {σSq θ : ℝ} (hσ : 0 ≤ σSq) (hθ : 0 ≤ θ) :
    (extrinsicCovMatrix σSq θ pts).PosSemidef :=
  (posSemidef_gaussianCorrelationMatrix pts hθ).smul hσ
/-- Strict positive definiteness of `extrinsicCovMatrix` when $\sigma^2 > 0$, $\theta > 0$, and
`Function.Injective pts`. -/
theorem posDef_extrinsicCovMatrix {M k : ℕ}
    {pts : Fin k → EuclideanSpace ℝ (Fin M)} (hpts : Function.Injective pts)
    {σSq θ : ℝ} (hσ : 0 < σSq) (hθ : 0 < θ) :
    (extrinsicCovMatrix σSq θ pts).PosDef :=
  (posDef_gaussianCorrelationMatrix hpts hθ).smul hσ
/-- Sharpness of $\theta \ge 0$: for $M > 0$ and $\theta < 0$, `gaussianCorrelation θ` is not
positive semidefinite. -/
theorem not_posSemidef_gaussianCorrelation_of_neg {M : ℕ} [NeZero M] {θ : ℝ} (hθ : θ < 0) :
    ¬ Matrix.PosSemidef (gaussianCorrelation (M := M) θ) := by
  have heq : (gaussianCorrelation (M := M) θ) =
      fun a b : EuclideanSpace ℝ (Fin M) ↦ Real.exp (-(θ * ‖a - b‖ ^ 2)) := by
    ext a b; simp only [gaussianCorrelation_def, neg_mul]
  rw [heq]; exact Matrix.not_posSemidef_rexp_neg_mul_sq_norm_of_neg hθ

private noncomputable def sqrtScale {M : ℕ} (θ : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun m ↦ Real.sqrt (θ m) * x m
private lemma gaussianCorrelation_one_sqrtScale {M : ℕ} {θ : Fin M → ℝ}
    (hθ : ∀ m, 0 ≤ θ m) (x x' : EuclideanSpace ℝ (Fin M)) :
    gaussianCorrelation 1 (sqrtScale θ x) (sqrtScale θ x') =
      anisotropicGaussianCorrelation θ x x' := by
  rw [gaussianCorrelation_def, anisotropicGaussianCorrelation_def, EuclideanSpace.real_norm_sq_eq]
  congr 1; rw [neg_one_mul, neg_inj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.sub_apply, sqrtScale]; rw [← mul_sub, mul_pow, Real.sq_sqrt (hθ m)]
private lemma injective_sqrtScale {M : ℕ} {θ : Fin M → ℝ} (hθ : ∀ m, 0 < θ m) :
    Function.Injective (sqrtScale (M := M) θ) := by
  intro x x' hxx'; ext m
  have hm := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v m) hxx'
  simp only [sqrtScale, PiLp.toLp_apply] at hm
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hθ m)).ne' hm

/-- Positive semidefiniteness of `anisotropicGaussianCorrelationMatrix` for $\theta_m \ge 0$. -/
theorem posSemidef_anisotropicGaussianCorrelationMatrix {M k : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin M)) {θ : Fin M → ℝ} (hθ : ∀ m, 0 ≤ θ m) :
    (anisotropicGaussianCorrelationMatrix pts θ).PosSemidef := by
  have heq : anisotropicGaussianCorrelationMatrix pts θ =
      gaussianCorrelationMatrix (fun i ↦ sqrtScale θ (pts i)) 1 := by
    ext i j
    simp only [anisotropicGaussianCorrelationMatrix_apply, gaussianCorrelationMatrix_apply,
      gaussianCorrelation_one_sqrtScale hθ]
  rw [heq]; exact posSemidef_gaussianCorrelationMatrix (fun i ↦ sqrtScale θ (pts i)) zero_le_one
/-- Strict positive definiteness of `anisotropicGaussianCorrelation` for $\theta_m > 0$. -/
theorem isStrictlyPosDef_anisotropicGaussianCorrelation {M : ℕ} {θ : Fin M → ℝ}
    (hθ : ∀ m, 0 < θ m) : Matrix.IsStrictlyPosDef (anisotropicGaussianCorrelation (M := M) θ) := by
  have heq : anisotropicGaussianCorrelation (M := M) θ =
      fun x x' ↦ gaussianCorrelation 1 (sqrtScale θ x) (sqrtScale θ x') := by
    ext x x'; exact (gaussianCorrelation_one_sqrtScale (fun m ↦ (hθ m).le) x x').symm
  rw [heq]; exact (isStrictlyPosDef_gaussianCorrelation one_pos).comp_injective
    (injective_sqrtScale hθ)
/-- Strict positive definiteness of `anisotropicGaussianCorrelationMatrix` when $\theta_m > 0$
and `Function.Injective pts`. -/
theorem posDef_anisotropicGaussianCorrelationMatrix {M k : ℕ}
    {pts : Fin k → EuclideanSpace ℝ (Fin M)} (hpts : Function.Injective pts)
    {θ : Fin M → ℝ} (hθ : ∀ m, 0 < θ m) :
    (anisotropicGaussianCorrelationMatrix pts θ).PosDef :=
  (isStrictlyPosDef_anisotropicGaussianCorrelation hθ).posDef_submatrix hpts
end PosDef

/-! ### 3. Deterministic Universal Kriging Likelihood, Concentrated MLE, and Predictor -/

section DeterministicKriging
variable {k s : ℕ}

/-- Deterministic Universal Kriging likelihood. -/
noncomputable def detKrigingLikelihood (R : Matrix (Fin k) (Fin k) ℝ)
    (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ) (σSq : ℝ) (β : Fin s → ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi * σSq) ^ k * R.det))⁻¹ *
    Real.exp (-glsResidualSq R F y β / (2 * σSq))
lemma detKrigingLikelihood_def (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) (σSq : ℝ) (β : Fin s → ℝ) :
    detKrigingLikelihood R F y σSq β =
      (Real.sqrt ((2 * Real.pi * σSq) ^ k * R.det))⁻¹ *
        Real.exp (-glsResidualSq R F y β / (2 * σSq)) := rfl

/-- Concentrated Kriging objective $\hat{\sigma}^2(\theta) |\mathbf{R}(\theta)|^{1/k}$. -/
noncomputable def concentratedKrigingObj (R : Matrix (Fin k) (Fin k) ℝ)
    (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ) : ℝ :=
  glsVarianceMLE R F y * R.det ^ ((1 : ℝ) / k)
lemma concentratedKrigingObj_def (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) :
    concentratedKrigingObj R F y = glsVarianceMLE R F y * R.det ^ ((1 : ℝ) / k) := rfl

/-- Kriging discrepancy $\mathbf{u}(x) = \mathbf{F}^\top \mathbf{R}^{-1} \mathbf{r}(x) -
\mathbf{f}(x)$. -/
noncomputable def detKrigingU (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (f : Fin s → ℝ) (r : Fin k → ℝ) : Fin s → ℝ :=
  Fᵀ *ᵥ (R⁻¹ *ᵥ r) - f
lemma detKrigingU_def (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (f : Fin s → ℝ) (r : Fin k → ℝ) : detKrigingU R F f r = Fᵀ *ᵥ (R⁻¹ *ᵥ r) - f := rfl
@[simp, grind =]
lemma detKrigingU_apply (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (f : Fin s → ℝ) (r : Fin k → ℝ) (j : Fin s) :
    detKrigingU R F f r j = (Fᵀ *ᵥ (R⁻¹ *ᵥ r)) j - f j := rfl
/-- Relation `detKrigingU R F f r = -krigingDiscrepancy R F f r`. -/
theorem detKrigingU_eq_neg_krigingDiscrepancy (R : Matrix (Fin k) (Fin k) ℝ)
    (F : Matrix (Fin k) (Fin s) ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) :
    detKrigingU R F f r = -krigingDiscrepancy R F f r := by
  rw [detKrigingU_def, krigingDiscrepancy_def, neg_sub]

/-- Deterministic Universal Kriging mean predictor. -/
noncomputable def detKrigingPred (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) : ℝ :=
  f ⬝ᵥ glsEstimator R F y + r ⬝ᵥ (R⁻¹ *ᵥ (y - F *ᵥ glsEstimator R F y))
lemma detKrigingPred_def (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) :
    detKrigingPred R F y f r =
      f ⬝ᵥ glsEstimator R F y + r ⬝ᵥ (R⁻¹ *ᵥ (y - F *ᵥ glsEstimator R F y)) := rfl
/-- Exact identification of `detKrigingPred` with `ProbabilityTheory.krigingMean`. -/
theorem detKrigingPred_eq_krigingMean (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) :
    detKrigingPred R F y f r = krigingMean R F y f r := by
  rw [detKrigingPred_def, krigingMean_def, krigingDualWeights_def,
    dotProduct_comm f (glsEstimator R F y),
    dotProduct_comm r (R⁻¹ *ᵥ (y - F *ᵥ glsEstimator R F y))]

/-- Deterministic Universal Kriging MSE. -/
noncomputable def detKrigingMSE (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (σSq : ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) : ℝ :=
  σSq * (1 - r ⬝ᵥ (R⁻¹ *ᵥ r) +
    detKrigingU R F f r ⬝ᵥ ((Fᵀ * R⁻¹ * F)⁻¹ *ᵥ detKrigingU R F f r))
lemma detKrigingMSE_def (R : Matrix (Fin k) (Fin k) ℝ) (F : Matrix (Fin k) (Fin s) ℝ)
    (σSq : ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) :
    detKrigingMSE R F σSq f r =
      σSq * (1 - r ⬝ᵥ (R⁻¹ *ᵥ r) +
        detKrigingU R F f r ⬝ᵥ ((Fᵀ * R⁻¹ * F)⁻¹ *ᵥ detKrigingU R F f r)) := rfl
/-- Exact identification of `detKrigingMSE` with `ProbabilityTheory.krigingVariance` at
unit diagonal $\psi_0 = 1$. -/
theorem detKrigingMSE_eq_krigingVariance (R : Matrix (Fin k) (Fin k) ℝ)
    (F : Matrix (Fin k) (Fin s) ℝ) (σSq : ℝ) (f : Fin s → ℝ) (r : Fin k → ℝ) :
    detKrigingMSE R F σSq f r = krigingVariance R F σSq 1 f r := by
  rw [detKrigingMSE_def, krigingVariance_def, detKrigingU_eq_neg_krigingDiscrepancy,
    ← glsGramMatrix_def, ← glsDispersionMatrix_def, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- Strict positivity of `detKrigingLikelihood` for $R$ positive definite and $\sigma^2 > 0$. -/
theorem detKrigingLikelihood_pos {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ) {σSq : ℝ} (hσ : 0 < σSq) (β : Fin s → ℝ) :
    0 < detKrigingLikelihood R F y σSq β := by
  rw [detKrigingLikelihood_def]; have hdet := hR.det_pos
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) k) hdet)))
    (Real.exp_pos _)
/-- Exact relation between $\log \mathcal{L}$ and `gaussianProfileLogLik` when $R$ is positive
definite and $\sigma^2 > 0$. -/
theorem log_detKrigingLikelihood {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ) {σSq : ℝ} (hσ : 0 < σSq) (β : Fin s → ℝ) :
    Real.log (detKrigingLikelihood R F y σSq β) =
      (gaussianProfileLogLik R (glsResidualSq R F y β) σSq - (k : ℝ) * Real.log (2 * Real.pi)) /
        2 := by
  have hdet := hR.det_pos; have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi * σSq) ^ k := pow_pos (mul_pos h2pi hσ) k
  have hsqrt := Real.sqrt_pos.mpr (mul_pos hpow hdet)
  rw [detKrigingLikelihood_def, Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (mul_pos hpow hdet).le, Real.log_mul hpow.ne' hdet.ne',
    Real.log_pow, Real.log_mul h2pi.ne' hσ.ne', Real.log_exp, gaussianProfileLogLik_def,
    Fintype.card_fin]; ring
/-- For fixed $\sigma^2 > 0$, `detKrigingLikelihood` is maximized in $\beta$ at `glsEstimator`. -/
theorem detKrigingLikelihood_le_glsEstimator {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {F : Matrix (Fin k) (Fin s) ℝ} (hF : Function.Injective F.mulVec) (y : Fin k → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) (β : Fin s → ℝ) :
    detKrigingLikelihood R F y σSq β ≤ detKrigingLikelihood R F y σSq (glsEstimator R F y) := by
  rw [detKrigingLikelihood_def, detKrigingLikelihood_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg (glsResidualSq_glsEstimator_le hR hF y β))
    (by positivity)

/-- Unique maximization in $\beta$ for fixed $\sigma^2 > 0$: equality holds iff
$\beta = \hat{\beta}(R, F, y)$. -/
theorem detKrigingLikelihood_eq_glsEstimator_iff {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {F : Matrix (Fin k) (Fin s) ℝ} (hF : Function.Injective F.mulVec) (y : Fin k → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) (β : Fin s → ℝ) :
    detKrigingLikelihood R F y σSq β = detKrigingLikelihood R F y σSq (glsEstimator R F y) ↔
      β = glsEstimator R F y := by
  have hdet := hR.det_pos
  have hpre : (Real.sqrt ((2 * Real.pi * σSq) ^ k * R.det))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) k) hdet)).ne'
  rw [detKrigingLikelihood_def, detKrigingLikelihood_def, mul_right_inj' hpre, Real.exp_eq_exp,
    div_left_inj₀ (by positivity), neg_inj, glsResidualSq_eq_glsEstimator_iff hR hF y β]

private lemma detKrigingLikelihood_glsEstimator_le (hk : 0 < k) {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.PosDef) (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ)
    (hq : 0 < glsResidualSq R F y (glsEstimator R F y)) {σSq : ℝ} (hσ : 0 < σSq) :
    detKrigingLikelihood R F y σSq (glsEstimator R F y) ≤
      detKrigingLikelihood R F y (glsVarianceMLE R F y) (glsEstimator R F y) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hmle_pos : 0 < glsVarianceMLE R F y := by
    rw [glsVarianceMLE_def, Fintype.card_fin]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)) hq
  have hlog : Real.log (detKrigingLikelihood R F y σSq (glsEstimator R F y)) ≤
      Real.log (detKrigingLikelihood R F y (glsVarianceMLE R F y) (glsEstimator R F y)) := by
    rw [log_detKrigingLikelihood hR F y hσ, log_detKrigingLikelihood hR F y hmle_pos]
    linarith [gaussianProfileLogLik_le_glsVarianceMLE R F y hq hσ]
  exact (Real.log_le_log_iff (detKrigingLikelihood_pos hR F y hσ _)
    (detKrigingLikelihood_pos hR F y hmle_pos _)).mp hlog

/-- Global maximization of `detKrigingLikelihood` over $(\sigma^2, \beta)$ at
`(glsVarianceMLE R F y, glsEstimator R F y)`. -/
theorem detKrigingLikelihood_le_at_gls (hk : 0 < k) {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {F : Matrix (Fin k) (Fin s) ℝ} (hF : Function.Injective F.mulVec) (y : Fin k → ℝ)
    (hq : 0 < glsResidualSq R F y (glsEstimator R F y)) {σSq : ℝ} (hσ : 0 < σSq)
    (β : Fin s → ℝ) :
    detKrigingLikelihood R F y σSq β ≤
      detKrigingLikelihood R F y (glsVarianceMLE R F y) (glsEstimator R F y) :=
  (detKrigingLikelihood_le_glsEstimator hR hF y hσ β).trans
    (detKrigingLikelihood_glsEstimator_le hk hR F y hq hσ)
/-- Sharp uniqueness of the MLE $(\hat{\sigma}^2, \hat{\beta})$ maximizing
`detKrigingLikelihood`. -/
theorem detKrigingLikelihood_eq_at_gls_iff (hk : 0 < k) {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.PosDef) {F : Matrix (Fin k) (Fin s) ℝ} (hF : Function.Injective F.mulVec)
    (y : Fin k → ℝ) (hq : 0 < glsResidualSq R F y (glsEstimator R F y)) {σSq : ℝ} (hσ : 0 < σSq)
    (β : Fin s → ℝ) :
    detKrigingLikelihood R F y σSq β =
        detKrigingLikelihood R F y (glsVarianceMLE R F y) (glsEstimator R F y) ↔
      σSq = glsVarianceMLE R F y ∧ β = glsEstimator R F y := by
  refine ⟨fun heq ↦ ?_, fun ⟨hσ_eq, hβ_eq⟩ ↦ by rw [hσ_eq, hβ_eq]⟩
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hmle_pos : 0 < glsVarianceMLE R F y := by
    rw [glsVarianceMLE_def, Fintype.card_fin]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)) hq
  have hβ_le := detKrigingLikelihood_le_glsEstimator hR hF y hσ β
  have hσ_le := detKrigingLikelihood_glsEstimator_le hk hR F y hq hσ
  have hlog_eq := congrArg Real.log (le_antisymm hσ_le (heq ▸ hβ_le))
  rw [log_detKrigingLikelihood hR F y hσ, log_detKrigingLikelihood hR F y hmle_pos] at hlog_eq
  exact ⟨(gaussianProfileLogLik_eq_glsVarianceMLE_iff R F y hq hσ).mp (by linarith),
    (detKrigingLikelihood_eq_glsEstimator_iff hR hF y hσ β).mp (le_antisymm hβ_le (heq ▸ hσ_le))⟩
/-- Strict positivity of `concentratedKrigingObj` for $k > 0$, $R$ positive definite, and
positive GLS residual quadratic form. -/
theorem concentratedKrigingObj_pos (hk : 0 < k) {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ)
    (hq : 0 < glsResidualSq R F y (glsEstimator R F y)) : 0 < concentratedKrigingObj R F y := by
  rw [concentratedKrigingObj_def, glsVarianceMLE_def, Fintype.card_fin]
  exact mul_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)) hq) (Real.rpow_pos_of_pos hR.det_pos _)
/-- Exact concentrated likelihood identity:
$\mathcal{L}(R, F, y; \hat{\sigma}^2, \hat{\beta}) =
(2\pi e)^{-k/2} (\hat{\sigma}^2 |R|^{1/k})^{-k/2}$. -/
theorem detKrigingLikelihood_at_gls_eq_rpow_concentratedKrigingObj (hk : 0 < k)
    {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) (hq : 0 < glsResidualSq R F y (glsEstimator R F y)) :
    detKrigingLikelihood R F y (glsVarianceMLE R F y) (glsEstimator R F y) =
      (2 * Real.pi * Real.exp 1) ^ (-(k : ℝ) / 2) *
        (concentratedKrigingObj R F y) ^ (-(k : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk_ne := hk_pos.ne'
  have hmle_pos : 0 < glsVarianceMLE R F y := by
    rw [glsVarianceMLE_def, Fintype.card_fin]; exact mul_pos (inv_pos.mpr hk_pos) hq
  have hdet_pos := hR.det_pos; have ha_pos : 0 < 2 * Real.pi * glsVarianceMLE R F y := by positivity
  have hexp_arg : -glsResidualSq R F y (glsEstimator R F y) / (2 * glsVarianceMLE R F y) =
      -(k : ℝ) / 2 := by
    rw [glsVarianceMLE_def, Fintype.card_fin]; have hq_ne := hq.ne'; field_simp
  have hpre : (Real.sqrt ((2 * Real.pi * glsVarianceMLE R F y) ^ k * R.det))⁻¹ =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * (glsVarianceMLE R F y) ^ (-(k : ℝ) / 2) *
        (R.det ^ ((1 : ℝ) / k)) ^ (-(k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos (pow_pos ha_pos k) hdet_pos).le,
      Real.mul_rpow (pow_pos ha_pos k).le hdet_pos.le,
      ← Real.rpow_natCast (2 * Real.pi * glsVarianceMLE R F y) k,
      ← Real.rpow_mul ha_pos.le, Real.mul_rpow (by positivity) hmle_pos.le,
      show (k : ℝ) * -(1 / 2 : ℝ) = -(k : ℝ) / 2 by ring,
      show -(1 / 2 : ℝ) = ((1 : ℝ) / k) * (-(k : ℝ) / 2) by field_simp, Real.rpow_mul hdet_pos.le]
  rw [detKrigingLikelihood_def, hexp_arg, hpre, ← Real.exp_one_rpow (-(k : ℝ) / 2),
    concentratedKrigingObj_def, Real.mul_rpow hmle_pos.le (Real.rpow_pos_of_pos hdet_pos _).le,
    Real.mul_rpow (by positivity) (Real.exp_pos 1).le]; ring
/-- Equivalence between maximizing profile likelihood and minimizing `concentratedKrigingObj`. -/
theorem detKrigingLikelihood_at_gls_le_iff_concentratedKrigingObj_le (hk : 0 < k)
    {R₁ R₂ : Matrix (Fin k) (Fin k) ℝ} (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ)
    (hq₁ : 0 < glsResidualSq R₁ F y (glsEstimator R₁ F y))
    (hq₂ : 0 < glsResidualSq R₂ F y (glsEstimator R₂ F y)) :
    detKrigingLikelihood R₁ F y (glsVarianceMLE R₁ F y) (glsEstimator R₁ F y) ≤
        detKrigingLikelihood R₂ F y (glsVarianceMLE R₂ F y) (glsEstimator R₂ F y) ↔
      concentratedKrigingObj R₂ F y ≤ concentratedKrigingObj R₁ F y := by
  rw [detKrigingLikelihood_at_gls_eq_rpow_concentratedKrigingObj hk hR₁ F y hq₁,
    detKrigingLikelihood_at_gls_eq_rpow_concentratedKrigingObj hk hR₂ F y hq₂]
  have hc_pos : 0 < (2 * Real.pi * Real.exp 1) ^ (-(k : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hc₁ := concentratedKrigingObj_pos hk hR₁ F y hq₁
  have hc₂ := concentratedKrigingObj_pos hk hR₂ F y hq₂
  rw [mul_le_mul_iff_right₀ hc_pos, show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring,
    Real.rpow_neg hc₁.le, Real.rpow_neg hc₂.le,
    inv_le_inv₀ (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _),
    Real.rpow_le_rpow_iff hc₂.le hc₁.le (div_pos (Nat.cast_pos.mpr hk) two_pos)]
/-- Strict positivity of the GLS residual quadratic form iff $y$ is not in the column space of
$F$. -/
theorem glsResidualSq_glsEstimator_pos_iff {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {F : Matrix (Fin k) (Fin s) ℝ} (hF : Function.Injective F.mulVec) (y : Fin k → ℝ) :
    0 < glsResidualSq R F y (glsEstimator R F y) ↔ ∀ β, F *ᵥ β ≠ y := by
  constructor
  · intro hpos β hβ; have hle := glsResidualSq_glsEstimator_le hR hF y β
    have hz : glsResidualSq R F y β = 0 := by
      rw [glsResidualSq_def, hβ, sub_self, Matrix.mulVec_zero, zero_dotProduct]
    linarith
  · intro hne
    simpa [glsResidualSq_def] using hR.inv.dotProduct_mulVec_pos
      (sub_ne_zero.mpr (hne (glsEstimator R F y)).symm)

section GaussianKriging
variable {M : ℕ}

/-- Profile likelihood maximization over Gaussian lengthscale $\theta > 0$ reduces to minimizing
`concentratedKrigingObj (gaussianCorrelationMatrix pts θ) F y`. -/
theorem detKrigingLikelihood_gaussianCorrelation_le_iff (hk : 0 < k)
    {pts : Fin k → EuclideanSpace ℝ (Fin M)} (hpts : Function.Injective pts) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (F : Matrix (Fin k) (Fin s) ℝ) (y : Fin k → ℝ)
    (hq₁ : 0 < glsResidualSq (gaussianCorrelationMatrix pts θ₁) F y
      (glsEstimator (gaussianCorrelationMatrix pts θ₁) F y))
    (hq₂ : 0 < glsResidualSq (gaussianCorrelationMatrix pts θ₂) F y
      (glsEstimator (gaussianCorrelationMatrix pts θ₂) F y)) :
    detKrigingLikelihood (gaussianCorrelationMatrix pts θ₁) F y
        (glsVarianceMLE (gaussianCorrelationMatrix pts θ₁) F y)
        (glsEstimator (gaussianCorrelationMatrix pts θ₁) F y) ≤
      detKrigingLikelihood (gaussianCorrelationMatrix pts θ₂) F y
        (glsVarianceMLE (gaussianCorrelationMatrix pts θ₂) F y)
        (glsEstimator (gaussianCorrelationMatrix pts θ₂) F y) ↔
      concentratedKrigingObj (gaussianCorrelationMatrix pts θ₂) F y ≤
        concentratedKrigingObj (gaussianCorrelationMatrix pts θ₁) F y :=
  detKrigingLikelihood_at_gls_le_iff_concentratedKrigingObj_le hk
    (posDef_gaussianCorrelationMatrix hpts hθ₁) (posDef_gaussianCorrelationMatrix hpts hθ₂)
    F y hq₁ hq₂
/-- Exact training-site interpolation for `detKrigingPred` with Gaussian correlation kernel. -/
theorem detKrigingPred_at_site {pts : Fin k → EuclideanSpace ℝ (Fin M)}
    (hpts : Function.Injective pts) {θ : ℝ} (hθ : 0 < θ) (F : Matrix (Fin k) (Fin s) ℝ)
    (y : Fin k → ℝ) (i : Fin k) :
    detKrigingPred (gaussianCorrelationMatrix pts θ) F y (F.row i)
        (gaussianCrossCorrVec pts θ (pts i)) = y i := by
  rw [detKrigingPred_eq_krigingMean, gaussianCrossCorrVec_eq_col]
  exact krigingMean_col_eq (posDef_gaussianCorrelationMatrix hpts hθ) F y i
/-- Exact vanishing of `detKrigingMSE` at every training site $x^{(i)}$. -/
theorem detKrigingMSE_at_site {pts : Fin k → EuclideanSpace ℝ (Fin M)}
    (hpts : Function.Injective pts) {θ : ℝ} (hθ : 0 < θ) (F : Matrix (Fin k) (Fin s) ℝ)
    (σSq : ℝ) (i : Fin k) :
    detKrigingMSE (gaussianCorrelationMatrix pts θ) F σSq (F.row i)
        (gaussianCrossCorrVec pts θ (pts i)) = 0 := by
  rw [detKrigingMSE_eq_krigingVariance, gaussianCrossCorrVec_eq_col,
    ← gaussianCorrelationMatrix_diag pts θ i]
  exact krigingVariance_col_eq_zero (posDef_gaussianCorrelationMatrix hpts hθ) F σSq i

/-- Nonnegativity of `detKrigingMSE` at every query point $x \in \mathbb{R}^M$. -/
theorem detKrigingMSE_gaussianCorrelation_nonneg {pts : Fin k → EuclideanSpace ℝ (Fin M)}
    (hpts : Function.Injective pts) {θ : ℝ} (hθ : 0 < θ) {F : Matrix (Fin k) (Fin s) ℝ}
    (hF : Function.Injective F.mulVec) {σSq : ℝ} (hσ : 0 ≤ σSq) (f : Fin s → ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    0 ≤ detKrigingMSE (gaussianCorrelationMatrix pts θ) F σSq f
      (gaussianCrossCorrVec pts θ x) := by
  rw [detKrigingMSE_eq_krigingVariance]
  let pts' : Fin k ⊕ Fin 1 → EuclideanSpace ℝ (Fin M) := Sum.elim pts (fun _ ↦ x)
  have heq : Matrix.fromBlocks (gaussianCorrelationMatrix pts θ)
      (Matrix.of fun i (_ : Fin 1) ↦ gaussianCrossCorrVec pts θ x i)
      (Matrix.of fun (_ : Fin 1) j ↦ gaussianCrossCorrVec pts θ x j)
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) =
      fun a b : Fin k ⊕ Fin 1 ↦ Real.exp (-(θ * ‖pts' a - pts' b‖ ^ 2)) := by
    ext a b; rcases a with i | _ <;> rcases b with j | _
    · simp [pts', gaussianCorrelation_def, neg_mul]
    · simp [pts', gaussianCorrelation_def, norm_sub_rev, neg_mul]
    · simp [pts', gaussianCorrelation_def, neg_mul]
    · simp [pts']
  exact krigingVariance_nonneg_of_fromBlocks_posSemidef (posDef_gaussianCorrelationMatrix hpts hθ)
    hF hσ (heq ▸ Matrix.posSemidef_rexp_neg_mul_sq_norm_comp pts' hθ.le) f
end GaussianKriging
end DeterministicKriging

/-! ### 4. Multidimensional (`M = 2`, Affine-Trend) Kriging Witnesses -/

section ConcreteWitnesses
/-- Three non-collinear design points $(0, 0), (1, 0), (0, 1) \in \mathbb{R}^2$. -/
noncomputable def triPts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
lemma triPts_def :
    triPts = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := rfl
/-- Four design points $(0, 0), (1, 0), (0, 1), (1, 1) \in \mathbb{R}^2$ extending `triPts`. -/
noncomputable def quadPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
/-- Affine trend information matrix $F_{i,\cdot} = [1, x_{i,1}, x_{i,2}]$ on $\mathbb{R}^2$. -/
noncomputable def affineDesign {k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin k) (Fin 3) ℝ := Matrix.of fun i j ↦ ![1, pts i 0, pts i 1] j
lemma affineDesign_def {k : ℕ} (pts : Fin k → EuclideanSpace ℝ (Fin 2)) :
    affineDesign pts = Matrix.of fun i j ↦ ![1, pts i 0, pts i 1] j := rfl

/-- Injectivity of `triPts`. -/
theorem triPts_injective : Function.Injective triPts := by
  intro i j hij
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> simp_all [triPts]
/-- Injectivity of `quadPts`. -/
theorem quadPts_injective : Function.Injective quadPts := by
  intro i j hij
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> simp_all [quadPts]
/-- Full column rank (`Function.Injective F.mulVec`) of `affineDesign triPts`. -/
theorem injective_mulVec_affineDesign_triPts :
    Function.Injective (affineDesign triPts).mulVec := by
  intro u v huv
  have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, affineDesign, Matrix.of_apply,
    triPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.toLp_apply] at h0 h1 h2
  have hu0 : u 0 = v 0 := by linarith
  have hu1 : u 1 = v 1 := by linarith
  have hu2 : u 2 = v 2 := by linarith
  ext j; fin_cases j <;> assumption
/-- Full column rank (`Function.Injective F.mulVec`) of `affineDesign quadPts`. -/
theorem injective_mulVec_affineDesign_quadPts :
    Function.Injective (affineDesign quadPts).mulVec := by
  intro u v huv
  refine injective_mulVec_affineDesign_triPts (funext fun i ↦ ?_)
  have hi := congrFun huv i.castSucc
  fin_cases i <;> simpa [affineDesign, Matrix.mulVec, dotProduct, triPts, quadPts] using hi
/-- For the square full-rank affine design `affineDesign triPts`, every $y \in \mathbb{R}^3$
is affine and `concentratedKrigingObj` vanishes. -/
theorem concentratedKrigingObj_triPts_eq_zero (y : Fin 3 → ℝ) :
    concentratedKrigingObj (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) y = 0 := by
  have hR := posDef_gaussianCorrelationMatrix triPts_injective one_pos
  have hF := injective_mulVec_affineDesign_triPts
  obtain ⟨β, hβ⟩ := LinearMap.surjective_of_injective (f := (affineDesign triPts).mulVecLin) hF y
  change affineDesign triPts *ᵥ β = y at hβ
  have hnn := glsResidualSq_nonneg hR.posSemidef (affineDesign triPts) y
    (glsEstimator (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) y)
  have hle := glsResidualSq_glsEstimator_le hR hF y β
  have hz : glsResidualSq (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) y β = 0 := by
    rw [glsResidualSq_def, hβ, sub_self, Matrix.mulVec_zero, zero_dotProduct]
  rw [concentratedKrigingObj_def, glsVarianceMLE_def, show glsResidualSq
    (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) y
    (glsEstimator (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) y) = 0 by linarith,
    mul_zero, zero_mul]
/-- Concrete $M = 2$, $k = 3$ non-collinear affine-trend Gaussian Kriging witness at
$\theta = 1$. -/
theorem exists_noncollinear_affine_kriging_witness (y : Fin 3 → ℝ) :
    (gaussianCorrelationMatrix triPts 1).PosDef ∧
      Function.Injective (affineDesign triPts).mulVec ∧
      (∀ i : Fin 3, detKrigingPred (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) y
        ((affineDesign triPts).row i) (gaussianCrossCorrVec triPts 1 (triPts i)) = y i) ∧
      (∀ i : Fin 3, detKrigingMSE (gaussianCorrelationMatrix triPts 1) (affineDesign triPts) 1
        ((affineDesign triPts).row i) (gaussianCrossCorrVec triPts 1 (triPts i)) = 0) :=
  ⟨posDef_gaussianCorrelationMatrix triPts_injective one_pos, injective_mulVec_affineDesign_triPts,
    fun i ↦ detKrigingPred_at_site triPts_injective one_pos (affineDesign triPts) y i,
    fun i ↦ detKrigingMSE_at_site triPts_injective one_pos (affineDesign triPts) 1 i⟩
/-- Concrete $M = 2$, $k = 3$ non-collinear witness with partial affine trend $[1, x_1]$ and
response $y = (0, 0, 1)^\top$: positive definite correlation matrix, strictly positive
`concentratedKrigingObj`, and exact training-site interpolation. -/
theorem exists_triPts_subtrend_pos_witness :
    let R := gaussianCorrelationMatrix triPts 1
    let F₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ ![1, triPts i 0] j
    let y : Fin 3 → ℝ := ![0, 0, 1]
    R.PosDef ∧ Function.Injective F₂.mulVec ∧ 0 < concentratedKrigingObj R F₂ y ∧
      (∀ i : Fin 3, detKrigingPred R F₂ y (F₂.row i) (gaussianCrossCorrVec triPts 1 (triPts i)) =
        y i) := by
  intro R F₂ y
  have hR := posDef_gaussianCorrelationMatrix triPts_injective one_pos
  have hF : Function.Injective F₂.mulVec := by
    intro u v huv; have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [F₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, triPts,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply] at h0 h1
    have hu0 : u 0 = v 0 := by linarith
    have hu1 : u 1 = v 1 := by linarith
    ext j; fin_cases j <;> assumption
  have hne : ∀ β : Fin 2 → ℝ, F₂ *ᵥ β ≠ y := by
    intro β hβ; have h0 := congrFun hβ 0; have h2 := congrFun hβ 2
    simp only [F₂, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, triPts,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply] at h0 h2
    linarith
  exact ⟨hR, hF, concentratedKrigingObj_pos (by decide) hR F₂ y
    ((glsResidualSq_glsEstimator_pos_iff hR hF y).mpr hne),
    fun i ↦ detKrigingPred_at_site triPts_injective one_pos F₂ y i⟩
/-- Concrete $M = 2$, $k = 4$ affine-trend Gaussian Kriging witness at $\theta = 1$ with
non-affine response $y = (0, 0, 0, 1)^\top$, positive `concentratedKrigingObj`, likelihood
optimality, exact interpolation, and nonnegative MSE everywhere. -/
theorem exists_pos_concentratedKrigingObj_affine_witness :
    let R := gaussianCorrelationMatrix quadPts 1
    let F := affineDesign quadPts
    let y : Fin 4 → ℝ := ![0, 0, 0, 1]
    R.PosDef ∧ Function.Injective F.mulVec ∧ 0 < concentratedKrigingObj R F y ∧
      (∀ (σSq : ℝ) (β : Fin 3 → ℝ), 0 < σSq →
        detKrigingLikelihood R F y σSq β ≤
          detKrigingLikelihood R F y (glsVarianceMLE R F y) (glsEstimator R F y)) ∧
      (∀ i : Fin 4, detKrigingPred R F y (F.row i) (gaussianCrossCorrVec quadPts 1 (quadPts i)) =
        y i) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ f : Fin 3 → ℝ,
        0 ≤ detKrigingMSE R F (glsVarianceMLE R F y) f (gaussianCrossCorrVec quadPts 1 x)) := by
  intro R F y
  have hR := posDef_gaussianCorrelationMatrix quadPts_injective one_pos
  have hF := injective_mulVec_affineDesign_quadPts
  have hne : ∀ β : Fin 3 → ℝ, F *ᵥ β ≠ y := by
    intro β hβ
    have h0 := congrFun hβ 0; have h1 := congrFun hβ 1
    have h2 := congrFun hβ 2; have h3 := congrFun hβ 3
    simp only [F, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, affineDesign, Matrix.of_apply,
      quadPts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.toLp_apply] at h0 h1 h2 h3
    linarith
  have hq := (glsResidualSq_glsEstimator_pos_iff hR hF y).mpr hne
  refine ⟨hR, hF, concentratedKrigingObj_pos (by decide) hR F y hq,
    fun σSq β hσ ↦ detKrigingLikelihood_le_at_gls (by decide) hR hF y hq hσ β,
    fun i ↦ detKrigingPred_at_site quadPts_injective one_pos F y i,
    fun x f ↦ detKrigingMSE_gaussianCorrelation_nonneg quadPts_injective one_pos hF
      (glsVarianceMLE_nonneg hR.posSemidef F y) f x⟩
end ConcreteWitnesses
end Papers.arxiv_2402_10936
