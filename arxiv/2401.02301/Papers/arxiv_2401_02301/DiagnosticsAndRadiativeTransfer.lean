module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adelina Bärligea, Philipp Hochstaffl, Franz
   Schreier, "A Generalized Variable Projection Algorithm for Least Squares Problems in
   Atmospheric Remote Sensing", arXiv:2401.02301 (v1), https://arxiv.org/abs/2401.02301, DOI:
   https://doi.org/10.3390/math11132839. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02301.SingleRHS
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Statistical Diagnostics and Beer–Lambert Trace Gas Radiative Transfer

Formalizes the statistical fit-quality diagnostics (sigma of regression, R-score with its ANOVA
and `[0, 1]` range bounds under an intercept column, combined sensitivity matrix, and symmetric
parameter covariance matrix) together with the Beer–Lambert short-wave infrared (SWIR) trace gas
radiative transfer forward model, its separability before and after sensor spectral convolution,
its analytical partial derivatives with respect to molecular optical depth scaling factors, and a
non-degenerate two-window OCO-2 full-column-rank instantiation from Section 4 of Bärligea,
Hochstaffl, and Schreier (`arXiv:2401.02301v1`). All results hold under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.02301».sigmaOfRegression`,
  `Papers.«arxiv-2401.02301».sigmaOfRegression_nonneg`,
  `Papers.«arxiv-2401.02301».sigmaOfRegression_sq`: residual standard error `σ = ‖r‖₂ / √dof`.
- `Papers.«arxiv-2401.02301».sampleMean`, `Papers.«arxiv-2401.02301».onesVec`,
  `Papers.«arxiv-2401.02301».rScore`, `Papers.«arxiv-2401.02301».anova_sum_sq_eq_of_orthProj`,
  `Papers.«arxiv-2401.02301».rScore_nonneg`,
  `Papers.«arxiv-2401.02301».rScore_le_one_of_orthProj`: R-score goodness-of-fit statistic and
  Pythagorean variance decomposition when the constant vector lies in the column space.
- `Papers.«arxiv-2401.02301».jointSensitivityMatrix`,
  `Papers.«arxiv-2401.02301».parameterCovarianceMatrix`,
  `Papers.«arxiv-2401.02301».parameterCovarianceMatrix_isSymm`: joint Jacobian matrix
  `H = (J_z G)` and symmetric covariance matrix `C = σ² (Hᵀ H)⁻¹`.
- `Papers.«arxiv-2401.02301».monochromaticBasis`,
  `Papers.«arxiv-2401.02301».monochromaticRadiance`,
  `Papers.«arxiv-2401.02301».monochromaticRadiance_eq_separableModel`,
  `Papers.«arxiv-2401.02301».convolvedBasis`, `Papers.«arxiv-2401.02301».convolvedRadiance`,
  `Papers.«arxiv-2401.02301».convolvedRadiance_eq_separableModel`,
  `Papers.«arxiv-2401.02301».monochromaticBasis_hasPartialDerivAt`: monochromatic and
  sensor-convolved Beer–Lambert radiative transfer forward models and analytical Jacobian.
- `Papers.«arxiv-2401.02301».beerLambertDesignMatrix_mulVec_injective`,
  `Papers.«arxiv-2401.02301».oco2TwoWindow_fullColumnRank`: full column rank of Beer–Lambert
  design matrices for distinct wavenumbers and a two-window OCO-2 instantiation.

## Source correspondence

Anchored to `reference.tex` (`arXiv:2401.02301v1`):
- `eq:NEsigmaofRegression`: `sigmaOfRegression`, `sigmaOfRegression_nonneg`, `sigmaOfRegression_sq`.
- `eq:NErsquare`: `sampleMean`, `rScore`, `anova_sum_sq_eq_of_orthProj`, `rScore_nonneg`,
  `rScore_le_one_of_orthProj`.
- `eq:NEcovarianceMatrix`, `eq:NEhmatrix`: `jointSensitivityMatrix`, `parameterCovarianceMatrix`,
  `parameterCovarianceMatrix_isSymm`.
- `eq:NEradianceMODEL`–`eq:NEfittingparameters`: `monochromaticBasis`, `monochromaticRadiance`,
  `monochromaticRadiance_eq_separableModel`, `convolvedBasis`, `convolvedRadiance`,
  `convolvedRadiance_eq_separableModel`, `monochromaticBasis_hasPartialDerivAt`,
  `oco2TwoWindow_fullColumnRank`.
-/

namespace Papers.arxiv_2401_02301

open Matrix

attribute [local instance] RCLike.toStarOrderedRing

@[expose] public section

/-! ### Statistical Diagnostics (`sec:Experiments`) -/

/-- Standard deviation of the residuals (sigma of regression)
`σ = ‖r‖₂ / √dof` (`eq:NEsigmaofRegression`). -/
noncomputable def sigmaOfRegression {M : ℕ} (r : EuclideanSpace ℝ (Fin M)) (dof : ℕ) : ℝ :=
  ‖r‖ / Real.sqrt (dof : ℝ)

theorem sigmaOfRegression_def {M : ℕ} (r : EuclideanSpace ℝ (Fin M)) (dof : ℕ) :
    sigmaOfRegression r dof = ‖r‖ / Real.sqrt (dof : ℝ) :=
  rfl

/-- Nonnegativity of the sigma of regression (`eq:NEsigmaofRegression`). -/
theorem sigmaOfRegression_nonneg {M : ℕ} (r : EuclideanSpace ℝ (Fin M)) (dof : ℕ) :
    0 ≤ sigmaOfRegression r dof :=
  div_nonneg (norm_nonneg r) (Real.sqrt_nonneg _)

/-- Squared sigma of regression `σ² = ‖r‖₂² / dof` for positive degrees of freedom `dof > 0`
(`eq:NEsigmaofRegression`). -/
theorem sigmaOfRegression_sq {M : ℕ} (r : EuclideanSpace ℝ (Fin M)) {dof : ℕ} (hdof : 0 < dof) :
    sigmaOfRegression r dof ^ 2 = ‖r‖ ^ 2 / (dof : ℝ) := by
  have hpos : (0 : ℝ) < (dof : ℝ) := Nat.cast_pos.mpr hdof
  rw [sigmaOfRegression_def, div_pow, Real.sq_sqrt hpos.le]

/-- Sample mean `ȳ = (1 / M) ∑_{i=1}^M y_i` of a data vector (`eq:NErsquare`). -/
noncomputable def sampleMean {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∑ i : Fin M, y.ofLp i) / (M : ℝ)

theorem sampleMean_def {M : ℕ} (y : EuclideanSpace ℝ (Fin M)) :
    sampleMean y = (∑ i : Fin M, y.ofLp i) / (M : ℝ) :=
  rfl

/-- Constant all-ones vector `1_M ∈ ℝ^M` representing an intercept or constant reflectivity basis
column. -/
def onesVec (M : ℕ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

@[simp]
theorem onesVec_apply (M : ℕ) (i : Fin M) : (onesVec M).ofLp i = 1 :=
  rfl

/-- R-score goodness-of-fit measure
`R = ∑_{i=1}^M (ŷ_i - ȳ)² / ∑_{i=1}^M (y_i - ȳ)²` (`eq:NErsquare`). -/
noncomputable def rScore {M : ℕ} (y y_hat : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∑ i : Fin M, (y_hat.ofLp i - sampleMean y) ^ 2) /
    (∑ i : Fin M, (y.ofLp i - sampleMean y) ^ 2)

theorem rScore_def {M : ℕ} (y y_hat : EuclideanSpace ℝ (Fin M)) :
    rScore y y_hat =
      (∑ i : Fin M, (y_hat.ofLp i - sampleMean y) ^ 2) /
        (∑ i : Fin M, (y.ofLp i - sampleMean y) ^ 2) :=
  rfl

/-- Nonnegativity `0 ≤ R` of the R-score (`eq:NErsquare`). -/
theorem rScore_nonneg {M : ℕ} (y y_hat : EuclideanSpace ℝ (Fin M)) :
    0 ≤ rScore y y_hat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Orthogonality of the orthogonal projection residual `y - P_G y` to the fitted vector `P_G y`. -/
theorem residual_inner_orthProj_eq_zero {M q : ℕ} (G : Matrix (Fin M) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    ∑ i : Fin M,
      (y.ofLp i - ((orthProj G).toEuclideanLin y).ofLp i) *
        ((orthProj G).toEuclideanLin y).ofLp i = 0 := by
  have hres : y - (orthProj G).toEuclideanLin y = (orthProjPerp G).toEuclideanLin y := by
    simp [orthProjPerp_def, map_sub]
  have hcoord : ∀ i : Fin M,
      y.ofLp i - ((orthProj G).toEuclideanLin y).ofLp i =
        ((orthProjPerp G).toEuclideanLin y).ofLp i := fun i ↦ by
    simpa [PiLp.sub_apply] using congrFun (congrArg WithLp.ofLp hres) i
  have hdot : ((orthProjPerp G).toEuclideanLin y).ofLp ⬝ᵥ ((orthProj G).toEuclideanLin y).ofLp =
      0 := by
    simp only [toEuclideanLin_apply_eq]
    calc
      ((orthProjPerp G) *ᵥ y.ofLp) ⬝ᵥ ((orthProj G) *ᵥ y.ofLp) =
          ((orthProjPerp G)ᵀᵀ *ᵥ y.ofLp) ⬝ᵥ ((orthProj G) *ᵥ y.ofLp) := by
        rw [Matrix.transpose_transpose]
      _ = y.ofLp ⬝ᵥ ((orthProjPerp G)ᵀ *ᵥ ((orthProj G) *ᵥ y.ofLp)) := by
        rw [Matrix.mulVec_transpose]
        exact (Matrix.dotProduct_mulVec y.ofLp (orthProjPerp G)ᵀ ((orthProj G) *ᵥ y.ofLp)).symm
      _ = y.ofLp ⬝ᵥ ((orthProjPerp G * orthProj G) *ᵥ y.ofLp) := by
        rw [orthProjPerp_isSymm, Matrix.mulVec_mulVec]
      _ = 0 := by rw [orthProjPerp_mul_orthProj, Matrix.zero_mulVec, dotProduct_zero]
  simp_rw [hcoord]
  simpa [dotProduct] using hdot

/-- Orthogonality of the orthogonal projection residual `y - P_G y` to the all-ones vector `1_M`
whenever `1_M` lies in the column space of `G`. -/
theorem residual_inner_onesVec_eq_zero {M q : ℕ} (G : Matrix (Fin M) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (hones : ∃ c : EuclideanSpace ℝ (Fin q),
      G.toEuclideanLin c = onesVec M) :
    ∑ i : Fin M, (y.ofLp i - ((orthProj G).toEuclideanLin y).ofLp i) = 0 := by
  obtain ⟨c, hc⟩ := hones
  have hres : y - (orthProj G).toEuclideanLin y = (orthProjPerp G).toEuclideanLin y := by
    simp [orthProjPerp_def, map_sub]
  have hcoord : ∀ i : Fin M,
      y.ofLp i - ((orthProj G).toEuclideanLin y).ofLp i =
        ((orthProjPerp G).toEuclideanLin y).ofLp i := fun i ↦ by
    simpa [PiLp.sub_apply] using congrFun (congrArg WithLp.ofLp hres) i
  have hones_vec : (onesVec M).ofLp = G *ᵥ c.ofLp := by
    have := congrArg WithLp.ofLp hc
    simpa [toEuclideanLin_apply_eq] using this.symm
  have hdot : ((orthProjPerp G).toEuclideanLin y).ofLp ⬝ᵥ (onesVec M).ofLp = 0 := by
    simp only [toEuclideanLin_apply_eq, hones_vec]
    calc
      ((orthProjPerp G) *ᵥ y.ofLp) ⬝ᵥ (G *ᵥ c.ofLp) =
          ((orthProjPerp G)ᵀᵀ *ᵥ y.ofLp) ⬝ᵥ (G *ᵥ c.ofLp) := by
        rw [Matrix.transpose_transpose]
      _ = y.ofLp ⬝ᵥ ((orthProjPerp G)ᵀ *ᵥ (G *ᵥ c.ofLp)) := by
        rw [Matrix.mulVec_transpose]
        exact (Matrix.dotProduct_mulVec y.ofLp (orthProjPerp G)ᵀ (G *ᵥ c.ofLp)).symm
      _ = y.ofLp ⬝ᵥ ((orthProjPerp G * G) *ᵥ c.ofLp) := by
        rw [orthProjPerp_isSymm, Matrix.mulVec_mulVec]
      _ = 0 := by rw [orthProjPerp_mul_self, Matrix.zero_mulVec, dotProduct_zero]
  simp_rw [hcoord]
  simpa [dotProduct, onesVec_apply, mul_one] using hdot

/-- ANOVA / Pythagorean sum-of-squares decomposition
`∑ (y_i - ȳ)² = ∑ (ŷ_i - ȳ)² + ∑ (y_i - ŷ_i)²` for an orthogonal projection `ŷ = P_G y`
when the constant vector `1_M` belongs to the column space of `G` (`eq:NErsquare`). -/
theorem anova_sum_sq_eq_of_orthProj {M q : ℕ} (G : Matrix (Fin M) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (hones : ∃ c : EuclideanSpace ℝ (Fin q), G.toEuclideanLin c = onesVec M) :
    ∑ i : Fin M, (y.ofLp i - sampleMean y) ^ 2 =
      ∑ i : Fin M, (((orthProj G).toEuclideanLin y).ofLp i - sampleMean y) ^ 2 +
        ∑ i : Fin M, (y.ofLp i - ((orthProj G).toEuclideanLin y).ofLp i) ^ 2 := by
  set y_hat := (orthProj G).toEuclideanLin y
  have horth1 := residual_inner_orthProj_eq_zero G y
  have horth2 := residual_inner_onesVec_eq_zero G y hones
  have hpt : ∀ i : Fin M,
      (y.ofLp i - sampleMean y) ^ 2 =
        (y_hat.ofLp i - sampleMean y) ^ 2 + (y.ofLp i - y_hat.ofLp i) ^ 2 +
          2 * ((y.ofLp i - y_hat.ofLp i) * y_hat.ofLp i) -
          2 * sampleMean y * (y.ofLp i - y_hat.ofLp i) := fun i ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth1, horth2]
  ring

/-- Range bound `0 ≤ R ≤ 1` for the R-score of an orthogonal projection fit `ŷ = P_G y` whenever
`1_M` lies in the column space of `G` (`eq:NErsquare`). -/
theorem rScore_le_one_of_orthProj {M q : ℕ} (G : Matrix (Fin M) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (hones : ∃ c : EuclideanSpace ℝ (Fin q), G.toEuclideanLin c = onesVec M) :
    0 ≤ rScore y ((orthProj G).toEuclideanLin y) ∧
      rScore y ((orthProj G).toEuclideanLin y) ≤ 1 := by
  refine ⟨rScore_nonneg y _, ?_⟩
  rw [rScore_def]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [anova_sum_sq_eq_of_orthProj G y hones]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg (y.ofLp i - ((orthProj G).toEuclideanLin y).ofLp i)]

/-- Combined sensitivity (Jacobian) matrix `H = (J_z  G) ∈ ℝ^{M × (p ⊕ L)}` concatenating the
nonlinear parameter Jacobian `J_z` and the linear design matrix `G` (`eq:NEhmatrix`). -/
def jointSensitivityMatrix {M p L : ℕ}
    (J_z : Matrix (Fin M) (Fin p) ℝ) (G : Matrix (Fin M) (Fin L) ℝ) :
    Matrix (Fin M) (Fin p ⊕ Fin L) ℝ :=
  Matrix.fromCols J_z G

theorem jointSensitivityMatrix_def {M p L : ℕ}
    (J_z : Matrix (Fin M) (Fin p) ℝ) (G : Matrix (Fin M) (Fin L) ℝ) :
    jointSensitivityMatrix J_z G = Matrix.fromCols J_z G :=
  rfl

/-- Parameter covariance matrix `C = σ² (Hᵀ H)⁻¹` (`eq:NEcovarianceMatrix`). -/
noncomputable def parameterCovarianceMatrix {M q : Type*} [Fintype M] [Fintype q] [DecidableEq q]
    (σ : ℝ) (H : Matrix M q ℝ) : Matrix q q ℝ :=
  (σ ^ 2) • (Hᵀ * H)⁻¹

theorem parameterCovarianceMatrix_def {M q : Type*} [Fintype M] [Fintype q] [DecidableEq q]
    (σ : ℝ) (H : Matrix M q ℝ) :
    parameterCovarianceMatrix σ H = (σ ^ 2) • (Hᵀ * H)⁻¹ :=
  rfl

/-- Symmetry `Cᵀ = C` of the parameter covariance matrix (`eq:NEcovarianceMatrix`). -/
theorem parameterCovarianceMatrix_isSymm {M q : Type*} [Fintype M] [Fintype q] [DecidableEq q]
    (σ : ℝ) (H : Matrix M q ℝ) :
    (parameterCovarianceMatrix σ H)ᵀ = parameterCovarianceMatrix σ H := by
  rw [parameterCovarianceMatrix_def, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Invertibility of the Gram matrix `Hᵀ H` when the combined sensitivity matrix `H` has full
column rank (`eq:NEcovarianceMatrix`). -/
theorem isUnit_transpose_mul_self_of_injective {M q : Type*} [Fintype M] [Fintype q]
    [DecidableEq q] {H : Matrix M q ℝ} (hH : Function.Injective H.mulVec) :
    IsUnit (Hᵀ * H) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (H.isUnit_conjTranspose_mul_self_iff_mulVec_injective).2 hH

/-! ### Trace Gas Radiative Transfer Forward Model & Analytical Jacobian (`subsec:Application`) -/

/-- Monochromatic Beer–Lambert basis function
`φ_j(α, ν) = ν^j · μ_⊙ · I₀(ν) · exp(-∑_{l=1}^p α_l τ_l^{prior}(ν))`
(`eq:NEradianceMODEL`). -/
noncomputable def monochromaticBasis {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (j : Fin n) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) : ℝ :=
  ν ^ (j : ℕ) * μ_sun * I₀ ν * Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l ν)

theorem monochromaticBasis_def {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (j : Fin n) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    monochromaticBasis μ_sun I₀ τ_prior j α ν =
      ν ^ (j : ℕ) * μ_sun * I₀ ν * Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l ν) :=
  rfl

/-- Monochromatic Beer–Lambert radiance prior to spectral instrument convolution
`I_mono(ν, r, α) = (∑_{j=0}^{n-1} r_j ν^j) · μ_⊙ · I₀(ν) · exp(-∑_{l=1}^p α_l τ_l^{prior}(ν))`
(`eq:NEradianceMODEL`). -/
noncomputable def monochromaticRadiance {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) : ℝ :=
  (∑ j : Fin n, r.ofLp j * ν ^ (j : ℕ)) * μ_sun * I₀ ν *
    Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l ν)

theorem monochromaticRadiance_def {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    monochromaticRadiance μ_sun I₀ τ_prior r α ν =
      (∑ j : Fin n, r.ofLp j * ν ^ (j : ℕ)) * μ_sun * I₀ ν *
        Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l ν) :=
  rfl

/-- Separability of the monochromatic Beer–Lambert radiance forward model
(`eq:NEradianceMODEL`). -/
theorem monochromaticRadiance_eq_separableModel {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    monochromaticRadiance μ_sun I₀ τ_prior r α ν =
      separableModel (monochromaticBasis μ_sun I₀ τ_prior) α r ν := by
  change
    (∑ j : Fin n, r.ofLp j * ν ^ (j : ℕ)) * μ_sun * I₀ ν *
      Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l ν) =
    ∑ j : Fin n, r.ofLp j * monochromaticBasis μ_sun I₀ τ_prior j α ν
  simp only [monochromaticBasis_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Sensor-convolved Beer–Lambert basis function
`φ̃_j(α, ν) = ∫ ν', φ_j(α, ν') S(ν - ν') dν'` (`eq:NEradianceMODEL`). -/
noncomputable def convolvedBasis {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ) (S : ℝ → ℝ)
    (j : Fin n) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) : ℝ :=
  ∫ ν', monochromaticBasis μ_sun I₀ τ_prior j α ν' * S (ν - ν')

theorem convolvedBasis_def {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ) (S : ℝ → ℝ)
    (j : Fin n) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    convolvedBasis μ_sun I₀ τ_prior S j α ν =
      ∫ ν', monochromaticBasis μ_sun I₀ τ_prior j α ν' * S (ν - ν') :=
  rfl

/-- Sensor-convolved Beer–Lambert spectral radiance model
`Î(ν, r, α) = ∫ ν', I_mono(ν', r, α) S(ν - ν') dν'` (`eq:NEradianceMODEL`). -/
noncomputable def convolvedRadiance {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ) (S : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) : ℝ :=
  ∫ ν', monochromaticRadiance μ_sun I₀ τ_prior r α ν' * S (ν - ν')

theorem convolvedRadiance_def {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ) (S : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    convolvedRadiance μ_sun I₀ τ_prior S r α ν =
      ∫ ν', monochromaticRadiance μ_sun I₀ τ_prior r α ν' * S (ν - ν') :=
  rfl

/-- Preservation of separability under sensor spectral convolution: linearity of the Bochner
integral factors out the polynomial surface reflectivity coefficients `r_j`
(`eq:NEradianceMODEL`). -/
theorem convolvedRadiance_eq_separableModel {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ) (S : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ)
    (hint : ∀ j : Fin n, MeasureTheory.Integrable
      (fun ν' ↦ monochromaticBasis μ_sun I₀ τ_prior j α ν' * S (ν - ν'))) :
    convolvedRadiance μ_sun I₀ τ_prior S r α ν =
      separableModel (convolvedBasis μ_sun I₀ τ_prior S) α r ν := by
  have hsep : ∀ ν' : ℝ,
      separableModel (monochromaticBasis μ_sun I₀ τ_prior) α r ν' =
        ∑ j : Fin n, r.ofLp j * monochromaticBasis μ_sun I₀ τ_prior j α ν' :=
    fun _ ↦ rfl
  have hrew :
      (fun ν' ↦ monochromaticRadiance μ_sun I₀ τ_prior r α ν' * S (ν - ν')) =
        fun ν' ↦ ∑ j : Fin n,
          r.ofLp j * (monochromaticBasis μ_sun I₀ τ_prior j α ν' * S (ν - ν')) := by
    ext ν'
    rw [monochromaticRadiance_eq_separableModel, hsep, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change
    convolvedRadiance μ_sun I₀ τ_prior S r α ν =
      ∑ j : Fin n, r.ofLp j * convolvedBasis μ_sun I₀ τ_prior S j α ν
  rw [convolvedRadiance_def, hrew,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul (r.ofLp j)]
  simp only [convolvedBasis_def, MeasureTheory.integral_const_mul]

/-- Analytical partial derivative of the Beer–Lambert basis function with respect to the
molecular optical depth scaling factor `α_l`:
`∂φ_j(α, ν) / ∂α_l = -τ_l^{prior}(ν) · φ_j(α, ν)` (`subsec:Application`). -/
theorem monochromaticBasis_hasPartialDerivAt {p n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (j : Fin n) (l : Fin p) (α : EuclideanSpace ℝ (Fin p)) (ν : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ monochromaticBasis μ_sun I₀ τ_prior j (α + t • EuclideanSpace.single l 1) ν)
      (-τ_prior l ν * monochromaticBasis μ_sun I₀ τ_prior j α ν) 0 := by
  have hterm : ∀ k : Fin p,
      HasDerivAt (fun t : ℝ ↦ (α + t • EuclideanSpace.single l 1).ofLp k * τ_prior k ν)
        ((EuclideanSpace.single l (1 : ℝ)).ofLp k * τ_prior k ν) 0 := by
    intro k
    simp_rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
      ((EuclideanSpace.single l (1 : ℝ)).ofLp k)).const_add (α.ofLp k)).mul_const (τ_prior k ν)
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ -∑ k : Fin p, (α + t • EuclideanSpace.single l 1).ofLp k * τ_prior k ν)
        (-∑ k : Fin p, (EuclideanSpace.single l (1 : ℝ)).ofLp k * τ_prior k ν) 0 := by
    convert (HasDerivAt.sum fun k _ ↦ hterm k).neg using 1
    ext t
    simp
  have hexp := hsum.exp.const_mul (ν ^ (j : ℕ) * μ_sun * I₀ ν)
  have hsingle :
      (∑ k : Fin p, (EuclideanSpace.single l (1 : ℝ)).ofLp k * τ_prior k ν) = τ_prior l ν := by
    have hof : (EuclideanSpace.single l (1 : ℝ)).ofLp = Pi.single l (1 : ℝ) := rfl
    rw [hof, Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      simp [hkl]
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  have hval :
      (ν ^ (j : ℕ) * μ_sun * I₀ ν) *
        (Real.exp (-∑ k : Fin p, (α + (0 : ℝ) • EuclideanSpace.single l 1).ofLp k * τ_prior k ν) *
          -∑ k : Fin p, (EuclideanSpace.single l (1 : ℝ)).ofLp k * τ_prior k ν) =
      -τ_prior l ν * monochromaticBasis μ_sun I₀ τ_prior j α ν := by
    rw [hsingle]
    simp only [zero_smul, add_zero, monochromaticBasis_def]
    ring
  simpa only [monochromaticBasis_def, hval] using hexp

/-! ### Full Column Rank & OCO-2 Two-Window Instantiation (`subsec:Application`) -/

/-- General full-column-rank criterion for Beer–Lambert design matrices: whenever a subset of
`n` spectral pixels has pairwise distinct wavenumbers and nonzero incoming solar irradiance
`μ_⊙ · I₀(ν) ≠ 0`, the `m × n` design matrix `Φ(α)` has injective `mulVec` for every nonlinear
parameter vector `α ∈ ℝ^p`. -/
theorem beerLambertDesignMatrix_mulVec_injective {p m n : ℕ}
    (μ_sun : ℝ) (I₀ : ℝ → ℝ) (τ_prior : Fin p → ℝ → ℝ)
    (ν : Fin m → ℝ) (hsub : Fin n → Fin m) (hν : Function.Injective (ν ∘ hsub))
    (hμ : μ_sun ≠ 0) (hI₀ : ∀ i : Fin n, I₀ (ν (hsub i)) ≠ 0)
    (α : EuclideanSpace ℝ (Fin p)) :
    Function.Injective
      (designMatrix (n := n) (monochromaticBasis μ_sun I₀ τ_prior) ν α).mulVec := by
  intro r₁ r₂ hEq
  have hzero :
      (designMatrix (n := n) (monochromaticBasis μ_sun I₀ τ_prior) ν α) *ᵥ (r₁ - r₂) = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  have hvand : Matrix.vandermonde (ν ∘ hsub) *ᵥ (r₁ - r₂) = 0 := by
    ext i
    have hrow := congrFun hzero (hsub i)
    simp only [Matrix.mulVec, dotProduct, designMatrix_apply, monochromaticBasis_def,
      Pi.zero_apply] at hrow
    have hfactor :
        (∑ j : Fin n,
          (ν (hsub i)) ^ (j : ℕ) * μ_sun * I₀ (ν (hsub i)) *
            Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l (ν (hsub i))) * (r₁ - r₂) j) =
        (μ_sun * I₀ (ν (hsub i)) *
          Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l (ν (hsub i)))) *
          ∑ j : Fin n, (ν (hsub i)) ^ (j : ℕ) * (r₁ - r₂) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor, mul_eq_zero] at hrow
    have hscale_ne :
        μ_sun * I₀ (ν (hsub i)) *
          Real.exp (-∑ l : Fin p, α.ofLp l * τ_prior l (ν (hsub i))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hμ (hI₀ i)) (Real.exp_ne_zero _)
    have hsum_zero : ∑ j : Fin n, (ν (hsub i)) ^ (j : ℕ) * (r₁ - r₂) j = 0 :=
      hrow.resolve_left hscale_ne
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hsum_zero
  have hdet_ne : (Matrix.vandermonde (ν ∘ hsub)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hν
  have hunit : IsUnit (Matrix.vandermonde (ν ∘ hsub)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have hinj : Function.Injective (Matrix.vandermonde (ν ∘ hsub)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  exact sub_eq_zero.mp (hinj (by simpa using hvand))

/-- Representative OCO-2 solar zenith geometry factor `μ_⊙ = cos(60°) = 1/2`. -/
noncomputable def oco2SolarZenithCos : ℝ := 1 / 2

/-- Positive incoming top-of-atmosphere solar spectral radiance `I₀(ν) = 100`. -/
noncomputable def oco2IncomingSolar : ℝ → ℝ := fun _ ↦ 100

/-- Positive a priori optical depth profiles `τ_l^{prior}(ν)` for the two SWIR absorbing species
(`0` = `CO₂`, `1` = `H₂O`) (`eq:NEfittingparameters`). -/
noncomputable def oco2PriorOpticalDepth : Fin 2 → ℝ → ℝ :=
  fun l ν ↦ if l = 0 then (1 / 10000) * ν else (1 / 20000) * ν

/-- Spectral wavenumber grid (`m₀ = 3` pixels near `6250 cm⁻¹`) for the OCO-2 strong `CO₂`
absorption band (`subsec:Application`). -/
noncomputable def oco2StrongWavenumbers : Fin 3 → ℝ :=
  fun i ↦ 6248 + 2 * (i : ℝ)

/-- Spectral wavenumber grid (`m₁ = 4` pixels near `5000 cm⁻¹`) for the OCO-2 weak `CO₂`
absorption band (`subsec:Application`). -/
noncomputable def oco2WeakWavenumbers : Fin 4 → ℝ :=
  fun i ↦ 4997 + 2 * (i : ℝ)

/-- Strong-band design matrix `Φ₀(α) ∈ ℝ^{3 × 3}` for `p = 2` nonlinear scaling parameters
`(α_{CO₂}, α_{H₂O})` and `n = 3` polynomial reflectivity coefficients `(r₀, r₁, r₂)`. -/
noncomputable def oco2StrongDesignMatrix :
    EuclideanSpace ℝ (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
  designMatrix
    (monochromaticBasis oco2SolarZenithCos oco2IncomingSolar oco2PriorOpticalDepth)
    oco2StrongWavenumbers

/-- Weak-band design matrix `Φ₁(α) ∈ ℝ^{4 × 3}` for `p = 2` nonlinear scaling parameters
`(α_{CO₂}, α_{H₂O})` and `n = 3` polynomial reflectivity coefficients `(r₀, r₁, r₂)`. -/
noncomputable def oco2WeakDesignMatrix :
    EuclideanSpace ℝ (Fin 2) → Matrix (Fin 4) (Fin 3) ℝ :=
  designMatrix
    (monochromaticBasis oco2SolarZenithCos oco2IncomingSolar oco2PriorOpticalDepth)
    oco2WeakWavenumbers

/-- Joint full-column-rank witness for the two-window (`m₀ = 3`, `m₁ = 4`), two-molecule
(`CO₂`, `H₂O`), three-reflectivity-parameter (`r₀, r₁, r₂`) OCO-2 radiative transfer model: for
every `α ∈ ℝ²`, both `Φ₀(α)` and `Φ₁(α)` have full column rank (`subsec:Application`,
`eq:NEfittingparameters`). -/
theorem oco2TwoWindow_fullColumnRank (α : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (oco2StrongDesignMatrix α).mulVec ∧
      Function.Injective (oco2WeakDesignMatrix α).mulVec := by
  refine ⟨?_, ?_⟩
  · refine beerLambertDesignMatrix_mulVec_injective oco2SolarZenithCos oco2IncomingSolar
      oco2PriorOpticalDepth oco2StrongWavenumbers id ?_
      (by norm_num [oco2SolarZenithCos]) (fun _ ↦ by norm_num [oco2IncomingSolar]) α
    intro i j hij
    simp only [Function.comp_apply, id_eq, oco2StrongWavenumbers] at hij
    exact Fin.ext (by exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith))
  · refine beerLambertDesignMatrix_mulVec_injective oco2SolarZenithCos oco2IncomingSolar
      oco2PriorOpticalDepth oco2WeakWavenumbers Fin.castSucc ?_
      (by norm_num [oco2SolarZenithCos]) (fun _ ↦ by norm_num [oco2IncomingSolar]) α
    intro i j hij
    simp only [Function.comp_apply, oco2WeakWavenumbers, Fin.val_castSucc] at hij
    exact Fin.ext (by exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith))

/-- Consequence for the two-window OCO-2 variable projection subproblems: for every `α ∈ ℝ²` and
measured spectra `y₀ ∈ ℝ³`, `y₁ ∈ ℝ⁴`, the inner linear reflectivity minimizers are uniquely
given by the Moore–Penrose pseudoinverse solutions `vpOptimalLinear` (`eq:NEfittingparameters`). -/
theorem oco2TwoWindow_uniqueOptimalLinear (α : EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 3)) (y₁ : EuclideanSpace ℝ (Fin 4))
    (β₀ β₁ : EuclideanSpace ℝ (Fin 3)) :
    (vpFunctional oco2StrongDesignMatrix y₀ α =
        ‖y₀ - (oco2StrongDesignMatrix α).toEuclideanLin β₀‖ ^ 2 ↔
      β₀ = vpOptimalLinear oco2StrongDesignMatrix y₀ α) ∧
    (vpFunctional oco2WeakDesignMatrix y₁ α =
        ‖y₁ - (oco2WeakDesignMatrix α).toEuclideanLin β₁‖ ^ 2 ↔
      β₁ = vpOptimalLinear oco2WeakDesignMatrix y₁ α) :=
  ⟨vpFunctional_eq_iff_of_injective oco2StrongDesignMatrix y₀ α
      (oco2TwoWindow_fullColumnRank α).1 β₀,
    vpFunctional_eq_iff_of_injective oco2WeakDesignMatrix y₁ α
      (oco2TwoWindow_fullColumnRank α).2 β₁⟩

end

end Papers.arxiv_2401_02301
