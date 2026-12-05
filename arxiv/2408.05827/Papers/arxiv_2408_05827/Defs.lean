module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biao Chen, Joshua Kortje, "Divergence
   Maximizing Linear Projection for Supervised Dimension Reduction", arXiv:2408.05827,
   https://arxiv.org/abs/2408.05827, DOI: https://doi.org/10.1109/tit.2025.3528340. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Core Definitions for Divergence-Maximizing Linear Projection (`arxiv-2408.05827`)

Core paper-specific definitions and definitional/`@[simp]` API lemmas for Chen and Kortje,
*Divergence Maximizing Linear Projection for Supervised Dimension Reduction* (`arXiv:2408.05827`,
DOI `10.1109/tit.2025.3528340`), formalized under standard Lean axioms on top of canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2408_05827.projectedGaussian`: pushforward law `N(A μ, A Σ Aᵀ)` under linear
  projection `A : Matrix κ ι ℝ`.
* `Papers.arxiv_2408_05827.kldMeanTerm` and `Papers.arxiv_2408_05827.kldCovTerm`: the mean
  and covariance terms `D_μ` and `D_Σ` in the multivariate Gaussian KL decomposition.
* `Papers.arxiv_2408_05827.gFun`: the spectral objective `g(λ) = 2⁻¹ * (log λ - 1 + λ⁻¹)`.
* `Papers.arxiv_2408_05827.chernoffInfo` and `gaussianChernoffObj`: Chernoff information
  `C(p₁, p₂) = sup_{s ∈ [0,1]} (-log H_s(p₁, p₂))` with nonnegativity and data processing.
* `Papers.arxiv_2408_05827.whitenedCov`, `descOrderPerm`, `alg1Matrix`, `alg2Matrix`,
  `alg2CompScore`: whitened covariance `Σ̃ = Σ₁⁻¹/² Σ₂ Σ₁⁻¹/²`, descending index ordering, and
  the Algorithm 1 and Algorithm 2 projection matrices and component scores.
* `Papers.arxiv_2408_05827.classMeanAvg`, `scatterBetween`, `multiclassKldSubspace`,
  `multiclassLdaSubspace`: multiclass mean average, between-class scatter `S_μ`, KLD-preserving
  subspace `S_KLD`, and LDA generalized eigenspace `S_LDA`.

## Source correspondence

* `arxiv.tex`: `\label{eq:kld}`, Algorithm 1,
  Algorithm 2, Step 1/Step 2 of `\label{thm:K}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set PaperLib
open scoped ENNReal NNReal Matrix RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2408_05827

/-! ### 1. Projected Gaussian distributions and KL decomposition terms -/

section ProjectedGaussian

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Pushforward of `multivariateGaussian μ S` under the linear map `x ↦ A.toEuclideanLin x`. -/
def projectedGaussian (A : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ κ) :=
  (multivariateGaussian μ S).map A.toEuclideanLin

omit [Fintype κ] [DecidableEq κ] in
/-- Definitional unfolding of `projectedGaussian`. -/
theorem projectedGaussian_def (A : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    projectedGaussian A μ S = (multivariateGaussian μ S).map A.toEuclideanLin :=
  rfl

/-- Exact multivariate Gaussian characterization of `projectedGaussian`. -/
@[simp, grind =]
theorem projectedGaussian_eq (A : Matrix κ ι ℝ) (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    projectedGaussian A μ S =
      multivariateGaussian (A.toEuclideanLin μ) (A * S * Aᵀ) := by
  simpa only [projectedGaussian_def, add_zero] using
    TauCeti.Probability.map_affine_multivariateGaussian μ hS A (0 : EuclideanSpace ℝ κ)

end ProjectedGaussian

section KldDecompositionTerms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean-separation contribution `D_μ(p₁ ‖ p₂) = 2⁻¹ * ⟪μ₂ - μ₁, S₂⁻¹ (μ₂ - μ₁)⟫`. -/
def kldMeanTerm (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * ⟪μ₂ - μ₁, S₂⁻¹.toEuclideanLin (μ₂ - μ₁)⟫

/-- Definitional unfolding of `kldMeanTerm`. -/
theorem kldMeanTerm_def (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    kldMeanTerm μ₁ μ₂ S₂ = 2⁻¹ * ⟪μ₂ - μ₁, S₂⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ :=
  rfl

/-- Covariance-separation contribution
`D_Σ(p₁ ‖ p₂) = 2⁻¹ * (log (det S₂ / det S₁) - d + tr(S₂⁻¹ S₁))`. -/
def kldCovTerm (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace)

/-- Definitional unfolding of `kldCovTerm`. -/
theorem kldCovTerm_def (S₁ S₂ : Matrix ι ι ℝ) :
    kldCovTerm S₁ S₂ =
      2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace) :=
  rfl

/-- Total multivariate Gaussian KL closed-form expression `D_μ + D_Σ`. -/
@[simp, grind =]
theorem kldMeanTerm_add_kldCovTerm (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    kldMeanTerm μ₁ μ₂ S₂ + kldCovTerm S₁ S₂ =
      2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace +
        ⟪μ₂ - μ₁, S₂⁻¹.toEuclideanLin (μ₂ - μ₁)⟫) := by
  rw [kldMeanTerm_def, kldCovTerm_def]
  ring

end KldDecompositionTerms

/-! ### 2. Spectral objective `g(λ)` -/

section GFun

/-- Spectral KLD function `g(λ) = 2⁻¹ * (log λ - 1 + λ⁻¹)`. -/
def gFun (lam : ℝ) : ℝ :=
  2⁻¹ * (Real.log lam - 1 + lam⁻¹)

/-- Definitional unfolding of `gFun`. -/
theorem gFun_def (lam : ℝ) : gFun lam = 2⁻¹ * (Real.log lam - 1 + lam⁻¹) :=
  rfl

/-- Evaluation of `gFun` at `1`. -/
@[simp, grind =]
theorem gFun_one : gFun 1 = 0 := by
  simp [gFun_def]

/-- Value of `gFun` at `λ⁻¹`: `gFun (λ⁻¹) = 2⁻¹ * (-log λ - 1 + λ)`. -/
theorem gFun_inv (lam : ℝ) : gFun lam⁻¹ = 2⁻¹ * (-Real.log lam - 1 + lam) := by
  rw [gFun_def, Real.log_inv, inv_inv]

/-- Reverse-KLD formula for `gFun`: for positive `λ`, `gFun (λ⁻¹)` expresses the swapped-order
term `2⁻¹ * (log (λ⁻¹) - 1 + λ)`. -/
theorem gFun_inv_eq_sub_add (lam : ℝ) :
    gFun lam⁻¹ = gFun lam + 2⁻¹ * (lam - lam⁻¹ - 2 * Real.log lam) := by
  rw [gFun_inv, gFun_def]
  ring

end GFun

/-! ### 3. Chernoff information -/

section ChernoffInfo

/-- Chernoff integrand `-log (H_s(μ₁, μ₂).toReal)` for `s ∈ [0, 1]`. -/
def chernoffIntegrand {α : Type*} [MeasurableSpace α] (s : ℝ) (μ₁ μ₂ : Measure α) : ℝ :=
  -Real.log (InformationTheory.hellingerIntegral s μ₁ μ₂).toReal

/-- Definitional unfolding of `chernoffIntegrand`. -/
theorem chernoffIntegrand_def {α : Type*} [MeasurableSpace α] (s : ℝ) (μ₁ μ₂ : Measure α) :
    chernoffIntegrand s μ₁ μ₂ =
      -Real.log (InformationTheory.hellingerIntegral s μ₁ μ₂).toReal :=
  rfl

/-- Chernoff information `C(μ₁, μ₂) = sup_{s ∈ [0, 1]} (-log H_s(μ₁, μ₂))` in `ℝ≥0∞`. -/
def chernoffInfo {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Icc (0 : ℝ) 1, (-ENNReal.log (InformationTheory.hellingerIntegral s μ₁ μ₂)).toENNReal

/-- Definitional unfolding of `chernoffInfo`. -/
theorem chernoffInfo_def {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α) :
    chernoffInfo μ₁ μ₂ =
      ⨆ s ∈ Set.Icc (0 : ℝ) 1,
        (-ENNReal.log (InformationTheory.hellingerIntegral s μ₁ μ₂)).toENNReal :=
  rfl

/-- Gaussian Chernoff objective at weight `s` for `(μ₁, S₁)` and `(μ₂, S₂)`. -/
def gaussianChernoffObj {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  let Ss := s • S₁ + (1 - s) • S₂
  s * (1 - s) / 2 * ⟪μ₂ - μ₁, Ss⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ +
    2⁻¹ * Real.log (Ss.det / (S₁.det ^ s * S₂.det ^ (1 - s)))

/-- Definitional unfolding of `gaussianChernoffObj`. -/
theorem gaussianChernoffObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianChernoffObj s μ₁ μ₂ S₁ S₂ =
      s * (1 - s) / 2 *
        ⟪μ₂ - μ₁, (s • S₁ + (1 - s) • S₂)⁻¹.toEuclideanLin (μ₂ - μ₁)⟫ +
        2⁻¹ * Real.log ((s • S₁ + (1 - s) • S₂).det / (S₁.det ^ s * S₂.det ^ (1 - s))) :=
  rfl

/-- **Chernoff data-processing inequality**: any measurable map cannot increase Chernoff
information between probability measures. -/
theorem chernoffInfo_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    chernoffInfo (μ.map f) (ν.map f) ≤ chernoffInfo μ ν := by
  rw [chernoffInfo_def, chernoffInfo_def]
  refine iSup₂_le fun s hs ↦ ?_
  have hle : InformationTheory.hellingerIntegral s μ ν ≤
      InformationTheory.hellingerIntegral s (μ.map f) (ν.map f) :=
    InformationTheory.hellingerIntegral_le_map hs.1 hs.2 hf
  have hlog : ENNReal.log (InformationTheory.hellingerIntegral s μ ν) ≤
      ENNReal.log (InformationTheory.hellingerIntegral s (μ.map f) (ν.map f)) :=
    ENNReal.logOrderIso.monotone hle
  have hneg : -ENNReal.log (InformationTheory.hellingerIntegral s (μ.map f) (ν.map f)) ≤
      -ENNReal.log (InformationTheory.hellingerIntegral s μ ν) :=
    EReal.neg_le_neg_iff.mpr hlog
  have hto : (-ENNReal.log (InformationTheory.hellingerIntegral s (μ.map f) (ν.map f))).toENNReal ≤
      (-ENNReal.log (InformationTheory.hellingerIntegral s μ ν)).toENNReal :=
    EReal.toENNReal_le_toENNReal hneg
  exact hto.trans (le_iSup₂ (f := fun s _ ↦
    (-ENNReal.log (InformationTheory.hellingerIntegral s μ ν)).toENNReal) s hs)

end ChernoffInfo

/-! ### 4. Whitened covariance, `g`-ranking selection, and Algorithms 1 and 2 -/

section WhitenedAndAlgorithms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whitened second covariance `Σ̃ = S₁⁻¹/² S₂ S₁⁻¹/²`. -/
def whitenedCov (S₁ S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.posDefInvSqrt S₁ * S₂ * Matrix.posDefInvSqrt S₁

/-- Definitional unfolding of `whitenedCov`. -/
theorem whitenedCov_def (S₁ S₂ : Matrix ι ι ℝ) :
    whitenedCov S₁ S₂ = Matrix.posDefInvSqrt S₁ * S₂ * Matrix.posDefInvSqrt S₁ :=
  rfl

/-- For symmetric `S₂` and positive-definite `S₁`, `whitenedCov S₁ S₂` is symmetric. -/
theorem isHermitian_whitenedCov {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) :
    (whitenedCov S₁ S₂).IsHermitian := by
  rw [whitenedCov_def, ← hS₁.isSymm_posDefInvSqrt.eq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS₁.isSymm_posDefInvSqrt.eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (Matrix.posDefInvSqrt S₁) hS₂

/-- If `S₁` and `S₂` are positive definite, so is `whitenedCov S₁ S₂`. -/
theorem posDef_whitenedCov {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (whitenedCov S₁ S₂).PosDef := by
  have hu : IsUnit (Matrix.posDefInvSqrt S₁) := hS₁.posDef_posDefInvSqrt.isUnit
  have hstar : star (Matrix.posDefInvSqrt S₁) = Matrix.posDefInvSqrt S₁ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS₁.isSymm_posDefInvSqrt.eq
  rw [whitenedCov_def]
  nth_rw 2 [← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hS₂

/-- Sorting permutation of `Fin d` ordering a score function `s : Fin d → ℝ` in descending order.
-/
def descOrderPerm {d : ℕ} (s : Fin d → ℝ) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun k ↦ -s k)

/-- Definitional unfolding of `descOrderPerm`. -/
theorem descOrderPerm_def {d : ℕ} (s : Fin d → ℝ) :
    descOrderPerm s = Tuple.sort (fun k ↦ -s k) :=
  rfl

/-- Descending monotonicity of `s ∘ descOrderPerm s`. -/
theorem antitone_comp_descOrderPerm {d : ℕ} (s : Fin d → ℝ) :
    Antitone (fun i ↦ s (descOrderPerm s i)) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun k : Fin d ↦ -s k) hij
  exact neg_le_neg_iff.mp h

/-- Projection matrix of Algorithm 1 (large-`μ` regime): row `0` is `S₂⁻¹ (μ₂ - μ₁)` and rows
`1 .. r-1` are the `r - 1` generalized eigenvectors of `(S₂, S₁)` maximizing `gFun` (ordered
by descending `gFun`). -/
def alg1Matrix {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : Matrix (Fin r) (Fin d) ℝ :=
  let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
  let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then (S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp) j
    else
      let idx : Fin d := perm ⟨i.1 - 1, by omega⟩
      let u := hW.eigenvectorBasis idx
      (Matrix.posDefInvSqrt S₁ *ᵥ u.ofLp) j

/-- Unfolded matrix entry of Algorithm 1 (`alg1Matrix`). -/
@[simp, grind =]
theorem alg1Matrix_apply {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : Fin r) (j : Fin d) :
    alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ i j =
      if (i : ℕ) = 0 then (S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp) j
      else
        let hW := isHermitian_whitenedCov hS₁ hS₂.isHermitian
        let perm := descOrderPerm (fun k : Fin d ↦ gFun (hW.eigenvalues k))
        let u := hW.eigenvectorBasis (perm ⟨i.1 - 1, by omega⟩)
        (Matrix.posDefInvSqrt S₁ *ᵥ u.ofLp) j :=
  rfl

/-- For `0 < r`, row `0` of `alg1Matrix` is `S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp`. -/
theorem alg1Matrix_row_zero {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (alg1Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂) ⟨0, hr⟩ = S₂⁻¹ *ᵥ (μ₂ - μ₁).ofLp := by
  ext j
  simp [alg1Matrix_apply]

/-- Projection matrix of Algorithm 2 (small-`μ` regime) applied to whitened samples
`y = S₁⁻¹/² (x - μ₁)`: rows are the `r` orthonormal eigenvectors `u_i` of `Σ̃` maximizing
the component univariate KLD `2⁻¹ * (log λ_i - 1 + (1 + (u_iᵀ μ)²) / λ_i)`. -/
def alg2Matrix {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) : Matrix (Fin r) (Fin d) ℝ :=
  let hW := isHermitian_whitenedCov hS₁ hS₂
  let μw : EuclideanSpace ℝ (Fin d) :=
    (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
  let compKld : Fin d → ℝ := fun k ↦
    let lam := hW.eigenvalues k
    let u := hW.eigenvectorBasis k
    2⁻¹ * (Real.log lam - 1 + (1 + (⟪u, μw⟫_ℝ) ^ 2) / lam)
  let perm := descOrderPerm compKld
  Matrix.of fun i j ↦ hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) j

/-- Unfolded matrix entry of Algorithm 2 (`alg2Matrix`). -/
@[simp, grind =]
theorem alg2Matrix_apply {d r : ℕ} (hrd : r ≤ d)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian) (i : Fin r) (j : Fin d) :
    alg2Matrix hrd μ₁ μ₂ S₁ S₂ hS₁ hS₂ i j =
      let hW := isHermitian_whitenedCov hS₁ hS₂
      let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
      let compKld : Fin d → ℝ := fun k ↦
        let lam := hW.eigenvalues k
        let u := hW.eigenvectorBasis k
        2⁻¹ * (Real.log lam - 1 + (1 + (⟪u, μw⟫_ℝ) ^ 2) / lam)
      let perm := descOrderPerm compKld
      hW.eigenvectorBasis (perm ⟨i.1, lt_of_lt_of_le i.2 hrd⟩) j :=
  rfl

/-- Component univariate KLD score `D(N(0, 1) ‖ N(uᵀ μ, λ))` appearing in Algorithm 2. -/
def alg2CompScore {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian)
    (k : Fin d) : ℝ :=
  let hW := isHermitian_whitenedCov hS₁ hS₂
  let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
  let lam := hW.eigenvalues k
  let u := hW.eigenvectorBasis k
  2⁻¹ * (Real.log lam - 1 + (1 + (⟪u, μw⟫_ℝ) ^ 2) / lam)

/-- Definitional unfolding of `alg2CompScore`. -/
theorem alg2CompScore_def {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (hS₁ : S₁.PosDef) (hS₂ : S₂.IsHermitian)
    (k : Fin d) :
    alg2CompScore μ₁ μ₂ S₁ S₂ hS₁ hS₂ k =
      let hW := isHermitian_whitenedCov hS₁ hS₂
      let μw := (Matrix.posDefInvSqrt S₁).toEuclideanLin (μ₂ - μ₁)
      2⁻¹ * (Real.log (hW.eigenvalues k) - 1 +
        (1 + (⟪hW.eigenvectorBasis k, μw⟫_ℝ) ^ 2) / hW.eigenvalues k) :=
  rfl

/-- Positive definiteness and symmetry of `alg2CompScore` eigenvalue denominator. -/
theorem whitenedCov_eigenvalues_pos {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (k : Fin d) :
    0 < (isHermitian_whitenedCov hS₁ hS₂.isHermitian).eigenvalues k :=
  (posDef_whitenedCov hS₁ hS₂).eigenvalues_pos k

end WhitenedAndAlgorithms

/-! ### 5. Multiclass LDA between-class scatter and subspaces -/

section MulticlassLdaDefs

/-- Empirical average class mean `μ̄ = (1 / K) ∑_{k=1}^K μ_k`. -/
def classMeanAvg {ι : Type*} {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ((K : ℝ)⁻¹) • ∑ k : Fin K, μ k

/-- Definitional unfolding of `classMeanAvg`. -/
theorem classMeanAvg_def {ι : Type*} {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι) :
    classMeanAvg μ = ((K : ℝ)⁻¹) • ∑ k : Fin K, μ k :=
  rfl

/-- Between-class scatter matrix `S_μ = ∑_{k=1}^K (μ_k - μ̄)(μ_k - μ̄)ᵀ`. -/
def scatterBetween {ι : Type*} {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let μbar := classMeanAvg μ
  ∑ k : Fin K, Matrix.vecMulVec (μ k - μbar).ofLp (μ k - μbar).ofLp

/-- Definitional unfolding of `scatterBetween`. -/
theorem scatterBetween_def {ι : Type*} {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι) :
    scatterBetween μ =
      ∑ k : Fin K, Matrix.vecMulVec (μ k - classMeanAvg μ).ofLp (μ k - classMeanAvg μ).ofLp :=
  rfl

/-- Symmetry of `scatterBetween μ`. -/
theorem isHermitian_scatterBetween {ι : Type*} {K : ℕ} (μ : Fin K → EuclideanSpace ℝ ι) :
    (scatterBetween μ).IsHermitian := by
  rw [scatterBetween_def, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of `scatterBetween μ`. -/
theorem posSemidef_scatterBetween {ι : Type*} [Finite ι] {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) :
    (scatterBetween μ).PosSemidef := by
  rw [scatterBetween_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hstar : star (μ k - classMeanAvg μ).ofLp = (μ k - classMeanAvg μ).ofLp := by
    ext i
    simp
  simpa only [hstar] using Matrix.posSemidef_vecMulVec_self_star (μ k - classMeanAvg μ).ofLp

/-- Pairwise KLD-preserving subspace `S_KLD = span { S⁻¹ (μ_k - μ_0) | k }`. -/
def multiclassKldSubspace {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (Set.range fun k : Fin (K - 1) ↦
    S⁻¹.toEuclideanLin (μ ⟨k.1 + 1, by omega⟩ - μ ⟨0, hK⟩))

/-- Definitional unfolding of `multiclassKldSubspace`. -/
theorem multiclassKldSubspace_def {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multiclassKldSubspace hK μ S =
      Submodule.span ℝ (Set.range fun k : Fin (K - 1) ↦
        S⁻¹.toEuclideanLin (μ ⟨k.1 + 1, by omega⟩ - μ ⟨0, hK⟩)) :=
  rfl

/-- Multiclass LDA subspace spanned by generalized eigenvectors of `(S_μ, S)` corresponding to
nonzero generalized eigenvalues. -/
def multiclassLdaSubspace {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {w : EuclideanSpace ℝ ι |
    ∃ lam : ℝ, lam ≠ 0 ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S lam w.ofLp}

/-- Definitional unfolding of `multiclassLdaSubspace`. -/
theorem multiclassLdaSubspace_def {ι : Type*} [Fintype ι] {K : ℕ}
    (μ : Fin K → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multiclassLdaSubspace μ S =
      Submodule.span ℝ {w : EuclideanSpace ℝ ι |
        ∃ lam : ℝ, lam ≠ 0 ∧ Matrix.IsPencilEigenpair (scatterBetween μ) S lam w.ofLp} :=
  rfl

end MulticlassLdaDefs

end Papers.arxiv_2408_05827

end
