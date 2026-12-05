module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2410_02833.Asymmetry
public import Papers.arxiv_2410_02833.ExpectedRisk
public import TauCeti.Probability.Distributions.Uniform.Support

/-!
# MNIST / HOG / PCA Numerical ERM-RER Instantiation

This module formalizes Section VII.C and Appendix U of Daunas, Esnaola, Perlaza, and Poor (2024)
(see `Papers.«arxiv-2410.02833».Examples` for Appendix T Examples 1–3 and the continuous
non-integrable risk witness):

- **Model space and uniform reference measure** (`\label{sec:subSimExample}`): Uniform product
  reference probability measure `MeasureTheory.mnistModelRefMeasure` on $[-50, 50]^2$.
- **Histogram of Oriented Gradients (HOG) feature extraction** (`\label{SubsectionHOG}`):
  Finite-difference image gradients (`MeasureTheory.hogGradW`, `MeasureTheory.hogGradH`),
  gradient magnitude (`MeasureTheory.hogMag`) and orientation (`MeasureTheory.hogOrientation`),
  $7 \times 7$ grid of $4 \times 4$ cells (`MeasureTheory.hogCellPixel`), $9$-bin cell histograms
  (`MeasureTheory.hogCellHist`), regularized $\ell_2$-normalized $2 \times 2$ block histograms
  (`MeasureTheory.hogBlockNormHist`), and the full $1296$-dimensional HOG feature vector
  (`MeasureTheory.hogFeatureVector`).
- **Principal Component Analysis (PCA) projection** (`\label{AppNumericalSimulation}`):
  Empirical sample mean (`MeasureTheory.pcaSampleMean`), Hermitian positive-semidefinite sample
  covariance matrix (`MeasureTheory.pcaCovarianceMatrix`), top-two orthonormal eigenvector
  projection matrix (`MeasureTheory.pcaTopTwoMatrix`), and linear map `MeasureTheory.pcaProject`.
- **MNIST binary classifier and ERM-RER instantiation** (`\label{sec:subSimExample}`):
  Binary classifier `MeasureTheory.mnistClassifier` on $\mathbb{R}^{1296} \times \{6, 7\}$ (modeled
  via `Fin 2`), decision-hyperplane nullity
  (`MeasureTheory.mnistClassifier_hyperplane_measure_zero`), $0$–$1$ loss
  (`MeasureTheory.zeroOneLoss`), empirical risk `MeasureTheory.mnistEmpiricalRisk`, and
  well-posedness and optimality of both Type-I (`MeasureTheory.mnistType1_wellPosed`) and Type-II
  (`MeasureTheory.mnistType2_isType2CircleMinimizer`, `MeasureTheory.mnistType2_isType2Minimizer`)
  ERM-RER posteriors.

## Main declarations

- `Papers.arxiv_2410_02833.mnistModelRefMeasure`,
  `Papers.arxiv_2410_02833.mnistModelRefMeasure_support`.
- `Papers.arxiv_2410_02833.hogGradW`, `Papers.arxiv_2410_02833.hogGradH`,
  `Papers.arxiv_2410_02833.hogMag`, `Papers.arxiv_2410_02833.hogOrientation`,
  `Papers.arxiv_2410_02833.hogCellPixel`, `Papers.arxiv_2410_02833.hogCellPixel_injective`,
  `Papers.arxiv_2410_02833.hogInBin`, `Papers.arxiv_2410_02833.hogCellHist`,
  `Papers.arxiv_2410_02833.hogBlockNormDenominator`, `Papers.arxiv_2410_02833.hogBlockNormHist`,
  `Papers.arxiv_2410_02833.hogFeatureEquiv`, `Papers.arxiv_2410_02833.hogFeatureVector`,
  `Papers.arxiv_2410_02833.hogFeatureVector_sum_sq_lt_36`.
- `Papers.arxiv_2410_02833.pcaSampleMean`, `Papers.arxiv_2410_02833.pcaCovarianceMatrix`,
  `Papers.arxiv_2410_02833.pcaCovarianceMatrix_isHermitian`,
  `Papers.arxiv_2410_02833.pcaCovarianceMatrix_posSemidef`,
  `Papers.arxiv_2410_02833.pcaTopTwoMatrix`,
  `Papers.arxiv_2410_02833.pcaTopTwoMatrix_transpose_mul_self`,
  `Papers.arxiv_2410_02833.pcaTopTwoMatrix_eigenproperty`, `Papers.arxiv_2410_02833.pcaProject`.
- `Papers.arxiv_2410_02833.mnistClassifier`, `Papers.arxiv_2410_02833.measurable_mnistClassifier`,
  `Papers.arxiv_2410_02833.mnistClassifier_hyperplane_measure_zero`,
  `Papers.arxiv_2410_02833.zeroOneLoss`, `Papers.arxiv_2410_02833.mnistEmpiricalRisk`,
  `Papers.arxiv_2410_02833.integrable_mnistEmpiricalRisk`,
  `Papers.arxiv_2410_02833.mnistType1_wellPosed`,
  `Papers.arxiv_2410_02833.mnistLambdaStar_le_two`,
  `Papers.arxiv_2410_02833.mnistType2_isType2CircleMinimizer`,
  `Papers.arxiv_2410_02833.mnistType2_isType2Minimizer`.

## Source correspondence

- Section VII.C (`\label{sec:subSimExample}`): `Papers.arxiv_2410_02833.mnistModelRefMeasure`,
  `Papers.arxiv_2410_02833.mnistClassifier`, `Papers.arxiv_2410_02833.zeroOneLoss`,
  `Papers.arxiv_2410_02833.mnistEmpiricalRisk`, `Papers.arxiv_2410_02833.mnistType1_wellPosed`,
  `Papers.arxiv_2410_02833.mnistType2_isType2CircleMinimizer`,
  `Papers.arxiv_2410_02833.mnistType2_isType2Minimizer`.
- Appendix U (`\label{AppNumericalSimulation}`, `\label{SubsectionHOG}`):
  `Papers.arxiv_2410_02833.hogGradW`, `Papers.arxiv_2410_02833.hogGradH`,
  `Papers.arxiv_2410_02833.hogMag`, `Papers.arxiv_2410_02833.hogOrientation`,
  `Papers.arxiv_2410_02833.hogCellPixel`, `Papers.arxiv_2410_02833.hogCellHist`,
  `Papers.arxiv_2410_02833.hogBlockNormHist`, `Papers.arxiv_2410_02833.hogFeatureVector`,
  `Papers.arxiv_2410_02833.pcaSampleMean`, `Papers.arxiv_2410_02833.pcaCovarianceMatrix`,
  `Papers.arxiv_2410_02833.pcaTopTwoMatrix`, `Papers.arxiv_2410_02833.pcaProject`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Filter
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2410_02833

section MnistHogPca

/-- Uniform product reference probability measure `mnistModelRefMeasure` on `[-50, 50]^2`
from Section VII.C (`\label{sec:subSimExample}`). -/
noncomputable def mnistModelRefMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (-50) 50

/-- Defining formula for `MeasureTheory.mnistModelRefMeasure`. -/
theorem mnistModelRefMeasure_def :
    mnistModelRefMeasure = Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (-50) 50 :=
  rfl

/-- `MeasureTheory.mnistModelRefMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMnistModelRefMeasure :
    IsProbabilityMeasure mnistModelRefMeasure := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-50) 50) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [mnistModelRefMeasure_def]
  infer_instance

/-- Topological support of `MeasureTheory.mnistModelRefMeasure` is `[-50, 50]^2`. -/
@[simp]
theorem mnistModelRefMeasure_support :
    mnistModelRefMeasure.support = Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-50) 50 := by
  have _ : SigmaFinite (TauCeti.Probability.uniformMeasure (-50) 50) := inferInstance
  rw [mnistModelRefMeasure_def, Measure.support_pi]
  simp_rw [TauCeti.Probability.support_uniformMeasure (by norm_num : (-50 : ℝ) < 50)]

/-- Horizontal finite-difference gradient `G_w(i, j)` of a `28 × 28` image `I`
(`\label{SubsectionHOG}`). -/
def hogGradW (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) : ℝ :=
  if _h0 : i.1 = 0 then I ⟨1, by omega⟩ j - I ⟨0, by omega⟩ j
  else if _h27 : i.1 = 27 then I ⟨27, by omega⟩ j - I ⟨26, by omega⟩ j
  else I ⟨i.1 + 1, by omega⟩ j - I ⟨i.1 - 1, by omega⟩ j

/-- Defining formula for `MeasureTheory.hogGradW`. -/
theorem hogGradW_def (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) :
    hogGradW I i j =
      if _h0 : i.1 = 0 then I ⟨1, by omega⟩ j - I ⟨0, by omega⟩ j
      else if _h27 : i.1 = 27 then I ⟨27, by omega⟩ j - I ⟨26, by omega⟩ j
      else I ⟨i.1 + 1, by omega⟩ j - I ⟨i.1 - 1, by omega⟩ j :=
  rfl

/-- Vertical finite-difference gradient `G_h(i, j)` of a `28 × 28` image `I`
(`\label{SubsectionHOG}`). -/
def hogGradH (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) : ℝ :=
  if _h0 : j.1 = 0 then I i ⟨1, by omega⟩ - I i ⟨0, by omega⟩
  else if _h27 : j.1 = 27 then I i ⟨27, by omega⟩ - I i ⟨26, by omega⟩
  else I i ⟨j.1 + 1, by omega⟩ - I i ⟨j.1 - 1, by omega⟩

/-- Defining formula for `MeasureTheory.hogGradH`. -/
theorem hogGradH_def (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) :
    hogGradH I i j =
      if _h0 : j.1 = 0 then I i ⟨1, by omega⟩ - I i ⟨0, by omega⟩
      else if _h27 : j.1 = 27 then I i ⟨27, by omega⟩ - I i ⟨26, by omega⟩
      else I i ⟨j.1 + 1, by omega⟩ - I i ⟨j.1 - 1, by omega⟩ :=
  rfl

/-- Gradient magnitude `m(i, j) = sqrt (G_w(i, j)^2 + G_h(i, j)^2)` (`\label{EqDefMagnitudeM}`). -/
noncomputable def hogMag (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) : ℝ :=
  Real.sqrt (hogGradW I i j ^ 2 + hogGradH I i j ^ 2)

/-- Defining formula for `MeasureTheory.hogMag`. -/
theorem hogMag_def (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) :
    hogMag I i j = Real.sqrt (hogGradW I i j ^ 2 + hogGradH I i j ^ 2) :=
  rfl

/-- Nonnegativity of `MeasureTheory.hogMag`. -/
theorem hogMag_nonneg (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) : 0 ≤ hogMag I i j :=
  Real.sqrt_nonneg _

/-- Gradient orientation `φ(i, j) = arctan (G_h(i, j) / G_w(i, j))`
(`\label{EqDefOrientationP}`). -/
noncomputable def hogOrientation (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) : ℝ :=
  Real.arctan (hogGradH I i j / hogGradW I i j)

/-- Defining formula for `MeasureTheory.hogOrientation`. -/
theorem hogOrientation_def (I : Fin 28 → Fin 28 → ℝ) (i j : Fin 28) :
    hogOrientation I i j = Real.arctan (hogGradH I i j / hogGradW I i j) :=
  rfl

/-- Cell pixel coordinate map `(w, h, u, v) ↦ (4w + u, 4h + v)` partitioning the `28 × 28` image
into a `7 × 7` grid of `4 × 4` cells (`\label{EqDefCellCm}`, `\label{EqDef_aw}`,
`\label{EqDef_bh}`). -/
def hogCellPixel (w h : Fin 7) (u v : Fin 4) : Fin 28 × Fin 28 :=
  (⟨4 * w.1 + u.1, by omega⟩, ⟨4 * h.1 + v.1, by omega⟩)

/-- Defining formula for `MeasureTheory.hogCellPixel`. -/
theorem hogCellPixel_def (w h : Fin 7) (u v : Fin 4) :
    hogCellPixel w h u v = (⟨4 * w.1 + u.1, by omega⟩, ⟨4 * h.1 + v.1, by omega⟩) :=
  rfl

/-- Disjointness of the `7 × 7` grid of `4 × 4` HOG cells (`hogCellPixel` is injective). -/
theorem hogCellPixel_injective :
    Function.Injective (fun p : (Fin 7 × Fin 7) × (Fin 4 × Fin 4) ↦
      hogCellPixel p.1.1 p.1.2 p.2.1 p.2.2) := by
  rintro ⟨⟨w₁, h₁⟩, ⟨u₁, v₁⟩⟩ ⟨⟨w₂, h₂⟩, ⟨u₂, v₂⟩⟩ heq
  simp only [hogCellPixel_def, Prod.mk.injEq, Fin.ext_iff] at heq
  rcases heq with ⟨hwu, hhv⟩
  have hw : w₁ = w₂ := Fin.ext (by omega)
  have hh : h₁ = h₂ := Fin.ext (by omega)
  have hu : u₁ = u₂ := Fin.ext (by omega)
  have hv : v₁ = v₂ := Fin.ext (by omega)
  simp [hw, hh, hu, hv]

/-- Orientation bin membership predicate (`\label{EqDefNthbin}`):
`180 * (n / 9) ≤ angle < 180 * ((n + 1) / 9)`. -/
def hogInBin (angle : ℝ) (n : Fin 9) : Prop :=
  180 * ((n : ℝ) / 9) ≤ angle ∧ angle < 180 * (((n : ℝ) + 1) / 9)

/-- Defining equivalence for `MeasureTheory.hogInBin`. -/
theorem hogInBin_def (angle : ℝ) (n : Fin 9) :
    hogInBin angle n ↔ 180 * ((n : ℝ) / 9) ≤ angle ∧ angle < 180 * (((n : ℝ) + 1) / 9) :=
  Iff.rfl

/-- Simp characterization for `MeasureTheory.hogInBin`. -/
@[simp, grind =]
theorem hogInBin_iff (angle : ℝ) (n : Fin 9) :
    hogInBin angle n ↔ 180 * ((n : ℝ) / 9) ≤ angle ∧ angle < 180 * (((n : ℝ) + 1) / 9) :=
  Iff.rfl

/-- `9`-bin histogram `H_{w, h}` of cell `(w, h)` (`\label{EqDefHistBinN}`,
`\label{EqDefHistVect}`). -/
noncomputable def hogCellHist (I : Fin 28 → Fin 28 → ℝ) (w h : Fin 7) (n : Fin 9) : ℝ := by
  classical
  exact ∑ u : Fin 4, ∑ v : Fin 4,
    let p := hogCellPixel w h u v
    if hogInBin (hogOrientation I p.1 p.2) n then hogMag I p.1 p.2 else 0

/-- Defining formula for `MeasureTheory.hogCellHist`. -/
theorem hogCellHist_def (I : Fin 28 → Fin 28 → ℝ) (w h : Fin 7) (n : Fin 9) :
    hogCellHist I w h n = by
      classical
      exact ∑ u : Fin 4, ∑ v : Fin 4,
        let p := hogCellPixel w h u v
        if hogInBin (hogOrientation I p.1 p.2) n then hogMag I p.1 p.2 else 0 :=
  rfl

/-- Nonnegativity of `MeasureTheory.hogCellHist`. -/
theorem hogCellHist_nonneg (I : Fin 28 → Fin 28 → ℝ) (w h : Fin 7) (n : Fin 9) :
    0 ≤ hogCellHist I w h n := by
  classical
  rw [hogCellHist_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  dsimp only
  split_ifs
  · exact hogMag_nonneg _ _ _
  · exact le_rfl

/-- Regularized `ℓ_2` block normalization denominator `sqrt (∑ H^2 + (10^-4)^2)` on the
`2 × 2` cell block `(m, s) ∈ Fin 6 × Fin 6` (`\label{EqDefBlockAsCell}`). -/
noncomputable def hogBlockNormDenominator (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) : ℝ :=
  Real.sqrt
    ((∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9,
      hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n ^ 2) + (1e-4 : ℝ) ^ 2)

/-- Defining formula for `MeasureTheory.hogBlockNormDenominator`. -/
theorem hogBlockNormDenominator_def (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) :
    hogBlockNormDenominator I m s =
      Real.sqrt
        ((∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9,
          hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n ^ 2) + (1e-4 : ℝ) ^ 2) :=
  rfl

/-- Strict positivity of `MeasureTheory.hogBlockNormDenominator` (ensured by `ε = 10^-4 > 0`). -/
theorem hogBlockNormDenominator_pos (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) :
    0 < hogBlockNormDenominator I m s := by
  rw [hogBlockNormDenominator_def, Real.sqrt_pos]
  have hsum : 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9,
      hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _
  linarith [show (0 : ℝ) < (1e-4 : ℝ) ^ 2 by norm_num]

/-- Normalized block cell histogram `\hat{H}^{(m,s)}_{m+a, s+b}` (`\label{EqDefBlockAsCell}`). -/
noncomputable def hogBlockNormHist (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) (a b : Fin 2)
    (n : Fin 9) : ℝ :=
  hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n /
    hogBlockNormDenominator I m s

/-- Defining formula for `MeasureTheory.hogBlockNormHist`. -/
theorem hogBlockNormHist_def (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) (a b : Fin 2)
    (n : Fin 9) :
    hogBlockNormHist I m s a b n =
      hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n /
        hogBlockNormDenominator I m s :=
  rfl

/-- Nonnegativity of `MeasureTheory.hogBlockNormHist`. -/
theorem hogBlockNormHist_nonneg (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) (a b : Fin 2)
    (n : Fin 9) :
    0 ≤ hogBlockNormHist I m s a b n := by
  rw [hogBlockNormHist_def]
  exact div_nonneg (hogCellHist_nonneg _ _ _ _) (hogBlockNormDenominator_pos _ _ _).le

/-- Each `2 × 2` normalized HOG block has squared Euclidean norm strictly less than `1`. -/
theorem hogBlockNormHist_sum_sq_lt_one (I : Fin 28 → Fin 28 → ℝ) (m s : Fin 6) :
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9, hogBlockNormHist I m s a b n ^ 2 < 1 := by
  let S : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9,
    hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_sq : hogBlockNormDenominator I m s ^ 2 = S + (1e-4 : ℝ) ^ 2 := by
    rw [hogBlockNormDenominator_def]
    exact Real.sq_sqrt (by linarith [show (0 : ℝ) < (1e-4 : ℝ) ^ 2 by norm_num])
  have hden_pos : 0 < hogBlockNormDenominator I m s ^ 2 := by
    rw [hden_sq]
    linarith [show (0 : ℝ) < (1e-4 : ℝ) ^ 2 by norm_num]
  calc
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9, hogBlockNormHist I m s a b n ^ 2
        = ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9,
            hogCellHist I ⟨m.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩ n ^ 2 /
              hogBlockNormDenominator I m s ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hogBlockNormHist_def, div_pow]
    _ = S / hogBlockNormDenominator I m s ^ 2 := by
          simp_rw [← Finset.sum_div]
          rfl
    _ < 1 := by
          rw [div_lt_one hden_pos, hden_sq]
          linarith [show (0 : ℝ) < (1e-4 : ℝ) ^ 2 by norm_num]

/-- Canonical index equivalence `((Fin 6 × Fin 6) × (Fin 2 × Fin 2)) × Fin 9 ≃ Fin 1296`
matching `36 * 4 * 9 = 1296` (`\label{EqIntHOGVectLength}`). -/
def hogFeatureEquiv : ((Fin 6 × Fin 6) × (Fin 2 × Fin 2)) × Fin 9 ≃ Fin 1296 :=
  ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv).prodCongr
    (Equiv.refl (Fin 9)) |>.trans finProdFinEquiv

/-- Full `1296`-dimensional HOG feature vector `\hat{x} ∈ ℝ^1296` (`\label{EqDefHOGPattern}`). -/
noncomputable def hogFeatureVector (I : Fin 28 → Fin 28 → ℝ) : Fin 1296 → ℝ :=
  fun k ↦
    let idx := hogFeatureEquiv.symm k
    hogBlockNormHist I idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 idx.2

/-- Defining formula for `MeasureTheory.hogFeatureVector`. -/
theorem hogFeatureVector_def (I : Fin 28 → Fin 28 → ℝ) (k : Fin 1296) :
    hogFeatureVector I k =
      let idx := hogFeatureEquiv.symm k
      hogBlockNormHist I idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 idx.2 :=
  rfl

/-- Componentwise nonnegativity of `MeasureTheory.hogFeatureVector`. -/
theorem hogFeatureVector_nonneg (I : Fin 28 → Fin 28 → ℝ) (k : Fin 1296) :
    0 ≤ hogFeatureVector I k := by
  rw [hogFeatureVector_def]
  exact hogBlockNormHist_nonneg _ _ _ _ _ _

/-- Squared Euclidean norm bound `∑ k, hogFeatureVector I k ^ 2 < 36`. -/
theorem hogFeatureVector_sum_sq_lt_36 (I : Fin 28 → Fin 28 → ℝ) :
    ∑ k : Fin 1296, hogFeatureVector I k ^ 2 < 36 := by
  have heq : ∑ k : Fin 1296, hogFeatureVector I k ^ 2 =
      ∑ ms : Fin 6 × Fin 6,
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9, hogBlockNormHist I ms.1 ms.2 a b n ^ 2 := by
    calc
      ∑ k : Fin 1296, hogFeatureVector I k ^ 2
          = ∑ idx : ((Fin 6 × Fin 6) × (Fin 2 × Fin 2)) × Fin 9,
              hogBlockNormHist I idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 idx.2 ^ 2 := by
            simp_rw [hogFeatureVector_def]
            exact Fintype.sum_equiv hogFeatureEquiv.symm _ _ fun _ ↦ rfl
      _ = ∑ bidx : (Fin 6 × Fin 6) × (Fin 2 × Fin 2), ∑ n : Fin 9,
            hogBlockNormHist I bidx.1.1 bidx.1.2 bidx.2.1 bidx.2.2 n ^ 2 :=
            Fintype.sum_prod_type _
      _ = ∑ ms : Fin 6 × Fin 6, ∑ ab : Fin 2 × Fin 2, ∑ n : Fin 9,
            hogBlockNormHist I ms.1 ms.2 ab.1 ab.2 n ^ 2 :=
            Fintype.sum_prod_type _
      _ = ∑ ms : Fin 6 × Fin 6, ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9,
            hogBlockNormHist I ms.1 ms.2 a b n ^ 2 := by
          refine Finset.sum_congr rfl fun ms _ ↦ Fintype.sum_prod_type _
  rw [heq]
  have hlt : ∑ ms : Fin 6 × Fin 6,
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ n : Fin 9, hogBlockNormHist I ms.1 ms.2 a b n ^ 2 <
      ∑ _ms : Fin 6 × Fin 6, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ms _ ↦
      hogBlockNormHist_sum_sq_lt_one I ms.1 ms.2
  simpa using hlt

/-- Empirical sample mean vector `\bar{x}` of `n` vectors in `ℝ^d`
(`\label{AppNumericalSimulation}`). -/
noncomputable def pcaSampleMean {n d : ℕ} (xs : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, xs i

/-- Defining formula for `MeasureTheory.pcaSampleMean`. -/
theorem pcaSampleMean_def {n d : ℕ} (xs : Fin n → Fin d → ℝ) :
    pcaSampleMean xs = (n : ℝ)⁻¹ • ∑ i : Fin n, xs i :=
  rfl

/-- Sample covariance matrix `C = (n - 1)⁻¹ ∑ (x_i - \bar{x})(x_i - \bar{x})ᵀ`
(`\label{EqCovarianceMatrix}`). -/
noncomputable def pcaCovarianceMatrix {n d : ℕ} (xs : Fin n → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ) - 1)⁻¹ •
    ∑ i : Fin n, Matrix.vecMulVec (xs i - pcaSampleMean xs) (xs i - pcaSampleMean xs)

/-- Defining formula for `MeasureTheory.pcaCovarianceMatrix`. -/
theorem pcaCovarianceMatrix_def {n d : ℕ} (xs : Fin n → Fin d → ℝ) :
    pcaCovarianceMatrix xs =
      ((n : ℝ) - 1)⁻¹ •
        ∑ i : Fin n, Matrix.vecMulVec (xs i - pcaSampleMean xs) (xs i - pcaSampleMean xs) :=
  rfl

/-- `pcaCovarianceMatrix xs` is Hermitian (symmetric). -/
theorem pcaCovarianceMatrix_isHermitian {n d : ℕ} (xs : Fin n → Fin d → ℝ) :
    (pcaCovarianceMatrix xs).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext j k
  simp [pcaCovarianceMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

/-- `pcaCovarianceMatrix xs` is positive semidefinite whenever `1 < n`. -/
theorem pcaCovarianceMatrix_posSemidef {n d : ℕ} (hn : 1 < n) (xs : Fin n → Fin d → ℝ) :
    (pcaCovarianceMatrix xs).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pcaCovarianceMatrix_isHermitian xs)
    fun v ↦ ?_
  rw [pcaCovarianceMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcoef : 0 ≤ ((n : ℝ) - 1)⁻¹ := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    exact inv_nonneg.mpr (by linarith)
  refine mul_nonneg hcoef ?_
  simp only [Matrix.sum_mulVec, dotProduct_sum, star_trivial]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let u := xs i - pcaSampleMean xs
  have hsq : v ⬝ᵥ (Matrix.vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) * (u ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsq]
  exact mul_self_nonneg _

/-- Top-two PCA projection matrix `W ∈ ℝ^{d × 2}` whose columns are the orthonormal eigenvectors
corresponding to the two largest eigenvalues of `pcaCovarianceMatrix xs`
(`\label{EqDefWPACsim}`). -/
noncomputable def pcaTopTwoMatrix {n d : ℕ} (xs : Fin n → Fin d → ℝ) (hd : 2 ≤ d) :
    Matrix (Fin d) (Fin 2) ℝ :=
  let hC := pcaCovarianceMatrix_isHermitian xs
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let idx : Fin 2 → Fin d := fun j ↦ e ⟨j.1, by rw [Fintype.card_fin]; omega⟩
  Matrix.of fun r j ↦ (hC.eigenvectorBasis (idx j)) r

/-- Defining formula for `MeasureTheory.pcaTopTwoMatrix`. -/
theorem pcaTopTwoMatrix_def {n d : ℕ} (xs : Fin n → Fin d → ℝ) (hd : 2 ≤ d) :
    pcaTopTwoMatrix xs hd =
      let hC := pcaCovarianceMatrix_isHermitian xs
      let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      let idx : Fin 2 → Fin d := fun j ↦ e ⟨j.1, by rw [Fintype.card_fin]; omega⟩
      Matrix.of fun r j ↦ (hC.eigenvectorBasis (idx j)) r :=
  rfl

/-- The columns of `pcaTopTwoMatrix xs hd` are orthonormal: `Wᵀ * W = 1`. -/
theorem pcaTopTwoMatrix_transpose_mul_self {n d : ℕ} (xs : Fin n → Fin d → ℝ) (hd : 2 ≤ d) :
    (pcaTopTwoMatrix xs hd)ᵀ * pcaTopTwoMatrix xs hd = 1 := by
  let hC := pcaCovarianceMatrix_isHermitian xs
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let idx : Fin 2 → Fin d := fun j ↦ e ⟨j.1, by rw [Fintype.card_fin]; omega⟩
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have he := e.injective hij
    rw [Fin.ext_iff] at he ⊢
    exact he
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      ∑ r : Fin d, (pcaTopTwoMatrix xs hd)ᵀ i r * pcaTopTwoMatrix xs hd r j =
        inner ℝ (hC.eigenvectorBasis (idx i)) (hC.eigenvectorBasis (idx j)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, pcaTopTwoMatrix_def]
    simp only [Matrix.of_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  rw [hinner, orthonormal_iff_ite.mp hC.eigenvectorBasis.orthonormal (idx i) (idx j)]
  simp [hidx_inj.eq_iff]

/-- Each column `j : Fin 2` of `pcaTopTwoMatrix xs hd` is an eigenvector of `pcaCovarianceMatrix xs`
with eigenvalue equal to the `j`-th largest eigenvalue (`eigenvalues₀`), which dominates all lower
eigenvalues and is nonnegative for `1 < n`. -/
theorem pcaTopTwoMatrix_eigenproperty {n d : ℕ} (xs : Fin n → Fin d → ℝ) (hd : 2 ≤ d)
    (j : Fin 2) :
    let hC := pcaCovarianceMatrix_isHermitian xs
    let k : Fin (Fintype.card (Fin d)) := ⟨j.1, by rw [Fintype.card_fin]; omega⟩
    pcaCovarianceMatrix xs *ᵥ (fun r ↦ pcaTopTwoMatrix xs hd r j) =
      hC.eigenvalues₀ k • (fun r ↦ pcaTopTwoMatrix xs hd r j) ∧
      (∀ m : Fin (Fintype.card (Fin d)), k ≤ m → hC.eigenvalues₀ m ≤ hC.eigenvalues₀ k) ∧
      (1 < n → 0 ≤ hC.eigenvalues₀ k) := by
  intro hC k
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hcol : (fun r ↦ pcaTopTwoMatrix xs hd r j) = ⇑(hC.eigenvectorBasis (e k)) := by
    ext r
    rw [pcaTopTwoMatrix_def]
    rfl
  have heig : hC.eigenvalues (e k) = hC.eigenvalues₀ k := by
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  refine ⟨?_, fun m hm ↦ hC.eigenvalues₀_antitone hm, fun hn ↦ ?_⟩
  · rw [hcol, ← heig]
    exact hC.mulVec_eigenvectorBasis (e k)
  · rw [← heig]
    exact (pcaCovarianceMatrix_posSemidef hn xs).eigenvalues_nonneg (e k)

/-- Linear PCA projection `x ↦ Wᵀ *ᵥ x` from `ℝ^d` to `ℝ^2` (`\label{EqDefRlToR2}`). -/
def pcaProject {d : ℕ} (W : Matrix (Fin d) (Fin 2) ℝ) (x : Fin d → ℝ) : Fin 2 → ℝ :=
  Wᵀ *ᵥ x

/-- Defining formula for `MeasureTheory.pcaProject`. -/
theorem pcaProject_def {d : ℕ} (W : Matrix (Fin d) (Fin 2) ℝ) (x : Fin d → ℝ) :
    pcaProject W x = Wᵀ *ᵥ x :=
  rfl

/-- Continuity of `MeasureTheory.pcaProject`. -/
theorem continuous_pcaProject {d : ℕ} (W : Matrix (Fin d) (Fin 2) ℝ) :
    Continuous (pcaProject W) := by
  rw [funext (pcaProject_def W)]
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Binary MNIST classifier `f(θ, x) : Fin 2` (with `0` representing digit `6` and `1`
representing digit `7`), matching `(x W) θ > 0` vs `< 0` (`\label{sec:subSimExample}`). -/
noncomputable def mnistClassifier (W : Matrix (Fin 1296) (Fin 2) ℝ) (θ : Fin 2 → ℝ)
    (x : Fin 1296 → ℝ) : Fin 2 :=
  if 0 < dotProduct (pcaProject W x) θ then 0 else 1

/-- Defining formula for `MeasureTheory.mnistClassifier`. -/
theorem mnistClassifier_def (W : Matrix (Fin 1296) (Fin 2) ℝ) (θ : Fin 2 → ℝ)
    (x : Fin 1296 → ℝ) :
    mnistClassifier W θ x = if 0 < dotProduct (pcaProject W x) θ then 0 else 1 :=
  rfl

/-- Measurability of `θ ↦ mnistClassifier W θ x` for every projection matrix `W` and pattern `x`. -/
theorem measurable_mnistClassifier (W : Matrix (Fin 1296) (Fin 2) ℝ) (x : Fin 1296 → ℝ) :
    Measurable fun θ ↦ mnistClassifier W θ x := by
  have hcont : Continuous fun θ : Fin 2 → ℝ ↦ dotProduct (pcaProject W x) θ := by
    simp only [dotProduct]
    fun_prop
  rw [funext fun θ ↦ mnistClassifier_def W θ x]
  exact measurable_const.ite (measurableSet_lt measurable_const hcont.measurable) measurable_const

private lemma uniformMeasure_singleton_eq_zero (a b c : ℝ) :
    TauCeti.Probability.uniformMeasure a b {c} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : {c} ∩ Set.Ioc a b ⊆ {c} := Set.inter_subset_left
  have hvol : volume ({c} ∩ Set.Ioc a b) = 0 := measure_mono_null hsub Real.volume_singleton
  rw [hvol, mul_zero]

/-- Whenever `pcaProject W x ≠ 0`, the unspecified decision boundary
`{θ : Fin 2 → ℝ | dotProduct (pcaProject W x) θ = 0}` has `mnistModelRefMeasure`-measure `0`. -/
theorem mnistClassifier_hyperplane_measure_zero (W : Matrix (Fin 1296) (Fin 2) ℝ)
    {x : Fin 1296 → ℝ} (hx : pcaProject W x ≠ 0) :
    mnistModelRefMeasure {θ : Fin 2 → ℝ | dotProduct (pcaProject W x) θ = 0} = 0 := by
  set v : Fin 2 → ℝ := pcaProject W x
  let u : Measure ℝ := TauCeti.Probability.uniformMeasure (-50) 50
  have _ : IsProbabilityMeasure u :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : SFinite u := inferInstance
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving e mnistModelRefMeasure (u.prod u) :=
    measurePreserving_piFinTwo fun _ ↦ u
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | v 0 * p.1 + v 1 * p.2 = 0}
  have hT_meas : MeasurableSet T :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ v 0 * p.1 + v 1 * p.2).measurable
      (measurableSet_singleton 0)
  have hpre : e ⁻¹' T = {θ : Fin 2 → ℝ | dotProduct v θ = 0} := by
    ext θ
    simp [T, e, dotProduct, Fin.sum_univ_two]
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet]
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext i
    fin_cases i <;> simp [hboth.1, hboth.2]
  rcases hv_or with hv0 | hv1
  · rw [Measure.prod_apply_symm hT_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    refine ae_of_all u fun y ↦ ?_
    have hset : (fun a : ℝ ↦ (a, y)) ⁻¹' T = {-(v 1 * y) / v 0} := by
      ext a
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h
      · field_simp [hv0]; linarith
      · rw [h]; field_simp [hv0]; ring
    dsimp only
    rw [hset]
    exact uniformMeasure_singleton_eq_zero (-50) 50 _
  · rw [Measure.prod_apply hT_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    refine ae_of_all u fun a ↦ ?_
    have hset : Prod.mk a ⁻¹' T = {-(v 0 * a) / v 1} := by
      ext y
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h
      · field_simp [hv1]; linarith
      · rw [h]; field_simp [hv1]; ring
    dsimp only
    rw [hset]
    exact uniformMeasure_singleton_eq_zero (-50) 50 _

/-- Zero-one point loss `ℓ(y₁, y₂) = 𝟙{y₁ ≠ y₂}` (`\label{EqEll}`). -/
def zeroOneLoss {Y : Type*} [DecidableEq Y] (y₁ y₂ : Y) : ℝ :=
  if y₁ = y₂ then 0 else 1

/-- Defining formula for `MeasureTheory.zeroOneLoss`. -/
theorem zeroOneLoss_def {Y : Type*} [DecidableEq Y] (y₁ y₂ : Y) :
    zeroOneLoss y₁ y₂ = if y₁ = y₂ then 0 else 1 :=
  rfl

/-- Nonnegativity of `MeasureTheory.zeroOneLoss`. -/
theorem zeroOneLoss_nonneg {Y : Type*} [DecidableEq Y] (y₁ y₂ : Y) : 0 ≤ zeroOneLoss y₁ y₂ := by
  rw [zeroOneLoss_def]
  split_ifs <;> norm_num

/-- Upper bound `zeroOneLoss y₁ y₂ ≤ 1`. -/
theorem zeroOneLoss_le_one {Y : Type*} [DecidableEq Y] (y₁ y₂ : Y) : zeroOneLoss y₁ y₂ ≤ 1 := by
  rw [zeroOneLoss_def]
  split_ifs <;> norm_num

/-- Diagonal vanishing `zeroOneLoss y y = 0`. -/
@[simp]
theorem zeroOneLoss_self {Y : Type*} [DecidableEq Y] (y : Y) : zeroOneLoss y y = 0 := by
  rw [zeroOneLoss_def]
  simp

/-- Empirical risk function for the MNIST binary classification setup in Section VII.C. -/
noncomputable def mnistEmpiricalRisk {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  empiricalRiskFn (mnistClassifier W) zeroOneLoss z θ

/-- Defining formula for `MeasureTheory.mnistEmpiricalRisk`. -/
theorem mnistEmpiricalRisk_def {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) (θ : Fin 2 → ℝ) :
    mnistEmpiricalRisk W z θ = empiricalRiskFn (mnistClassifier W) zeroOneLoss z θ :=
  rfl

/-- Measurability of `MeasureTheory.mnistEmpiricalRisk`. -/
theorem measurable_mnistEmpiricalRisk {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) :
    Measurable (mnistEmpiricalRisk W z) := by
  rw [funext (mnistEmpiricalRisk_def W z)]
  refine measurable_empiricalRiskFn (fun x y ↦ ?_) z
  exact (measurable_of_countable (fun c : Fin 2 ↦ zeroOneLoss c y)).comp
    (measurable_mnistClassifier W x)

/-- Nonnegativity of `MeasureTheory.mnistEmpiricalRisk`. -/
theorem mnistEmpiricalRisk_nonneg {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) (θ : Fin 2 → ℝ) :
    0 ≤ mnistEmpiricalRisk W z θ := by
  rw [mnistEmpiricalRisk_def]
  exact empiricalRiskFn_nonneg zeroOneLoss_nonneg z θ

/-- Upper bound `mnistEmpiricalRisk W z θ ≤ 1`. -/
theorem mnistEmpiricalRisk_le_one {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) (θ : Fin 2 → ℝ) :
    mnistEmpiricalRisk W z θ ≤ 1 := by
  rw [mnistEmpiricalRisk_def, empiricalRiskFn_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ i : Fin n, zeroOneLoss (mnistClassifier W θ (z i).1) (z i).2 ≤ (n : ℝ) := by
      calc
        ∑ i : Fin n, zeroOneLoss (mnistClassifier W θ (z i).1) (z i).2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ zeroOneLoss_le_one _ _
        _ = (n : ℝ) := by simp
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (mnistClassifier W θ (z i).1) (z i).2
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- Integrability of `mnistEmpiricalRisk W z` with respect to `mnistModelRefMeasure`. -/
theorem integrable_mnistEmpiricalRisk {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) :
    Integrable (mnistEmpiricalRisk W z) mnistModelRefMeasure := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_mnistEmpiricalRisk W z).aestronglyMeasurable ?_
  refine ae_of_all _ fun θ ↦ ?_
  rw [Real.norm_of_nonneg (mnistEmpiricalRisk_nonneg W z θ)]
  exact mnistEmpiricalRisk_le_one W z θ

/-- Existence, unique Type-I optimality, support `[-50, 50]^2`, and finite KL divergences for the
MNIST Type-I ERM-RER posterior `type1GibbsOf mnistModelRefMeasure (mnistEmpiricalRisk W z) lam`
for every `lam > 0`. -/
theorem mnistType1_wellPosed {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) {lam : ℝ} (hlam : 0 < lam) :
    let P1 := type1GibbsOf mnistModelRefMeasure (mnistEmpiricalRisk W z) lam
    IsType1Minimizer mnistModelRefMeasure (mnistEmpiricalRisk W z) lam P1 ∧
      P1.support = (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-50) 50) ∧
      InformationTheory.klDiv P1 mnistModelRefMeasure ≠ ⊤ ∧
      InformationTheory.klDiv mnistModelRefMeasure P1 ≠ ⊤ := by
  intro P1
  have hLm : AEMeasurable (mnistEmpiricalRisk W z) mnistModelRefMeasure :=
    (measurable_mnistEmpiricalRisk W z).aemeasurable
  have hL0 : 0 ≤ᵐ[mnistModelRefMeasure] mnistEmpiricalRisk W z :=
    ae_of_all _ (mnistEmpiricalRisk_nonneg W z)
  have hLQ := integrable_mnistEmpiricalRisk W z
  refine ⟨(isType1Minimizer_iff_eq_type1GibbsOf hLm hL0 hlam).mpr rfl, ?_,
    klDiv_type1GibbsOf_ne_top hLm hL0 hlam,
    klDiv_Q_type1GibbsOf_ne_top_of_integrable hLm hL0 hLQ hlam⟩
  rw [support_type1GibbsOf_eq hLm hL0 hlam, mnistModelRefMeasure_support]

/-- Upper bound `lambdaStar mnistModelRefMeasure (mnistEmpiricalRisk W z) ≤ 2` on the Type-II
threshold regularization parameter for MNIST. -/
theorem mnistLambdaStar_le_two {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) :
    lambdaStar mnistModelRefMeasure (mnistEmpiricalRisk W z) ≤ 2 := by
  have hLm : AEMeasurable (mnistEmpiricalRisk W z) mnistModelRefMeasure :=
    (measurable_mnistEmpiricalRisk W z).aemeasurable
  have hpos : ∀ᵐ θ ∂mnistModelRefMeasure, 0 < (1 : ℝ) + mnistEmpiricalRisk W z θ :=
    ae_of_all _ fun θ ↦ by linarith [mnistEmpiricalRisk_nonneg W z θ]
  have hint : Integrable (fun θ ↦ ((1 : ℝ) + mnistEmpiricalRisk W z θ)⁻¹) mnistModelRefMeasure := by
    refine (integrable_const (1 : ℝ)).mono'
      ((aemeasurable_const.add hLm).inv.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
    have h0 := mnistEmpiricalRisk_nonneg W z θ
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hmem : normFunInv mnistModelRefMeasure (mnistEmpiricalRisk W z) 1 ∈
      type2LambdaSet mnistModelRefMeasure (mnistEmpiricalRisk W z) :=
    normFunInv_mem_type2LambdaSet hLm hpos hint
  have hle_int :
      (1 / 2 : ℝ) ≤ ∫ θ, ((1 : ℝ) + mnistEmpiricalRisk W z θ)⁻¹ ∂mnistModelRefMeasure := by
    have hconst : ∫ _ : Fin 2 → ℝ, (1 / 2 : ℝ) ∂mnistModelRefMeasure = 1 / 2 := by simp
    rw [← hconst]
    refine integral_mono_ae (integrable_const _) hint (ae_of_all _ fun θ ↦ ?_)
    have h0 := mnistEmpiricalRisk_nonneg W z θ
    have h1 := mnistEmpiricalRisk_le_one W z θ
    rw [one_div]
    exact inv_anti₀ (by linarith) (by linarith)
  have hinv_le : normFunInv mnistModelRefMeasure (mnistEmpiricalRisk W z) 1 ≤ 2 := by
    rw [normFunInv_def]
    calc
      (∫ θ, ((1 : ℝ) + mnistEmpiricalRisk W z θ)⁻¹ ∂mnistModelRefMeasure)⁻¹
          ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hle_int
      _ = 2 := by norm_num
  have hstar_le : lambdaStar mnistModelRefMeasure (mnistEmpiricalRisk W z) ≤
      normFunInv mnistModelRefMeasure (mnistEmpiricalRisk W z) 1 :=
    csInf_le (bddBelow_type2LambdaSet _ _) hmem
  exact hstar_le.trans hinv_le

/-- Existence, unique ancillary Type-II optimality over `circleSet`, support `[-50, 50]^2`, and
finite forward/reverse KL divergences for the MNIST Type-II posterior for every
`lam > lambdaStar mnistModelRefMeasure (mnistEmpiricalRisk W z)`. -/
theorem mnistType2_isType2CircleMinimizer {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) {lam : ℝ}
    (hlam : lambdaStar mnistModelRefMeasure (mnistEmpiricalRisk W z) < lam) :
    let P2 := type2Optimal mnistModelRefMeasure (mnistEmpiricalRisk W z) lam
    IsType2CircleMinimizer mnistModelRefMeasure (mnistEmpiricalRisk W z) lam P2 ∧
      P2.support = (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-50) 50) ∧
      InformationTheory.klDiv P2 mnistModelRefMeasure ≠ ⊤ ∧
      InformationTheory.klDiv mnistModelRefMeasure P2 ≠ ⊤ := by
  intro P2
  have hLm : AEMeasurable (mnistEmpiricalRisk W z) mnistModelRefMeasure :=
    (measurable_mnistEmpiricalRisk W z).aemeasurable
  have hL0 : 0 ≤ᵐ[mnistModelRefMeasure] mnistEmpiricalRisk W z :=
    ae_of_all _ (mnistEmpiricalRisk_nonneg W z)
  have hmem := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  refine ⟨isType2CircleMinimizer_type2Optimal hL0 hmem, ?_,
    klDiv_type2Optimal_Q_ne_top hLm hL0 hlam, ?_⟩
  · rw [support_type2Optimal_eq hmem, mnistModelRefMeasure_support]
  · exact klDiv_Q_type2Measure_ne_top_of_integrable (isType2Param_normFun hmem)
      (integrable_mnistEmpiricalRisk W z)

/-- Global Type-II ERM-RER optimality over `triangleDownSet mnistModelRefMeasure` for every
feasible `lam ≥ 1` (in particular every `lam > 2` by `mnistLambdaStar_le_two`). -/
theorem mnistType2_isType2Minimizer {n : ℕ} (W : Matrix (Fin 1296) (Fin 2) ℝ)
    (z : Fin n → (Fin 1296 → ℝ) × Fin 2) {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet mnistModelRefMeasure (mnistEmpiricalRisk W z))
    (hle : 1 ≤ lam) :
    IsType2Minimizer mnistModelRefMeasure (mnistEmpiricalRisk W z) lam
      (type2Optimal mnistModelRefMeasure (mnistEmpiricalRisk W z) lam) := by
  have _ : IsProbabilityMeasure
      (type2Optimal mnistModelRefMeasure (mnistEmpiricalRisk W z) lam) :=
    isProbabilityMeasure_type2Optimal hlam
  have hR_le : expectedEmpiricalRisk (mnistEmpiricalRisk W z)
      (type2Optimal mnistModelRefMeasure (mnistEmpiricalRisk W z) lam) ≤ 1 := by
    rw [expectedEmpiricalRisk_def]
    calc
      ∫ θ, mnistEmpiricalRisk W z θ ∂type2Optimal mnistModelRefMeasure (mnistEmpiricalRisk W z) lam
          ≤ ∫ _, (1 : ℝ) ∂type2Optimal mnistModelRefMeasure (mnistEmpiricalRisk W z) lam :=
        integral_mono_ae (integrable_type2Optimal hlam) (integrable_const 1)
          (ae_of_all _ (mnistEmpiricalRisk_le_one W z))
      _ = 1 := by simp
  have hK_nn : 0 ≤ normFun mnistModelRefMeasure (mnistEmpiricalRisk W z) lam := by
    have hEq := expectedEmpiricalRisk_type2Optimal hlam
    linarith
  exact isType2Minimizer_type2Optimal (measurable_mnistEmpiricalRisk W z)
    (mnistEmpiricalRisk_nonneg W z) hlam fun θ ↦
      add_nonneg hK_nn (mnistEmpiricalRisk_nonneg W z θ)

end MnistHogPca

end Papers.arxiv_2410_02833
