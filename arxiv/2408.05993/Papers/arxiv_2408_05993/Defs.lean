module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, "Auto-Calibration Tests
   for Discrete Finite Regression Functions", arXiv:2408.05993 (v1),
   https://arxiv.org/abs/2408.05993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile

/-!
# Definitions and Test Statistics for Discrete Finite Auto-Calibration

Core definitions for Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression
Functions* (`arXiv:2408.05993v1`), covering:
1. Auto-calibration of a measurable regression function `π : 𝒳 → ℝ` for `(Y, X)` (Section 1).
2. Discrete finite level events, level probabilities `p_k`, cumulative probabilities `α_{k-1}`,
   conditional expectations, and conditional variances `τ_k^2` (Section 2).
3. Population and empirical partition scores `S^{(k)}`, `S_n^{(k)}`, vector `𝐒_n`, and diagonal
   covariance matrix `diag(p_1 τ_1^2, …, p_K τ_K^2)` (Section 2, Test 1).
4. Aggregated random-walk statistics `T^{(k)}`, `T_n^{(k)}`, mirrored statistics `T̃^{(k)}`,
   `T̃_n^{(k)}`, lower-triangular summation matrix, and random-walk covariance matrix
   (Section 2, Test 2).
5. Concentration–Lorenz curve difference `U(α)`, level differences `U^{(k)}`, empirical
   counterparts `U_n^{(k)}`, unscaled area between the curves `ABC°`, empirical integrated random
   walk `ABĈ_n°`, weighted `L²`-norm statistic `V_n^2`, unweighted `Ṽ_n^2`, and standardized `χ²`
   statistic (Section 3, Test 3).

## Main declarations
- `Papers.arxiv_2408_05993.IsAutoCalibrated`
- `Papers.arxiv_2408_05993.levelEvent`, `Papers.arxiv_2408_05993.levelProb`,
  `Papers.arxiv_2408_05993.cumProb`
- `Papers.arxiv_2408_05993.condExpEvent`, `Papers.arxiv_2408_05993.condVarEvent`
- `Papers.arxiv_2408_05993.popScore`, `Papers.arxiv_2408_05993.empScore`,
  `Papers.arxiv_2408_05993.empScoreVec`, `Papers.arxiv_2408_05993.scoreCovMatrix`
- `Papers.arxiv_2408_05993.popAggScore`, `Papers.arxiv_2408_05993.empAggScore`,
  `Papers.arxiv_2408_05993.empAggScoreVec`, `Papers.arxiv_2408_05993.cumSumMatrix`,
  `Papers.arxiv_2408_05993.aggCovMatrix`, `Papers.arxiv_2408_05993.popMirrorScore`,
  `Papers.arxiv_2408_05993.empMirrorScore`, `Papers.arxiv_2408_05993.empMirrorScoreVec`,
  `Papers.arxiv_2408_05993.mirrorSumMatrix`, `Papers.arxiv_2408_05993.mirrorCovMatrix`,
  `Papers.arxiv_2408_05993.empLevelMean`
- `Papers.arxiv_2408_05993.cclcDiff`, `Papers.arxiv_2408_05993.cclcLevelDiff`,
  `Papers.arxiv_2408_05993.empCclcLevelDiff`
- `Papers.arxiv_2408_05993.unscaledABC`, `Papers.arxiv_2408_05993.empUnscaledABC`,
  `Papers.arxiv_2408_05993.weightedScoreSqSum`, `Papers.arxiv_2408_05993.unweightedScoreSqSum`,
  `Papers.arxiv_2408_05993.chiSqTestStat`

## Source correspondence
- `Manuscript.tex` (`arXiv:2408.05993v1`), Sections 1–3, lines
  180–446, and Supplementary Example, lines 624–636 and 732–785.

## Formalization Notes
- In `Manuscript.tex` (line 407), the displayed integral identity for `ABC°` writes
  `∑_{k=1}^{K-1} p_{k+1} T^{(k)}` instead of `∑_{k=1}^{K} p_k T^{(k)}`; in `Manuscript.tex`
  (line 635), the lift-plot numerator sum writes `∑_{i=1}^k` instead of `∑_{i=1}^n`; see
  `README.md#formalization-notes`, `CurveArea.lean`, and `GammaExample.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05993

@[expose] public section

section AutoCalibratedDef

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- A measurable regression function `π : 𝒳 → ℝ` is **auto-calibrated** for `(Y, X)` under `P`
if `π(X) = 𝔼[Y | σ(π(X))]` `P`-almost surely (`Manuscript.tex`, Definition 1.1). -/
def IsAutoCalibrated (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) : Prop :=
  (fun ω ↦ π (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap (π ∘ X) inferInstance]

theorem isAutoCalibrated_def (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) :
    IsAutoCalibrated P Y X π =
      ((fun ω ↦ π (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap (π ∘ X) inferInstance]) := rfl

end AutoCalibratedDef

section LevelSets

variable {Ω 𝒳 : Type*}

/-- The level event `{ω | π (X ω) = c}` on which the regression score equals `c`. -/
def levelEvent (X : Ω → 𝒳) (π : 𝒳 → ℝ) (c : ℝ) : Set Ω :=
  {ω | π (X ω) = c}

@[simp]
theorem mem_levelEvent {X : Ω → 𝒳} {π : 𝒳 → ℝ} {c : ℝ} {ω : Ω} :
    ω ∈ levelEvent X π c ↔ π (X ω) = c := Iff.rfl

theorem measurableSet_levelEvent [MeasurableSpace Ω] [MeasurableSpace 𝒳] {X : Ω → 𝒳}
    {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X) (c : ℝ) :
    MeasurableSet (levelEvent X π c) :=
  (hπ.comp hX) (measurableSet_singleton c)

/-- The sub-level event `{ω | π (X ω) ≤ c}` used in cumulative and Lorenz/concentration
differences. -/
def subLevelEvent (X : Ω → 𝒳) (π : 𝒳 → ℝ) (c : ℝ) : Set Ω :=
  {ω | π (X ω) ≤ c}

@[simp]
theorem mem_subLevelEvent {X : Ω → 𝒳} {π : 𝒳 → ℝ} {c : ℝ} {ω : Ω} :
    ω ∈ subLevelEvent X π c ↔ π (X ω) ≤ c := Iff.rfl

theorem measurableSet_subLevelEvent [MeasurableSpace Ω] [MeasurableSpace 𝒳] {X : Ω → 𝒳}
    {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X) (c : ℝ) :
    MeasurableSet (subLevelEvent X π c) :=
  (hπ.comp hX) measurableSet_Iic

/-- The super-level event `{ω | c ≤ π (X ω)}` used in mirrored random-walk statistics. -/
def superLevelEvent (X : Ω → 𝒳) (π : 𝒳 → ℝ) (c : ℝ) : Set Ω :=
  {ω | c ≤ π (X ω)}

@[simp]
theorem mem_superLevelEvent {X : Ω → 𝒳} {π : 𝒳 → ℝ} {c : ℝ} {ω : Ω} :
    ω ∈ superLevelEvent X π c ↔ c ≤ π (X ω) := Iff.rfl

theorem measurableSet_superLevelEvent [MeasurableSpace Ω] [MeasurableSpace 𝒳] {X : Ω → 𝒳}
    {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X) (c : ℝ) :
    MeasurableSet (superLevelEvent X π c) :=
  (hπ.comp hX) measurableSet_Ici

end LevelSets

section PartitionAndMoments

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- The level probability `p_k = ℙ[π(X) = π_k]` (`Manuscript.tex`, eq. (2.1)). -/
noncomputable def levelProb {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  P.real (levelEvent X π (levels k))

theorem levelProb_def {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    levelProb P X π levels k = P.real (levelEvent X π (levels k)) := rfl

theorem levelProb_nonneg {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : 0 ≤ levelProb P X π levels k :=
  measureReal_nonneg

/-- The cumulative probability `α_{k-1} = ∑_{j < k} p_j` (with `α_0 = 0` at `k = 0`). -/
noncomputable def cumProb {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < k), levelProb P X π levels j

theorem cumProb_def {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    cumProb P X π levels k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < k), levelProb P X π levels j := rfl

@[simp]
theorem cumProb_zero {K : ℕ} [NeZero K] (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) : cumProb P X π levels 0 = 0 := by
  simp [cumProb]

/-- Elementary conditional expectation `𝔼[Y | A] = (ℙ.real A)⁻¹ * ∫ ω in A, Y ω ∂ℙ`. -/
noncomputable def condExpEvent (P : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) : ℝ :=
  (P.real A)⁻¹ * ∫ ω in A, Y ω ∂P

theorem condExpEvent_def (P : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) :
    condExpEvent P Y A = (P.real A)⁻¹ * ∫ ω in A, Y ω ∂P := rfl

/-- Elementary conditional variance
`Var(Y | A) = (ℙ.real A)⁻¹ * ∫ ω in A, (Y ω - 𝔼[Y | A])^2 ∂ℙ`. -/
noncomputable def condVarEvent (P : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) : ℝ :=
  (P.real A)⁻¹ * ∫ ω in A, (Y ω - condExpEvent P Y A) ^ 2 ∂P

theorem condVarEvent_def (P : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) :
    condVarEvent P Y A = (P.real A)⁻¹ * ∫ ω in A, (Y ω - condExpEvent P Y A) ^ 2 ∂P := rfl

theorem condVarEvent_nonneg (P : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) :
    0 ≤ condVarEvent P Y A :=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _))

/-- Conditional variance `τ_k^2 = Var(Y | π(X) = π_k)` (`Manuscript.tex`, Proposition 2.1). -/
noncomputable def condVarLevel {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  condVarEvent P Y (levelEvent X π (levels k))

theorem condVarLevel_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    condVarLevel P Y X π levels k = condVarEvent P Y (levelEvent X π (levels k)) := rfl

theorem condVarLevel_nonneg {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : 0 ≤ condVarLevel P Y X π levels k :=
  condVarEvent_nonneg P Y (levelEvent X π (levels k))

end PartitionAndMoments

section PointwiseScores

variable {Ω 𝒳 : Type*}

/-- Single-observation partition score `(Y - π(X)) 𝟏_{π(X) = c}` at level `c`. -/
noncomputable def singleScore (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (c : ℝ) (ω : Ω) : ℝ :=
  (levelEvent X π c).indicator (fun ω' ↦ Y ω' - π (X ω')) ω

theorem singleScore_def (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (c : ℝ) (ω : Ω) :
    singleScore Y X π c ω = (levelEvent X π c).indicator (fun ω' ↦ Y ω' - π (X ω')) ω := rfl

/-- Single-observation score vector `W = ((Y - π(X)) 𝟏_{π(X) = π_k})_{k=1}^K` in
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def singleScoreVec {K : ℕ} (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ singleScore Y X π (levels k) ω)

@[simp]
theorem singleScoreVec_apply {K : ℕ} (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (ω : Ω) (k : Fin K) :
    singleScoreVec Y X π levels ω k = singleScore Y X π (levels k) ω := rfl

/-- Empirical partition score `S_n^{(k)} = n⁻¹ ∑_{i < n} (Y_i - π(X_i)) 𝟏_{π(X_i) = π_k}`
(`Manuscript.tex`, Section 2). -/
noncomputable def empScore {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleScore (Y_seq i) (X_seq i) π (levels k) ω

theorem empScore_def {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) :
    empScore Y_seq X_seq π levels k n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleScore (Y_seq i) (X_seq i) π (levels k) ω := rfl

/-- Empirical partition score vector `𝐒_n = (S_n^{(1)}, …, S_n^{(K)})^⊤` in
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def empScoreVec {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ empScore Y_seq X_seq π levels k n ω)

@[simp]
theorem empScoreVec_apply {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (n : ℕ) (ω : Ω) (k : Fin K) :
    empScoreVec Y_seq X_seq π levels n ω k = empScore Y_seq X_seq π levels k n ω := rfl

/-- Empirical aggregated score `T_n^{(k)} = n⁻¹ ∑_{i < n} (Y_i - π(X_i)) 𝟏_{π(X_i) ≤ π_k}`
(`Manuscript.tex`, Section 2). -/
noncomputable def empAggScore {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (subLevelEvent (X_seq i) π (levels k)).indicator (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω

theorem empAggScore_def {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) :
    empAggScore Y_seq X_seq π levels k n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (subLevelEvent (X_seq i) π (levels k)).indicator
          (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω := rfl

/-- Empirical aggregated score vector `𝐓_n = (T_n^{(1)}, …, T_n^{(K)})^⊤` in
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def empAggScoreVec {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ empAggScore Y_seq X_seq π levels k n ω)

@[simp]
theorem empAggScoreVec_apply {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (n : ℕ) (ω : Ω) (k : Fin K) :
    empAggScoreVec Y_seq X_seq π levels n ω k = empAggScore Y_seq X_seq π levels k n ω := rfl

/-- Lower-triangular summation matrix `L_{k, j} = 1` for `j ≤ k` and `0` otherwise. -/
def cumSumMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦ if j ≤ k then 1 else 0

@[simp]
theorem cumSumMatrix_apply (K : ℕ) (k j : Fin K) :
    cumSumMatrix K k j = if j ≤ k then 1 else 0 := rfl

/-- Mirrored empirical score `T̃_n^{(k)} = n⁻¹ ∑_{i < n} (Y_i - π(X_i)) 𝟏_{π(X_i) ≥ π_k}`
(`Manuscript.tex`, Supplementary Example). -/
noncomputable def empMirrorScore {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (superLevelEvent (X_seq i) π (levels k)).indicator (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω

theorem empMirrorScore_def {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) :
    empMirrorScore Y_seq X_seq π levels k n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (superLevelEvent (X_seq i) π (levels k)).indicator
          (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω := rfl

/-- Mirrored empirical score vector `T̃_n = (T̃_n^{(1)}, …, T̃_n^{(K)})^⊤` in
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def empMirrorScoreVec {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k ↦ empMirrorScore Y_seq X_seq π levels k n ω)

@[simp]
theorem empMirrorScoreVec_apply {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (n : ℕ) (ω : Ω) (k : Fin K) :
    empMirrorScoreVec Y_seq X_seq π levels n ω k = empMirrorScore Y_seq X_seq π levels k n ω := rfl

/-- Upper-triangular mirrored summation matrix `U_{k, j} = 1` for `k ≤ j` and `0` otherwise. -/
def mirrorSumMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦ if k ≤ j then 1 else 0

@[simp]
theorem mirrorSumMatrix_apply (K : ℕ) (k j : Fin K) :
    mirrorSumMatrix K k j = if k ≤ j then 1 else 0 := rfl

/-- Empirical level count `∑_{i < n} 𝟏_{π(X_i) = π_k}`. -/
noncomputable def empLevelCount {K : ℕ} (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (levelEvent (X_seq i) π (levels k)).indicator (fun _ ↦ (1 : ℝ)) ω

theorem empLevelCount_def {K : ℕ} (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) :
    empLevelCount X_seq π levels k n ω =
      ∑ i ∈ Finset.range n,
        (levelEvent (X_seq i) π (levels k)).indicator (fun _ ↦ (1 : ℝ)) ω := rfl

/-- Empirical level mean `ȳ_k = (∑_{i < n} 𝟏_{π(X_i) = π_k})⁻¹ ∑_{i < n} Y_i 𝟏_{π(X_i) = π_k}`
(`Manuscript.tex`, Supplementary Example, eq. for `ȳ_k`). -/
noncomputable def empLevelMean {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  (empLevelCount X_seq π levels k n ω)⁻¹ *
    ∑ i ∈ Finset.range n, (levelEvent (X_seq i) π (levels k)).indicator (Y_seq i) ω

theorem empLevelMean_def {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) :
    empLevelMean Y_seq X_seq π levels k n ω =
      (empLevelCount X_seq π levels k n ω)⁻¹ *
        ∑ i ∈ Finset.range n, (levelEvent (X_seq i) π (levels k)).indicator (Y_seq i) ω := rfl

/-- Sample mean `n⁻¹ ∑_{i < n} f_i(ω)`. -/
noncomputable def sampleMean (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i ω

theorem sampleMean_def (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean f n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i ω := rfl

/-- Empirical CC–LC level difference `U_n^{(k)}` normalized by empirical means `ȳ` and `π̄`
(`Manuscript.tex`, Section 3). -/
noncomputable def empCclcLevelDiff {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (subLevelEvent (X_seq i) π (levels k)).indicator
      (fun ω' ↦ Y_seq i ω' / sampleMean Y_seq n ω' -
        π (X_seq i ω') / sampleMean (fun j ω'' ↦ π (X_seq j ω'')) n ω') ω

theorem empCclcLevelDiff_def {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω) :
    empCclcLevelDiff Y_seq X_seq π levels k n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (subLevelEvent (X_seq i) π (levels k)).indicator
          (fun ω' ↦ Y_seq i ω' / sampleMean Y_seq n ω' -
            π (X_seq i ω') / sampleMean (fun j ω'' ↦ π (X_seq j ω'')) n ω') ω := rfl

/-- Unweighted `L²`-norm statistic `Ṽ_n^2 = ∑_{k=1}^K (S_n^{(k)})^2`
(`Manuscript.tex`, eq. (A.4)). -/
noncomputable def unweightedScoreSqSum {K : ℕ} (π : 𝒳 → ℝ) (levels : Fin K → ℝ)
    (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin K, (empScore Y_seq X_seq π levels k n ω) ^ 2

theorem unweightedScoreSqSum_def {K : ℕ} (π : 𝒳 → ℝ) (levels : Fin K → ℝ)
    (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    unweightedScoreSqSum π levels Y_seq X_seq n ω =
      ∑ k : Fin K, (empScore Y_seq X_seq π levels k n ω) ^ 2 := rfl

end PointwiseScores

section MeasureTestStatistics

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- Population partition score `S^{(k)} = 𝔼[(Y - π(X)) 𝟏_{π(X) = π_k}]`
(`Manuscript.tex`, eq. (2.2)). -/
noncomputable def popScore {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∫ ω, singleScore Y X π (levels k) ω ∂P

theorem popScore_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    popScore P Y X π levels k = ∫ ω, singleScore Y X π (levels k) ω ∂P := rfl

/-- Asymptotic diagonal covariance matrix `diag(p_1 τ_1^2, …, p_K τ_K^2)` of `√n 𝐒_n`
(`Manuscript.tex`, Proposition 2.1). -/
noncomputable def scoreCovMatrix {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun k ↦ levelProb P X π levels k * condVarLevel P Y X π levels k)

theorem scoreCovMatrix_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) :
    scoreCovMatrix P Y X π levels =
      Matrix.diagonal (fun k ↦ levelProb P X π levels k * condVarLevel P Y X π levels k) := rfl

theorem posSemidef_scoreCovMatrix {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) : (scoreCovMatrix P Y X π levels).PosSemidef := by
  rw [scoreCovMatrix_def]
  exact Matrix.PosSemidef.diagonal fun k ↦
    mul_nonneg (levelProb_nonneg P X π levels k) (condVarLevel_nonneg P Y X π levels k)

/-- Population aggregated score `T^{(k)} = 𝔼[(Y - π(X)) 𝟏_{π(X) ≤ π_k}]`
(`Manuscript.tex`, eq. (2.4)). -/
noncomputable def popAggScore {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∫ ω, (subLevelEvent X π (levels k)).indicator (fun ω' ↦ Y ω' - π (X ω')) ω ∂P

theorem popAggScore_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    popAggScore P Y X π levels k =
      ∫ ω, (subLevelEvent X π (levels k)).indicator (fun ω' ↦ Y ω' - π (X ω')) ω ∂P := rfl

/-- Random-walk asymptotic covariance matrix `(∑_{j ≤ min k m} p_j τ_j^2)_{k, m}`
(`Manuscript.tex`, Corollary 2.2). -/
noncomputable def aggCovMatrix {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k m ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ min k m),
      levelProb P X π levels j * condVarLevel P Y X π levels j

theorem aggCovMatrix_apply {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k m : Fin K) :
    aggCovMatrix P Y X π levels k m =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ min k m),
        levelProb P X π levels j * condVarLevel P Y X π levels j := rfl

/-- Mirrored population score `T̃^{(k)} = 𝔼[(Y - π(X)) 𝟏_{π(X) ≥ π_k}]`
(`Manuscript.tex`, eq. (A.3)). -/
noncomputable def popMirrorScore {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∫ ω, (superLevelEvent X π (levels k)).indicator (fun ω' ↦ Y ω' - π (X ω')) ω ∂P

theorem popMirrorScore_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    popMirrorScore P Y X π levels k =
      ∫ ω, (superLevelEvent X π (levels k)).indicator (fun ω' ↦ Y ω' - π (X ω')) ω ∂P := rfl

/-- Mirrored random-walk asymptotic covariance matrix `(∑_{max k m ≤ j} p_j τ_j^2)_{k, m}`
(`Manuscript.tex`, eq. (A.3)). -/
noncomputable def mirrorCovMatrix {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k m ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ max k m ≤ j),
      levelProb P X π levels j * condVarLevel P Y X π levels j

theorem mirrorCovMatrix_apply {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k m : Fin K) :
    mirrorCovMatrix P Y X π levels k m =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ max k m ≤ j),
        levelProb P X π levels j * condVarLevel P Y X π levels j := rfl

/-- Difference `U(α)` between the concentration curve and the Lorenz curve at probability level `α`,
using `Measure.quantile (P.map (π ∘ X)) α` for the left-continuous generalized inverse
`F_{π(X)}^{-1}(α)` (`Manuscript.tex`, Section 3). -/
noncomputable def cclcDiff (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (α : ℝ) : ℝ :=
  ∫ ω, (subLevelEvent X π ((P.map (π ∘ X)).quantile α)).indicator
    (fun ω' ↦ Y ω' / (∫ ω'', Y ω'' ∂P) - π (X ω') / (∫ ω'', π (X ω'') ∂P)) ω ∂P

theorem cclcDiff_def (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (α : ℝ) :
    cclcDiff P Y X π α =
      ∫ ω, (subLevelEvent X π ((P.map (π ∘ X)).quantile α)).indicator
        (fun ω' ↦ Y ω' / (∫ ω'', Y ω'' ∂P) - π (X ω') / (∫ ω'', π (X ω'') ∂P)) ω ∂P := rfl

/-- Discrete-level CC–LC difference `U^{(k)} = 𝔼[(Y / 𝔼[Y] - π(X) / 𝔼[π(X)]) 𝟏_{π(X) ≤ π_k}]`
(`Manuscript.tex`, eq. (3.1)). -/
noncomputable def cclcLevelDiff {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∫ ω, (subLevelEvent X π (levels k)).indicator
    (fun ω' ↦ Y ω' / (∫ ω'', Y ω'' ∂P) - π (X ω') / (∫ ω'', π (X ω'') ∂P)) ω ∂P

theorem cclcLevelDiff_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    cclcLevelDiff P Y X π levels k =
      ∫ ω, (subLevelEvent X π (levels k)).indicator
        (fun ω' ↦ Y ω' / (∫ ω'', Y ω'' ∂P) - π (X ω') / (∫ ω'', π (X ω'') ∂P)) ω ∂P := rfl

/-- Unscaled area between the curves
`ABC° = ∫_{α ∈ (0, 1]} 𝔼[(Y - π(X)) 𝟏_{π(X) ≤ F_{π(X)}^{-1}(α)}] dα`
(`Manuscript.tex`, Section 3). -/
noncomputable def unscaledABC (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) : ℝ :=
  ∫ α in Set.Ioc (0 : ℝ) 1,
    ∫ ω, (subLevelEvent X π ((P.map (π ∘ X)).quantile α)).indicator
      (fun ω' ↦ Y ω' - π (X ω')) ω ∂P

theorem unscaledABC_def (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) :
    unscaledABC P Y X π =
      ∫ α in Set.Ioc (0 : ℝ) 1,
        ∫ ω, (subLevelEvent X π ((P.map (π ∘ X)).quantile α)).indicator
          (fun ω' ↦ Y ω' - π (X ω')) ω ∂P := rfl

/-- Empirical integrated random-walk statistic `ABĈ_n° = ∑_{k=1}^{K-1} p_{k+1} T_n^{(k)}`
(`Manuscript.tex`, Section 3). -/
noncomputable def empUnscaledABC {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin (K - 1),
    levelProb P X π levels ⟨(k : ℕ) + 1, by omega⟩ *
      empAggScore Y_seq X_seq π levels ⟨(k : ℕ), by omega⟩ n ω

theorem empUnscaledABC_def {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    empUnscaledABC P X π levels Y_seq X_seq n ω =
      ∑ k : Fin (K - 1),
        levelProb P X π levels ⟨(k : ℕ) + 1, by omega⟩ *
          empAggScore Y_seq X_seq π levels ⟨(k : ℕ), by omega⟩ n ω := rfl

/-- Weighted `L²`-norm statistic `V_n^2 = ∑_{k=1}^K (1 - α_{k-1}) (S_n^{(k)})^2`
(`Manuscript.tex`, eq. (3.3)). -/
noncomputable def weightedScoreSqSum {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin K, (1 - cumProb P X π levels k) * (empScore Y_seq X_seq π levels k n ω) ^ 2

theorem weightedScoreSqSum_def {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    weightedScoreSqSum P X π levels Y_seq X_seq n ω =
      ∑ k : Fin K,
        (1 - cumProb P X π levels k) * (empScore Y_seq X_seq π levels k n ω) ^ 2 := rfl

/-- Standardized `χ²` statistic `∑_{k=1}^K (S_n^{(k)})^2 / (p_k τ_k^2)`
(`Manuscript.tex`, eq. (A.5)). -/
noncomputable def chiSqTestStat {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin K,
    (empScore Y_seq X_seq π levels k n ω) ^ 2 /
      (levelProb P X π levels k * condVarLevel P Y X π levels k)

theorem chiSqTestStat_def {K : ℕ} (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    chiSqTestStat P Y X π levels Y_seq X_seq n ω =
      ∑ k : Fin K,
        (empScore Y_seq X_seq π levels k n ω) ^ 2 /
          (levelProb P X π levels k * condVarLevel P Y X π levels k) := rfl

end MeasureTestStatistics

end

end Papers.arxiv_2408_05993
