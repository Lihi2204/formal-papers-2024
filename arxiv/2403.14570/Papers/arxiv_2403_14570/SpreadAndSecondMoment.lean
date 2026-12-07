module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Li Tuobang, "Robust estimations from distribution
structures: II. Central Moments", arXiv:2403.14570v4 (2024-09-11),
https://arxiv.org/abs/2403.14570. Original paper copyright (c) 2024 Li Tuobang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Probability.Distributions.Unimodal.Basic
public import PaperLib.Probability.Distributions.Unimodal.HodgesLehmann
public import PaperLib.Statistics.Estimation.CentralMomentKernel.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Bickel–Lehmann Spread Estimators and the Second Central Moment Kernel Distribution

This module formalizes the introductory spread-estimator comparison and the structural theorem on
the second central moment kernel distribution of a unimodal probability distribution on `ℝ`:

1. **Sample order statistics, sample mean, Bessel-corrected sample variance, and standard
   deviation**: `sampleOrderStat`, `sampleMean`, `besselSampleVariance`, and `besselSampleStdDev`,
   together with monotonicity, permutation invariance, affine equivariance, and the exact
   finite-sample identity `empiricalUStat 2 (heffernanKernel 2) X = besselSampleVariance X` for
   `2 ≤ n`.
2. **Symmetric-pair order-statistic spread vs. pairwise-difference spread**:
   - `bickelLehmannOrderSpread`: the symmetric-pair order-statistic spread estimator with
     permutation invariance, translation invariance, and positive scale equivariance.
   - `finChooseTwoEquivOrderEmb`, `pairwiseDiffPseudosample`, `sortedPairwiseDiffs`,
     `bickelLehmannPairwiseSpread`, and `trimmedUStdDev`: the $\binom{n}{2}$-pair difference
     pseudosample, its order statistics, Bickel–Lehmann's untrimmed identity
     `bickelLehmannPairwiseSpread X 0 γ = √2 * besselSampleStdDev X` (`2 ≤ n`), the `1 / √2`
     trimmed standard deviation normalization `trimmedUStdDev X 0 γ = besselSampleStdDev X`
     (`2 ≤ n`), the `heffernanKernel 2` half-squared summand identity, and the exact
     pseudosample-size ratios `choose_two_div_half_eq_sub_one` and
     `sq_div_self_pseudosample_ratio`.
3. **Structure and quantile density ordering of the second central moment kernel distribution**:
   for any unimodal density `f` with induced law `μ`, the pairwise difference law has symmetric
   unimodal density `diffConvDensity f` peaking at `0`, its `{p | p.1 < p.2}`-conditioned law has
   density `fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0` monotone on `(-∞, 0)`, and the
   second central moment kernel law `secondCentralMomentKernelLaw μ` (the pushforward of
   `Measure.pi (fun _ : Fin 2 ↦ μ)` along `heffernanKernel 2`) coincides with both the
   unconditional and `{p | p.1 < p.2}`-conditioned laws of `(p.1 - p.2) ^ 2 / 2`, admits Lebesgue
   density `halfSqDiffDensity (diffConvDensity f)` supported on `(0, ∞)` and antitone on `(0, ∞)`,
   and satisfies the `γ`-quantile density ordering (`0 ≤ γ`), instantiated concretely on both
   `expMeasure 1` and `gaussianReal 0 1`, along with the `w → 0⁺` density pole behavior
   `tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop` and the boundary obstruction
   `secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure`.

## Main declarations

- Order statistics and Bessel sample moments: `sampleOrderStat`, `sampleOrderStat_def`,
  `sampleOrderStat_apply`, `monotone_sampleOrderStat`, `sampleOrderStat_comp_perm`,
  `sum_sampleOrderStat`, `sampleOrderStat_add_const`, `sampleOrderStat_const_mul_nonneg`,
  `sampleOrderStat_smul_nonneg`, `sampleMean`, `sampleMean_def`, `sampleMean_comp_perm`,
  `sampleMean_add_const`, `sampleMean_const_mul`, `besselSampleVariance`,
  `besselSampleVariance_def`, `besselSampleVariance_nonneg`, `besselSampleVariance_comp_perm`,
  `besselSampleVariance_add_const`, `besselSampleVariance_const_mul`, `besselSampleStdDev`,
  `besselSampleStdDev_def`, `besselSampleStdDev_nonneg`, `besselSampleStdDev_comp_perm`,
  `besselSampleStdDev_add_const`, `besselSampleStdDev_const_mul`, `sum_orderEmb_sub_sq_eq`,
  `empiricalUStat_heffernanKernel_two_eq`, `orderedUStatistic_heffernanKernel_two_eq`.
- Bickel–Lehmann spread estimators and `1 / √2` trimmed standard deviation:
  `bickelLehmannOrderSpread`, `bickelLehmannOrderSpread_def`, `bickelLehmannOrderSpread_nonneg`,
  `bickelLehmannOrderSpread_comp_perm`, `bickelLehmannOrderSpread_add_const`,
  `bickelLehmannOrderSpread_const_mul_nonneg`, `bickelLehmannOrderSpread_smul_nonneg`,
  `finChooseTwoEquivOrderEmb`, `pairwiseDiffPseudosample`, `pairwiseDiffPseudosample_def`,
  `pairwiseDiffPseudosample_apply`, `pairwiseDiffPseudosample_add_const`,
  `pairwiseDiffPseudosample_const_mul`, `pairwiseDiffPseudosample_sq_div_two_eq_heffernanKernel`,
  `sortedPairwiseDiffs`, `sortedPairwiseDiffs_def`, `monotone_sortedPairwiseDiffs`,
  `sortedPairwiseDiffs_eq_of_equiv`, `sortedPairwiseDiffs_add_const`,
  `sortedPairwiseDiffs_const_mul_nonneg`, `inv_sqrt_two_mul_sortedPairwiseDiffs_sq`,
  `bickelLehmannPairwiseSpread`, `bickelLehmannPairwiseSpread_def`,
  `bickelLehmannPairwiseSpread_nonneg`, `bickelLehmannPairwiseSpread_add_const`,
  `bickelLehmannPairwiseSpread_const_mul_nonneg`, `bickelLehmannPairwiseSpread_smul_nonneg`,
  `bickelLehmannPairwiseSpread_zero`, `trimmedUStdDev`, `trimmedUStdDev_def`,
  `trimmedUStdDev_nonneg`, `trimmedUStdDev_zero`, `trimmedUStdDev_add_const`,
  `trimmedUStdDev_const_mul_nonneg`, `trimmedUStdDev_smul_nonneg`, `trimmedUStdDev_eq_half_sq_sum`,
  `choose_two_div_half_eq_sub_one`, `sq_div_self_pseudosample_ratio`,
  `trimmedUStdDev_zero_fin_three_witness`.
- Second central moment kernel distribution (`Ξ₂`) and concrete unimodal witnesses:
  `secondCentralMomentKernelLaw`, `secondCentralMomentKernelLaw_def`,
  `map_pi_fin_two_sub_eq_map_prod`, `cond_pi_fin_two_lt_map_sub_eq`,
  `map_pi_heffernanKernel_two_eq_map_prod`, `secondCentralMomentKernelLaw_eq_map_prod`,
  `cond_pi_fin_two_lt_map_heffernanKernel_two_eq`,
  `pairwise_diff_and_cond_lt_structure_of_isUnimodalPDF`,
  `map_pi_heffernanKernel_two_eq_withDensity_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_eq_cond_lt_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_measure_Iic_zero_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_measure_Iio_zero_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_quantile_nonneg_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_quantile_le_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF`,
  `secondCentralMomentKernelLaw_expMeasure_one_gamma_ordered`,
  `secondCentralMomentKernelLaw_gaussianReal_zero_one_gamma_ordered`,
  `tendsto_halfSqDiffDensity_atTop_of_continuousAt_pos`,
  `tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop`,
  `secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure`.

## Source correspondence

- `arXiv:2403.14570v4` (`PNAS-template-main.tex`, lines 123–146):
  - Eq. (1) (lines 125–130): `bickelLehmannOrderSpread`, `bickelLehmannOrderSpread_def`,
    `bickelLehmannOrderSpread_comp_perm`, `bickelLehmannOrderSpread_add_const`,
    `bickelLehmannOrderSpread_const_mul_nonneg`, `bickelLehmannOrderSpread_smul_nonneg`.
  - Eq. (2) and untrimmed standard-deviation identity (lines 133–135):
    `pairwiseDiffPseudosample`, `sortedPairwiseDiffs`, `bickelLehmannPairwiseSpread`,
    `bickelLehmannPairwiseSpread_zero`, `sum_orderEmb_sub_sq_eq`,
    `empiricalUStat_heffernanKernel_two_eq`.
  - Pseudosample-size ratios (line 138): `choose_two_div_half_eq_sub_one`,
    `sq_div_self_pseudosample_ratio`.
  - `1 / √2` trimmed standard deviation normalization and `heffernanKernel 2` summands (line 140):
    `trimmedUStdDev`, `trimmedUStdDev_zero`, `inv_sqrt_two_mul_sortedPairwiseDiffs_sq`,
    `pairwiseDiffPseudosample_sq_div_two_eq_heffernanKernel`, `trimmedUStdDev_eq_half_sq_sum`.
  - Theorem 0.1 (line 142): `secondCentralMomentKernelLaw`,
    `pairwise_diff_and_cond_lt_structure_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_eq_cond_lt_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_measure_Iic_zero_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_measure_Iio_zero_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_quantile_nonneg_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_quantile_le_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF`,
    `secondCentralMomentKernelLaw_expMeasure_one_gamma_ordered`,
    `secondCentralMomentKernelLaw_gaussianReal_zero_one_gamma_ordered`,
    `tendsto_halfSqDiffDensity_atTop_of_continuousAt_pos`,
    `tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop`,
    `secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure`.

## Formalization Notes

- At the boundary parameter `γ = 0` in Theorem 0.1, the lower quantile level `γ * ε = 0`
  evaluates to the left support endpoint `0`, where the transformed Lebesgue density
  `w ↦ 2 * g (√(2 * w)) / √(2 * w)` diverges to `+∞` as `w → 0⁺` whenever `g 0 > 0` is
  continuous at `0` (`tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop`), so no real-valued
  extension `f : ℝ → ℝ` agreeing with `h₂` on `(0, ∞)` can stay bounded above near `0` or remain
  antitone on `[0, ∞)` (`secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure`),
  while under standard real-valued totalization `halfSqDiffDensity` vanishes for `w ≤ 0`. The
  quantile ordering `0 ≤ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε)` holds unconditionally for all
  `γ ≥ 0` and `ε ∈ (0, 1 / (1 + γ))`, and the finite `ℝ`-valued density inequality
  `h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε))` holds whenever `0 < ν.quantile (γ * ε)`,
  and in particular unconditionally for every `γ > 0` and `ε ∈ (0, 1 / (1 + γ))`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Real Finset ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2403_14570

/-! ### 1. Sample Order Statistics, Sample Moments, and Degree-2 $U$-Statistic Identity -/

section SampleOrderStatAndMoments

/-- **Sample order statistics** $X_{(1)} \le \dots \le X_{(n)}$ of a real `n`-sample
`X : Fin n → ℝ`, defined via Mathlib's stable sorting permutation `X ∘ Tuple.sort X`. -/
def sampleOrderStat {n : ℕ} (X : Fin n → ℝ) : Fin n → ℝ := X ∘ Tuple.sort X

/-- Function-level unfolding of `ProbabilityTheory.sampleOrderStat`. -/
theorem sampleOrderStat_def {n : ℕ} (X : Fin n → ℝ) :
    sampleOrderStat X = X ∘ Tuple.sort X := by rfl

@[simp, grind =]
theorem sampleOrderStat_apply {n : ℕ} (X : Fin n → ℝ) (k : Fin n) :
    sampleOrderStat X k = X (Tuple.sort X k) := by rfl

/-- `sampleOrderStat X` is monotone nondecreasing on `Fin n`. -/
theorem monotone_sampleOrderStat {n : ℕ} (X : Fin n → ℝ) : Monotone (sampleOrderStat X) :=
  Tuple.monotone_sort X

/-- `sampleOrderStat` is invariant under every coordinate permutation `σ : Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem sampleOrderStat_comp_perm {n : ℕ} (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sampleOrderStat (X ∘ σ) = sampleOrderStat X := Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Summing `sampleOrderStat X` over `Fin n` equals the sum of the unsorted sample `X`. -/
theorem sum_sampleOrderStat {n : ℕ} (X : Fin n → ℝ) :
    ∑ k : Fin n, sampleOrderStat X k = ∑ i : Fin n, X i := Equiv.sum_comp (Tuple.sort X) X

/-- Translation equivariance of `sampleOrderStat`: shifting every observation by `c` shifts every
order statistic by `c`. -/
@[simp]
theorem sampleOrderStat_add_const {n : ℕ} (X : Fin n → ℝ) (c : ℝ) :
    sampleOrderStat (fun i ↦ X i + c) = fun k ↦ sampleOrderStat X k + c := by
  let Y : Fin n → ℝ := fun i ↦ X i + c
  have hmono : Monotone (Y ∘ Tuple.sort X) := fun i j hij ↦ by
    have hle : X (Tuple.sort X i) ≤ X (Tuple.sort X j) := Tuple.monotone_sort X hij
    dsimp only [Y, Function.comp_apply]
    linarith
  exact Tuple.unique_monotone (Tuple.monotone_sort Y) hmono

/-- Nonnegative scale equivariance of `sampleOrderStat`: multiplying every observation by `c ≥ 0`
multiplies every order statistic by `c`. -/
theorem sampleOrderStat_const_mul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ) :
    sampleOrderStat (fun i ↦ c * X i) = fun k ↦ c * sampleOrderStat X k := by
  let Y : Fin n → ℝ := fun i ↦ c * X i
  have hmono : Monotone (Y ∘ Tuple.sort X) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort X hij) hc
  exact Tuple.unique_monotone (Tuple.monotone_sort Y) hmono

/-- Nonnegative scalar-action equivariance of `sampleOrderStat` (`c • X` with `0 ≤ c`). -/
theorem sampleOrderStat_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ) :
    sampleOrderStat (c • X) = c • sampleOrderStat X :=
  sampleOrderStat_const_mul_nonneg hc X

/-- **Sample mean** $\bar{X} = n^{-1} \sum_{i=1}^{n} X_i$ of a finite sample `X : Fin n → ℝ`. -/
def sampleMean {n : ℕ} (X : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, X i
/-- Definitional unfolding of `ProbabilityTheory.sampleMean`. -/
theorem sampleMean_def {n : ℕ} (X : Fin n → ℝ) :
    sampleMean X = (n : ℝ)⁻¹ * ∑ i : Fin n, X i := by rfl
/-- Permutation invariance of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_comp_perm {n : ℕ} (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sampleMean (X ∘ σ) = sampleMean X := by
  simp only [sampleMean_def, Function.comp_apply, Equiv.sum_comp σ X]
/-- Translation equivariance of `sampleMean` for nonempty samples (`1 ≤ n`). -/
theorem sampleMean_add_const {n : ℕ} (hn : 1 ≤ n) (X : Fin n → ℝ) (c : ℝ) :
    sampleMean (fun i ↦ X i + c) = sampleMean X + c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sampleMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]
/-- Scale homogeneity of `sampleMean`. -/
@[simp]
theorem sampleMean_const_mul {n : ℕ} (c : ℝ) (X : Fin n → ℝ) :
    sampleMean (fun i ↦ c * X i) = c * sampleMean X := by
  simp only [sampleMean_def, ← Finset.mul_sum, mul_left_comm]

/-- **Bessel-corrected sample variance** $(n - 1)^{-1} \sum_{i=1}^{n} (X_i - \bar{X})^2$ of a
finite sample `X : Fin n → ℝ` (equal to `0` when `n ≤ 1`). -/
def besselSampleVariance {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, (X i - sampleMean X) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.besselSampleVariance`. -/
theorem besselSampleVariance_def {n : ℕ} (X : Fin n → ℝ) :
    besselSampleVariance X = ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, (X i - sampleMean X) ^ 2 := by rfl

/-- `besselSampleVariance X` is always nonnegative. -/
theorem besselSampleVariance_nonneg {n : ℕ} (X : Fin n → ℝ) : 0 ≤ besselSampleVariance X :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Permutation invariance of `besselSampleVariance`. -/
@[simp, grind =]
theorem besselSampleVariance_comp_perm {n : ℕ} (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    besselSampleVariance (X ∘ σ) = besselSampleVariance X := by
  simp only [besselSampleVariance_def, sampleMean_comp_perm, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ (X i - sampleMean X) ^ 2)]

/-- Translation invariance of `besselSampleVariance`. -/
@[simp]
theorem besselSampleVariance_add_const {n : ℕ} (X : Fin n → ℝ) (c : ℝ) :
    besselSampleVariance (fun i ↦ X i + c) = besselSampleVariance X := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [besselSampleVariance_def]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    simp only [besselSampleVariance_def, sampleMean_add_const hn1, add_sub_add_right_eq_sub]

/-- Degree-2 scale homogeneity of `besselSampleVariance`. -/
@[simp]
theorem besselSampleVariance_const_mul {n : ℕ} (c : ℝ) (X : Fin n → ℝ) :
    besselSampleVariance (fun i ↦ c * X i) = c ^ 2 * besselSampleVariance X := by
  simp only [besselSampleVariance_def, sampleMean_const_mul]
  have hterm : ∀ i : Fin n, (c * X i - c * sampleMean X) ^ 2 =
      c ^ 2 * (X i - sampleMean X) ^ 2 := fun i ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, mul_left_comm]

/-- **Bessel-corrected sample standard deviation** $\sqrt{s^2} =
\sqrt{(n - 1)^{-1} \sum_{i=1}^{n} (X_i - \bar{X})^2}$ of `X : Fin n → ℝ`. -/
def besselSampleStdDev {n : ℕ} (X : Fin n → ℝ) : ℝ := √(besselSampleVariance X)
/-- Definitional unfolding of `ProbabilityTheory.besselSampleStdDev`. -/
theorem besselSampleStdDev_def {n : ℕ} (X : Fin n → ℝ) :
    besselSampleStdDev X = √(besselSampleVariance X) := by rfl
/-- `besselSampleStdDev X` is always nonnegative. -/
theorem besselSampleStdDev_nonneg {n : ℕ} (X : Fin n → ℝ) : 0 ≤ besselSampleStdDev X :=
  Real.sqrt_nonneg _
/-- Permutation invariance of `besselSampleStdDev`. -/
@[simp, grind =]
theorem besselSampleStdDev_comp_perm {n : ℕ} (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    besselSampleStdDev (X ∘ σ) = besselSampleStdDev X := by
  rw [besselSampleStdDev_def, besselSampleVariance_comp_perm, besselSampleStdDev_def]
/-- Translation invariance of `besselSampleStdDev`. -/
@[simp]
theorem besselSampleStdDev_add_const {n : ℕ} (X : Fin n → ℝ) (c : ℝ) :
    besselSampleStdDev (fun i ↦ X i + c) = besselSampleStdDev X := by
  rw [besselSampleStdDev_def, besselSampleVariance_add_const, besselSampleStdDev_def]
/-- Absolute scale homogeneity `besselSampleStdDev (c * X) = |c| * besselSampleStdDev X`. -/
@[simp]
theorem besselSampleStdDev_const_mul {n : ℕ} (c : ℝ) (X : Fin n → ℝ) :
    besselSampleStdDev (fun i ↦ c * X i) = |c| * besselSampleStdDev X := by
  rw [besselSampleStdDev_def, besselSampleVariance_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, besselSampleStdDev_def]

private def orderEmbFinTwoEquivLt (n : ℕ) :
    (Fin 2 ↪o Fin n) ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun e := ⟨(e 0, e 1), e.strictMono (by decide)⟩
  invFun p := OrderEmbedding.ofMapLEIff ![p.1.1, p.1.2] fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [p.2.le, p.2.not_ge]
  left_inv e := DFunLike.ext _ _ fun a ↦ by fin_cases a <;> rfl
  right_inv p := Subtype.ext rfl

private lemma two_mul_sum_orderEmb_sub_sq_eq {n : ℕ} (X : Fin n → ℝ) :
    2 * ∑ e : Fin 2 ↪o Fin n, (X (e 0) - X (e 1)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (X i - X j) ^ 2 := by
  have hlt_sum : ∑ e : Fin 2 ↪o Fin n, (X (e 0) - X (e 1)) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.1 - X p.2) ^ 2 := by
    rw [Fintype.sum_equiv (orderEmbFinTwoEquivLt n) (fun e ↦ (X (e 0) - X (e 1)) ^ 2)
      (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ (X p.1.1 - X p.1.2) ^ 2) (fun _ ↦ rfl)]
    exact (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (fun _ ↦ by simp) (fun p ↦ (X p.1 - X p.2) ^ 2)).symm
  rw [hlt_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 < p.2)]
  have hnot_lt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2),
      (X p.1 - X p.2) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), (X p.1 - X p.2) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2))
      (fun p : Fin n × Fin n ↦ p.2 < p.1)]
    have heq_diag : ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)).filter
        (fun p : Fin n × Fin n ↦ ¬ p.2 < p.1), (X p.1 - X p.2) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 := (Finset.mem_filter.mp hp).2
      have hpeq : p.1 = p.2 := le_antisymm (not_lt.mp hp2) (not_lt.mp hp1)
      simp [hpeq]
    have hgt_eq : (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)).filter
        (fun p : Fin n × Fin n ↦ p.2 < p.1) =
        Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.asymm, h⟩⟩
    rw [heq_diag, add_zero, hgt_eq]
  have hgt_swap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
      (X p.1 - X p.2) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.1 - X p.2) ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simpa using (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa using (Finset.mem_filter.mp hp).2, Prod.swap_swap p⟩
    · intro p _
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      ring
  rw [hnot_lt, hgt_swap, two_mul]

/-- Exact finite-sample pairwise-square identity: summing $(X_{e(0)} - X_{e(1)})^2$ over all
strictly increasing pairs `e : Fin 2 ↪o Fin n` equals $n \sum_{i=1}^{n} (X_i - \bar{X})^2$. -/
theorem sum_orderEmb_sub_sq_eq {n : ℕ} (X : Fin n → ℝ) :
    ∑ e : Fin 2 ↪o Fin n, (X (e 0) - X (e 1)) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, (X i - sampleMean X) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have : IsEmpty (Fin 2 ↪o Fin 0) := ⟨fun e ↦ Fin.elim0 (e 0)⟩
    simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    let μ := sampleMean X
    have hsum_dev : ∑ i : Fin n, (X i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [μ]
      rw [sampleMean_def, mul_inv_cancel_left₀ hn_ne, sub_self]
    have hdouble : ∑ i : Fin n, ∑ j : Fin n, (X i - X j) ^ 2 =
        2 * ((n : ℝ) * ∑ i : Fin n, (X i - μ) ^ 2) := by
      have hexp : ∀ i j : Fin n, (X i - X j) ^ 2 =
          (X i - μ) ^ 2 - 2 * ((X i - μ) * (X j - μ)) + (X j - μ) ^ 2 := fun i j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin n, ∑ _j : Fin n, (X i - μ) ^ 2 =
          (n : ℝ) * ∑ i : Fin n, (X i - μ) ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have h2 : ∑ _i : Fin n, ∑ j : Fin n, (X j - μ) ^ 2 =
          (n : ℝ) * ∑ j : Fin n, (X j - μ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ i : Fin n, ∑ j : Fin n, 2 * ((X i - μ) * (X j - μ)) = 0 := by
        simp only [← Finset.mul_sum, hsum_dev, mul_zero, Finset.sum_const_zero]
      rw [h1, h2, hmid, sub_zero, ← two_mul]
    linarith [two_mul_sum_orderEmb_sub_sq_eq X]

private lemma two_mul_choose_two_real (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm,
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  exact_mod_cast hnat

/-- For every sample of size `2 ≤ n`, the empirical increasing-pair $U$-statistic of
`heffernanKernel 2` equals the Bessel-corrected sample variance `besselSampleVariance X`. -/
theorem empiricalUStat_heffernanKernel_two_eq {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℝ) :
    empiricalUStat 2 (heffernanKernel 2) X = besselSampleVariance X := by
  have hch_ne : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch := two_mul_choose_two_real n
  rw [empiricalUStat_def, besselSampleVariance_def]
  have hsum : ∑ e : Fin 2 ↪o Fin n, heffernanKernel 2 (X ∘ e) =
      ((n : ℝ) * ∑ i : Fin n, (X i - sampleMean X) ^ 2) / 2 := by
    simp_rw [heffernanKernel_two, Function.comp_apply, ← Finset.sum_div, sum_orderEmb_sub_sq_eq]
  rw [hsum]
  field_simp [hch_ne, hn1_ne]
  linear_combination (∑ i : Fin n, (X i - sampleMean X) ^ 2) * hch.symm

/-- For every sample of size `2 ≤ n`, Hoeffding's ordered-tuple $U$-statistic of
`heffernanKernel 2` equals `besselSampleVariance X`. -/
theorem orderedUStatistic_heffernanKernel_two_eq {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℝ) :
    orderedUStatistic (heffernanKernel 2) X = besselSampleVariance X := by
  rw [← empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_heffernanKernel 2),
    empiricalUStat_heffernanKernel_two_eq hn]

end SampleOrderStatAndMoments

/-! ### 2. Bickel–Lehmann Spread Estimators and `1 / √2` Trimmed Standard Deviation -/

section BickelLehmannSpread

/-- **Symmetric-pair order-statistic spread estimator**: for a sample `X : Fin n → ℝ` and trimming
parameter `ε : ℝ`, sums squared symmetric order-statistic differences
`(X_{(i)} - X_{(n - i + 1)})^2` over `1`-indexed `n / 2 ≤ i ≤ n * (1 - ε)` (`i = (k : ℕ) + 1`),
normalized by `(n * (1 / 2 - ε)) ^ (-1 / 2)`. -/
def bickelLehmannOrderSpread {n : ℕ} (X : Fin n → ℝ) (ε : ℝ) : ℝ :=
  ((n : ℝ) * (1 / 2 - ε)) ^ (-(1 / 2 : ℝ)) *
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
        (n : ℝ) / 2 ≤ ((k : ℕ) + 1 : ℝ) ∧ ((k : ℕ) + 1 : ℝ) ≤ (n : ℝ) * (1 - ε)),
      (sampleOrderStat X k - sampleOrderStat X ⟨n - 1 - (k : ℕ), by omega⟩) ^ 2) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.bickelLehmannOrderSpread`. -/
theorem bickelLehmannOrderSpread_def {n : ℕ} (X : Fin n → ℝ) (ε : ℝ) :
    bickelLehmannOrderSpread X ε =
      ((n : ℝ) * (1 / 2 - ε)) ^ (-(1 / 2 : ℝ)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
            (n : ℝ) / 2 ≤ ((k : ℕ) + 1 : ℝ) ∧ ((k : ℕ) + 1 : ℝ) ≤ (n : ℝ) * (1 - ε)),
          (sampleOrderStat X k -
            sampleOrderStat X ⟨n - 1 - (k : ℕ), by omega⟩) ^ 2) ^ (1 / 2 : ℝ) := by rfl
/-- Nonnegativity of `bickelLehmannOrderSpread X ε` for `ε ≤ 1 / 2`. -/
theorem bickelLehmannOrderSpread_nonneg {n : ℕ} (X : Fin n → ℝ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    0 ≤ bickelLehmannOrderSpread X ε := by
  rw [bickelLehmannOrderSpread_def]
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
/-- Permutation invariance of `bickelLehmannOrderSpread`. -/
@[simp, grind =]
theorem bickelLehmannOrderSpread_comp_perm {n : ℕ} (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (ε : ℝ) : bickelLehmannOrderSpread (X ∘ σ) ε = bickelLehmannOrderSpread X ε := by
  simp only [bickelLehmannOrderSpread_def, sampleOrderStat_comp_perm]
/-- Translation invariance of `bickelLehmannOrderSpread`. -/
@[simp]
theorem bickelLehmannOrderSpread_add_const {n : ℕ} (X : Fin n → ℝ) (c ε : ℝ) :
    bickelLehmannOrderSpread (fun i ↦ X i + c) ε = bickelLehmannOrderSpread X ε := by
  simp only [bickelLehmannOrderSpread_def, sampleOrderStat_add_const, add_sub_add_right_eq_sub]
/-- Positive scale equivariance of `bickelLehmannOrderSpread` (`0 ≤ c`). -/
theorem bickelLehmannOrderSpread_const_mul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ)
    (ε : ℝ) : bickelLehmannOrderSpread (fun i ↦ c * X i) ε = c * bickelLehmannOrderSpread X ε := by
  rw [bickelLehmannOrderSpread_def, bickelLehmannOrderSpread_def,
    sampleOrderStat_const_mul_nonneg hc]
  have hterm : ∀ k : Fin n,
      (c * sampleOrderStat X k - c * sampleOrderStat X ⟨n - 1 - (k : ℕ), by omega⟩) ^ 2 =
        c ^ 2 * (sampleOrderStat X k - sampleOrderStat X ⟨n - 1 - (k : ℕ), by omega⟩) ^ 2 :=
    fun _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.mul_rpow (sq_nonneg c) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_eq_rpow (c ^ 2), Real.sqrt_sq hc, mul_left_comm]
/-- Positive scalar-action equivariance of `bickelLehmannOrderSpread` (`c • X` for `0 ≤ c`). -/
theorem bickelLehmannOrderSpread_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ)
    (ε : ℝ) : bickelLehmannOrderSpread (c • X) ε = c * bickelLehmannOrderSpread X ε :=
  bickelLehmannOrderSpread_const_mul_nonneg hc X ε

/-- Canonical equivalence indexing the $\binom{n}{2}$ strictly increasing pairs
`Fin 2 ↪o Fin n` by `Fin (n.choose 2)`. -/
def finChooseTwoEquivOrderEmb (n : ℕ) : Fin (n.choose 2) ≃ (Fin 2 ↪o Fin n) :=
  (Fintype.equivFinOfCardEq (card_orderEmbedding_fin 2 n)).symm

lemma finChooseTwoEquivOrderEmb_def (n : ℕ) :
    finChooseTwoEquivOrderEmb n =
      (Fintype.equivFinOfCardEq (card_orderEmbedding_fin 2 n)).symm := by rfl

/-- **Pairwise-difference pseudosample** of size $\binom{n}{2}$ associated with `X : Fin n → ℝ`,
evaluating $X_{i_1} - X_{i_2}$ across all pairs $i_1 < i_2$. -/
def pairwiseDiffPseudosample {n : ℕ} (X : Fin n → ℝ) (m : Fin (n.choose 2)) : ℝ :=
  X (finChooseTwoEquivOrderEmb n m 0) - X (finChooseTwoEquivOrderEmb n m 1)
/-- Function-level unfolding of `ProbabilityTheory.pairwiseDiffPseudosample`. -/
theorem pairwiseDiffPseudosample_def {n : ℕ} (X : Fin n → ℝ) :
    pairwiseDiffPseudosample X =
      fun m ↦ X (finChooseTwoEquivOrderEmb n m 0) - X (finChooseTwoEquivOrderEmb n m 1) := by rfl
@[simp, grind =]
theorem pairwiseDiffPseudosample_apply {n : ℕ} (X : Fin n → ℝ) (m : Fin (n.choose 2)) :
    pairwiseDiffPseudosample X m =
      X (finChooseTwoEquivOrderEmb n m 0) - X (finChooseTwoEquivOrderEmb n m 1) := by rfl
/-- Translation invariance of `pairwiseDiffPseudosample`. -/
@[simp]
theorem pairwiseDiffPseudosample_add_const {n : ℕ} (X : Fin n → ℝ) (c : ℝ) :
    pairwiseDiffPseudosample (fun i ↦ X i + c) = pairwiseDiffPseudosample X := by
  ext m; simp [pairwiseDiffPseudosample_apply]
/-- Linear homogeneity of `pairwiseDiffPseudosample` under scalar multiplication. -/
@[simp]
theorem pairwiseDiffPseudosample_const_mul {n : ℕ} (c : ℝ) (X : Fin n → ℝ) :
    pairwiseDiffPseudosample (fun i ↦ c * X i) = fun m ↦ c * pairwiseDiffPseudosample X m := by
  ext m; simp only [pairwiseDiffPseudosample_apply]; ring
/-- Half the square of each entry of `pairwiseDiffPseudosample X` equals `heffernanKernel 2`
evaluated on the corresponding increasing pair. -/
theorem pairwiseDiffPseudosample_sq_div_two_eq_heffernanKernel {n : ℕ} (X : Fin n → ℝ)
    (m : Fin (n.choose 2)) :
    (pairwiseDiffPseudosample X m) ^ 2 / 2 =
      heffernanKernel 2 (X ∘ finChooseTwoEquivOrderEmb n m) := by
  rw [heffernanKernel_two, Function.comp_apply, Function.comp_apply,
    pairwiseDiffPseudosample_apply]

/-- **Sorted pairwise differences** $(X_{i_1} - X_{i_2})_{(1)} \le \dots \le
(X_{i_1} - X_{i_2})_{(\binom{n}{2})}$, defined as the order statistics of
`pairwiseDiffPseudosample X`. -/
def sortedPairwiseDiffs {n : ℕ} (X : Fin n → ℝ) : Fin (n.choose 2) → ℝ :=
  sampleOrderStat (pairwiseDiffPseudosample X)
/-- Definitional unfolding of `ProbabilityTheory.sortedPairwiseDiffs`. -/
theorem sortedPairwiseDiffs_def {n : ℕ} (X : Fin n → ℝ) :
    sortedPairwiseDiffs X = sampleOrderStat (pairwiseDiffPseudosample X) := by rfl
/-- `sortedPairwiseDiffs X` is monotone nondecreasing on `Fin (n.choose 2)`. -/
theorem monotone_sortedPairwiseDiffs {n : ℕ} (X : Fin n → ℝ) : Monotone (sortedPairwiseDiffs X) :=
  monotone_sampleOrderStat _
/-- `sortedPairwiseDiffs X` is independent of the choice of enumeration
`φ : Fin (n.choose 2) ≃ (Fin 2 ↪o Fin n)` of the $\binom{n}{2}$ increasing pairs. -/
theorem sortedPairwiseDiffs_eq_of_equiv {n : ℕ} (X : Fin n → ℝ)
    (φ : Fin (n.choose 2) ≃ (Fin 2 ↪o Fin n)) :
    sampleOrderStat (fun m ↦ X (φ m 0) - X (φ m 1)) = sortedPairwiseDiffs X := by
  let σ : Equiv.Perm (Fin (n.choose 2)) := φ.trans (finChooseTwoEquivOrderEmb n).symm
  have hcomp : (fun m ↦ X (φ m 0) - X (φ m 1)) = pairwiseDiffPseudosample X ∘ σ := by
    ext m; simp [σ, pairwiseDiffPseudosample_apply]
  rw [hcomp, sampleOrderStat_comp_perm, sortedPairwiseDiffs_def]
/-- Translation invariance of `sortedPairwiseDiffs`. -/
@[simp]
theorem sortedPairwiseDiffs_add_const {n : ℕ} (X : Fin n → ℝ) (c : ℝ) :
    sortedPairwiseDiffs (fun i ↦ X i + c) = sortedPairwiseDiffs X := by
  rw [sortedPairwiseDiffs_def, pairwiseDiffPseudosample_add_const, sortedPairwiseDiffs_def]
/-- Nonnegative scale equivariance of `sortedPairwiseDiffs` (`0 ≤ c`). -/
theorem sortedPairwiseDiffs_const_mul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ) :
    sortedPairwiseDiffs (fun i ↦ c * X i) = fun k ↦ c * sortedPairwiseDiffs X k := by
  rw [sortedPairwiseDiffs_def, pairwiseDiffPseudosample_const_mul,
    sampleOrderStat_const_mul_nonneg hc, sortedPairwiseDiffs_def]
/-- Rescaling `sortedPairwiseDiffs X k` by `1 / √2` and squaring yields the half-squared difference
`(sortedPairwiseDiffs X k) ^ 2 / 2`. -/
theorem inv_sqrt_two_mul_sortedPairwiseDiffs_sq {n : ℕ} (X : Fin n → ℝ)
    (k : Fin (n.choose 2)) :
    ((1 / √2) * sortedPairwiseDiffs X k) ^ 2 = (sortedPairwiseDiffs X k) ^ 2 / 2 := by
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- **Bickel–Lehmann pairwise-difference spread estimator**: sums `(sortedPairwiseDiffs X k) ^ 2`
over `1`-indexed `i = (k : ℕ) + 1` in `[\binom{n}{2} γ ε₀, \binom{n}{2} (1 - ε₀)]`, normalized by
`(\binom{n}{2} (1 - ε₀ - γ ε₀)) ^ (-1 / 2)`. -/
def bickelLehmannPairwiseSpread {n : ℕ} (X : Fin n → ℝ) (ε₀ γ : ℝ) : ℝ :=
  ((n.choose 2 : ℝ) * (1 - ε₀ - γ * ε₀)) ^ (-(1 / 2 : ℝ)) *
    (∑ k ∈ Finset.univ.filter (fun k : Fin (n.choose 2) ↦
        (n.choose 2 : ℝ) * γ * ε₀ ≤ ((k : ℕ) + 1 : ℝ) ∧
          ((k : ℕ) + 1 : ℝ) ≤ (n.choose 2 : ℝ) * (1 - ε₀)),
      (sortedPairwiseDiffs X k) ^ 2) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.bickelLehmannPairwiseSpread`. -/
theorem bickelLehmannPairwiseSpread_def {n : ℕ} (X : Fin n → ℝ) (ε₀ γ : ℝ) :
    bickelLehmannPairwiseSpread X ε₀ γ =
      ((n.choose 2 : ℝ) * (1 - ε₀ - γ * ε₀)) ^ (-(1 / 2 : ℝ)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin (n.choose 2) ↦
            (n.choose 2 : ℝ) * γ * ε₀ ≤ ((k : ℕ) + 1 : ℝ) ∧
              ((k : ℕ) + 1 : ℝ) ≤ (n.choose 2 : ℝ) * (1 - ε₀)),
          (sortedPairwiseDiffs X k) ^ 2) ^ (1 / 2 : ℝ) := by
  rfl

/-- Nonnegativity of `bickelLehmannPairwiseSpread X ε₀ γ` whenever `ε₀ + γ * ε₀ ≤ 1`. -/
theorem bickelLehmannPairwiseSpread_nonneg {n : ℕ} (X : Fin n → ℝ) {ε₀ γ : ℝ}
    (hε : ε₀ + γ * ε₀ ≤ 1) :
    0 ≤ bickelLehmannPairwiseSpread X ε₀ γ := by
  rw [bickelLehmannPairwiseSpread_def]
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

/-- Translation invariance of `bickelLehmannPairwiseSpread`. -/
@[simp]
theorem bickelLehmannPairwiseSpread_add_const {n : ℕ} (X : Fin n → ℝ) (c ε₀ γ : ℝ) :
    bickelLehmannPairwiseSpread (fun i ↦ X i + c) ε₀ γ = bickelLehmannPairwiseSpread X ε₀ γ := by
  simp only [bickelLehmannPairwiseSpread_def, sortedPairwiseDiffs_add_const]

/-- Positive scale equivariance of `bickelLehmannPairwiseSpread` (`0 ≤ c`). -/
theorem bickelLehmannPairwiseSpread_const_mul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ)
    (ε₀ γ : ℝ) :
    bickelLehmannPairwiseSpread (fun i ↦ c * X i) ε₀ γ =
      c * bickelLehmannPairwiseSpread X ε₀ γ := by
  rw [bickelLehmannPairwiseSpread_def, bickelLehmannPairwiseSpread_def,
    sortedPairwiseDiffs_const_mul_nonneg hc]
  have hterm : ∀ k : Fin (n.choose 2),
      (c * sortedPairwiseDiffs X k) ^ 2 = c ^ 2 * (sortedPairwiseDiffs X k) ^ 2 := fun _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.mul_rpow (sq_nonneg c) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_eq_rpow (c ^ 2), Real.sqrt_sq hc, mul_left_comm]

/-- Positive scalar-action equivariance of `bickelLehmannPairwiseSpread` (`c • X` for `0 ≤ c`). -/
theorem bickelLehmannPairwiseSpread_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ)
    (ε₀ γ : ℝ) :
    bickelLehmannPairwiseSpread (c • X) ε₀ γ = c * bickelLehmannPairwiseSpread X ε₀ γ :=
  bickelLehmannPairwiseSpread_const_mul_nonneg hc X ε₀ γ

/-- **Bickel–Lehmann's Untrimmed Pairwise Spread Identity**: when `ε₀ = 0` and `2 ≤ n`,
`bickelLehmannPairwiseSpread X 0 γ` equals `√2 * besselSampleStdDev X` for every `γ : ℝ`. -/
theorem bickelLehmannPairwiseSpread_zero {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℝ) (γ : ℝ) :
    bickelLehmannPairwiseSpread X 0 γ = √2 * besselSampleStdDev X := by
  rw [bickelLehmannPairwiseSpread_def]
  have hfilt : (Finset.univ.filter fun k : Fin (n.choose 2) ↦
      (n.choose 2 : ℝ) * γ * 0 ≤ ((k : ℕ) + 1 : ℝ) ∧
        ((k : ℕ) + 1 : ℝ) ≤ (n.choose 2 : ℝ) * (1 - 0)) = Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, sub_zero, mul_one, iff_true]
    exact ⟨by positivity, by exact_mod_cast Nat.succ_le_of_lt k.2⟩
  rw [hfilt]
  have hsum_sorted : ∑ k : Fin (n.choose 2), (sortedPairwiseDiffs X k) ^ 2 =
      (n : ℝ) * ∑ i : Fin n, (X i - sampleMean X) ^ 2 := by
    simp only [sortedPairwiseDiffs_def, sampleOrderStat_apply]
    rw [Equiv.sum_comp (Tuple.sort (pairwiseDiffPseudosample X))
      (fun m ↦ (pairwiseDiffPseudosample X m) ^ 2)]
    simp only [pairwiseDiffPseudosample_apply]
    rw [Equiv.sum_comp (finChooseTwoEquivOrderEmb n) (fun e ↦ (X (e 0) - X (e 1)) ^ 2),
      sum_orderEmb_sub_sq_eq]
  rw [hsum_sorted]
  have h1 : (n.choose 2 : ℝ) * (1 - 0 - γ * 0) = (n.choose 2 : ℝ) := by ring
  rw [h1, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hch_ne : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch := two_mul_choose_two_real n
  have hvar : (n.choose 2 : ℝ)⁻¹ * ((n : ℝ) * ∑ i : Fin n, (X i - sampleMean X) ^ 2) =
      2 * besselSampleVariance X := by
    rw [besselSampleVariance_def]
    field_simp [hch_ne, hn1_ne]
    linear_combination (∑ i : Fin n, (X i - sampleMean X) ^ 2) * hch.symm
  rw [hvar, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), besselSampleStdDev_def]

/-- **Trimmed $U$-statistic standard deviation** (`(√2)⁻¹ * bickelLehmannPairwiseSpread X ε₀ γ`),
rescaling all pairwise differences by `1 / √2` so that the untrimmed limit (`ε₀ = 0`) recovers the
Bessel-corrected sample standard deviation and each squared summand matches `heffernanKernel 2`. -/
def trimmedUStdDev {n : ℕ} (X : Fin n → ℝ) (ε₀ γ : ℝ) : ℝ :=
  (√2)⁻¹ * bickelLehmannPairwiseSpread X ε₀ γ
/-- Definitional unfolding of `ProbabilityTheory.trimmedUStdDev`. -/
theorem trimmedUStdDev_def {n : ℕ} (X : Fin n → ℝ) (ε₀ γ : ℝ) :
    trimmedUStdDev X ε₀ γ = (√2)⁻¹ * bickelLehmannPairwiseSpread X ε₀ γ := by rfl
/-- Nonnegativity of `trimmedUStdDev X ε₀ γ` whenever `ε₀ + γ * ε₀ ≤ 1`. -/
theorem trimmedUStdDev_nonneg {n : ℕ} (X : Fin n → ℝ) {ε₀ γ : ℝ} (hε : ε₀ + γ * ε₀ ≤ 1) :
    0 ≤ trimmedUStdDev X ε₀ γ :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (bickelLehmannPairwiseSpread_nonneg X hε)
/-- At zero trimming (`ε₀ = 0`) and `2 ≤ n`, `trimmedUStdDev X 0 γ` equals
`besselSampleStdDev X`. -/
@[simp, grind =]
theorem trimmedUStdDev_zero {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℝ) (γ : ℝ) :
    trimmedUStdDev X 0 γ = besselSampleStdDev X := by
  rw [trimmedUStdDev_def, bickelLehmannPairwiseSpread_zero hn,
    inv_mul_cancel_left₀ (by positivity)]
/-- Translation invariance of `trimmedUStdDev`. -/
@[simp]
theorem trimmedUStdDev_add_const {n : ℕ} (X : Fin n → ℝ) (c ε₀ γ : ℝ) :
    trimmedUStdDev (fun i ↦ X i + c) ε₀ γ = trimmedUStdDev X ε₀ γ := by
  rw [trimmedUStdDev_def, bickelLehmannPairwiseSpread_add_const, trimmedUStdDev_def]
/-- Positive scale equivariance of `trimmedUStdDev` (`0 ≤ c`). -/
theorem trimmedUStdDev_const_mul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ) (ε₀ γ : ℝ) :
    trimmedUStdDev (fun i ↦ c * X i) ε₀ γ = c * trimmedUStdDev X ε₀ γ := by
  rw [trimmedUStdDev_def, bickelLehmannPairwiseSpread_const_mul_nonneg hc, trimmedUStdDev_def,
    mul_left_comm]
/-- Positive scalar-action equivariance of `trimmedUStdDev` (`c • X` for `0 ≤ c`). -/
theorem trimmedUStdDev_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (X : Fin n → ℝ) (ε₀ γ : ℝ) :
    trimmedUStdDev (c • X) ε₀ γ = c * trimmedUStdDev X ε₀ γ :=
  trimmedUStdDev_const_mul_nonneg hc X ε₀ γ

/-- Representation of `trimmedUStdDev` directly as the square root of the normalized trimmed sum of
half-squared sorted pairwise differences `(sortedPairwiseDiffs X k) ^ 2 / 2`. -/
theorem trimmedUStdDev_eq_half_sq_sum {n : ℕ} (X : Fin n → ℝ) (ε₀ γ : ℝ) :
    trimmedUStdDev X ε₀ γ =
      ((n.choose 2 : ℝ) * (1 - ε₀ - γ * ε₀)) ^ (-(1 / 2 : ℝ)) *
        (∑ k ∈ Finset.univ.filter (fun k : Fin (n.choose 2) ↦
            (n.choose 2 : ℝ) * γ * ε₀ ≤ ((k : ℕ) + 1 : ℝ) ∧
              ((k : ℕ) + 1 : ℝ) ≤ (n.choose 2 : ℝ) * (1 - ε₀)),
          (sortedPairwiseDiffs X k) ^ 2 / 2) ^ (1 / 2 : ℝ) := by
  rw [trimmedUStdDev_def, bickelLehmannPairwiseSpread_def, mul_left_comm]
  congr 1
  have hhalf : (√2)⁻¹ = (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [hhalf, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact ratio of the $\binom{n}{2}$-pair pseudosample size to the $n / 2$ symmetric-pair
pseudosample size for `2 ≤ n`: `(n.choose 2 : ℝ) / ((n : ℝ) / 2) = (n : ℝ) - 1`. -/
theorem choose_two_div_half_eq_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 2 : ℝ) / ((n : ℝ) / 2) = (n : ℝ) - 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch := two_mul_choose_two_real n
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub] at hch
  field_simp [hn_ne]
  linarith

/-- Ratio of the $n^2$ ordered-pair pseudosample size to an $n$-element pseudosample size for
`1 ≤ n`: `((n : ℝ) ^ 2) / (n : ℝ) = (n : ℝ)`. -/
theorem sq_div_self_pseudosample_ratio {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ 2) / (n : ℝ) = (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sq, mul_div_cancel_right₀ _ hn_ne]

/-- Concrete finite-sample sanity witness on the asymmetric 3-point sample `![0, 1, 4]`:
`sampleMean ![0, 1, 4] = 5 / 3`, `besselSampleVariance ![0, 1, 4] = 13 / 3`, and
`trimmedUStdDev ![0, 1, 4] 0 γ = √(13 / 3)`. -/
theorem trimmedUStdDev_zero_fin_three_witness (γ : ℝ) :
    sampleMean (![0, 1, 4] : Fin 3 → ℝ) = 5 / 3 ∧
      besselSampleVariance (![0, 1, 4] : Fin 3 → ℝ) = 13 / 3 ∧
      trimmedUStdDev (![0, 1, 4] : Fin 3 → ℝ) 0 γ = √(13 / 3) := by
  have hmean : sampleMean (![0, 1, 4] : Fin 3 → ℝ) = 5 / 3 := by
    rw [sampleMean_def, Fin.sum_univ_three]
    norm_num
  have hvar : besselSampleVariance (![0, 1, 4] : Fin 3 → ℝ) = 13 / 3 := by
    rw [besselSampleVariance_def, hmean, Fin.sum_univ_three]
    norm_num
  refine ⟨hmean, hvar, ?_⟩
  rw [trimmedUStdDev_zero (by decide : 2 ≤ 3), besselSampleStdDev_def, hvar]

end BickelLehmannSpread

/-! ### 3. Structure and Quantile Ordering of the Second Central Moment Kernel Distribution -/

section SecondCentralMomentKernelLaw

/-- The **second central moment kernel distribution** (`Ξ₂`) generated from a real law `μ`, defined
as the pushforward of `Measure.pi (fun _ : Fin 2 ↦ μ)` along Heffernan's kernel
`heffernanKernel 2`. -/
def secondCentralMomentKernelLaw (μ : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin 2 ↦ μ).map (heffernanKernel 2)

/-- Definitional unfolding of `ProbabilityTheory.secondCentralMomentKernelLaw`. -/
theorem secondCentralMomentKernelLaw_def (μ : Measure ℝ) :
    secondCentralMomentKernelLaw μ =
      (Measure.pi fun _ : Fin 2 ↦ μ).map (heffernanKernel 2) := by rfl

/-- Under `MeasurableEquiv.finTwoArrow`, the coordinate difference pushforward of
`Measure.pi (fun _ : Fin 2 ↦ μ)` coincides with `(μ.prod μ).map (fun p ↦ p.1 - p.2)`. -/
theorem map_pi_fin_two_sub_eq_map_prod (μ : Measure ℝ) [SigmaFinite μ] :
    (Measure.pi fun _ : Fin 2 ↦ μ).map (fun x : Fin 2 → ℝ ↦ x 0 - x 1) =
      (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  have hcomp : (fun x : Fin 2 → ℝ ↦ x 0 - x 1) =
      (fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ MeasurableEquiv.finTwoArrow := by rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
    (measurePreserving_finTwoArrow μ).map_eq]

private lemma cond_pi_fin_two_lt_map_finTwoArrow (μ : Measure ℝ) [SigmaFinite μ] :
    ((Measure.pi fun _ : Fin 2 ↦ μ)[|{x : Fin 2 → ℝ | x 0 < x 1}]).map
        MeasurableEquiv.finTwoArrow =
      (μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}] := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hmp : (Measure.pi fun _ : Fin 2 ↦ μ).map e = μ.prod μ :=
    (measurePreserving_finTwoArrow μ).map_eq
  have hpre : {x : Fin 2 → ℝ | x 0 < x 1} = e ⁻¹' L := rfl
  ext B hB
  change (Measure.map e ((Measure.pi fun _ : Fin 2 ↦ μ)[|e ⁻¹' L])) B = ((μ.prod μ)[|L]) B
  rw [Measure.map_apply e.measurable hB, ProbabilityTheory.cond, ProbabilityTheory.cond,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (e.measurable hB), Measure.restrict_apply hB,
    ← preimage_inter, ← Measure.map_apply e.measurable (hB.inter hL_meas),
    ← Measure.map_apply e.measurable hL_meas, hmp]

/-- Conditioning `Measure.pi (fun _ : Fin 2 ↦ μ)` on `{x | x 0 < x 1}` and pushing forward along
`x ↦ x 0 - x 1` yields `((μ.prod μ)[|{p | p.1 < p.2}]).map (fun p ↦ p.1 - p.2)`. -/
theorem cond_pi_fin_two_lt_map_sub_eq (μ : Measure ℝ) [SigmaFinite μ] :
    ((Measure.pi fun _ : Fin 2 ↦ μ)[|{x : Fin 2 → ℝ | x 0 < x 1}]).map
        (fun x : Fin 2 → ℝ ↦ x 0 - x 1) =
      ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  have hcomp : (fun x : Fin 2 → ℝ ↦ x 0 - x 1) =
      (fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ MeasurableEquiv.finTwoArrow := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
    cond_pi_fin_two_lt_map_finTwoArrow μ]

/-- Pushing `Measure.pi (fun _ : Fin 2 ↦ μ)` forward along `heffernanKernel 2` coincides with
`(μ.prod μ).map (fun p ↦ (p.1 - p.2) ^ 2 / 2)`. -/
theorem map_pi_heffernanKernel_two_eq_map_prod (μ : Measure ℝ) [SigmaFinite μ] :
    (Measure.pi fun _ : Fin 2 ↦ μ).map (heffernanKernel 2) =
      (μ.prod μ).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) := by
  have hcomp : heffernanKernel 2 =
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) ∘ MeasurableEquiv.finTwoArrow :=
    funext heffernanKernel_two
  rw [hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
    (measurePreserving_finTwoArrow μ).map_eq]

/-- Product-measure formula for `secondCentralMomentKernelLaw μ`. -/
theorem secondCentralMomentKernelLaw_eq_map_prod (μ : Measure ℝ) [SigmaFinite μ] :
    secondCentralMomentKernelLaw μ = (μ.prod μ).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) :=
  map_pi_heffernanKernel_two_eq_map_prod μ

/-- Conditioning `Measure.pi (fun _ : Fin 2 ↦ μ)` on `{x | x 0 < x 1}` and pushing forward along
`heffernanKernel 2` coincides with
`((μ.prod μ)[|{p | p.1 < p.2}]).map (fun p ↦ (p.1 - p.2) ^ 2 / 2)`. -/
theorem cond_pi_fin_two_lt_map_heffernanKernel_two_eq (μ : Measure ℝ) [SigmaFinite μ] :
    ((Measure.pi fun _ : Fin 2 ↦ μ)[|{x : Fin 2 → ℝ | x 0 < x 1}]).map (heffernanKernel 2) =
      ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) := by
  have hcomp : heffernanKernel 2 =
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) ∘ MeasurableEquiv.finTwoArrow :=
    funext heffernanKernel_two
  rw [hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
    cond_pi_fin_two_lt_map_finTwoArrow μ]

/-- **Pairwise-difference and order-conditioned difference laws (`Ξ_Δ`)**: if `μ` has unimodal
Lebesgue density `f`, then `(μ.prod μ).map (fun p ↦ p.1 - p.2)` has symmetric unimodal density
`diffConvDensity f` peaking at `0`, while `((μ.prod μ)[|{p | p.1 < p.2}]).map (fun p ↦ p.1 - p.2)`
has Lebesgue density `fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0`, which is monotone
nondecreasing on `(-∞, 0)`. -/
theorem pairwise_diff_and_cond_lt_structure_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (diffConvDensity f z)) ∧
      IsSymmUnimodalPDF (diffConvDensity f) ∧
      IsMaxOn (diffConvDensity f) Set.univ 0 ∧
      ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
        volume.withDensity
          (fun z ↦ ENNReal.ofReal (if z < 0 then 2 * diffConvDensity f z else 0)) ∧
      MonotoneOn (fun z ↦ if z < 0 then 2 * diffConvDensity f z else 0) (Set.Iio 0) :=
  ⟨hf.map_sub_prod_eq_withDensity hμ, hf.isSymmUnimodalPDF_diffConvDensity,
    hf.isMaxOn_diffConvDensity, hf.map_sub_cond_lt_eq_withDensity hμ,
    hf.monotoneOn_condDiffDensity⟩

/-- If `μ` has unimodal Lebesgue density `f`, then
`(Measure.pi fun _ : Fin 2 ↦ μ).map (heffernanKernel 2)` has Lebesgue density
`halfSqDiffDensity (diffConvDensity f)`. -/
theorem map_pi_heffernanKernel_two_eq_withDensity_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (Measure.pi fun _ : Fin 2 ↦ μ).map (heffernanKernel 2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity (diffConvDensity f) w)) := by
  have : IsProbabilityMeasure μ := hμ ▸ hf.isProbabilityMeasure_withDensity
  rw [map_pi_heffernanKernel_two_eq_map_prod μ, hf.map_halfSqDiff_prod_eq_withDensity hμ]

/-- Lebesgue density formula for `secondCentralMomentKernelLaw μ` when `μ` has unimodal density
`f`. -/
theorem secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    secondCentralMomentKernelLaw μ =
      volume.withDensity (fun w ↦ ENNReal.ofReal (halfSqDiffDensity (diffConvDensity f) w)) :=
  map_pi_heffernanKernel_two_eq_withDensity_of_isUnimodalPDF hf hμ

/-- For a unimodal law `μ`, `secondCentralMomentKernelLaw μ` coincides with both the
`{p | p.1 < p.2}`-conditioned pushforward of `(p.1 - p.2) ^ 2 / 2` on `ℝ × ℝ` and the
`{x | x 0 < x 1}`-conditioned pushforward of `heffernanKernel 2` on `Fin 2 → ℝ`. -/
theorem secondCentralMomentKernelLaw_eq_cond_lt_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    secondCentralMomentKernelLaw μ =
        ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) ∧
      secondCentralMomentKernelLaw μ =
        ((Measure.pi fun _ : Fin 2 ↦ μ)[|{x : Fin 2 → ℝ | x 0 < x 1}]).map
          (heffernanKernel 2) := by
  have : IsProbabilityMeasure μ := hμ ▸ hf.isProbabilityMeasure_withDensity
  have h1 : secondCentralMomentKernelLaw μ =
      ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) := by
    rw [secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ,
      hf.map_halfSqDiff_cond_lt_eq_withDensity hμ]
  exact ⟨h1, h1.trans (cond_pi_fin_two_lt_map_heffernanKernel_two_eq μ).symm⟩

/-- `secondCentralMomentKernelLaw μ` assigns zero mass to `(-∞, 0]` for any unimodal density `f`. -/
theorem secondCentralMomentKernelLaw_measure_Iic_zero_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    secondCentralMomentKernelLaw μ (Set.Iic 0) = 0 := by
  rw [secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ,
    withDensity_apply _ measurableSet_Iic,
    lintegral_eq_zero_iff
      hf.isSymmUnimodalPDF_diffConvDensity.measurable_halfSqDiffDensity.ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
  simp [halfSqDiffDensity_of_nonpos _ hw]

/-- `secondCentralMomentKernelLaw μ` assigns zero mass to `(-∞, 0)` for any unimodal density `f`. -/
theorem secondCentralMomentKernelLaw_measure_Iio_zero_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    secondCentralMomentKernelLaw μ (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self
    (secondCentralMomentKernelLaw_measure_Iic_zero_of_isUnimodalPDF hf hμ)

private lemma quantile_levels_mem_Ioo {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : ε ∈ Set.Ioo 0 (1 / (1 + γ))) :
    (1 + γ) * ε < 1 ∧ 1 - ε ∈ Set.Ioo 0 1 ∧ (0 < γ → γ * ε ∈ Set.Ioo 0 1) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hsum_lt : (1 + γ) * ε < 1 := by
    calc (1 + γ) * ε < (1 + γ) * (1 / (1 + γ)) := mul_lt_mul_of_pos_left hε.2 h1γ
      _ = 1 := mul_one_div_cancel h1γ.ne'
  exact ⟨hsum_lt, ⟨by nlinarith [hε.1], by linarith [hε.1]⟩,
    fun hγ_pos ↦ ⟨mul_pos hγ_pos hε.1, by linarith [hε.1]⟩⟩

/-- For all `γ ≥ 0` and `ε ∈ (0, 1 / (1 + γ))`, the lower quantile
`(secondCentralMomentKernelLaw μ).quantile (γ * ε)` is nonnegative. -/
theorem secondCentralMomentKernelLaw_quantile_nonneg_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : ε ∈ Set.Ioo 0 (1 / (1 + γ))) :
    0 ≤ (secondCentralMomentKernelLaw μ).quantile (γ * ε) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  · exact (hf.isSymmUnimodalPDF_diffConvDensity.quantile_withDensity_halfSqDiffDensity_pos
      (secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ)
      ((quantile_levels_mem_Ioo hγ hε).2.2 hγ_pos)).le

/-- For all `γ ≥ 0` and `ε ∈ (0, 1 / (1 + γ))`,
`(secondCentralMomentKernelLaw μ).quantile (γ * ε) ≤
(secondCentralMomentKernelLaw μ).quantile (1 - ε)`. -/
theorem secondCentralMomentKernelLaw_quantile_le_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : ε ∈ Set.Ioo 0 (1 / (1 + γ))) :
    (secondCentralMomentKernelLaw μ).quantile (γ * ε) ≤
      (secondCentralMomentKernelLaw μ).quantile (1 - ε) := by
  obtain ⟨_, h1ε_mem, hγε_fn⟩ := quantile_levels_mem_Ioo hγ hε
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [zero_mul, Measure.quantile_of_nonpos _ le_rfl]
    exact (hf.isSymmUnimodalPDF_diffConvDensity.quantile_withDensity_halfSqDiffDensity_pos
      (secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ) h1ε_mem).le
  · exact Measure.monotoneOn_quantile _ (hγε_fn hγ_pos) h1ε_mem (by linarith)

/-- **Structure and `γ`-Quantile Density Ordering of the Second Central Moment Kernel Distribution**
(`γ ≥ 0`): for any unimodal probability density `f` with induced measure `μ`, the second central
moment kernel law `ν = secondCentralMomentKernelLaw μ` has Lebesgue density
`h₂ = halfSqDiffDensity (diffConvDensity f)`, vanishes on `(-∞, 0]` (`∀ w ≤ 0, h₂ w = 0`,
`ν (Set.Iic 0) = 0`, `ν (Set.Iio 0) = 0`), is antitone on `(0, ∞)`, satisfies
`0 ≤ ν.quantile (γ * ε)` and `ν.quantile (γ * ε) ≤ ν.quantile (1 - ε)` for all `γ ≥ 0` and
`ε ∈ (0, 1 / (1 + γ))`, and satisfies `h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε))`
whenever `0 < ν.quantile (γ * ε)`. -/
theorem secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    let ν := secondCentralMomentKernelLaw μ
    let h₂ := halfSqDiffDensity (diffConvDensity f)
    ν = volume.withDensity (fun w ↦ ENNReal.ofReal (h₂ w)) ∧ (∀ w ≤ 0, h₂ w = 0) ∧
      ν (Set.Iio 0) = 0 ∧ ν (Set.Iic 0) = 0 ∧ AntitoneOn h₂ (Set.Ioi 0) ∧
      (∀ {γ ε : ℝ}, 0 ≤ γ → ε ∈ Set.Ioo 0 (1 / (1 + γ)) →
        0 ≤ ν.quantile (γ * ε) ∧ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) ∧
          (0 < ν.quantile (γ * ε) → h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε)))) := by
  dsimp only
  have hν := secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ
  refine ⟨hν, fun w hw ↦ halfSqDiffDensity_of_nonpos _ hw,
    secondCentralMomentKernelLaw_measure_Iio_zero_of_isUnimodalPDF hf hμ,
    secondCentralMomentKernelLaw_measure_Iic_zero_of_isUnimodalPDF hf hμ,
    hf.isSymmUnimodalPDF_diffConvDensity.halfSqDiffDensity_antitoneOn,
    fun hγ hε ↦ ⟨secondCentralMomentKernelLaw_quantile_nonneg_of_isUnimodalPDF hf hμ hγ hε,
      secondCentralMomentKernelLaw_quantile_le_of_isUnimodalPDF hf hμ hγ hε, fun hq ↦
        (hf.isSymmUnimodalPDF_diffConvDensity.halfSqDiffDensity_quantile_ordering
          hν hγ hε hq).2.2⟩⟩

/-- Unconditional `γ > 0` specialization of
`secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF`: for every `γ > 0` and
`ε ∈ (0, 1 / (1 + γ))`, `0 < ν.quantile (γ * ε) ≤ ν.quantile (1 - ε)` and
`h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε))` hold automatically. -/
theorem secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF {f : ℝ → ℝ} {m : ℝ}
    (hf : IsUnimodalPDF f m) {μ : Measure ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 (1 / (1 + γ))) :
    let ν := secondCentralMomentKernelLaw μ; let h₂ := halfSqDiffDensity (diffConvDensity f)
    0 < ν.quantile (γ * ε) ∧ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) ∧
      h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε)) := by
  have hν := secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ
  have hord := hf.isSymmUnimodalPDF_diffConvDensity.halfSqDiffDensity_quantile_ordering_of_pos
    hν hγ hε
  exact ⟨hf.isSymmUnimodalPDF_diffConvDensity.quantile_withDensity_halfSqDiffDensity_pos
    hν ((quantile_levels_mem_Ioo hγ.le hε).2.2 hγ), hord.2.1, hord.2.2⟩

/-! ### 4. Concrete Asymmetric Exponential and Symmetric Gaussian Non-Vacuity Witnesses -/

/-- Concrete intended-domain instantiation on the asymmetric unit-rate exponential distribution
`expMeasure 1` (`exponentialPDFReal 1`): its second central moment kernel distribution has density
`halfSqDiffDensity (diffConvDensity (exponentialPDFReal 1))`, vanishes on `(-∞, 0]`, is antitone on
`(0, ∞)`, and satisfies the unconditional `γ`-quantile density ordering for all `γ > 0` and
`ε ∈ (0, 1 / (1 + γ))`. -/
theorem secondCentralMomentKernelLaw_expMeasure_one_gamma_ordered :
    let ν := secondCentralMomentKernelLaw (expMeasure 1)
    let h₂ := halfSqDiffDensity (diffConvDensity (exponentialPDFReal 1))
    ν = volume.withDensity (fun w ↦ ENNReal.ofReal (h₂ w)) ∧
      ν (Set.Iic 0) = 0 ∧ AntitoneOn h₂ (Set.Ioi 0) ∧
      (∀ {γ ε : ℝ}, 0 < γ → ε ∈ Set.Ioo 0 (1 / (1 + γ)) →
        0 < ν.quantile (γ * ε) ∧ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) ∧
          h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε))) := by
  have hf := isUnimodalPDF_exponentialPDFReal (r := 1) one_pos
  have hmain :=
    secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF hf (μ := expMeasure 1) rfl
  exact ⟨hmain.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    fun hγ hε ↦ secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF hf rfl hγ hε⟩

/-- Concrete intended-domain instantiation on the standard Gaussian distribution
`gaussianReal 0 1` (`gaussianPDFReal 0 1`): its second central moment kernel distribution has
density `halfSqDiffDensity (diffConvDensity (gaussianPDFReal 0 1))`, vanishes on `(-∞, 0]`, is
antitone on `(0, ∞)`, and satisfies the unconditional `γ`-quantile density ordering for all `γ > 0`
and `ε ∈ (0, 1 / (1 + γ))`. -/
theorem secondCentralMomentKernelLaw_gaussianReal_zero_one_gamma_ordered :
    let ν := secondCentralMomentKernelLaw (gaussianReal 0 1)
    let h₂ := halfSqDiffDensity (diffConvDensity (gaussianPDFReal 0 1))
    ν = volume.withDensity (fun w ↦ ENNReal.ofReal (h₂ w)) ∧
      ν (Set.Iic 0) = 0 ∧ AntitoneOn h₂ (Set.Ioi 0) ∧
      (∀ {γ ε : ℝ}, 0 < γ → ε ∈ Set.Ioo 0 (1 / (1 + γ)) →
        0 < ν.quantile (γ * ε) ∧ ν.quantile (γ * ε) ≤ ν.quantile (1 - ε) ∧
          h₂ (ν.quantile (1 - ε)) ≤ h₂ (ν.quantile (γ * ε))) := by
  have hf := isUnimodalPDF_gaussianPDFReal 0 (v := 1) one_pos
  have hμ : gaussianReal 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hmain := secondCentralMomentKernelLaw_gamma_ordered_of_isUnimodalPDF hf hμ
  exact ⟨hmain.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    fun hγ hε ↦ secondCentralMomentKernelLaw_gamma_ordered_of_pos_of_isUnimodalPDF hf hμ hγ hε⟩

/-- **Left-endpoint pole of `halfSqDiffDensity`**: if `g : ℝ → ℝ` is continuous at `0` with
`0 < g 0`, then `halfSqDiffDensity g w → +∞` as `w → 0⁺`, explaining why the `γ = 0` lower
quantile `0` hits a `+∞` pole rather than a finite real density value. -/
theorem tendsto_halfSqDiffDensity_atTop_of_continuousAt_pos {g : ℝ → ℝ}
    (hg_cont : ContinuousAt g 0) (hg_pos : 0 < g 0) :
    Tendsto (halfSqDiffDensity g) (𝓝[>] 0) atTop := by
  have hsqrt_gt : Tendsto (fun w : ℝ ↦ √(2 * w)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun w hw ↦ Real.sqrt_pos.mpr (by linarith [hw.out])⟩
    have h0 : Tendsto (fun w : ℝ ↦ √(2 * w)) (𝓝 0) (𝓝 (√(2 * 0))) :=
      (continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
    simpa only [mul_zero, Real.sqrt_zero] using h0.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun w : ℝ ↦ 2 * g (√(2 * w))) (𝓝[>] 0) (𝓝 (2 * g 0)) :=
    (hg_cont.tendsto.comp (hsqrt_gt.mono_right nhdsWithin_le_nhds)).const_mul 2
  have hinv : Tendsto (fun w : ℝ ↦ (√(2 * w))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_gt
  have hmul : Tendsto (fun w : ℝ ↦ 2 * g (√(2 * w)) * (√(2 * w))⁻¹) (𝓝[>] 0) atTop :=
    hnum.pos_mul_atTop (by positivity) hinv
  refine hmul.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with w hw
  rw [halfSqDiffDensity_of_pos g hw, div_eq_mul_inv]

/-- **Gaussian `w → 0⁺` density pole at the `γ = 0` boundary**: on the standard Gaussian law
`gaussianReal 0 1`, `halfSqDiffDensity (diffConvDensity (gaussianPDFReal 0 1)) w → +∞` as
`w → 0⁺`. -/
theorem tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop :
    Tendsto (halfSqDiffDensity (diffConvDensity (gaussianPDFReal 0 1))) (𝓝[>] 0) atTop := by
  have hf := isUnimodalPDF_gaussianPDFReal 0 (v := 1) one_pos
  have hbound : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 0) :=
    hf.integrable.mul_const _
  have hcont : Continuous (diffConvDensity (gaussianPDFReal 0 1)) := by
    rw [diffConvDensity_def]
    refine continuous_of_dominated
      (F := fun z x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (x - z))
      (bound := fun x ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 0) ?_ ?_ hbound ?_
    · intro z
      exact (hf.measurable.mul
        (hf.measurable.comp (measurable_id.sub_const z))).aestronglyMeasurable
    · intro z
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg x) (hf.nonneg _))]
      exact mul_le_mul_of_nonneg_left (hf.le_mode (x - z)) (hf.nonneg x)
    · filter_upwards with x
      have hgauss : Continuous (gaussianPDFReal 0 1) := by
        unfold gaussianPDFReal
        fun_prop
      exact continuous_const.mul (hgauss.comp (continuous_const.sub continuous_id))
  have hg_pos : 0 < diffConvDensity (gaussianPDFReal 0 1) 0 := by
    rw [diffConvDensity_apply]
    have hintg : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (x - 0)) := by
      refine hbound.mono'
        ((hf.measurable.mul (hf.measurable.comp (measurable_id.sub_const 0))).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg x) (hf.nonneg _))]
      exact mul_le_mul_of_nonneg_left (hf.le_mode (x - 0)) (hf.nonneg x)
    rw [integral_pos_iff_support_of_nonneg
      (fun x ↦ mul_nonneg (hf.nonneg x) (hf.nonneg _)) hintg]
    have hsupp : Function.support (fun x : ℝ ↦
        gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (x - 0)) = Set.univ := by
      ext x
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, Set.mem_univ, iff_true]
      exact ⟨(gaussianPDFReal_pos 0 1 x one_ne_zero).ne',
        (gaussianPDFReal_pos 0 1 (x - 0) one_ne_zero).ne'⟩
    rw [hsupp]
    simp
  exact tendsto_halfSqDiffDensity_atTop_of_continuousAt_pos hcont.continuousAt hg_pos

/-- **Boundary failure of real-valued density ordering at `γ = 0` (`w = 0`) on `gaussianReal 0 1`**:
at `γ = 0` and `ε = 1 / 2 ∈ (0, 1 / (1 + 0))`, the lower quantile level `0 * (1 / 2) = 0` reaches
the left support endpoint `0`, where `h₂` diverges to `+∞` as `w → 0⁺`
(`tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop`). Consequently, for every real-valued
function `f : ℝ → ℝ` agreeing with `h₂` on `(0, ∞)` (including `h₂` itself), there exists
`w ∈ Set.Ioo 0 (ν.quantile (1 - 1 / 2))` with `f 0 < f w` (so `f` cannot be antitone on
`[0, ∞)` or bounded above by `f 0` near `0`). -/
theorem secondCentralMomentKernelLaw_gaussianReal_zero_one_zero_boundary_failure :
    let ν := secondCentralMomentKernelLaw (gaussianReal 0 1)
    let h₂ := halfSqDiffDensity (diffConvDensity (gaussianPDFReal 0 1))
    (0 : ℝ) ∈ Set.Ici 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 (1 / (1 + (0 : ℝ))) ∧
      ∀ f : ℝ → ℝ, (∀ w > 0, f w = h₂ w) →
        ∃ w ∈ Set.Ioo 0 (ν.quantile (1 - (1 / 2 : ℝ))), f 0 < f w := by
  dsimp only
  refine ⟨le_rfl, ⟨by norm_num, by norm_num⟩, fun f hf_eq ↦ ?_⟩
  have hf := isUnimodalPDF_gaussianPDFReal 0 (v := 1) one_pos
  have hμ : gaussianReal 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hν := secondCentralMomentKernelLaw_eq_withDensity_of_isUnimodalPDF hf hμ
  have hq_pos : 0 < (secondCentralMomentKernelLaw (gaussianReal 0 1)).quantile (1 - (1 / 2 : ℝ)) :=
    hf.isSymmUnimodalPDF_diffConvDensity.quantile_withDensity_halfSqDiffDensity_pos
      hν ⟨by norm_num, by norm_num⟩
  have hev_lt : ∀ᶠ w in 𝓝[>] (0 : ℝ),
      w < (secondCentralMomentKernelLaw (gaussianReal 0 1)).quantile (1 - (1 / 2 : ℝ)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hq_pos)
  have hev_gt : ∀ᶠ w in 𝓝[>] (0 : ℝ),
      f 0 < halfSqDiffDensity (diffConvDensity (gaussianPDFReal 0 1)) w :=
    tendsto_halfSqDiffDensity_gaussianReal_zero_one_atTop (Ioi_mem_atTop (f 0))
  obtain ⟨w, hw_pos, hw_lt, hw_gt⟩ := (eventually_mem_nhdsWithin.and (hev_lt.and hev_gt)).exists
  exact ⟨w, ⟨hw_pos, hw_lt⟩, (hf_eq w hw_pos).symm ▸ hw_gt⟩

end SecondCentralMomentKernelLaw

end Papers.arxiv_2403_14570
