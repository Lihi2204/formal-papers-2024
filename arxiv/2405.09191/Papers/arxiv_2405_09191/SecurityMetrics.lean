module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Amaithi Rajan, Vetriselvi V,
   "QMedShield: A Novel Quantum Chaos-based Image Encryption Scheme for Secure Medical Image
   Storage in the Cloud", arXiv:2405.09191, https://arxiv.org/abs/2405.09191, DOI:
   https://doi.org/10.1080/09500340.2024.2436521. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.ChiSquare
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.FinEnum
public import Papers.arxiv_2405_09191.BitPlaneDNA

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Security and Error Metrics for QMedShield

Formalizes Section 5 (Experimental Results and Analysis: Key Space Analysis, Chi-Square Test,
Pixel Correlation Analysis, Differential Attack Analysis NPCR/UACI, Entropy Analysis, and
Error Metrics MAE/MSE/RMSE/PSNR; Equations 13–25 and Tables 4–8, `main.tex:468-791`) from
`arXiv:2405.09191`, reusing canonical upstream `CslibFrontier` and `Mathlib` probability,
entropy, chi-square divergence, and Hamming-distance carriers.

## Main definitions

- `pixelHistPMF`, `pixelCount`: empirical pixel-intensity distribution `PMF (BitVec 8)` and
  histogram counts of an 8-bit grayscale image.
- `chiSquareStat`, `imageChiSquare`: Pearson $\chi^2$ histogram-uniformity statistic
  (Equation 13, `main.tex:581`).
- `sampleMean`, `sampleVar`, `sampleCov`, `pearsonCorr`, `literalEq17Corr`: sample moments and
  Pearson correlation (Equations 14–17, `main.tex:607-616`).
- `npcr`, `literalEq19NPCR`, `uaci`, `literalEq20UACI`: differential-attack metrics NPCR and
  UACI (Equations 18–20, `main.tex:685-720`).
- `imageEntropy`: base-2 Shannon entropy of an 8-bit grayscale image via
  `Cslib.Probability.PMF.entropy` (Equation 21, `main.tex:726`).
- `mae`, `mse`, `rmse`, `psnr`: image error metrics (Equations 22–25, `main.tex:756-771`).

## Main results

- `keySpace_literal_mul_ne` and `keySpace_power_eq_and_gt`: formalization note and sharp
  repair for Section 5.2 (`main.tex:470`), distinguishing `2^52 * 11 < 2^128` from
  `(2^52)^11 = 2^572 > 2^128`.
- `imageChiSquare_eq_card_mul_pmfChiSquare`, `imageChiSquare_eq_zero_iff_uniform`,
  `imageChiSquare_dist_bound`: exact bridge from Equation (13) to
  `Cslib.Probability.PMF.chiSquare` and statistical distance bound from uniform.
- `sampleCov_sq_le`, `abs_pearsonCorr_le_one`, `pearsonCorr_self`, `literalEq17Corr_counterexample`:
  Cauchy–Schwarz correlation bounds for repaired Pearson correlation, and concrete counterexample
  to literal Equation (17) (which omits square roots and yields `ρ_{xx} = 4 > 1`).
- `npcr_bounds`, `literalEq19NPCR_add_npcr`, `uaci_bounds`, `literalEq20UACI_counterexamples`:
  bounds and formalization notes for Equations (18)–(20).
- `imageEntropy_nonneg`, `imageEntropy_le_eight`, `imageEntropy_eq_eight_of_uniform`,
  `imageEntropy_comp_injective`, `literalEq21_uniform_base2_lt_table7`,
  `naturalLog_256_lt_six`: exact `[0, 8]` entropy range via `Cslib.Probability.PMF.entropy`
  plus formalization notes on the summation range and logarithm base in Equation (21).
- `mae_le_rmse`, `not_exists_images_mae_gt_rmse`, `psnr_antitone_mse`: Cauchy–Schwarz proof
  that `MAE ≤ RMSE` universally, showing that Table 8's reported `MAE > RMSE` values
  (`main.tex:783-788`) cannot be realized simultaneously by any pair of grayscale images.
-/

public section

namespace Papers.arxiv_2405_09191

open Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ### Section 5.2: Key Space Analysis (`main.tex:468-471`) -/

/-- Formalization note on Section 5.2 (`main.tex:470`): literal multiplication `2^52 * 11` does
not equal `2^572` and is strictly below the `2^128` brute-force threshold. -/
theorem keySpace_literal_mul_ne :
    (2 : ℕ) ^ 52 * 11 ≠ 2 ^ 572 ∧ (2 : ℕ) ^ 52 * 11 < 2 ^ 128 := by
  have h12 : (1 : ℕ) < 2 := Nat.one_lt_two
  have hlt128 : (2 : ℕ) ^ 52 * 11 < 2 ^ 128 := by
    calc
      (2 : ℕ) ^ 52 * 11 < 2 ^ 52 * 2 ^ 4 :=
        Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
      _ = 2 ^ 56 := by rw [← pow_add]
      _ < 2 ^ 128 := Nat.pow_lt_pow_right h12 (by decide)
  have hlt572 : (2 : ℕ) ^ 128 < 2 ^ 572 :=
    pow_lt_pow_right₀ h12 (by decide)
  exact ⟨ne_of_lt (lt_trans hlt128 hlt572), hlt128⟩

/-- Sharp repair for Section 5.2 (`main.tex:470`): the Cartesian product of 11 independent
52-bit double-precision keys has cardinality `(2^52)^11 = 2^572 > 2^128`. -/
theorem keySpace_power_eq_and_gt :
    ((2 : ℕ) ^ 52) ^ 11 = 2 ^ 572 ∧ (2 : ℕ) ^ 128 < ((2 : ℕ) ^ 52) ^ 11 := by
  have heq : ((2 : ℕ) ^ 52) ^ 11 = 2 ^ 572 := by
    rw [← pow_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact pow_lt_pow_right₀ Nat.one_lt_two (by decide)

/-- Under decimal precision `10⁻¹⁴` (`main.tex:470`), 11 independent keys likewise provide
`(10^14)^11 > 2^128` distinct key combinations. -/
theorem keySpace_decimal_precision_gt :
    (2 : ℕ) ^ 128 < ((10 : ℕ) ^ 14) ^ 11 := by
  have h8 : (2 : ℕ) ^ 3 < 10 := by decide
  have h14 : ((2 : ℕ) ^ 3) ^ 14 < 10 ^ 14 := Nat.pow_lt_pow_left h8 (by decide)
  have h11 : (((2 : ℕ) ^ 3) ^ 14) ^ 11 < (10 ^ 14) ^ 11 := Nat.pow_lt_pow_left h14 (by decide)
  have hpow : (2 : ℕ) ^ (3 * 14 * 11) = (((2 : ℕ) ^ 3) ^ 14) ^ 11 := by
    rw [pow_mul, pow_mul]
  calc
    (2 : ℕ) ^ 128 < 2 ^ (3 * 14 * 11) := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
    _ = (((2 : ℕ) ^ 3) ^ 14) ^ 11 := hpow
    _ < (10 ^ 14) ^ 11 := h11

/-! ### Section 5.4–5.5: Pixel Histogram and Chi-Square Uniformity Test (Equation 13) -/

/-- Empirical pixel-intensity probability mass function `PMF (BitVec 8)` of an 8-bit grayscale
image over a finite nonempty pixel domain `ι`. -/
noncomputable def pixelHistPMF {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) : PMF (BitVec 8) :=
  (PMF.uniformOfFintype ι).map img

/-- Histogram count `OB_k` of pixels in `img` having 8-bit intensity `k`. -/
def pixelCount {ι : Type*} [Fintype ι] (img : GrayscaleImage ι) (k : BitVec 8) : ℕ :=
  (Finset.univ.filter fun p ↦ img p = k).card

/-- Exact relation between `pixelHistPMF` probabilities and histogram counts `OB_k / |ι|`. -/
theorem pixelHistPMF_toReal_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) (k : BitVec 8) :
    ((pixelHistPMF img) k).toReal = (pixelCount img k : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card ι : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have happly : (pixelHistPMF img) k =
      (pixelCount img k : ENNReal) * (Fintype.card ι : ENNReal)⁻¹ := by
    simp only [pixelHistPMF, PMF.map_apply, PMF.uniformOfFintype_apply, pixelCount]
    rw [tsum_fintype, ← Finset.sum_filter (p := fun p ↦ k = img p)]
    have hfilt : Finset.univ.filter (fun p ↦ k = img p) =
        Finset.univ.filter (fun p ↦ img p = k) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [happly, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- General Pearson chi-square statistic (Equation 13, `main.tex:581`):
`χ² = ∑_{k=0}^{255} (OB_k - EX_k)² / EX_k`. -/
noncomputable def chiSquareStat (ob ex : BitVec 8 → ℝ) : ℝ :=
  ∑ k : BitVec 8, (ob k - ex k) ^ 2 / ex k

/-- Image histogram chi-square uniformity statistic against the uniform expectation
`EX_k = |ι| / 256` (Equation 13, `main.tex:581-583`). -/
noncomputable def imageChiSquare {ι : Type*} [Fintype ι] (img : GrayscaleImage ι) : ℝ :=
  chiSquareStat (fun k ↦ (pixelCount img k : ℝ)) (fun _ ↦ (Fintype.card ι : ℝ) / 256)

/-- Nonnegativity of the Pearson chi-square statistic whenever all expected counts are positive. -/
theorem chiSquareStat_nonneg {ob ex : BitVec 8 → ℝ} (hex : ∀ k, 0 < ex k) :
    0 ≤ chiSquareStat ob ex :=
  Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hex k).le

/-- The chi-square statistic vanishes if and only if observed counts match expected counts
identically across all 256 gray levels. -/
theorem chiSquareStat_eq_zero_iff {ob ex : BitVec 8 → ℝ} (hex : ∀ k, 0 < ex k) :
    chiSquareStat ob ex = 0 ↔ ∀ k, ob k = ex k := by
  unfold chiSquareStat
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hex k).le]
  constructor
  · intro h k
    have hk := h k (Finset.mem_univ k)
    rw [div_eq_zero_iff] at hk
    rcases hk with hsq | h0
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd h0 (hex k).ne'
  · intro h k _
    rw [h k, sub_self, zero_pow (by norm_num), zero_div]

private theorem card_bitVec8 : Fintype.card (BitVec 8) = 256 := by
  rw [Fintype.card_congr Cslib.BitString.equivBitVec.symm, Cslib.BitString.card]
  norm_num

private theorem uniformBitVec8_toReal (k : BitVec 8) :
    ((PMF.uniformOfFintype (BitVec 8)) k).toReal = (1 : ℝ) / 256 := by
  rw [PMF.uniformOfFintype_apply, card_bitVec8]
  norm_num

/-- Exact bridge between Equation (13) and `Cslib.Probability.PMF.chiSquare`:
`imageChiSquare img = |ι| · χ²(pixelHistPMF img, Uniform(BitVec 8))`. -/
theorem imageChiSquare_eq_card_mul_pmfChiSquare {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) :
    imageChiSquare img =
      (Fintype.card ι : ℝ) *
        PMF.chiSquare (pixelHistPMF img) (PMF.uniformOfFintype (BitVec 8)) := by
  have hsupp : (pixelHistPMF img).support ⊆ (PMF.uniformOfFintype (BitVec 8)).support := by
    intro k _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply, card_bitVec8]
    norm_num
  rw [PMF.chiSquare_eq_sum hsupp, Finset.mul_sum]
  unfold imageChiSquare chiSquareStat
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pixelHistPMF_toReal_eq, uniformBitVec8_toReal]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hN]

/-- Nonnegativity of `imageChiSquare`. -/
theorem imageChiSquare_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) : 0 ≤ imageChiSquare img := by
  rw [imageChiSquare_eq_card_mul_pmfChiSquare]
  exact mul_nonneg (Nat.cast_nonneg _) (PMF.chiSquare_nonneg _ _)

/-- `imageChiSquare img = 0` if and only if the empirical histogram is perfectly uniform. -/
theorem imageChiSquare_eq_zero_iff_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) :
    imageChiSquare img = 0 ↔ pixelHistPMF img = PMF.uniformOfFintype (BitVec 8) := by
  have hsupp : (pixelHistPMF img).support ⊆ (PMF.uniformOfFintype (BitVec 8)).support := by
    intro k _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply, card_bitVec8]
    norm_num
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [imageChiSquare_eq_card_mul_pmfChiSquare, mul_eq_zero, or_iff_right hN,
    PMF.chiSquare_eq_zero_iff hsupp]

/-- Statistical distance from uniform is bounded by `√(imageChiSquare img / |ι|) / 2`,
connecting Equation (13) to `Cslib.Probability.PMF.dist_le_sqrt_chiSquare_div_two`. -/
theorem imageChiSquare_dist_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) :
    dist (pixelHistPMF img) (PMF.uniformOfFintype (BitVec 8)) ≤
      Real.sqrt (imageChiSquare img / (Fintype.card ι : ℝ)) / 2 := by
  have hsupp : (pixelHistPMF img).support ⊆ (PMF.uniformOfFintype (BitVec 8)).support := by
    intro k _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply, card_bitVec8]
    norm_num
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [imageChiSquare_eq_card_mul_pmfChiSquare, mul_div_cancel_left₀ _ hN]
  exact PMF.dist_le_sqrt_chiSquare_div_two hsupp

/-! ### Section 5.6: Pixel Correlation Analysis (Equations 14–17, `main.tex:603-679`) -/

/-- Empirical sample expectation `Exp(x)` (Equation 14, `main.tex:607`). -/
noncomputable def sampleMean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, x i) / (Fintype.card ι : ℝ)

/-- Empirical sample variance `D(x)` (Equation 15, `main.tex:610`). -/
noncomputable def sampleVar {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, (x i - sampleMean x) ^ 2) / (Fintype.card ι : ℝ)

/-- Empirical sample covariance `Cov(x, y)` (Equation 16, `main.tex:613`). -/
noncomputable def sampleCov {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  (∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / (Fintype.card ι : ℝ)

/-- Canonical Pearson correlation coefficient `ρ_{xy} = Cov(x, y) / (√D(x) √D(y))`
(sharp repair of Equation 17, `main.tex:616`). -/
noncomputable def pearsonCorr {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  sampleCov x y / (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y))

/-- Verbatim Equation (17) (`main.tex:616`): `Cov(x, y) / (D(x) · D(y))`, omitting square roots
in the denominator. -/
noncomputable def literalEq17Corr {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  sampleCov x y / (sampleVar x * sampleVar y)

/-- Sample variance is nonnegative. -/
theorem sampleVar_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sampleVar x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Sample covariance of `x` with itself equals sample variance `D(x)`. -/
theorem sampleCov_self {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleCov x x = sampleVar x := by
  simp only [sampleCov, sampleVar, sq]

/-- Sample covariance is symmetric. -/
theorem sampleCov_symm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCov x y = sampleCov y x := by
  unfold sampleCov
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Cauchy–Schwarz inequality for empirical covariance: `Cov(x, y)² ≤ D(x) D(y)`. -/
theorem sampleCov_sq_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCov x y ^ 2 ≤ sampleVar x * sampleVar y := by
  unfold sampleCov sampleVar
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x i - sampleMean x)
      (fun i ↦ y i - sampleMean y))
    (sq_nonneg _)

/-- Canonical Pearson correlation always satisfies `|ρ_{xy}| ≤ 1` when variances are positive. -/
theorem abs_pearsonCorr_le_one {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : 0 < sampleVar x) (hy : 0 < sampleVar y) :
    |pearsonCorr x y| ≤ 1 := by
  unfold pearsonCorr
  have hden : 0 < Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y) :=
    mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have hsq : |sampleCov x y| ^ 2 ≤ (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
    exact sampleCov_sq_le x y
  nlinarith [abs_nonneg (sampleCov x y)]

/-- Canonical Pearson self-correlation equals `1` whenever `D(x) > 0`. -/
theorem pearsonCorr_self {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : 0 < sampleVar x) :
    pearsonCorr x x = 1 := by
  unfold pearsonCorr
  rw [sampleCov_self, Real.mul_self_sqrt hx.le, div_self hx.ne']

/-- Positive affine rescaling invariance of canonical Pearson correlation. -/
theorem pearsonCorr_affine_left {ι : Type*} [Fintype ι] [Nonempty ι] {x y : ι → ℝ}
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    pearsonCorr (fun i ↦ a * x i + b) y = pearsonCorr x y := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : sampleMean (fun i ↦ a * x i + b) = a * sampleMean x + b := by
    unfold sampleMean
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN]
  have hdev : ∀ i, a * x i + b - sampleMean (fun j ↦ a * x j + b) = a * (x i - sampleMean x) := by
    intro i
    rw [hmean]
    ring
  have hcov : sampleCov (fun i ↦ a * x i + b) y = a * sampleCov x y := by
    unfold sampleCov
    have hsum : ∑ i, (a * x i + b - sampleMean (fun j ↦ a * x j + b)) * (y i - sampleMean y) =
        a * ∑ i, (x i - sampleMean x) * (y i - sampleMean y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdev i]
      ring
    rw [hsum, mul_div_assoc]
  have hvar : sampleVar (fun i ↦ a * x i + b) = a ^ 2 * sampleVar x := by
    unfold sampleVar
    have hsum : ∑ i, (a * x i + b - sampleMean (fun j ↦ a * x j + b)) ^ 2 =
        a ^ 2 * ∑ i, (x i - sampleMean x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdev i, mul_pow]
    rw [hsum, mul_div_assoc]
  unfold pearsonCorr
  rw [hcov, hvar, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_assoc,
    mul_div_mul_left _ _ ha.ne']

/-- Formalization note on Equation (17) (`main.tex:616`): omitting square roots yields
`literalEq17Corr x x = (sampleVar x)⁻¹` instead of `1`. -/
theorem literalEq17Corr_self {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : 0 < sampleVar x) :
    literalEq17Corr x x = (sampleVar x)⁻¹ := by
  unfold literalEq17Corr
  rw [sampleCov_self, div_mul_cancel_left₀ hx.ne']

/-- Concrete counterexample to literal Equation (17) (`main.tex:616`): for `x = ![0, 1]`,
`D(x) = 1 / 4 > 0`, so literal Equation (17) evaluates to `4 > 1`, whereas the repaired
Pearson correlation gives `1`. -/
theorem literalEq17Corr_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    0 < sampleVar x ∧ literalEq17Corr x x = 4 ∧ pearsonCorr x x = 1 := by
  intro x
  have hm : sampleMean x = 1 / 2 := by
    simp [sampleMean, x, Fin.sum_univ_two]
  have hv : sampleVar x = 1 / 4 := by
    simp only [sampleVar, hm, Fintype.card_fin, Fin.sum_univ_two, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hv_pos : 0 < sampleVar x := by rw [hv]; norm_num
  refine ⟨hv_pos, ?_, pearsonCorr_self hv_pos⟩
  rw [literalEq17Corr_self hv_pos, hv]
  norm_num

/-! ### Section 5.7: Differential Attack Metrics — NPCR and UACI (Equations 18–20) -/

/-- Standard Number of Pixel Change Rate (NPCR), expressed via `Mathlib`'s `hammingDist`
(sharp repair of Equations 18–19, `main.tex:685-695`). -/
noncomputable def npcr {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  (hammingDist img₁ img₂ : ℝ) / (Fintype.card ι : ℝ) * 100

/-- Verbatim Equation (19) (`main.tex:689-694`), which assigns `DF(p, q) = 1` when pixels are
equal and `0` when pixels differ (inverted from standard NPCR). -/
noncomputable def literalEq19NPCR {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  ((Finset.univ.filter fun p ↦ img₁ p = img₂ p).card : ℝ) / (Fintype.card ι : ℝ) * 100

/-- Standard NPCR lies in `[0, 100]`. -/
theorem npcr_bounds {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    0 ≤ npcr img₁ img₂ ∧ npcr img₁ img₂ ≤ 100 := by
  unfold npcr
  constructor
  · positivity
  · have hle : (hammingDist img₁ img₂ : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast hammingDist_le_card_fintype (x := img₁) (y := img₂)
    by_cases hN : Fintype.card ι = 0
    · simp [hN]
    · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hdiv : (hammingDist img₁ img₂ : ℝ) / (Fintype.card ι : ℝ) ≤ 1 :=
        (div_le_one hpos).mpr hle
      linarith

/-- Standard NPCR vanishes if and only if the two images are identical. -/
theorem npcr_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    npcr img₁ img₂ = 0 ↔ img₁ = img₂ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold npcr
  rw [mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0), div_eq_zero_iff,
    or_iff_left hN, Nat.cast_eq_zero, hammingDist_eq_zero]

/-- Standard NPCR equals `100` if and only if every pixel changed (`∀ p, img₁ p ≠ img₂ p`). -/
theorem npcr_eq_hundred_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    npcr img₁ img₂ = 100 ↔ ∀ p, img₁ p ≠ img₂ p := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold npcr hammingDist
  constructor
  · intro h p
    have hcard_real : ((Finset.univ.filter fun i ↦ img₁ i ≠ img₂ i).card : ℝ) =
        (Fintype.card ι : ℝ) := by
      have hdiv : ((Finset.univ.filter fun i ↦ img₁ i ≠ img₂ i).card : ℝ) /
          (Fintype.card ι : ℝ) = 1 := by linarith
      exact (div_eq_one_iff_eq hN).mp hdiv
    have hcard : (Finset.univ.filter fun i ↦ img₁ i ≠ img₂ i).card =
        (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      exact Nat.cast_injective (R := ℝ) hcard_real
    have heq : Finset.univ.filter (fun i ↦ img₁ i ≠ img₂ i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    have hp : p ∈ Finset.univ.filter (fun i ↦ img₁ i ≠ img₂ i) := by
      rw [heq]; exact Finset.mem_univ p
    exact (Finset.mem_filter.mp hp).2
  · intro h
    have heq : Finset.univ.filter (fun i ↦ img₁ i ≠ img₂ i) = Finset.univ := by
      ext p; simp [h p]
    rw [heq, Finset.card_univ, div_self hN, one_mul]

/-- Formalization note on Equation (19) (`main.tex:689-694`): literal Equation (19) is the
exact complement `100 - npcr`, so it assigns `100` to identical images and `0` when all pixels
change. -/
theorem literalEq19NPCR_add_npcr {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    literalEq19NPCR img₁ img₂ + npcr img₁ img₂ = 100 := by
  classical
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdisj : Disjoint (Finset.univ.filter fun p ↦ img₁ p = img₂ p)
      (Finset.univ.filter fun p ↦ img₁ p ≠ img₂ p) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
  have hunion : (Finset.univ.filter fun p ↦ img₁ p = img₂ p) ∪
      (Finset.univ.filter fun p ↦ img₁ p ≠ img₂ p) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eq_or_ne (img₁ p) (img₂ p)
  have hsum : (Finset.univ.filter fun p ↦ img₁ p = img₂ p).card +
      (Finset.univ.filter fun p ↦ img₁ p ≠ img₂ p).card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsumR : ((Finset.univ.filter fun p ↦ img₁ p = img₂ p).card : ℝ) +
      (hammingDist img₁ img₂ : ℝ) = (Fintype.card ι : ℝ) := by
    unfold hammingDist
    exact_mod_cast hsum
  unfold literalEq19NPCR npcr
  rw [← add_mul, ← add_div, hsumR, div_self hN, one_mul]

/-- Standard Unified Average Changing Intensity (UACI) with absolute pixel differences
(sharp repair of Equation 20, `main.tex:719`). -/
noncomputable def uaci {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  (∑ p, |((img₁ p).toNat : ℝ) - ((img₂ p).toNat : ℝ)|) /
    (255 * (Fintype.card ι : ℝ)) * 100

/-- Verbatim Equation (20) (`main.tex:719`) omitting the absolute value around
`Med(p, q) - CMed(p, q)`. -/
noncomputable def literalEq20UACI {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  (∑ p, (((img₁ p).toNat : ℝ) - ((img₂ p).toNat : ℝ))) /
    (255 * (Fintype.card ι : ℝ)) * 100

private theorem bitVec8_abs_diff_le_255 (x y : BitVec 8) :
    |((x.toNat : ℝ) - (y.toNat : ℝ))| ≤ 255 := by
  have hx : (x.toNat : ℝ) ≤ 255 := by exact_mod_cast Nat.le_pred_of_lt x.isLt
  have hy : (y.toNat : ℝ) ≤ 255 := by exact_mod_cast Nat.le_pred_of_lt y.isLt
  have hx0 : (0 : ℝ) ≤ (x.toNat : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ (y.toNat : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- Standard UACI lies in `[0, 100]`. -/
theorem uaci_bounds {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    0 ≤ uaci img₁ img₂ ∧ uaci img₁ img₂ ≤ 100 := by
  unfold uaci
  constructor
  · exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
      (by norm_num)
  · by_cases hN : Fintype.card ι = 0
    · simp [hN]
    · have hpos : (0 : ℝ) < 255 * (Fintype.card ι : ℝ) := by
        have : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        positivity
      have hsum : ∑ p : ι, |((img₁ p).toNat : ℝ) - ((img₂ p).toNat : ℝ)| ≤
          255 * (Fintype.card ι : ℝ) := by
        calc
          ∑ p : ι, |((img₁ p).toNat : ℝ) - ((img₂ p).toNat : ℝ)| ≤ ∑ _p : ι, (255 : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ bitVec8_abs_diff_le_255 (img₁ p) (img₂ p)
          _ = 255 * (Fintype.card ι : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have hdiv : (∑ p, |((img₁ p).toNat : ℝ) - ((img₂ p).toNat : ℝ)|) /
          (255 * (Fintype.card ι : ℝ)) ≤ 1 := (div_le_one hpos).mpr hsum
      linarith

/-- Standard UACI vanishes if and only if the two images are identical. -/
theorem uaci_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    uaci img₁ img₂ = 0 ↔ img₁ = img₂ := by
  have hden : (255 * (Fintype.card ι : ℝ)) ≠ 0 := by
    have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    positivity
  unfold uaci
  rw [mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0), div_eq_zero_iff,
    or_iff_left hden, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h
    funext p
    have hp := h p (Finset.mem_univ p)
    rw [abs_eq_zero, sub_eq_zero] at hp
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hp)
  · intro h p _
    rw [h, sub_self, abs_zero]

/-- Formalization note on Equation (20) (`main.tex:719`): without absolute values,
`literalEq20UACI` can be strictly negative (`-100`) and can cancel to `0` on maximally
different images whose standard `uaci` equals `100`. -/
theorem literalEq20UACI_counterexamples :
    literalEq20UACI (fun _ : Fin 1 ↦ 0#8) (fun _ : Fin 1 ↦ 255#8) = -100 ∧
    literalEq20UACI (![0#8, 255#8] : GrayscaleImage (Fin 2)) ![255#8, 0#8] = 0 ∧
    uaci (![0#8, 255#8] : GrayscaleImage (Fin 2)) ![255#8, 0#8] = 100 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [literalEq20UACI]
  · simp [literalEq20UACI, Fin.sum_univ_two]
  · simp only [uaci, Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, BitVec.toNat_ofNat]
    norm_num

/-! ### Section 5.8: Shannon Entropy Analysis (Equation 21, `main.tex:722-750`) -/

/-- Base-2 Shannon entropy `H(img) = -∑_{k=0}^{255} P_k log₂(P_k)` of an 8-bit grayscale image,
reusing `Cslib.Probability.PMF.entropy` (sharp repair of Equation 21, `main.tex:726-730`). -/
noncomputable def imageEntropy {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) : ℝ :=
  PMF.entropy (pixelHistPMF img)

/-- Image Shannon entropy is nonnegative (`main.tex:728-729`). -/
theorem imageEntropy_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) : 0 ≤ imageEntropy img :=
  PMF.entropy_nonneg (pixelHistPMF img)

private theorem logb_two_256 : Real.logb 2 (256 : ℝ) = 8 := by
  have h : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

/-- Image Shannon entropy is bounded above by `8` bits for any 8-bit grayscale image
(`main.tex:728-730`). -/
theorem imageEntropy_le_eight {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) : imageEntropy img ≤ 8 := by
  unfold imageEntropy
  have h := PMF.entropy_le_log_card (pixelHistPMF img)
  rw [card_bitVec8] at h
  simpa only [Nat.cast_ofNat, logb_two_256] using h

/-- An 8-bit grayscale image with uniform pixel histogram achieves the exact maximum entropy
`8` bits (`main.tex:730`). -/
theorem imageEntropy_eq_eight_of_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) (h : pixelHistPMF img = PMF.uniformOfFintype (BitVec 8)) :
    imageEntropy img = 8 := by
  unfold imageEntropy
  rw [h, PMF.entropy_uniform, card_bitVec8]
  simpa only [Nat.cast_ofNat] using logb_two_256

/-- Any constant (solid black or solid white) image has Shannon entropy `0`. -/
theorem imageEntropy_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : BitVec 8) :
    imageEntropy (fun _ : ι ↦ c) = 0 := by
  unfold imageEntropy
  have hpmf : pixelHistPMF (fun _ : ι ↦ c) = PMF.pure c := by
    ext k
    simp only [pixelHistPMF, PMF.map_apply, PMF.pure_apply]
    by_cases hk : k = c
    · subst hk
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [hk]
  rw [hpmf, PMF.entropy_pure]

/-- Any injective pixelwise transformation (such as bit-plane scrambling `scramblePixel σ`
or a fixed-key bijection) leaves the image's Shannon entropy invariant. -/
theorem imageEntropy_comp_injective {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : GrayscaleImage ι) {f : BitVec 8 → BitVec 8} (hf : Function.Injective f) :
    imageEntropy (fun p ↦ f (img p)) = imageEntropy img := by
  unfold imageEntropy
  have hmap : pixelHistPMF (fun p ↦ f (img p)) = (pixelHistPMF img).map f := by
    simp only [pixelHistPMF, PMF.map_comp]
    rfl
  rw [hmap, PMF.entropy_map_of_injective _ hf]

/-- Formalization note on Equation (21) (`main.tex:726`, Table 7 `main.tex:742-747`):
summing `-P_k log₂(P_k)` only over `k = 1..255` (omitting `k = 0`) for a uniform 8-bit
histogram (`P_k = 1 / 256`) yields `255 / 32 = 7.96875`, strictly below every encrypted
entropy in Table 7 (`7.9969`–`7.9971`). -/
theorem literalEq21_uniform_base2_lt_table7 :
    let uniformTrunc : ℝ :=
      -∑ _k : Fin 255, ((1 : ℝ) / 256) * Real.logb 2 ((1 : ℝ) / 256)
    uniformTrunc = 255 / 32 ∧ uniformTrunc < 79969 / 10000 := by
  intro uniformTrunc
  have hlog : Real.logb 2 ((1 : ℝ) / 256) = -8 := by
    rw [one_div, Real.logb_inv, logb_two_256]
  have hval : uniformTrunc = 255 / 32 := by
    dsimp only [uniformTrunc]
    rw [hlog, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Formalization note on Equation (21) (`main.tex:726-730`): under natural logarithm `ln`,
the maximum entropy of an 8-bit image is `ln 256 < 6 < 8`, confirming that Equation (21) uses
base-2 logarithm `log₂`. -/
theorem naturalLog_256_lt_six : Real.log (256 : ℝ) < 6 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h6 : (2.7182818283 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hexp6 : Real.exp 1 ^ 6 = Real.exp 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp6] at h6
  linarith [show (256 : ℝ) < (2.7182818283 : ℝ) ^ 6 by norm_num]

/-! ### Section 5.9: Error Metrics — MAE, MSE, RMSE, PSNR (Equations 22–25 & Table 8) -/

/-- Mean Absolute Error (Equation 22, `main.tex:756`). -/
noncomputable def mae {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  (∑ p, |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)|) / (Fintype.card ι : ℝ)

/-- Mean Squared Error (Equation 23, `main.tex:762`). -/
noncomputable def mse {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  (∑ p, (((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)) ^ 2) / (Fintype.card ι : ℝ)

/-- Root Mean Squared Error (Equation 24, `main.tex:765`). -/
noncomputable def rmse {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) : ℝ :=
  Real.sqrt (mse img₁ img₂)

/-- Peak Signal-to-Noise Ratio in decibels for `m`-bit pixels (Equation 25, `main.tex:771`). -/
noncomputable def psnr (m : ℕ) (mseVal : ℝ) : ℝ :=
  10 * Real.logb 10 (((2 ^ m - 1 : ℕ) : ℝ) ^ 2 / mseVal)

/-- `MAE ∈ [0, 255]` for any 8-bit grayscale images (`main.tex:753` with `m = 8`). -/
theorem mae_bounds {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    0 ≤ mae img₁ img₂ ∧ mae img₁ img₂ ≤ 255 := by
  unfold mae
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  · by_cases hN : Fintype.card ι = 0
    · simp [hN]
    · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [div_le_iff₀ hpos]
      calc
        ∑ p : ι, |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)| ≤ ∑ _p : ι, (255 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ bitVec8_abs_diff_le_255 (img₂ p) (img₁ p)
        _ = 255 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- `MSE ∈ [0, 255²]` for any 8-bit grayscale images. -/
theorem mse_bounds {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    0 ≤ mse img₁ img₂ ∧ mse img₁ img₂ ≤ 255 ^ 2 := by
  unfold mse
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  · by_cases hN : Fintype.card ι = 0
    · simp [hN]
    · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [div_le_iff₀ hpos]
      calc
        ∑ p : ι, (((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)) ^ 2 ≤
            ∑ _p : ι, (255 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (bitVec8_abs_diff_le_255 (img₂ p) (img₁ p)) 2
        _ = 255 ^ 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- `RMSE ∈ [0, 255]` (and in particular `0 ≤ RMSE`, `main.tex:768`). -/
theorem rmse_bounds {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    0 ≤ rmse img₁ img₂ ∧ rmse img₁ img₂ ≤ 255 := by
  unfold rmse
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc
    Real.sqrt (mse img₁ img₂) ≤ Real.sqrt (255 ^ 2) := Real.sqrt_le_sqrt (mse_bounds img₁ img₂).2
    _ = 255 := Real.sqrt_sq (by norm_num)

/-- Exact proportionality relating UACI (Equation 20) to MAE (Equation 22):
`UACI = (MAE / 255) · 100`. -/
theorem uaci_eq_mae_scaled {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    uaci img₁ img₂ = mae img₁ img₂ / 255 * 100 := by
  unfold uaci mae
  have hsum : ∑ p : ι, |((img₁ p).toNat : ℝ) - ((img₂ p).toNat : ℝ)| =
      ∑ p : ι, |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)| :=
    Finset.sum_congr rfl fun p _ ↦ abs_sub_comm _ _
  rw [hsum, div_div, mul_comm (Fintype.card ι : ℝ) 255]

/-- `MAE` vanishes if and only if the two images are identical. -/
theorem mae_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    mae img₁ img₂ = 0 ↔ img₁ = img₂ := by
  rw [← uaci_eq_zero_iff, uaci_eq_mae_scaled]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have : mae img₁ img₂ / 255 = 0 := by linarith
    linarith

/-- `MSE` vanishes if and only if the two images are identical. -/
theorem mse_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    mse img₁ img₂ = 0 ↔ img₁ = img₂ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold mse
  rw [div_eq_zero_iff, or_iff_left hN,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    funext p
    have hp := h p (Finset.mem_univ p)
    rw [sq_eq_zero_iff, sub_eq_zero] at hp
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hp.symm)
  · intro h p _
    rw [h, sub_self, zero_pow (by norm_num)]

/-- `RMSE` vanishes if and only if the two images are identical. -/
theorem rmse_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (img₁ img₂ : GrayscaleImage ι) :
    rmse img₁ img₂ = 0 ↔ img₁ = img₂ := by
  unfold rmse
  rw [Real.sqrt_eq_zero (mse_bounds img₁ img₂).1, mse_eq_zero_iff]

/-- Universal Cauchy–Schwarz / Jensen inequality relating Equation (22) and Equation (24):
`MAE(img₁, img₂) ≤ RMSE(img₁, img₂)` for EVERY pair of 8-bit grayscale images. -/
theorem mae_le_rmse {ι : Type*} [Fintype ι] (img₁ img₂ : GrayscaleImage ι) :
    mae img₁ img₂ ≤ rmse img₁ img₂ := by
  unfold mae rmse mse
  by_cases hN : Fintype.card ι = 0
  · simp [hN]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hcs :
        (∑ p : ι, |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)| * 1) ^ 2 ≤
          (∑ p : ι, |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)| ^ 2) *
            (∑ _p : ι, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p ↦ |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)|) (fun _ ↦ 1)
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
    have hsq : ((∑ p : ι, |((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)|) /
        (Fintype.card ι : ℝ)) ^ 2 ≤
        (∑ p : ι, (((img₂ p).toNat : ℝ) - ((img₁ p).toNat : ℝ)) ^ 2) /
          (Fintype.card ι : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq

/-- Formalization note on Table 8 (`main.tex:783-788`): no pair of grayscale images over ANY
finite pixel domain `ι` can simultaneously satisfy `MAE = a` and `RMSE = b` when `b < a`.
In particular, all six rows of Table 8 (e.g. `BMRI₁`: `MAE = 127.24 > 104.97 = RMSE`) are
mutually inconsistent with Equations (22)–(24). -/
theorem not_exists_images_mae_gt_rmse {ι : Type*} [Fintype ι] {a b : ℝ} (hab : b < a) :
    ¬∃ img₁ img₂ : GrayscaleImage ι, mae img₁ img₂ = a ∧ rmse img₁ img₂ = b := by
  rintro ⟨img₁, img₂, hmae, hrmse⟩
  have h := mae_le_rmse img₁ img₂
  linarith

/-- Concrete instantiation of `not_exists_images_mae_gt_rmse` for Table 8 row `BMRI₁`
(`MAE = 127.24`, `RMSE = 104.97`, `main.tex:783`). -/
theorem table8_bmri1_impossible {ι : Type*} [Fintype ι] :
    ¬∃ img₁ img₂ : GrayscaleImage ι,
      mae img₁ img₂ = 12724 / 100 ∧ rmse img₁ img₂ = 10497 / 100 :=
  not_exists_images_mae_gt_rmse (by norm_num)

/-- PSNR (Equation 25, `main.tex:771`) is antitone in MSE on `(0, ∞)`: smaller MSE yields
higher PSNR. -/
theorem psnr_antitone_mse {m : ℕ} (hm : 1 ≤ m) {mse₁ mse₂ : ℝ}
    (h1 : 0 < mse₁) (hle : mse₁ ≤ mse₂) :
    psnr m mse₂ ≤ psnr m mse₁ := by
  unfold psnr
  have hmax : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) ^ 2 := by
    have hpow : 2 ≤ 2 ^ m := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
      simpa using this
    have hpos : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 ^ m - 1)
    positivity
  have h2 : 0 < mse₂ := lt_of_lt_of_le h1 hle
  have hdiv : ((2 ^ m - 1 : ℕ) : ℝ) ^ 2 / mse₂ ≤ ((2 ^ m - 1 : ℕ) : ℝ) ^ 2 / mse₁ :=
    div_le_div_of_nonneg_left hmax.le h1 hle
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (div_pos hmax h2) hdiv
  linarith

/-- When `MSE` attains its maximum `(2^m - 1)²`, Equation (25) yields `PSNR = 0` dB. -/
theorem psnr_at_max_mse {m : ℕ} (hm : 1 ≤ m) :
    psnr m (((2 ^ m - 1 : ℕ) : ℝ) ^ 2) = 0 := by
  unfold psnr
  have hpow : 2 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
    simpa using this
  have hne : ((2 ^ m - 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 ^ m - 1)
    positivity
  rw [div_self hne, Real.logb_one, mul_zero]

end Papers.arxiv_2405_09191
