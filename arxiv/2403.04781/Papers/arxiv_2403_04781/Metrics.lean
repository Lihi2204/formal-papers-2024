module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Arut Prakash, Aditya Ganesh Kumar, Prabhu
   Shankar K. C., Lithicka Anandavel, Aditya Lakshmi Narayanan, "Selective Encryption using
   Segmentation Mask with Chaotic Henon Map for Multidimensional Medical Images",
   arXiv:2403.04781, https://arxiv.org/abs/2403.04781. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2403_04781.Preprocessing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Image Quality Evaluation Metrics (MSE, RMSE, PSNR, SSIM, UQI)

This module formalizes the image quality evaluation metrics from Section 3.4 and the ideal lossless
benchmarks from Section 6 of Prakash et al., *Selective Encryption using Segmentation Mask with
Chaotic Henon Map for Multidimensional Medical Images* (`arXiv:2403.04781`), over an arbitrary
finite nonempty multidimensional voxel grid `ι`.

It also documents and proves exact counterexamples for three typographical discrepancies in the
display equations of Section 3.4, alongside the canonical Wang–Bovik (2002, 2004) definitions
satisfying every claimed ideal-value property (Sections 3.4 and 6).

## Main definitions

- `Papers.arxiv_2403_04781.mse`, `rmse`: Mean Squared Error and Root Mean Squared Error
  (Section 3.4).
- `Papers.arxiv_2403_04781.psnr`, `psnr8Bit`: extended-real (`EReal`) Peak Signal-to-Noise Ratio
  in decibels (`10 log₁₀(L^2 / MSE)`, taking `⊤` when `MSE = 0`; Sections 3.4 and 6).
- `Papers.arxiv_2403_04781.ssim`, `uqi`: canonical Wang–Bovik Structural Similarity Index Measure
  and Universal Quality Image Index (Sections 3.4 and 6).
- `Papers.arxiv_2403_04781.psnrLiteral`, `ssimLiteral`, `uqiLiteral`: literal renderings of the
  Section 3.4 display equations used solely to state compiling counterexamples.

## Main results

- `mse_eq_zero_iff`, `rmse_eq_zero_iff`, `rmse_triangle`: metric-space properties of `rmse`.
- `mse_eq_sum_filter_of_eq_off`: selective-encryption MSE decomposition restricted to the ROI.
- `psnr_eq_top_iff`, `psnr_strictAnti_mse`, `psnr_eq_twenty_mul_logb_rmse`: ideal value `⊤` iff
  images match, strict anti-monotonicity in distortion (Section 3.4), and dB-RMSE equivalence.
- `uqi_eq_ssim_zero`, `abs_ssim_le_one`, `neg_one_lt_ssim`, `ssim_eq_one_iff`, `abs_uqi_le_one`,
  `uqi_self`: full Wang–Bovik mathematical properties of SSIM and UQI.
- `psnrLiteral_ne_psnr8Bit`, `psnrLiteral_table3_gt_321`, `ssimLiteral_self_ne_one`,
  `ssimLiteral_zero_ne_uqiLiteral`, `uqiLiteral_self_ne_one`: compiling counterexamples for the
  Section 3.4 display-equation discrepancies.
-/

public section

namespace Papers.arxiv_2403_04781

section Metrics

variable {ι : Type*} [Fintype ι]

private lemma card_pos_real_metrics [Nonempty ι] : (0 : ℝ) < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-! ### Mean Squared Error (MSE) and Root Mean Squared Error (RMSE) (Section 3.4) -/

/-- Mean Squared Error between two real-valued multidimensional images `A` and `B`
(Section 3.4). -/
noncomputable def mse (A B : ι → ℝ) : ℝ :=
  (∑ i : ι, (A i - B i) ^ 2) / (Fintype.card ι : ℝ)

/-- Root Mean Squared Error `√(MSE(A, B))` (Section 3.4). -/
noncomputable def rmse (A B : ι → ℝ) : ℝ :=
  Real.sqrt (mse A B)

/-- MSE is always nonnegative. -/
theorem mse_nonneg (A B : ι → ℝ) : 0 ≤ mse A B :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- MSE is symmetric. -/
theorem mse_comm (A B : ι → ℝ) : mse A B = mse B A := by
  unfold mse
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- MSE of an image with itself is zero. -/
@[simp]
theorem mse_self (A : ι → ℝ) : mse A A = 0 := by
  simp [mse]

/-- On a nonempty finite grid, `mse A B = 0` if and only if `A = B`. -/
theorem mse_eq_zero_iff [Nonempty ι] (A B : ι → ℝ) : mse A B = 0 ↔ A = B := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real_metrics
  constructor
  · intro h
    unfold mse at h
    have hsum : ∑ i : ι, (A i - B i) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hpos)
    have hall : ∀ i ∈ (Finset.univ : Finset ι), (A i - B i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
  · rintro rfl
    exact mse_self A

/-- MSE on a two-voxel image `A B : Bool → ℝ`. -/
theorem mse_bool (A B : Bool → ℝ) :
    mse A B = ((A true - B true) ^ 2 + (A false - B false) ^ 2) / 2 := by
  simp [mse]

/-- Selective encryption MSE decomposition: if `A` and `B` agree outside the region where
`mask i = true`, then `mse A B` sums only over the ROI voxels. -/
theorem mse_eq_sum_filter_of_eq_off (mask : ι → Bool) (A B : ι → ℝ)
    (hoff : ∀ i : ι, mask i = false → A i = B i) :
    mse A B =
      (∑ i ∈ Finset.univ.filter (fun p ↦ mask p = true), (A i - B i) ^ 2) /
        (Fintype.card ι : ℝ) := by
  unfold mse
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ mask p = true)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun p ↦ ¬ mask p = true), (A i - B i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hfalse : mask i = false := by
      have hm := (Finset.mem_filter.mp hi).2
      cases h : mask i <;> simp_all
    rw [hoff i hfalse, sub_self, zero_pow two_ne_zero]
  rw [hzero, add_zero]

/-- Pointwise upper bound on MSE: if `|A i - B i| ≤ M` on the ROI and `A i = B i` off the ROI,
then `mse A B ≤ (|ROI| / |ι|) * M^2`. -/
theorem mse_le_of_eq_off_of_bound (mask : ι → Bool) (A B : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hoff : ∀ i : ι, mask i = false → A i = B i)
    (hroi : ∀ i : ι, mask i = true → |A i - B i| ≤ M) :
    mse A B ≤
      ((Finset.univ.filter (fun p ↦ mask p = true)).card : ℝ) / (Fintype.card ι : ℝ) * M ^ 2 := by
  rw [mse_eq_sum_filter_of_eq_off mask A B hoff, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ Finset.univ.filter (fun p ↦ mask p = true), (A i - B i) ^ 2 ≤
      ∑ _i ∈ Finset.univ.filter (fun p ↦ mask p = true), M ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have htrue : mask i = true := (Finset.mem_filter.mp hi).2
    have h1 : |A i - B i| ≤ M := hroi i htrue
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

/-- RMSE is always nonnegative. -/
theorem rmse_nonneg (A B : ι → ℝ) : 0 ≤ rmse A B :=
  Real.sqrt_nonneg _

/-- RMSE is symmetric. -/
theorem rmse_comm (A B : ι → ℝ) : rmse A B = rmse B A := by
  rw [rmse, rmse, mse_comm]

/-- RMSE of an image with itself is zero (Section 6). -/
@[simp]
theorem rmse_self (A : ι → ℝ) : rmse A A = 0 := by
  simp [rmse]

/-- Squaring RMSE recovers MSE. -/
@[simp]
theorem rmse_sq (A B : ι → ℝ) : rmse A B ^ 2 = mse A B :=
  Real.sq_sqrt (mse_nonneg A B)

/-- RMSE equals the square root of MSE (Section 3.4). -/
theorem rmse_eq_sqrt_mse (A B : ι → ℝ) : rmse A B = Real.sqrt (mse A B) := by
  rfl

/-- On a nonempty finite grid, `rmse A B = 0` if and only if `A = B`. -/
theorem rmse_eq_zero_iff [Nonempty ι] (A B : ι → ℝ) : rmse A B = 0 ↔ A = B := by
  rw [rmse, Real.sqrt_eq_zero (mse_nonneg A B), mse_eq_zero_iff]

/-- Triangle inequality for RMSE: `rmse A C ≤ rmse A B + rmse B C`. -/
theorem rmse_triangle (A B C : ι → ℝ) : rmse A C ≤ rmse A B + rmse B C := by
  have h1 : 0 ≤ rmse A B := rmse_nonneg A B
  have h2 : 0 ≤ rmse B C := rmse_nonneg B C
  have h3 : 0 ≤ rmse A C := rmse_nonneg A C
  have hsq : rmse A C ^ 2 ≤ (rmse A B + rmse B C) ^ 2 := by
    rw [rmse_sq, add_sq, rmse_sq, rmse_sq]
    have hcs :
        (∑ i : ι, (A i - B i) * (B i - C i)) ^ 2 ≤
          (∑ i : ι, (A i - B i) ^ 2) * (∑ i : ι, (B i - C i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ A i - B i) (fun i ↦ B i - C i)
    have hsum :
        ∑ i : ι, (A i - C i) ^ 2 =
          (∑ i : ι, (A i - B i) ^ 2) + 2 * (∑ i : ι, (A i - B i) * (B i - C i)) +
            (∑ i : ι, (B i - C i) ^ 2) := by
      have hpt : ∀ i : ι, (A i - C i) ^ 2 =
          (A i - B i) ^ 2 + 2 * ((A i - B i) * (B i - C i)) + (B i - C i) ^ 2 := fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases hcard : (Fintype.card ι : ℝ) = 0
    · simp [mse, rmse, hcard]
    · have hcardPos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hcard)
      have hcross :
          (∑ i : ι, (A i - B i) * (B i - C i)) / (Fintype.card ι : ℝ) ≤ rmse A B * rmse B C := by
        have hsqCross :
            ((∑ i : ι, (A i - B i) * (B i - C i)) / (Fintype.card ι : ℝ)) ^ 2 ≤
              (rmse A B * rmse B C) ^ 2 := by
          rw [mul_pow, rmse_sq, rmse_sq, mse, mse, div_pow, div_mul_div_comm, ← sq]
          exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
        nlinarith [mul_nonneg h1 h2]
      have hdecomp :
          mse A C =
            mse A B + 2 * ((∑ i : ι, (A i - B i) * (B i - C i)) / (Fintype.card ι : ℝ)) +
              mse B C := by
        unfold mse
        rw [hsum]
        ring
      linarith
  nlinarith

/-! ### Peak Signal-to-Noise Ratio (PSNR) (Sections 3.4 and 6) -/

/-- Standard decibel Peak Signal-to-Noise Ratio in `EReal`: `⊤` (`+∞`) when `MSE = 0`, and
`10 * log₁₀(maxVal^2 / MSE)` when `MSE ≠ 0` (Sections 3.4 and 6). -/
noncomputable def psnr (maxVal : ℝ) (A B : ι → ℝ) : EReal :=
  if mse A B = 0 then ⊤
  else ((10 * Real.logb 10 (maxVal ^ 2 / mse A B) : ℝ) : EReal)

/-- 8-bit PSNR with maximum pixel value `255` (Section 3.4). -/
noncomputable abbrev psnr8Bit (A B : ι → ℝ) : EReal :=
  psnr 255 A B

/-- PSNR of an image with itself is `+∞` (`⊤`), matching the ideal lossless value in
Section 6. -/
@[simp]
theorem psnr_self (maxVal : ℝ) (A : ι → ℝ) : psnr maxVal A A = ⊤ := by
  simp [psnr]

/-- 8-bit PSNR of an image with itself is `+∞` (`⊤`, Section 6). -/
theorem psnr8Bit_self (A : ι → ℝ) : psnr8Bit A A = ⊤ :=
  psnr_self 255 A

/-- PSNR is symmetric. -/
theorem psnr_comm (maxVal : ℝ) (A B : ι → ℝ) : psnr maxVal A B = psnr maxVal B A := by
  simp [psnr, mse_comm]

/-- On a nonempty finite grid, `psnr maxVal A B = ⊤` if and only if `A = B`. -/
theorem psnr_eq_top_iff [Nonempty ι] (maxVal : ℝ) (A B : ι → ℝ) :
    psnr maxVal A B = ⊤ ↔ A = B := by
  unfold psnr
  split_ifs with h
  · simp [(mse_eq_zero_iff A B).mp h]
  · simp only [EReal.coe_ne_top, false_iff]
    exact (mse_eq_zero_iff A B).not.mp h

/-- Formula for `psnr` when `mse A B > 0`. -/
theorem psnr_of_pos (maxVal : ℝ) {A B : ι → ℝ} (h : 0 < mse A B) :
    psnr maxVal A B = ((10 * Real.logb 10 (maxVal ^ 2 / mse A B) : ℝ) : EReal) := by
  simp [psnr, ne_of_gt h]

/-- Strict anti-monotonicity of PSNR in MSE: a strictly larger MSE yields a strictly lower PSNR
(Section 3.4: "A lower PSNR value indicates a stronger image encryption method"). -/
theorem psnr_strictAnti_mse {maxVal : ℝ} (hL : 0 < maxVal) {A B A' B' : ι → ℝ}
    (hlt : mse A B < mse A' B') : psnr maxVal A' B' < psnr maxVal A B := by
  have hpos' : 0 < mse A' B' := lt_of_le_of_lt (mse_nonneg A B) hlt
  rw [psnr_of_pos maxVal hpos']
  by_cases hzero : mse A B = 0
  · simp only [psnr, hzero, ↓reduceIte]
    exact EReal.coe_lt_top _
  · have hpos : 0 < mse A B := lt_of_le_of_ne (mse_nonneg A B) (Ne.symm hzero)
    rw [psnr_of_pos maxVal hpos, EReal.coe_lt_coe_iff]
    have hdiv : maxVal ^ 2 / mse A' B' < maxVal ^ 2 / mse A B :=
      div_lt_div_of_pos_left (sq_pos_of_pos hL) hpos hlt
    have hlog : Real.logb 10 (maxVal ^ 2 / mse A' B') < Real.logb 10 (maxVal ^ 2 / mse A B) :=
      Real.logb_lt_logb (by norm_num) (div_pos (sq_pos_of_pos hL) hpos') hdiv
    linarith

/-- Standard dB decomposition `PSNR = 20 log₁₀(L) - 20 log₁₀(RMSE)` for `L > 0` and `MSE > 0`. -/
theorem psnr_eq_twenty_mul_logb_rmse {maxVal : ℝ} (hL : 0 < maxVal) {A B : ι → ℝ}
    (h : 0 < mse A B) :
    psnr maxVal A B =
      ((20 * Real.logb 10 maxVal - 20 * Real.logb 10 (rmse A B) : ℝ) : EReal) := by
  rw [psnr_of_pos maxVal h]
  congr 1
  have hrmsePos : 0 < rmse A B := Real.sqrt_pos.mpr h
  have hsq : maxVal ^ 2 / mse A B = (maxVal / rmse A B) ^ 2 := by
    rw [div_pow, rmse_sq]
  rw [hsq, Real.logb_pow, Real.logb_div (ne_of_gt hL) (ne_of_gt hrmsePos)]
  norm_num
  ring

/-- Literal PSNR display equation from Section 3.4 (`10 * (255^2 / MSE)` without `log₁₀`),
included for the formalization note counterexamples. -/
noncomputable def psnrLiteral (A B : ι → ℝ) : ℝ :=
  10 * (255 ^ 2 / mse A B)

/-- Formalization note (Section 3.4): the literal display formula `10 * (255^2 / MSE)` disagrees
with standard decibel PSNR `10 * log₁₀(255^2 / MSE)` (at `MSE = 255^2`, standard PSNR is `0` dB
whereas `psnrLiteral` evaluates to `10`). -/
theorem psnrLiteral_ne_psnr8Bit :
    let A : Bool → ℝ := fun b ↦ if b then 255 else 0
    let B : Bool → ℝ := fun b ↦ if b then 0 else 255
    ((psnrLiteral A B : ℝ) : EReal) ≠ psnr8Bit A B ∧
      psnrLiteral A B = 10 ∧ psnr8Bit A B = (0 : ℝ) := by
  intro A B
  have hmse : mse A B = 255 ^ 2 := by
    rw [mse_bool]
    simp only [A, B, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hpos : 0 < mse A B := by rw [hmse]; positivity
  have hlit : psnrLiteral A B = 10 := by
    unfold psnrLiteral
    rw [hmse, div_self (by norm_num), mul_one]
  have hstd : psnr8Bit A B = (0 : ℝ) := by
    rw [psnr8Bit, psnr_of_pos 255 hpos, hmse, div_self (by norm_num), Real.logb_one, mul_zero]
  refine ⟨?_, hlit, hstd⟩
  rw [hlit, hstd]
  norm_num

/-- Formalization note (Section 3.4 vs. Table 3): at Table 3's reported `RMSE = 44.998`, the
literal formula `10 * 255^2 / RMSE^2` exceeds `321`, inconsistent with Table 3's reported decibel
value `17.332`. -/
theorem psnrLiteral_table3_gt_321 :
    (321 : ℝ) < 10 * (255 ^ 2 / (44998 / 1000 : ℝ) ^ 2) := by
  norm_num

/-! ### Structural Similarity (SSIM) and Universal Quality Index (UQI) (Section 3.4) -/

/-- Canonical Wang–Bovik (2004) Structural Similarity Index Measure:
`SSIM(A, B) = ((2 μ_A μ_B + C₁)(2 σ_{AB} + C₂)) / ((μ_A^2 + μ_B^2 + C₁)(σ_A^2 + σ_B^2 + C₂))`
(repairing the Section 3.4 denominator typo). -/
noncomputable def ssim (c₁ c₂ : ℝ) (A B : ι → ℝ) : ℝ :=
  ((2 * sampleMean A * sampleMean B + c₁) * (2 * sampleCovariance A B + c₂)) /
    ((sampleMean A ^ 2 + sampleMean B ^ 2 + c₁) *
      (sampleVariance A + sampleVariance B + c₂))

/-- Canonical Wang–Bovik (2002) Universal Quality Image Index:
`UQI(A, B) = (4 μ_A μ_B σ_{AB}) / ((σ_A^2 + σ_B^2)(μ_A^2 + μ_B^2))`
(repairing the Section 3.4 variance-squaring typo). -/
noncomputable def uqi (A B : ι → ℝ) : ℝ :=
  (4 * sampleMean A * sampleMean B * sampleCovariance A B) /
    ((sampleVariance A + sampleVariance B) * (sampleMean A ^ 2 + sampleMean B ^ 2))

/-- UQI is the exact `C₁ = C₂ = 0` specialization of SSIM (Section 3.4). -/
theorem uqi_eq_ssim_zero (A B : ι → ℝ) : uqi A B = ssim 0 0 A B := by
  unfold uqi ssim
  ring

/-- SSIM is symmetric in `A` and `B`. -/
theorem ssim_comm (c₁ c₂ : ℝ) (A B : ι → ℝ) : ssim c₁ c₂ A B = ssim c₁ c₂ B A := by
  unfold ssim
  rw [sampleCovariance_comm A B]
  ring

/-- UQI is symmetric in `A` and `B`. -/
theorem uqi_comm (A B : ι → ℝ) : uqi A B = uqi B A := by
  rw [uqi_eq_ssim_zero, uqi_eq_ssim_zero, ssim_comm]

/-- For `C₁ > 0` and `C₂ > 0`, SSIM of any image with itself is `1` (Section 6). -/
theorem ssim_self {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (A : ι → ℝ) :
    ssim c₁ c₂ A A = 1 := by
  unfold ssim
  rw [sampleCovariance_self]
  have hd1 : 0 < sampleMean A ^ 2 + sampleMean A ^ 2 + c₁ := by positivity
  have hvar : 0 ≤ sampleVariance A := sampleVariance_nonneg A
  have hd2 : 0 < sampleVariance A + sampleVariance A + c₂ := by linarith
  have hden :
      (sampleMean A ^ 2 + sampleMean A ^ 2 + c₁) *
        (sampleVariance A + sampleVariance A + c₂) ≠ 0 :=
    ne_of_gt (mul_pos hd1 hd2)
  rw [div_eq_one_iff_eq hden]
  ring

/-- For any image with nonzero mean and nonzero variance, `UQI(A, A) = 1` (Section 6). -/
theorem uqi_self {A : ι → ℝ} (hmean : sampleMean A ≠ 0) (hvar : sampleVariance A ≠ 0) :
    uqi A A = 1 := by
  unfold uqi
  rw [sampleCovariance_self]
  have hvpos : 0 < sampleVariance A :=
    lt_of_le_of_ne (sampleVariance_nonneg A) (Ne.symm hvar)
  have hmpos : 0 < sampleMean A ^ 2 := sq_pos_of_ne_zero hmean
  have hden : (sampleVariance A + sampleVariance A) * (sampleMean A ^ 2 + sampleMean A ^ 2) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  rw [div_eq_one_iff_eq hden]
  ring

/-- Without stabilization (`C₂ = 0`), SSIM on a constant image degenerates to `0` rather than `1`.
-/
theorem ssim_const_zero_right [Nonempty ι] (c₁ c : ℝ) :
    ssim c₁ 0 (fun _ : ι ↦ c) (fun _ : ι ↦ c) = 0 := by
  simp [ssim]

/-- Luminance factor bound: for `c₁ > 0`, `|2 μ_A μ_B + c₁| ≤ μ_A^2 + μ_B^2 + c₁`. -/
private lemma abs_luminance_le {c₁ : ℝ} (hc₁ : 0 < c₁) (x y : ℝ) :
    |2 * x * y + c₁| ≤ x ^ 2 + y ^ 2 + c₁ := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-- Luminance factor strict lower bound: for `c₁ > 0`, `-(μ_A^2 + μ_B^2 + c₁) < 2 μ_A μ_B + c₁`. -/
private lemma neg_lt_luminance {c₁ : ℝ} (hc₁ : 0 < c₁) (x y : ℝ) :
    -(x ^ 2 + y ^ 2 + c₁) < 2 * x * y + c₁ := by
  nlinarith [sq_nonneg (x + y)]

/-- Contrast-structure factor bound: for `c₂ > 0`,
`|2 Cov(A, B) + c₂| ≤ Var(A) + Var(B) + c₂`. -/
private lemma abs_contrast_le {c₂ : ℝ} (hc₂ : 0 < c₂) (A B : ι → ℝ) :
    |2 * sampleCovariance A B + c₂| ≤ sampleVariance A + sampleVariance B + c₂ := by
  have hcs := two_mul_abs_sampleCovariance_le A B
  have h1 : |2 * sampleCovariance A B| = 2 * |sampleCovariance A B| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |2 * sampleCovariance A B + c₂|
      ≤ |2 * sampleCovariance A B| + |c₂| := abs_add_le _ _
    _ = 2 * |sampleCovariance A B| + c₂ := by rw [h1, abs_of_pos hc₂]
    _ ≤ sampleVariance A + sampleVariance B + c₂ := by linarith

/-- Contrast-structure strict lower bound: for `c₂ > 0`,
`-(Var(A) + Var(B) + c₂) < 2 Cov(A, B) + c₂`. -/
private lemma neg_lt_contrast {c₂ : ℝ} (hc₂ : 0 < c₂) (A B : ι → ℝ) :
    -(sampleVariance A + sampleVariance B + c₂) < 2 * sampleCovariance A B + c₂ := by
  have hadd : 0 ≤ sampleVariance (fun i ↦ A i + B i) := sampleVariance_nonneg _
  rw [sampleVariance_add] at hadd
  linarith

/-- For `C₁ > 0` and `C₂ > 0`, SSIM is always bounded in magnitude by `1`: `|SSIM(A, B)| ≤ 1`. -/
theorem abs_ssim_le_one {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (A B : ι → ℝ) :
    |ssim c₁ c₂ A B| ≤ 1 := by
  unfold ssim
  have hd1 : 0 < sampleMean A ^ 2 + sampleMean B ^ 2 + c₁ := by positivity
  have hd2 : 0 < sampleVariance A + sampleVariance B + c₂ := by
    have h1 := sampleVariance_nonneg A
    have h2 := sampleVariance_nonneg B
    linarith
  have hden : 0 < (sampleMean A ^ 2 + sampleMean B ^ 2 + c₁) *
      (sampleVariance A + sampleVariance B + c₂) := mul_pos hd1 hd2
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_mul]
  exact mul_le_mul (abs_luminance_le hc₁ _ _) (abs_contrast_le hc₂ A B)
    (abs_nonneg _) hd1.le

/-- Upper bound `SSIM(A, B) ≤ 1` for `C₁ > 0, C₂ > 0`. -/
theorem ssim_le_one {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (A B : ι → ℝ) :
    ssim c₁ c₂ A B ≤ 1 :=
  (abs_le.mp (abs_ssim_le_one hc₁ hc₂ A B)).2

/-- Strict lower bound `-1 < SSIM(A, B)` for `C₁ > 0, C₂ > 0`. -/
theorem neg_one_lt_ssim {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (A B : ι → ℝ) :
    -1 < ssim c₁ c₂ A B := by
  unfold ssim
  set d₁ := sampleMean A ^ 2 + sampleMean B ^ 2 + c₁
  set d₂ := sampleVariance A + sampleVariance B + c₂
  set n₁ := 2 * sampleMean A * sampleMean B + c₁
  set n₂ := 2 * sampleCovariance A B + c₂
  have hd1 : 0 < d₁ := by positivity
  have hd2 : 0 < d₂ := by
    have h1 := sampleVariance_nonneg A
    have h2 := sampleVariance_nonneg B
    linarith
  have hden : 0 < d₁ * d₂ := mul_pos hd1 hd2
  rw [lt_div_iff₀ hden]
  have hn1_le : n₁ ≤ d₁ := (abs_le.mp (abs_luminance_le hc₁ _ _)).2
  have hn1_gt : -d₁ < n₁ := neg_lt_luminance hc₁ _ _
  have hn2_le : n₂ ≤ d₂ := (abs_le.mp (abs_contrast_le hc₂ A B)).2
  have hn2_gt : -d₂ < n₂ := neg_lt_contrast hc₂ A B
  -- From `d₁ - n₁ ≥ 0`, `d₁ + n₁ > 0`, `d₂ - n₂ ≥ 0`, `d₂ + n₂ > 0`:
  -- `2 (n₁ n₂ + d₁ d₂) = (d₁ + n₁)(d₂ + n₂) + (d₁ - n₁)(d₂ - n₂) > 0`.
  have hp1 : 0 < (d₁ + n₁) * (d₂ + n₂) := mul_pos (by linarith) (by linarith)
  have hp2 : 0 ≤ (d₁ - n₁) * (d₂ - n₂) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Unique Maximum Characterization of SSIM** (Wang et al. 2004): on any nonempty finite grid
with `C₁ > 0` and `C₂ > 0`, `SSIM(A, B) = 1` if and only if `A = B`. -/
theorem ssim_eq_one_iff [Nonempty ι] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (A B : ι → ℝ) :
    ssim c₁ c₂ A B = 1 ↔ A = B := by
  constructor
  · intro heq
    unfold ssim at heq
    set d₁ := sampleMean A ^ 2 + sampleMean B ^ 2 + c₁
    set d₂ := sampleVariance A + sampleVariance B + c₂
    set n₁ := 2 * sampleMean A * sampleMean B + c₁
    set n₂ := 2 * sampleCovariance A B + c₂
    have hd1 : 0 < d₁ := by positivity
    have hd2 : 0 < d₂ := by
      have h1 := sampleVariance_nonneg A
      have h2 := sampleVariance_nonneg B
      linarith
    have hden : d₁ * d₂ ≠ 0 := ne_of_gt (mul_pos hd1 hd2)
    have hmul : n₁ * n₂ = d₁ * d₂ := (div_eq_one_iff_eq hden).mp heq
    have hn1_le : n₁ ≤ d₁ := (abs_le.mp (abs_luminance_le hc₁ _ _)).2
    have hn1_gt : -d₁ < n₁ := neg_lt_luminance hc₁ _ _
    have hn2_le : n₂ ≤ d₂ := (abs_le.mp (abs_contrast_le hc₂ A B)).2
    have hn2_gt : -d₂ < n₂ := neg_lt_contrast hc₂ A B
    -- `2 (d₁ d₂ - n₁ n₂) = (d₁ - n₁)(d₂ + n₂) + (d₁ + n₁)(d₂ - n₂) = 0`.
    have hsumZero : (d₁ - n₁) * (d₂ + n₂) + (d₁ + n₁) * (d₂ - n₂) = 0 := by linarith
    have ht1 : 0 ≤ (d₁ - n₁) * (d₂ + n₂) := mul_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ (d₁ + n₁) * (d₂ - n₂) := mul_nonneg (by linarith) (by linarith)
    have h1zero : (d₁ - n₁) * (d₂ + n₂) = 0 := by linarith
    have h2zero : (d₁ + n₁) * (d₂ - n₂) = 0 := by linarith
    have hn1_eq : n₁ = d₁ := by
      have : d₁ - n₁ = 0 := (mul_eq_zero.mp h1zero).resolve_right (ne_of_gt (by linarith))
      linarith
    have hn2_eq : n₂ = d₂ := by
      have : d₂ - n₂ = 0 := (mul_eq_zero.mp h2zero).resolve_left (ne_of_gt (by linarith))
      linarith
    have hmeanEq : sampleMean A = sampleMean B := by
      have hsq : (sampleMean A - sampleMean B) ^ 2 = 0 := by
        dsimp only [n₁, d₁] at hn1_eq
        linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hvarSub : sampleVariance (fun i ↦ A i - B i) = 0 := by
      rw [sampleVariance_sub]
      dsimp only [n₂, d₂] at hn2_eq
      linarith
    have hconst : ∀ i j : ι, A i - B i = A j - B j :=
      (sampleVariance_eq_zero_iff (fun i ↦ A i - B i)).mp hvarSub
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hdiff_eq : (fun i ↦ A i - B i) = fun _ : ι ↦ A i₀ - B i₀ :=
      funext fun i ↦ hconst i i₀
    have hc0 : A i₀ - B i₀ = 0 := by
      have hms := sampleMean_sub A B
      rw [hdiff_eq, sampleMean_const, hmeanEq, sub_self] at hms
      exact hms
    funext i
    exact sub_eq_zero.mp ((hconst i i₀).trans hc0)
  · rintro rfl
    exact ssim_self hc₁ hc₂ A

/-- UQI is always bounded in magnitude by `1`: `|UQI(A, B)| ≤ 1`. -/
theorem abs_uqi_le_one (A B : ι → ℝ) : |uqi A B| ≤ 1 := by
  unfold uqi
  have h1 : 0 ≤ sampleVariance A + sampleVariance B :=
    add_nonneg (sampleVariance_nonneg A) (sampleVariance_nonneg B)
  have h2 : 0 ≤ sampleMean A ^ 2 + sampleMean B ^ 2 := by positivity
  by_cases hden : (sampleVariance A + sampleVariance B) * (sampleMean A ^ 2 + sampleMean B ^ 2) = 0
  · rw [hden, div_zero, abs_zero]
    norm_num
  · have hpos :
        0 < (sampleVariance A + sampleVariance B) * (sampleMean A ^ 2 + sampleMean B ^ 2) :=
      lt_of_le_of_ne (mul_nonneg h1 h2) (Ne.symm hden)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hm : |2 * sampleMean A * sampleMean B| ≤ sampleMean A ^ 2 + sampleMean B ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (sampleMean A - sampleMean B),
        sq_nonneg (sampleMean A + sampleMean B)]
    have hv : |2 * sampleCovariance A B| ≤ sampleVariance A + sampleVariance B := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact two_mul_abs_sampleCovariance_le A B
    have hmul :
        |4 * sampleMean A * sampleMean B * sampleCovariance A B| =
          |2 * sampleCovariance A B| * |2 * sampleMean A * sampleMean B| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [hmul]
    exact mul_le_mul hv hm (abs_nonneg _) h1

/-! ### Formalization Note Counterexamples for Section 3.4 Display Equations -/

/-- Literal SSIM display equation from Section 3.4, which repeats `(a_A^2 + a_B^2 + c₂)` in the
second denominator factor instead of `(V_A + V_B + c₂)`. -/
noncomputable def ssimLiteral (c₁ c₂ : ℝ) (A B : ι → ℝ) : ℝ :=
  ((2 * sampleMean A * sampleMean B + c₁) * (2 * sampleCovariance A B + c₂)) /
    ((sampleMean A ^ 2 + sampleMean B ^ 2 + c₁) *
      (sampleMean A ^ 2 + sampleMean B ^ 2 + c₂))

/-- Literal UQI display equation from Section 3.4, which squares the variances `V_A^2 + V_B^2`
in the denominator despite Section 3.4 defining `V_A, V_B` as variances. -/
noncomputable def uqiLiteral (A B : ι → ℝ) : ℝ :=
  (4 * sampleMean A * sampleMean B * sampleCovariance A B) /
    ((sampleVariance A ^ 2 + sampleVariance B ^ 2) * (sampleMean A ^ 2 + sampleMean B ^ 2))

/-- Formalization note (Section 3.4 vs. Section 6): the literal SSIM display formula fails
`SSIM(A, A) = 1` on the concrete non-constant image `A = (3, 1)` for every `C₁ > 0, C₂ > 0`. -/
theorem ssimLiteral_self_ne_one {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let A : Bool → ℝ := fun b ↦ if b then 3 else 1
    ssimLiteral c₁ c₂ A A ≠ 1 := by
  intro A
  have hm : sampleMean A = 2 := by
    rw [sampleMean_bool]; simp only [A, ↓reduceIte, Bool.false_eq_true]; norm_num
  have hv : sampleVariance A = 1 := by
    rw [sampleVariance_bool]; simp only [A, ↓reduceIte, Bool.false_eq_true]; norm_num
  unfold ssimLiteral
  rw [sampleCovariance_self, hm, hv]
  intro h
  have hd1 : (0 : ℝ) < 2 ^ 2 + 2 ^ 2 + c₁ := by linarith
  have hd2 : (0 : ℝ) < 2 ^ 2 + 2 ^ 2 + c₂ := by linarith
  have hmul := (div_eq_one_iff_eq (ne_of_gt (mul_pos hd1 hd2))).mp h
  nlinarith

/-- Formalization note (Section 3.4 vs. Section 6): taking `V_A, V_B` to be variances as defined
in Section 3.4, the literal UQI formula evaluates to `1 / 4 ≠ 1` on the non-constant image
`A = (5, 1)` (whose variance is `4`). -/
theorem uqiLiteral_self_ne_one :
    let A : Bool → ℝ := fun b ↦ if b then 5 else 1
    uqiLiteral A A = 1 / 4 ∧ uqiLiteral A A ≠ 1 := by
  intro A
  have hm : sampleMean A = 3 := by
    rw [sampleMean_bool]; simp only [A, ↓reduceIte, Bool.false_eq_true]; norm_num
  have hv : sampleVariance A = 4 := by
    rw [sampleVariance_bool]; simp only [A, ↓reduceIte, Bool.false_eq_true]; norm_num
  have hval : uqiLiteral A A = 1 / 4 := by
    unfold uqiLiteral
    rw [sampleCovariance_self, hm, hv]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Formalization note (Section 3.4): the literal SSIM formula at `C₁ = C₂ = 0` does not
specialize to the literal UQI formula on the non-constant image `A = (5, 1)` (`4 / 9 ≠ 1 / 4`). -/
theorem ssimLiteral_zero_ne_uqiLiteral :
    let A : Bool → ℝ := fun b ↦ if b then 5 else 1
    ssimLiteral 0 0 A A ≠ uqiLiteral A A := by
  intro A
  have hm : sampleMean A = 3 := by
    rw [sampleMean_bool]; simp only [A, ↓reduceIte, Bool.false_eq_true]; norm_num
  have hv : sampleVariance A = 4 := by
    rw [sampleVariance_bool]; simp only [A, ↓reduceIte, Bool.false_eq_true]; norm_num
  unfold ssimLiteral uqiLiteral
  rw [sampleCovariance_self, hm, hv]
  norm_num

end Metrics

end Papers.arxiv_2403_04781
