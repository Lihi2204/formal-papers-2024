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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dataset Label Merging, Spatial/Intensity Normalization, and Segmentation Metrics

This module formalizes the preprocessing operations and segmentation evaluation metrics from
Sections 2.1, 3.1, 3.2, and 6 of Prakash et al., *Selective Encryption using Segmentation Mask with
Chaotic Henon Map for Multidimensional Medical Images* (`arXiv:2403.04781`).

## Main definitions

- `Papers.arxiv_2403_04781.MRBrainS18Label`: the 11-class MRBrainS18 voxel label space `Fin 11`
  (Section 3.1, Table 2).
- `Papers.arxiv_2403_04781.mergeBrainROI`: binary merging of MRBrainS18 labels `1..10` into
  Brain ROI (`true`) vs. background `0` (`false`) (Section 3.1).
- `Papers.arxiv_2403_04781.spatialNormalizedSize`: axis-wise spatial normalization formula
  `s' = (s / sp) * sp_med` (Section 3.2).
- `Papers.arxiv_2403_04781.sampleMean`, `sampleVariance`, `sampleCovariance`, `sampleStdDev`:
  empirical moments over an arbitrary finite nonempty multidimensional voxel grid `ι`.
- `Papers.arxiv_2403_04781.zScoreNormalize`: intensity normalization
  `v'_i = (v_i - v_m) / v_sd` (Section 3.2).
- `Papers.arxiv_2403_04781.diceCoeff`, `iouCoeff`: Sørensen–Dice and Intersection-over-Union
  segmentation accuracy metrics (Section 2.1 & Section 6, Fig. 8).

## Main results

- `mergeBrainROI_eq_true_iff`: exact characterization of Brain ROI merging.
- `spatialNormalizedSize_pos`, `spatialNormalizedSize_self`, `spatialNormalizedSize_cancel`,
  `spatialNormalizedSize_mul_spacing`: positivity, fixed-point, invertibility, and ratio laws for
  spatial normalization.
- `sampleMean_zScoreNormalize`, `sampleVariance_zScoreNormalize`, `sampleStdDev_zScoreNormalize`,
  `zScoreNormalize_affine`, `zScoreNormalize_recover`: zero mean, unit variance, unit standard
  deviation, positive affine invariance, and exact invertibility of intensity normalization.
- `zScoreNormalize_exists_neg`: formalization note showing that z-score normalization (Section 3.2)
  always produces a strictly negative voxel intensity on any non-constant volume, in contrast with
  the prose remark in Section 4 stating a `[0, 1]` range.
- `diceCoeff_nonneg`, `diceCoeff_le_one`, `diceCoeff_eq_one_iff`, `diceCoeff_eq_two_mul_iou_div`,
  `iouCoeff_le_diceCoeff`: bounds, exact characterization of perfect segmentation, and the
  Dice–IoU identity.
-/

public section

namespace Papers.arxiv_2403_04781

/-! ### Section 3.1: MRBrainS18 11-Class Labels and Binary Brain ROI Merging -/

/-- The 11 anatomical voxel labels in the MRBrainS18 dataset (`0` = Background, `1..10` = brain
structures; Section 3.1, Table 2). -/
abbrev MRBrainS18Label := Fin 11

/-- Background label (`0`) in MRBrainS18 (Section 3.1, Table 2). -/
def mrBrainBackground : MRBrainS18Label := 0

/-- The MRBrainS18 background label is `0`. -/
theorem mrBrainBackground_eq_zero : mrBrainBackground = 0 := by
  rfl

/-- Binary ROI merge map sending background label `0` to `false` and all ten brain tissue labels
`1..10` to `true` (Section 3.1). -/
def mergeBrainROI (l : MRBrainS18Label) : Bool :=
  decide (l ≠ mrBrainBackground)

/-- Background (`0`) maps to `false` under `mergeBrainROI`. -/
@[simp]
theorem mergeBrainROI_background : mergeBrainROI mrBrainBackground = false := by
  simp [mergeBrainROI]

/-- A voxel label lies in the merged Brain ROI if and only if it is not background `0`. -/
theorem mergeBrainROI_eq_true_iff (l : MRBrainS18Label) :
    mergeBrainROI l = true ↔ l ≠ mrBrainBackground := by
  simp [mergeBrainROI]

/-- Lifting the binary ROI merge pointwise to any multidimensional segmentation volume. -/
def mergeBrainROIVolume {ι : Type*} (labels : ι → MRBrainS18Label) : ι → Bool :=
  fun p ↦ mergeBrainROI (labels p)

/-- Evaluating the merged binary ROI mask at voxel `p`. -/
@[simp]
theorem mergeBrainROIVolume_apply {ι : Type*} (labels : ι → MRBrainS18Label) (p : ι) :
    mergeBrainROIVolume labels p = mergeBrainROI (labels p) := by
  rfl

/-- `mergeBrainROI` is surjective onto `{false, true}`. -/
theorem mergeBrainROI_surjective : Function.Surjective mergeBrainROI := by
  intro b
  cases b with
  | false => exact ⟨0, by decide⟩
  | true => exact ⟨1, by decide⟩

/-! ### Section 3.2: Spatial Normalization -/

/-- Spatial normalization formula for one axis: `s' = (s / sp) * sp_med`, where `s` is the raw
image extent, `sp` is the image voxel spacing, and `spMed` is the domain median spacing
(Section 3.2). -/
noncomputable def spatialNormalizedSize (s sp spMed : ℝ) : ℝ :=
  (s / sp) * spMed

/-- Axis-wise spatial normalization applied across all three 3D axes (`x, y, z`) of a medical
volume (Section 3.2). -/
noncomputable def spatialNormalizeVolumeSize (size spacing medSpacing : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun ax ↦ spatialNormalizedSize (size ax) (spacing ax) (medSpacing ax)

/-- Evaluating `spatialNormalizeVolumeSize` on axis `ax`. -/
@[simp]
theorem spatialNormalizeVolumeSize_apply (size spacing medSpacing : Fin 3 → ℝ) (ax : Fin 3) :
    spatialNormalizeVolumeSize size spacing medSpacing ax =
      spatialNormalizedSize (size ax) (spacing ax) (medSpacing ax) := by
  rfl

/-- Spatial normalization preserves strictly positive image dimensions when spacings are
positive. -/
theorem spatialNormalizedSize_pos {s sp spMed : ℝ} (hs : 0 < s) (hsp : 0 < sp)
    (hmed : 0 < spMed) : 0 < spatialNormalizedSize s sp spMed := by
  unfold spatialNormalizedSize
  positivity

/-- When an image already matches the domain median spacing (`sp ≠ 0`), spatial normalization leaves
its size unchanged. -/
theorem spatialNormalizedSize_self {s sp : ℝ} (hsp : sp ≠ 0) :
    spatialNormalizedSize s sp sp = s := by
  unfold spatialNormalizedSize
  field_simp

/-- Cross-multiplication identity `s' * sp = s * sp_med` for the paper's literal formula
(Section 3.2). -/
theorem spatialNormalizedSize_mul_spacing {s sp spMed : ℝ} (hsp : sp ≠ 0) :
    spatialNormalizedSize s sp spMed * sp = s * spMed := by
  unfold spatialNormalizedSize
  field_simp

/-- Spatial normalization is invertible whenever both spacings are nonzero: normalizing back from
`spMed` to `sp` recovers the original size `s`. -/
theorem spatialNormalizedSize_cancel {s sp spMed : ℝ} (hsp : sp ≠ 0) (hmed : spMed ≠ 0) :
    spatialNormalizedSize (spatialNormalizedSize s sp spMed) spMed sp = s := by
  unfold spatialNormalizedSize
  field_simp

/-- Spatial normalization is idempotent once the spacing has been normalized to `spMed ≠ 0`. -/
theorem spatialNormalizedSize_idempotent {s sp spMed : ℝ} (hmed : spMed ≠ 0) :
    spatialNormalizedSize (spatialNormalizedSize s sp spMed) spMed spMed =
      spatialNormalizedSize s sp spMed :=
  spatialNormalizedSize_self hmed

/-- Spatial normalization is homogeneous of degree `1` in the raw image size `s`. -/
theorem spatialNormalizedSize_mul_left (c s sp spMed : ℝ) :
    spatialNormalizedSize (c * s) sp spMed = c * spatialNormalizedSize s sp spMed := by
  unfold spatialNormalizedSize
  ring

/-! ### Empirical Moments on Finite Multidimensional Grids -/

section Moments

variable {ι : Type*} [Fintype ι]

/-- Empirical mean `μ(v) = (1 / |ι|) ∑ i, v i` of a real-valued multidimensional image `v`. -/
noncomputable def sampleMean (v : ι → ℝ) : ℝ :=
  (∑ i : ι, v i) / (Fintype.card ι : ℝ)

/-- Empirical population covariance `(1 / |ι|) ∑ i, (A i - μ(A)) * (B i - μ(B))`. -/
noncomputable def sampleCovariance (A B : ι → ℝ) : ℝ :=
  (∑ i : ι, (A i - sampleMean A) * (B i - sampleMean B)) / (Fintype.card ι : ℝ)

/-- Empirical population variance `(1 / |ι|) ∑ i, (v i - μ(v))^2`. -/
noncomputable def sampleVariance (v : ι → ℝ) : ℝ :=
  (∑ i : ι, (v i - sampleMean v) ^ 2) / (Fintype.card ι : ℝ)

/-- Empirical population standard deviation `√(Var(v))`. -/
noncomputable def sampleStdDev (v : ι → ℝ) : ℝ :=
  Real.sqrt (sampleVariance v)

/-- The cardinality of a nonempty finite type is strictly positive as a real number. -/
private lemma card_pos_real [Nonempty ι] : (0 : ℝ) < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- Self-covariance equals variance. -/
@[simp]
theorem sampleCovariance_self (v : ι → ℝ) : sampleCovariance v v = sampleVariance v := by
  simp [sampleCovariance, sampleVariance, sq]

/-- Covariance is symmetric. -/
theorem sampleCovariance_comm (A B : ι → ℝ) : sampleCovariance A B = sampleCovariance B A := by
  simp only [sampleCovariance]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Sample mean of a constant image equals that constant. -/
@[simp]
theorem sampleMean_const [Nonempty ι] (c : ℝ) : sampleMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos_real
  simp [sampleMean, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Sample mean is linear under addition. -/
theorem sampleMean_add (A B : ι → ℝ) :
    sampleMean (fun i ↦ A i + B i) = sampleMean A + sampleMean B := by
  simp [sampleMean, Finset.sum_add_distrib, add_div]

/-- Sample mean is linear under subtraction. -/
theorem sampleMean_sub (A B : ι → ℝ) :
    sampleMean (fun i ↦ A i - B i) = sampleMean A - sampleMean B := by
  simp [sampleMean, Finset.sum_sub_distrib, sub_div]

/-- Sample mean is homogeneous under scalar multiplication. -/
theorem sampleMean_const_mul (a : ℝ) (v : ι → ℝ) :
    sampleMean (fun i ↦ a * v i) = a * sampleMean v := by
  simp [sampleMean, ← Finset.mul_sum, mul_div_assoc]

/-- Sample mean of an affine transformation `a * v + b`. -/
theorem sampleMean_affine [Nonempty ι] (a b : ℝ) (v : ι → ℝ) :
    sampleMean (fun i ↦ a * v i + b) = a * sampleMean v + b := by
  rw [sampleMean_add, sampleMean_const_mul, sampleMean_const]

/-- Sample mean is monotone in the pointwise order on images. -/
@[gcongr]
theorem sampleMean_mono {A B : ι → ℝ} (h : ∀ i : ι, A i ≤ B i) :
    sampleMean A ≤ sampleMean B :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

/-- Deviations from the sample mean sum to zero. -/
theorem sum_sub_sampleMean [Nonempty ι] (v : ι → ℝ) :
    ∑ i : ι, (v i - sampleMean v) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos_real
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean]
  field_simp
  ring

/-- Sample variance is always nonnegative. -/
theorem sampleVariance_nonneg (v : ι → ℝ) : 0 ≤ sampleVariance v := by
  unfold sampleVariance
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Sample standard deviation is always nonnegative. -/
theorem sampleStdDev_nonneg (v : ι → ℝ) : 0 ≤ sampleStdDev v :=
  Real.sqrt_nonneg _

/-- Squaring `sampleStdDev` recovers `sampleVariance`. -/
@[simp]
theorem sampleStdDev_sq (v : ι → ℝ) : sampleStdDev v ^ 2 = sampleVariance v :=
  Real.sq_sqrt (sampleVariance_nonneg v)

/-- Sample variance of a constant image is zero. -/
@[simp]
theorem sampleVariance_const [Nonempty ι] (c : ℝ) : sampleVariance (fun _ : ι ↦ c) = 0 := by
  simp [sampleVariance]

/-- Sample variance vanishes if and only if the image is constant. -/
theorem sampleVariance_eq_zero_iff [Nonempty ι] (v : ι → ℝ) :
    sampleVariance v = 0 ↔ ∀ i j : ι, v i = v j := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real
  constructor
  · intro h i j
    have hsum : ∑ k : ι, (v k - sampleMean v) ^ 2 = 0 := by
      unfold sampleVariance at h
      exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hpos)
    have hall : ∀ k ∈ (Finset.univ : Finset ι), (v k - sampleMean v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
    have hi : v i = sampleMean v := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
    have hj : v j = sampleMean v := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j)))
    exact hi.trans hj.symm
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hfun : v = fun _ : ι ↦ v i₀ := funext fun i ↦ hconst i i₀
    rw [hfun]
    exact sampleVariance_const (v i₀)

/-- Sample variance is strictly positive if and only if the image is non-constant. -/
theorem sampleVariance_pos_iff [Nonempty ι] (v : ι → ℝ) :
    0 < sampleVariance v ↔ ∃ i j : ι, v i ≠ v j := by
  rw [lt_iff_le_and_ne, and_iff_right (sampleVariance_nonneg v), ne_comm, ne_eq,
    sampleVariance_eq_zero_iff]
  push Not
  rfl

/-- Sample standard deviation is strictly positive if and only if the image is non-constant. -/
theorem sampleStdDev_pos_iff [Nonempty ι] (v : ι → ℝ) :
    0 < sampleStdDev v ↔ ∃ i j : ι, v i ≠ v j := by
  rw [sampleStdDev, Real.sqrt_pos, sampleVariance_pos_iff]

/-- Sample variance under an affine transformation `a * v + b` scales by `a^2`. -/
theorem sampleVariance_affine [Nonempty ι] (a b : ℝ) (v : ι → ℝ) :
    sampleVariance (fun i ↦ a * v i + b) = a ^ 2 * sampleVariance v := by
  unfold sampleVariance
  rw [sampleMean_affine]
  have hterm : ∀ i : ι, (a * v i + b - (a * sampleMean v + b)) ^ 2 =
      a ^ 2 * (v i - sampleMean v) ^ 2 := fun i ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]

/-- Sample standard deviation under a positive affine transformation `a * v + b` (`0 < a`) scales
by `a`. -/
theorem sampleStdDev_affine [Nonempty ι] {a : ℝ} (ha : 0 < a) (b : ℝ) (v : ι → ℝ) :
    sampleStdDev (fun i ↦ a * v i + b) = a * sampleStdDev v := by
  rw [sampleStdDev, sampleVariance_affine, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    sampleStdDev]

/-- Variance of a difference decomposes as `Var(A - B) = Var(A) + Var(B) - 2 * Cov(A, B)`. -/
theorem sampleVariance_sub (A B : ι → ℝ) :
    sampleVariance (fun i ↦ A i - B i) =
      sampleVariance A + sampleVariance B - 2 * sampleCovariance A B := by
  unfold sampleVariance sampleCovariance
  rw [sampleMean_sub]
  have hterm : ∀ i : ι,
      (A i - B i - (sampleMean A - sampleMean B)) ^ 2 =
        (A i - sampleMean A) ^ 2 + (B i - sampleMean B) ^ 2 -
          2 * ((A i - sampleMean A) * (B i - sampleMean B)) := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Variance of a sum decomposes as `Var(A + B) = Var(A) + Var(B) + 2 * Cov(A, B)`. -/
theorem sampleVariance_add (A B : ι → ℝ) :
    sampleVariance (fun i ↦ A i + B i) =
      sampleVariance A + sampleVariance B + 2 * sampleCovariance A B := by
  unfold sampleVariance sampleCovariance
  rw [sampleMean_add]
  have hterm : ∀ i : ι,
      (A i + B i - (sampleMean A + sampleMean B)) ^ 2 =
        (A i - sampleMean A) ^ 2 + (B i - sampleMean B) ^ 2 +
          2 * ((A i - sampleMean A) * (B i - sampleMean B)) := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Cauchy–Schwarz inequality for empirical covariance: `Cov(A, B)^2 ≤ Var(A) * Var(B)`. -/
theorem sampleCovariance_sq_le (A B : ι → ℝ) :
    sampleCovariance A B ^ 2 ≤ sampleVariance A * sampleVariance B := by
  unfold sampleCovariance sampleVariance
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ A i - sampleMean A)
    (fun i ↦ B i - sampleMean B)

/-- AM–GM / Cauchy–Schwarz bound `2 * |Cov(A, B)| ≤ Var(A) + Var(B)`. -/
theorem two_mul_abs_sampleCovariance_le (A B : ι → ℝ) :
    2 * |sampleCovariance A B| ≤ sampleVariance A + sampleVariance B := by
  have hcs := sampleCovariance_sq_le A B
  have h1 : 0 ≤ sampleVariance A := sampleVariance_nonneg A
  have h2 : 0 ≤ sampleVariance B := sampleVariance_nonneg B
  have hsq : (2 * |sampleCovariance A B|) ^ 2 ≤ (sampleVariance A + sampleVariance B) ^ 2 := by
    have habs : |sampleCovariance A B| ^ 2 = sampleCovariance A B ^ 2 := sq_abs _
    nlinarith [sq_nonneg (sampleVariance A - sampleVariance B)]
  nlinarith [abs_nonneg (sampleCovariance A B)]

/-- Exact empirical mean on a two-voxel image `v : Bool → ℝ`. -/
theorem sampleMean_bool (v : Bool → ℝ) : sampleMean v = (v true + v false) / 2 := by
  simp [sampleMean]

/-- Exact empirical variance on a two-voxel image `v : Bool → ℝ`. -/
theorem sampleVariance_bool (v : Bool → ℝ) : sampleVariance v = (v true - v false) ^ 2 / 4 := by
  simp only [sampleVariance, sampleMean_bool, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  ring

/-- Exact empirical covariance on two-voxel images `A B : Bool → ℝ`. -/
theorem sampleCovariance_bool (A B : Bool → ℝ) :
    sampleCovariance A B = (A true - A false) * (B true - B false) / 4 := by
  simp only [sampleCovariance, sampleMean_bool, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  ring

/-! ### Section 3.2: Intensity Normalization (Z-Score) -/

/-- Z-score intensity normalization `v'_i = (v_i - v_m) / v_sd` (Section 3.2). -/
noncomputable def zScoreNormalize (v : ι → ℝ) (i : ι) : ℝ :=
  (v i - sampleMean v) / sampleStdDev v

/-- Z-score normalization produces zero empirical mean on any finite nonempty volume. -/
theorem sampleMean_zScoreNormalize [Nonempty ι] (v : ι → ℝ) :
    sampleMean (zScoreNormalize v) = 0 := by
  unfold sampleMean zScoreNormalize
  rw [← Finset.sum_div, sum_sub_sampleMean, zero_div, zero_div]

/-- Z-score normalization produces unit empirical variance on any non-constant volume. -/
theorem sampleVariance_zScoreNormalize [Nonempty ι] {v : ι → ℝ} (hv : ∃ i j : ι, v i ≠ v j) :
    sampleVariance (zScoreNormalize v) = 1 := by
  have hvarPos : 0 < sampleVariance v := (sampleVariance_pos_iff v).mpr hv
  have hsdPos : 0 < sampleStdDev v := (sampleStdDev_pos_iff v).mpr hv
  unfold sampleVariance
  rw [sampleMean_zScoreNormalize]
  simp only [sub_zero, zScoreNormalize, div_pow, sampleStdDev_sq]
  rw [← Finset.sum_div]
  have hne : sampleVariance v ≠ 0 := ne_of_gt hvarPos
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos_real
  have hsum : ∑ i : ι, (v i - sampleMean v) ^ 2 = sampleVariance v * (Fintype.card ι : ℝ) := by
    unfold sampleVariance
    field_simp
  rw [hsum]
  field_simp

/-- Z-score normalization produces unit empirical standard deviation on any non-constant volume. -/
theorem sampleStdDev_zScoreNormalize [Nonempty ι] {v : ι → ℝ} (hv : ∃ i j : ι, v i ≠ v j) :
    sampleStdDev (zScoreNormalize v) = 1 := by
  rw [sampleStdDev, sampleVariance_zScoreNormalize hv, Real.sqrt_one]

/-- Positive affine transformations `a * v + b` (`0 < a`) leave z-score normalization invariant. -/
theorem zScoreNormalize_affine [Nonempty ι] {a : ℝ} (ha : 0 < a) (b : ℝ) (v : ι → ℝ) :
    zScoreNormalize (fun i ↦ a * v i + b) = zScoreNormalize v := by
  funext i
  unfold zScoreNormalize
  rw [sampleMean_affine, sampleStdDev_affine ha]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hnum : a * v i + b - (a * sampleMean v + b) = a * (v i - sampleMean v) := by ring
  rw [hnum, mul_div_mul_left _ _ ha0]

/-- Exact recovery of raw intensities from z-score normalized values on any non-constant volume. -/
theorem zScoreNormalize_recover [Nonempty ι] {v : ι → ℝ} (hv : ∃ i j : ι, v i ≠ v j) (i : ι) :
    sampleMean v + sampleStdDev v * zScoreNormalize v i = v i := by
  have hsd : sampleStdDev v ≠ 0 := ne_of_gt ((sampleStdDev_pos_iff v).mpr hv)
  unfold zScoreNormalize
  field_simp
  ring

/-- Formalization note (Section 3.2 vs. Section 4): on any non-constant volume, the z-score formula
`v'_i = (v_i - v_m) / v_sd` takes a strictly negative value at some voxel, so it cannot map a
non-constant volume into the unit interval `[0, 1]`. -/
theorem zScoreNormalize_exists_neg [Nonempty ι] {v : ι → ℝ} (hv : ∃ i j : ι, v i ≠ v j) :
    ∃ i : ι, zScoreNormalize v i < 0 := by
  by_contra h
  push Not at h
  have hsum : ∑ i : ι, zScoreNormalize v i = 0 := by
    have hmean := sampleMean_zScoreNormalize v
    unfold sampleMean at hmean
    exact (div_eq_zero_iff.mp hmean).resolve_right (ne_of_gt card_pos_real)
  have hall : ∀ i ∈ (Finset.univ : Finset ι), zScoreNormalize v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h i)).mp hsum
  have hvar : sampleVariance (zScoreNormalize v) = 0 := by
    rw [sampleVariance_eq_zero_iff]
    intro i j
    rw [hall i (Finset.mem_univ i), hall j (Finset.mem_univ j)]
  linarith [sampleVariance_zScoreNormalize hv]

end Moments

/-! ### Section 6 / Fig. 8: Segmentation Metrics (Dice Coefficient and IoU) -/

section SegmentationMetrics

variable {ι : Type*} [DecidableEq ι]

/-- Sørensen–Dice similarity coefficient `2 |P ∩ G| / (|P| + |G|)` between predicted ROI `P` and
ground-truth ROI `G` (Section 6, Fig. 8). -/
noncomputable def diceCoeff (P G : Finset ι) : ℝ :=
  (2 * (P ∩ G).card : ℝ) / ((P.card + G.card : ℕ) : ℝ)

/-- Intersection-over-Union (Jaccard) index `|P ∩ G| / |P ∪ G|` (Section 2.1). -/
noncomputable def iouCoeff (P G : Finset ι) : ℝ :=
  ((P ∩ G).card : ℝ) / ((P ∪ G).card : ℝ)

/-- Dice coefficient is always nonnegative. -/
theorem diceCoeff_nonneg (P G : Finset ι) : 0 ≤ diceCoeff P G := by
  unfold diceCoeff
  positivity

/-- IoU is always nonnegative. -/
theorem iouCoeff_nonneg (P G : Finset ι) : 0 ≤ iouCoeff P G := by
  unfold iouCoeff
  positivity

/-- Dice coefficient is symmetric in prediction and ground truth. -/
theorem diceCoeff_comm (P G : Finset ι) : diceCoeff P G = diceCoeff G P := by
  simp only [diceCoeff, Finset.inter_comm, add_comm]

/-- IoU is symmetric in prediction and ground truth. -/
theorem iouCoeff_comm (P G : Finset ι) : iouCoeff P G = iouCoeff G P := by
  simp only [iouCoeff, Finset.inter_comm, Finset.union_comm]

/-- Dice coefficient is bounded above by `1`. -/
theorem diceCoeff_le_one (P G : Finset ι) : diceCoeff P G ≤ 1 := by
  unfold diceCoeff
  by_cases h : P.card + G.card = 0
  · simp [h]
  · have hpos : (0 : ℝ) < ((P.card + G.card : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    have h1 : (P ∩ G).card ≤ P.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (P ∩ G).card ≤ G.card := Finset.card_le_card Finset.inter_subset_right
    have hnat : 2 * (P ∩ G).card ≤ P.card + G.card := by omega
    exact_mod_cast hnat

/-- IoU is bounded above by `1`. -/
theorem iouCoeff_le_one (P G : Finset ι) : iouCoeff P G ≤ 1 := by
  unfold iouCoeff
  by_cases h : (P ∪ G).card = 0
  · simp [h]
  · have hpos : (0 : ℝ) < ((P ∪ G).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)

/-- For nonempty union (`0 < |P| + |G|`), the Dice coefficient equals `1` if and only if `P = G`. -/
theorem diceCoeff_eq_one_iff {P G : Finset ι} (h : 0 < P.card + G.card) :
    diceCoeff P G = 1 ↔ P = G := by
  unfold diceCoeff
  have hpos : (0 : ℝ) < ((P.card + G.card : ℕ) : ℝ) := Nat.cast_pos.mpr h
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor
  · intro heq
    have hnat : 2 * (P ∩ G).card = P.card + G.card := by exact_mod_cast heq
    have h1 : (P ∩ G).card ≤ P.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (P ∩ G).card ≤ G.card := Finset.card_le_card Finset.inter_subset_right
    have hP : P ∩ G = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hG : P ∩ G = G := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hP.symm.trans hG
  · rintro rfl
    simp [two_mul]

/-- For nonempty union (`0 < |P| + |G|`), the Dice coefficient vanishes if and only if `P` and `G`
are disjoint. -/
theorem diceCoeff_eq_zero_iff {P G : Finset ι} (h : 0 < P.card + G.card) :
    diceCoeff P G = 0 ↔ Disjoint P G := by
  unfold diceCoeff
  have hne : ((P.card + G.card : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr h)
  rw [div_eq_zero_iff, or_iff_left hne]
  constructor
  · intro hzero
    have hcard : (P ∩ G).card = 0 := by
      have : ((P ∩ G).card : ℝ) = 0 := by linarith
      exact_mod_cast this
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard)
  · intro hdisj
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
    simp

/-- Exact algebraic relation `Dice = 2 * IoU / (1 + IoU)` whenever `P ∪ G` is nonempty. -/
theorem diceCoeff_eq_two_mul_iou_div {P G : Finset ι} (h : (P ∪ G).Nonempty) :
    diceCoeff P G = 2 * iouCoeff P G / (1 + iouCoeff P G) := by
  unfold diceCoeff iouCoeff
  have hunion : (0 : ℝ) < ((P ∪ G).card : ℝ) := Nat.cast_pos.mpr h.card_pos
  have hadd : ((P ∪ G).card : ℝ) + ((P ∩ G).card : ℝ) = ((P.card + G.card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter P G
  have hden : ((P.card + G.card : ℕ) : ℝ) ≠ 0 := by
    have : 0 ≤ ((P ∩ G).card : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 : 1 + ((P ∩ G).card : ℝ) / ((P ∪ G).card : ℝ) =
      ((P.card + G.card : ℕ) : ℝ) / ((P ∪ G).card : ℝ) := by
    field_simp
    linarith
  rw [h1]
  have hunionNe : ((P ∪ G).card : ℝ) ≠ 0 := ne_of_gt hunion
  field_simp

/-- IoU never exceeds the Dice coefficient: `IoU(P, G) ≤ Dice(P, G)`. -/
theorem iouCoeff_le_diceCoeff (P G : Finset ι) : iouCoeff P G ≤ diceCoeff P G := by
  by_cases h : (P ∪ G).Nonempty
  · rw [diceCoeff_eq_two_mul_iou_div h]
    have h0 : 0 ≤ iouCoeff P G := iouCoeff_nonneg P G
    have h1 : iouCoeff P G ≤ 1 := iouCoeff_le_one P G
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + iouCoeff P G)]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have hP : P = ∅ := Finset.union_eq_empty.mp h |>.1
    have hG : G = ∅ := Finset.union_eq_empty.mp h |>.2
    simp [iouCoeff, diceCoeff, hP, hG]

end SegmentationMetrics

end Papers.arxiv_2403_04781
