module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Leandros
   Tassiulas, "Over-the-Air Federated Learning via Weighted Aggregation", arXiv:2409.07822 (v1),
   https://arxiv.org/abs/2409.07822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_07822/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# WAFeL Core Definitions and Algebraic Model Identities

Core mathematical definitions and algebraic API for *Over-the-Air Federated Learning via
Weighted Aggregation* (`arXiv:2409.07822v1`), Sections II–V.

## Main declarations

* `onesVec`, `sampleMean`, `sampleVar`, `sampleStd`, `normalizeVec`: transmit normalization of
  model vectors in `EuclideanSpace ℝ (Fin s)` to zero sample mean and Euclidean norm squared `s`.
* `localLoss`, `globalLoss`: empirical local loss and weighted global empirical loss.
* `channelMatrix`, `complexReVec`, `complexImVec`, `rxComplexSignal`, `rxRealMat`,
  `serverEstimate`: real-equivalent wireless multiple-access channel, received baseband signal, and
  server equalizer estimator, with algebraic error expansion `serverEstimate_sub_weighted_sum`.
* `mseMatrix`, `mseQuadForm`, `optEqualizer`, `optMSE`: equalizer MSE quadratic form,
  closed-form MMSE equalizer vector, and reduced MSE matrix.
* `invBatchVec`, `batchWeightVec`, `wafelErrorTerm`, `wafelRepairedErrorTerm`, `idealErrorTerm`,
  `idealRepairedErrorTerm`, `costMatrix`, `costLinear`: batch-heterogeneity vectors, convergence
  error terms, and quadratic aggregation cost matrix/vector.

## Source correspondence

From `arXiv_WAFeL.tex` (`arXiv:2409.07822v1`):

* Section II.B (eqs. `\eqref{lossfunction}`, `\eqref{agg}`): `localLoss`, `globalLoss`,
  `batchWeightVec`.
* Section III.A–III.B (eqs. `\eqref{real_signal}`, `\eqref{realsignal}`, `\eqref{mse}`,
  `\eqref{mse_final}`): `sampleMean`, `sampleVar`, `sampleStd`, `normalizeVec`,
  `channelMatrix`, `rxComplexSignal`, `rxRealMat`, `serverEstimate`, `mseQuadForm`, `mseMatrix`,
  `optEqualizer`, `optMSE`.
* Section IV: `invBatchVec`, `wafelErrorTerm`,
  `idealErrorTerm`.
* Section V: `costMatrix`, `costLinear`.

## Formalization notes

None in this definitions module; see `Papers/arxiv_2409_07822/README.md`.
-/

noncomputable section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2409_07822

public section

/-! ### Transmit normalization and empirical losses -/

section Normalization

variable {s : ℕ}

/-- All-ones vector in `EuclideanSpace ℝ (Fin s)`. -/
def onesVec (s : ℕ) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ))

/-- Definitional equation for `onesVec`. -/
theorem onesVec_def (s : ℕ) :
    onesVec s = WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ)) := by rfl

/-- Entrywise evaluation of `onesVec`. -/
@[simp]
theorem onesVec_apply (s : ℕ) (i : Fin s) : onesVec s i = 1 := by rfl

/-- Squared Euclidean norm of `onesVec s`. -/
@[simp]
theorem norm_onesVec_sq (s : ℕ) : ‖onesVec s‖ ^ 2 = (s : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [onesVec_apply]

/-- Sample mean of the entries of a model vector `v : EuclideanSpace ℝ (Fin s)`. -/
def sampleMean (v : EuclideanSpace ℝ (Fin s)) : ℝ :=
  (s : ℝ)⁻¹ * ∑ i : Fin s, v i

/-- Definitional equation for `sampleMean`. -/
theorem sampleMean_def (v : EuclideanSpace ℝ (Fin s)) :
    sampleMean v = (s : ℝ)⁻¹ * ∑ i : Fin s, v i := by rfl

/-- Sum of entries in terms of `sampleMean` when `0 < s`. -/
theorem sum_eq_mul_sampleMean (hs : 0 < s) (v : EuclideanSpace ℝ (Fin s)) :
    ∑ i : Fin s, v i = (s : ℝ) * sampleMean v := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [sampleMean_def, mul_inv_cancel_left₀ hs0]

/-- Sample variance of the entries of a model vector `v : EuclideanSpace ℝ (Fin s)`. -/
def sampleVar (v : EuclideanSpace ℝ (Fin s)) : ℝ :=
  (s : ℝ)⁻¹ * ∑ i : Fin s, (v i - sampleMean v) ^ 2

/-- Definitional equation for `sampleVar`. -/
theorem sampleVar_def (v : EuclideanSpace ℝ (Fin s)) :
    sampleVar v = (s : ℝ)⁻¹ * ∑ i : Fin s, (v i - sampleMean v) ^ 2 := by rfl

/-- Nonnegativity of `sampleVar`. -/
theorem sampleVar_nonneg (v : EuclideanSpace ℝ (Fin s)) : 0 ≤ sampleVar v := by
  rw [sampleVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sample standard deviation of the entries of `v : EuclideanSpace ℝ (Fin s)`. -/
def sampleStd (v : EuclideanSpace ℝ (Fin s)) : ℝ :=
  Real.sqrt (sampleVar v)

/-- Definitional equation for `sampleStd`. -/
theorem sampleStd_def (v : EuclideanSpace ℝ (Fin s)) :
    sampleStd v = Real.sqrt (sampleVar v) := by rfl

/-- Nonnegativity of `sampleStd`. -/
theorem sampleStd_nonneg (v : EuclideanSpace ℝ (Fin s)) : 0 ≤ sampleStd v :=
  Real.sqrt_nonneg _

/-- Square of `sampleStd` equals `sampleVar`. -/
@[simp]
theorem sampleStd_sq (v : EuclideanSpace ℝ (Fin s)) : sampleStd v ^ 2 = sampleVar v :=
  Real.sq_sqrt (sampleVar_nonneg v)

/-- Normalized model parameter vector `(v - μ • 1) / σ` transmitted by a device. -/
def normalizeVec (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  (sampleStd v)⁻¹ • (v - sampleMean v • onesVec s)

/-- Definitional equation for `normalizeVec`. -/
theorem normalizeVec_def (v : EuclideanSpace ℝ (Fin s)) :
    normalizeVec v = (sampleStd v)⁻¹ • (v - sampleMean v • onesVec s) := by rfl

/-- Coordinate evaluation of `normalizeVec`. -/
@[simp]
theorem normalizeVec_apply (v : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    normalizeVec v i = (sampleStd v)⁻¹ * (v i - sampleMean v) := by
  rw [normalizeVec_def]
  simp [onesVec_apply]

/-- Reconstruction of `v` from its sample mean, standard deviation, and normalized vector when
`0 < sampleVar v`. -/
theorem eq_mean_add_std_smul_normalizeVec {v : EuclideanSpace ℝ (Fin s)}
    (hv : 0 < sampleVar v) :
    v = sampleMean v • onesVec s + sampleStd v • normalizeVec v := by
  have hσ : sampleStd v ≠ 0 := by
    rw [sampleStd_def]
    exact (Real.sqrt_pos.mpr hv).ne'
  rw [normalizeVec_def, smul_smul, mul_inv_cancel₀ hσ, one_smul, add_sub_cancel]

/-- Sum of coordinates of `normalizeVec v` vanishes whenever `0 < s`. -/
theorem sum_normalizeVec_eq_zero (hs : 0 < s) (v : EuclideanSpace ℝ (Fin s)) :
    ∑ i : Fin s, normalizeVec v i = 0 := by
  simp only [normalizeVec_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_eq_mul_sampleMean hs]
  ring

/-- Squared Euclidean norm of `normalizeVec v` equals `s` whenever `0 < sampleVar v`. -/
theorem norm_sq_normalizeVec_eq {v : EuclideanSpace ℝ (Fin s)} (hv : 0 < sampleVar v) :
    ‖normalizeVec v‖ ^ 2 = (s : ℝ) := by
  have hs : 0 < s := by
    by_contra hle
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos hle
    subst hs0
    have hvar0 : sampleVar v = 0 := by simp [sampleVar_def]
    linarith
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hvar0 : sampleVar v ≠ 0 := hv.ne'
  rw [EuclideanSpace.norm_sq_eq]
  simp only [normalizeVec_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
  rw [inv_pow, sampleStd_sq]
  have hsum : ∑ i : Fin s, (v i - sampleMean v) ^ 2 = (s : ℝ) * sampleVar v := by
    rw [sampleVar_def, mul_inv_cancel_left₀ hs0]
  rw [hsum]
  field_simp

end Normalization

section EmpiricalLoss

/-- Local empirical loss `F_k(w) = |D_k|⁻¹ ∑_{ξ ∈ D_k} ℓ(w, ξ)`. -/
def localLoss {Sample Model : Type*} (ℓ : Model → Sample → ℝ) (D : Finset Sample)
    (w : Model) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ ξ ∈ D, ℓ w ξ

/-- Definitional equation for `localLoss`. -/
theorem localLoss_def {Sample Model : Type*} (ℓ : Model → Sample → ℝ) (D : Finset Sample)
    (w : Model) : localLoss ℓ D w = (D.card : ℝ)⁻¹ * ∑ ξ ∈ D, ℓ w ξ := by rfl

/-- Global empirical loss `F(w) = (∑_k |D_k|)⁻¹ ∑_k |D_k| F_k(w)`. -/
def globalLoss {K : ℕ} {Sample Model : Type*} (ℓ : Model → Sample → ℝ)
    (D : Fin K → Finset Sample) (w : Model) : ℝ :=
  ((∑ k : Fin K, (D k).card : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin K, ((D k).card : ℝ) * localLoss ℓ (D k) w

/-- Definitional equation for `globalLoss`. -/
theorem globalLoss_def {K : ℕ} {Sample Model : Type*} (ℓ : Model → Sample → ℝ)
    (D : Fin K → Finset Sample) (w : Model) :
    globalLoss ℓ D w = ((∑ k : Fin K, (D k).card : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ((D k).card : ℝ) * localLoss ℓ (D k) w := by rfl

/-- Equivalence of `globalLoss` with the sample-sum over all devices when local datasets are
nonempty. -/
theorem globalLoss_eq_total_avg {K : ℕ} {Sample Model : Type*} (ℓ : Model → Sample → ℝ)
    (D : Fin K → Finset Sample) (hD : ∀ k : Fin K, (D k).Nonempty) (w : Model) :
    globalLoss ℓ D w = ((∑ k : Fin K, (D k).card : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ ξ ∈ D k, ℓ w ξ := by
  rw [globalLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcard : ((D k).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos (hD k)).ne'
  rw [localLoss_def, mul_inv_cancel_left₀ hcard]

end EmpiricalLoss

/-! ### Real-equivalent multiple-access channel and receiver model -/

section ChannelModel

/-- Real-valued `2 × K` channel matrix `H = [Re hᵀ; Im hᵀ]` associated with complex channel
gains `h : Fin K → ℂ`. -/
def channelMatrix {K : ℕ} (h : Fin K → ℂ) : Matrix (Fin 2) (Fin K) ℝ :=
  Matrix.of fun r k ↦ if r = 0 then (h k).re else (h k).im

/-- Definitional equation for `channelMatrix`. -/
theorem channelMatrix_def {K : ℕ} (h : Fin K → ℂ) :
    channelMatrix h = Matrix.of fun r k ↦ if r = 0 then (h k).re else (h k).im := by rfl

/-- Entrywise evaluation of `channelMatrix` at row `0`. -/
@[simp]
theorem channelMatrix_zero {K : ℕ} (h : Fin K → ℂ) (k : Fin K) :
    channelMatrix h 0 k = (h k).re := by rfl

/-- Entrywise evaluation of `channelMatrix` at row `1`. -/
@[simp]
theorem channelMatrix_one {K : ℕ} (h : Fin K → ℂ) (k : Fin K) :
    channelMatrix h 1 k = (h k).im := by rfl

/-- Entry `(j, k)` of `Hᵀ * H` equals `Re h_j * Re h_k + Im h_j * Im h_k`. -/
theorem channelMatrix_transpose_mul_apply {K : ℕ} (h : Fin K → ℂ) (j k : Fin K) :
    ((channelMatrix h)ᵀ * channelMatrix h) j k = (h j).re * (h k).re + (h j).im * (h k).im := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- When every channel lies in the closed first quadrant (`0 ≤ Re h_k` and `0 ≤ Im h_k`,
capturing quadrant phase compensation `[0, π/2)`), every entry of `Hᵀ * H` is nonnegative. -/
theorem channelMatrix_transpose_mul_nonneg {K : ℕ} {h : Fin K → ℂ}
    (hquad : ∀ k : Fin K, 0 ≤ (h k).re ∧ 0 ≤ (h k).im) (j k : Fin K) :
    0 ≤ ((channelMatrix h)ᵀ * channelMatrix h) j k := by
  rw [channelMatrix_transpose_mul_apply]
  exact add_nonneg (mul_nonneg (hquad j).1 (hquad k).1) (mul_nonneg (hquad j).2 (hquad k).2)

/-- Real part of a complex vector in `EuclideanSpace ℝ (Fin s)`. -/
def complexReVec {s : ℕ} (v : Fin s → ℂ) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun i ↦ (v i).re)

/-- Definitional equation for `complexReVec`. -/
theorem complexReVec_def {s : ℕ} (v : Fin s → ℂ) :
    complexReVec v = WithLp.toLp 2 (fun i ↦ (v i).re) := by rfl

/-- Coordinate evaluation of `complexReVec`. -/
@[simp]
theorem complexReVec_apply {s : ℕ} (v : Fin s → ℂ) (i : Fin s) :
    complexReVec v i = (v i).re := by rfl

/-- Imaginary part of a complex vector in `EuclideanSpace ℝ (Fin s)`. -/
def complexImVec {s : ℕ} (v : Fin s → ℂ) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun i ↦ (v i).im)

/-- Definitional equation for `complexImVec`. -/
theorem complexImVec_def {s : ℕ} (v : Fin s → ℂ) :
    complexImVec v = WithLp.toLp 2 (fun i ↦ (v i).im) := by rfl

/-- Coordinate evaluation of `complexImVec`. -/
@[simp]
theorem complexImVec_apply {s : ℕ} (v : Fin s → ℂ) (i : Fin s) :
    complexImVec v i = (v i).im := by rfl

/-- `2 × s` real-valued matrix `[Re vᵀ; Im vᵀ]` representing a complex signal `v : Fin s → ℂ`. -/
def rxRealMat {s : ℕ} (v : Fin s → ℂ) : Matrix (Fin 2) (Fin s) ℝ :=
  Matrix.of fun r i ↦ if r = 0 then (v i).re else (v i).im

/-- Definitional equation for `rxRealMat`. -/
theorem rxRealMat_def {s : ℕ} (v : Fin s → ℂ) :
    rxRealMat v = Matrix.of fun r i ↦ if r = 0 then (v i).re else (v i).im := by rfl

/-- Row `0` entry of `rxRealMat`. -/
@[simp]
theorem rxRealMat_zero {s : ℕ} (v : Fin s → ℂ) (i : Fin s) :
    rxRealMat v 0 i = (v i).re := by rfl

/-- Row `1` entry of `rxRealMat`. -/
@[simp]
theorem rxRealMat_one {s : ℕ} (v : Fin s → ℂ) (i : Fin s) :
    rxRealMat v 1 i = (v i).im := by rfl

/-- Baseband complex received signal `y = ∑_k √P h_k wBar_k + z` at the server. -/
def rxComplexSignal {K s : ℕ} (P : ℝ) (h : Fin K → ℂ)
    (wBar : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ) : Fin s → ℂ :=
  fun i ↦ (∑ k : Fin K, ((Real.sqrt P : ℂ) * h k) * (wBar k i : ℂ)) + z i

/-- Definitional equation for `rxComplexSignal`. -/
theorem rxComplexSignal_def {K s : ℕ} (P : ℝ) (h : Fin K → ℂ)
    (wBar : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ) :
    rxComplexSignal P h wBar z =
      fun i ↦ (∑ k : Fin K, ((Real.sqrt P : ℂ) * h k) * (wBar k i : ℂ)) + z i := by rfl

/-- Coordinate evaluation of `rxComplexSignal`. -/
@[simp]
theorem rxComplexSignal_apply {K s : ℕ} (P : ℝ) (h : Fin K → ℂ)
    (wBar : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ) (i : Fin s) :
    rxComplexSignal P h wBar z i =
      (∑ k : Fin K, ((Real.sqrt P : ℂ) * h k) * (wBar k i : ℂ)) + z i := by rfl

/-- Real-valued matrix equation `Y = √P H WBar + Z` for the complex received signal. -/
theorem rxRealMat_rxComplexSignal {K s : ℕ} (P : ℝ) (h : Fin K → ℂ)
    (wBar : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ) :
    rxRealMat (rxComplexSignal P h wBar z) =
      Real.sqrt P • (channelMatrix h * Matrix.of (fun k i ↦ wBar k i)) + rxRealMat z := by
  ext r i
  fin_cases r <;>
    simp [rxRealMat_def, rxComplexSignal_apply, Matrix.mul_apply, channelMatrix_def,
      Finset.mul_sum, mul_assoc]

/-- Server global model estimator `wHat = P⁻¹/² (bᵀ Y) + (α ⬝ᵥ μVec) • 1` from a complex
received signal `y`. -/
def serverEstimate {K s : ℕ} (P : ℝ) (b : Fin 2 → ℝ) (α μVec : Fin K → ℝ)
    (y : Fin s → ℂ) : EuclideanSpace ℝ (Fin s) :=
  ((Real.sqrt P)⁻¹ * b 0) • complexReVec y +
    ((Real.sqrt P)⁻¹ * b 1) • complexImVec y +
    (α ⬝ᵥ μVec) • onesVec s

/-- Definitional equation for `serverEstimate`. -/
theorem serverEstimate_def {K s : ℕ} (P : ℝ) (b : Fin 2 → ℝ) (α μVec : Fin K → ℝ)
    (y : Fin s → ℂ) :
    serverEstimate P b α μVec y =
      ((Real.sqrt P)⁻¹ * b 0) • complexReVec y +
        ((Real.sqrt P)⁻¹ * b 1) • complexImVec y +
        (α ⬝ᵥ μVec) • onesVec s := by rfl

/-- Coordinate evaluation of `serverEstimate`. -/
@[simp]
theorem serverEstimate_apply {K s : ℕ} (P : ℝ) (b : Fin 2 → ℝ) (α μVec : Fin K → ℝ)
    (y : Fin s → ℂ) (i : Fin s) :
    serverEstimate P b α μVec y i =
      (Real.sqrt P)⁻¹ * (b 0 * (y i).re + b 1 * (y i).im) + α ⬝ᵥ μVec := by
  rw [serverEstimate_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, complexReVec_apply,
    complexImVec_apply, onesVec_apply]
  ring

/-- Expansion of `serverEstimate` on `rxComplexSignal P h wBar z` when `0 < P`. -/
theorem serverEstimate_rxComplexSignal {K s : ℕ} {P : ℝ} (hP : 0 < P)
    (h : Fin K → ℂ) (b : Fin 2 → ℝ) (α μVec : Fin K → ℝ)
    (wBar : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ) :
    serverEstimate P b α μVec (rxComplexSignal P h wBar z) =
      (∑ k : Fin K, ((channelMatrix h)ᵀ *ᵥ b) k • wBar k) +
        (Real.sqrt P)⁻¹ • (b 0 • complexReVec z + b 1 • complexImVec z) +
        (α ⬝ᵥ μVec) • onesVec s := by
  have hsq : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  ext i
  simp only [serverEstimate_apply, rxComplexSignal_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, complexReVec_apply, complexImVec_apply, onesVec_apply,
    Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, Fin.sum_univ_two, channelMatrix_zero, channelMatrix_one]
  have hre : ∀ k : Fin K, (((Real.sqrt P : ℂ) * h k) * (wBar k i : ℂ)).re =
      Real.sqrt P * (h k).re * wBar k i := fun k ↦ by
    simp [Complex.mul_re]
  have him : ∀ k : Fin K, (((Real.sqrt P : ℂ) * h k) * (wBar k i : ℂ)).im =
      Real.sqrt P * (h k).im * wBar k i := fun k ↦ by
    simp [Complex.mul_im]
  simp_rw [hre, him]
  have hsum_eq :
      b 0 * ∑ x : Fin K, Real.sqrt P * (h x).re * wBar x i +
      b 1 * ∑ x : Fin K, Real.sqrt P * (h x).im * wBar x i =
      Real.sqrt P * ∑ x : Fin K, ((h x).re * b 0 + (h x).im * b 1) * wBar x i := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hrhs_sum :
      (∑ k : Fin K, ((h k).re * b 0 + (h k).im * b 1) • wBar k).ofLp i =
        ∑ k : Fin K, ((h k).re * b 0 + (h k).im * b 1) * wBar k i := by
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hrhs_sum]
  calc
    (Real.sqrt P)⁻¹ *
        (b 0 * ((∑ x : Fin K, Real.sqrt P * (h x).re * wBar x i) + (z i).re) +
         b 1 * ((∑ x : Fin K, Real.sqrt P * (h x).im * wBar x i) + (z i).im)) +
        ∑ i, α i * μVec i
      = (Real.sqrt P)⁻¹ *
          ((b 0 * ∑ x : Fin K, Real.sqrt P * (h x).re * wBar x i +
            b 1 * ∑ x : Fin K, Real.sqrt P * (h x).im * wBar x i) +
            (b 0 * (z i).re + b 1 * (z i).im)) + ∑ i, α i * μVec i := by ring
    _ = (Real.sqrt P)⁻¹ *
          (Real.sqrt P * ∑ x : Fin K, ((h x).re * b 0 + (h x).im * b 1) * wBar x i +
            (b 0 * (z i).re + b 1 * (z i).im)) + ∑ i, α i * μVec i := by rw [hsum_eq]
    _ = (∑ k : Fin K, ((h k).re * b 0 + (h k).im * b 1) * wBar k i) +
          (Real.sqrt P)⁻¹ * (b 0 * (z i).re + b 1 * (z i).im) +
          (∑ i, α i * μVec i) * 1 := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul, mul_one]

/-- Exact estimation error decomposition `wHat - ∑_k α_k w_k` when `0 < P` and each local
vector has `0 < sampleVar (w k)` (so `w_k = μ_k 1 + σ_k wBar_k`). -/
theorem serverEstimate_sub_weighted_sum {K s : ℕ} {P : ℝ} (hP : 0 < P)
    (h : Fin K → ℂ) (α : Fin K → ℝ) (b_eq : Fin 2 → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ)
    (hw : ∀ k : Fin K, 0 < sampleVar (w k)) :
    let μVec : Fin K → ℝ := fun k ↦ sampleMean (w k)
    let σVec : Fin K → ℝ := fun k ↦ sampleStd (w k)
    let wBar : Fin K → EuclideanSpace ℝ (Fin s) := fun k ↦ normalizeVec (w k)
    serverEstimate P b_eq α μVec (rxComplexSignal P h wBar z) -
        ∑ k : Fin K, α k • w k =
      (∑ k : Fin K, (((channelMatrix h)ᵀ *ᵥ b_eq) k - α k * σVec k) • wBar k) +
        (Real.sqrt P)⁻¹ • (b_eq 0 • complexReVec z + b_eq 1 • complexImVec z) := by
  intro μVec σVec wBar
  have hw_eq : ∑ k : Fin K, α k • w k =
      (α ⬝ᵥ μVec) • onesVec s + ∑ k : Fin K, (α k * σVec k) • wBar k := by
    have h1 : ∑ k : Fin K, α k • w k =
        ∑ k : Fin K, ((α k * μVec k) • onesVec s + (α k * σVec k) • wBar k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [eq_mean_add_std_smul_normalizeVec (hw k)]
      simp only [smul_add, smul_smul, μVec, σVec, wBar]
    rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [dotProduct, Finset.sum_smul]
  rw [serverEstimate_rxComplexSignal hP, hw_eq]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

end ChannelModel

/-! ### MSE matrix, optimal equalizer, batch heterogeneity, and cost metrics -/

section Metrics

/-- Equalizer MSE quadratic expression
`s * (‖bᵀ H - (α ⊙ σ)ᵀ‖² + SNR⁻¹ * ‖b‖²)`. -/
def mseQuadForm {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ) (σ α : Fin K → ℝ)
    (b : Fin 2 → ℝ) : ℝ :=
  (s : ℝ) * (∑ k : Fin K, (((channelMatrix h)ᵀ *ᵥ b) k - α k * σ k) ^ 2 +
    snr⁻¹ * (b 0 ^ 2 + b 1 ^ 2))

/-- Definitional equation for `mseQuadForm`. -/
theorem mseQuadForm_def {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ) (σ α : Fin K → ℝ)
    (b : Fin 2 → ℝ) :
    mseQuadForm s snr h σ α b =
      (s : ℝ) * (∑ k : Fin K, (((channelMatrix h)ᵀ *ᵥ b) k - α k * σ k) ^ 2 +
        snr⁻¹ * (b 0 ^ 2 + b 1 ^ 2)) := by rfl

/-- Reduced `K × K` MSE matrix `diag(σ) * (I_K + SNR * Hᵀ H)⁻¹ * diag(σ)`. -/
def mseMatrix {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal σ * ((1 : Matrix (Fin K) (Fin K) ℝ) +
    snr • ((channelMatrix h)ᵀ * channelMatrix h))⁻¹ * Matrix.diagonal σ

/-- Definitional equation for `mseMatrix`. -/
theorem mseMatrix_def {K : ℕ} (h : Fin K → ℂ) (snr : ℝ) (σ : Fin K → ℝ) :
    mseMatrix h snr σ = Matrix.diagonal σ * ((1 : Matrix (Fin K) (Fin K) ℝ) +
      snr • ((channelMatrix h)ᵀ * channelMatrix h))⁻¹ * Matrix.diagonal σ := by rfl

/-- Optimal equalization vector
`b_opt = (SNR⁻¹ * I_2 + H * Hᵀ)⁻¹ * H * (α ⊙ σ)`. -/
def optEqualizer {K : ℕ} (snr : ℝ) (h : Fin K → ℂ) (σ α : Fin K → ℝ) : Fin 2 → ℝ :=
  (snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ)⁻¹ *ᵥ
    (channelMatrix h *ᵥ (fun k ↦ α k * σ k))

/-- Definitional equation for `optEqualizer`. -/
theorem optEqualizer_def {K : ℕ} (snr : ℝ) (h : Fin K → ℂ) (σ α : Fin K → ℝ) :
    optEqualizer snr h σ α =
      (snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ)⁻¹ *ᵥ
        (channelMatrix h *ᵥ (fun k ↦ α k * σ k)) := by rfl

/-- Optimal MSE achieved at `b_opt`, written via the Woodbury-reduced quadratic form
`s * (α ⬝ᵥ (mseMatrix h snr σ *ᵥ α))`. -/
def optMSE {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ) (σ α : Fin K → ℝ) : ℝ :=
  (s : ℝ) * (α ⬝ᵥ (mseMatrix h snr σ *ᵥ α))

/-- Definitional equation for `optMSE`. -/
theorem optMSE_def {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ) (σ α : Fin K → ℝ) :
    optMSE s snr h σ α = (s : ℝ) * (α ⬝ᵥ (mseMatrix h snr σ *ᵥ α)) := by rfl

/-- Vector `b_s = [1 / B_1, ..., 1 / B_K]ᵀ` of inverse batch sizes. -/
def invBatchVec {K : ℕ} (B : Fin K → ℕ) : Fin K → ℝ :=
  fun k ↦ (B k : ℝ)⁻¹

/-- Definitional equation for `invBatchVec`. -/
theorem invBatchVec_def {K : ℕ} (B : Fin K → ℕ) :
    invBatchVec B = fun k ↦ (B k : ℝ)⁻¹ := by rfl

/-- Coordinate evaluation of `invBatchVec`. -/
@[simp]
theorem invBatchVec_apply {K : ℕ} (B : Fin K → ℕ) (k : Fin K) :
    invBatchVec B k = (B k : ℝ)⁻¹ := by rfl

/-- Total batch size `B = ∑_k B_k`. -/
def totalBatch {K : ℕ} (B : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, B k

/-- Definitional equation for `totalBatch`. -/
theorem totalBatch_def {K : ℕ} (B : Fin K → ℕ) :
    totalBatch B = ∑ k : Fin K, B k := by rfl

/-- Ideal heterogeneity-aware weight vector `b_w = [B_1 / B, ..., B_K / B]ᵀ`. -/
def batchWeightVec {K : ℕ} (B : Fin K → ℕ) : Fin K → ℝ :=
  fun k ↦ (B k : ℝ) / (totalBatch B : ℝ)

/-- Definitional equation for `batchWeightVec`. -/
theorem batchWeightVec_def {K : ℕ} (B : Fin K → ℕ) :
    batchWeightVec B = fun k ↦ (B k : ℝ) / (totalBatch B : ℝ) := by rfl

/-- Coordinate evaluation of `batchWeightVec`. -/
@[simp]
theorem batchWeightVec_apply {K : ℕ} (B : Fin K → ℕ) (k : Fin K) :
    batchWeightVec B k = (B k : ℝ) / (totalBatch B : ℝ) := by rfl

/-- Nonnegativity of `batchWeightVec` entries. -/
theorem batchWeightVec_nonneg {K : ℕ} (B : Fin K → ℕ) (k : Fin K) :
    0 ≤ batchWeightVec B k := by
  rw [batchWeightVec_apply]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Sum of entries of `batchWeightVec` equals `1` when `0 < totalBatch B`. -/
theorem sum_batchWeightVec {K : ℕ} {B : Fin K → ℕ} (hB : 0 < totalBatch B) :
    ∑ k : Fin K, batchWeightVec B k = 1 := by
  have hB0 : ((∑ k : Fin K, B k : ℕ) : ℝ) ≠ 0 := by
    rw [← totalBatch_def]
    exact Nat.cast_ne_zero.mpr hB.ne'
  simp only [batchWeightVec_apply, ← Finset.sum_div, totalBatch_def, Nat.cast_sum]
  exact div_self (by simpa [Nat.cast_sum] using hB0)

/-- WAFeL per-round error term `I_t(α)` from the paper's convergence rate bound. -/
def wafelErrorTerm {K : ℕ} (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ)
    (mseVal : ℝ) (α : Fin K → ℝ) : ℝ :=
  L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2 * (α ⬝ᵥ invBatchVec B) +
    η ^ 2 * σg ^ 2 * (τ : ℝ) * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) + mseVal

/-- Definitional equation for `wafelErrorTerm`. -/
theorem wafelErrorTerm_def {K : ℕ} (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ)
    (mseVal : ℝ) (α : Fin K → ℝ) :
    wafelErrorTerm L η τ σg B mseVal α =
      L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2 * (α ⬝ᵥ invBatchVec B) +
        η ^ 2 * σg ^ 2 * (τ : ℝ) * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) + mseVal := by
  rfl

/-- Repaired WAFeL per-round error term `I_t^rep(α)` incorporating the factor `2` from Young's
inequality on dependent local stochastic-gradient variance terms when `τ ≥ 2`. -/
def wafelRepairedErrorTerm {K : ℕ} (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ)
    (mseVal : ℝ) (α : Fin K → ℝ) : ℝ :=
  L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1)) * σg ^ 2 * (α ⬝ᵥ invBatchVec B) +
    2 * η ^ 2 * σg ^ 2 * (τ : ℝ) * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) + mseVal

/-- Definitional equation for `wafelRepairedErrorTerm`. -/
theorem wafelRepairedErrorTerm_def {K : ℕ} (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ)
    (mseVal : ℝ) (α : Fin K → ℝ) :
    wafelRepairedErrorTerm L η τ σg B mseVal α =
      L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1)) * σg ^ 2 * (α ⬝ᵥ invBatchVec B) +
        2 * η ^ 2 * σg ^ 2 * (τ : ℝ) * (α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α)) +
        mseVal := by rfl

/-- Error-free FedAvg error term `I = L η³ (τ(τ-1)/2) (σ_g² / B) K + η² τ (σ_g² / B)`. -/
def idealErrorTerm (K : ℕ) (L η : ℝ) (τ : ℕ) (σg : ℝ) (Btot : ℕ) : ℝ :=
  L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * (σg ^ 2 / (Btot : ℝ)) * (K : ℝ) +
    η ^ 2 * (τ : ℝ) * (σg ^ 2 / (Btot : ℝ))

/-- Definitional equation for `idealErrorTerm`. -/
theorem idealErrorTerm_def (K : ℕ) (L η : ℝ) (τ : ℕ) (σg : ℝ) (Btot : ℕ) :
    idealErrorTerm K L η τ σg Btot =
      L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * (σg ^ 2 / (Btot : ℝ)) * (K : ℝ) +
        η ^ 2 * (τ : ℝ) * (σg ^ 2 / (Btot : ℝ)) := by rfl

/-- Repaired error-free FedAvg error term for general `τ ≥ 1`. -/
def idealRepairedErrorTerm (K : ℕ) (L η : ℝ) (τ : ℕ) (σg : ℝ) (Btot : ℕ) : ℝ :=
  L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1)) * (σg ^ 2 / (Btot : ℝ)) * (K : ℝ) +
    2 * η ^ 2 * (τ : ℝ) * (σg ^ 2 / (Btot : ℝ))

/-- Definitional equation for `idealRepairedErrorTerm`. -/
theorem idealRepairedErrorTerm_def (K : ℕ) (L η : ℝ) (τ : ℕ) (σg : ℝ) (Btot : ℕ) :
    idealRepairedErrorTerm K L η τ σg Btot =
      L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1)) * (σg ^ 2 / (Btot : ℝ)) * (K : ℝ) +
        2 * η ^ 2 * (τ : ℝ) * (σg ^ 2 / (Btot : ℝ)) := by rfl

/-- Quadratic cost matrix `G_t = s • mseMatrix + η² σ_g² τ • diag(b_s)`. -/
def costMatrix {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ) (σ : Fin K → ℝ)
    (η σg : ℝ) (τ : ℕ) (B : Fin K → ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  (s : ℝ) • mseMatrix h snr σ + (η ^ 2 * σg ^ 2 * (τ : ℝ)) • Matrix.diagonal (invBatchVec B)

/-- Definitional equation for `costMatrix`. -/
theorem costMatrix_def {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ) (σ : Fin K → ℝ)
    (η σg : ℝ) (τ : ℕ) (B : Fin K → ℕ) :
    costMatrix s snr h σ η σg τ B =
      (s : ℝ) • mseMatrix h snr σ +
        (η ^ 2 * σg ^ 2 * (τ : ℝ)) • Matrix.diagonal (invBatchVec B) := by rfl

/-- Linear cost vector `c = L η³ (τ(τ-1)/2) σ_g² b_s`. -/
def costLinear {K : ℕ} (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ) : Fin K → ℝ :=
  (L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2) • invBatchVec B

/-- Definitional equation for `costLinear`. -/
theorem costLinear_def {K : ℕ} (L η : ℝ) (τ : ℕ) (σg : ℝ) (B : Fin K → ℕ) :
    costLinear L η τ σg B =
      (L * η ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * σg ^ 2) • invBatchVec B := by rfl

/-- Equivalence of the quadratic cost `αᵀ G_t α + αᵀ c` with `wafelErrorTerm`. -/
theorem quad_cost_eq_wafelErrorTerm {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ)
    (σ : Fin K → ℝ) (L η σg : ℝ) (τ : ℕ) (B : Fin K → ℕ) (α : Fin K → ℝ) :
    α ⬝ᵥ (costMatrix s snr h σ η σg τ B *ᵥ α) + α ⬝ᵥ costLinear L η τ σg B =
      wafelErrorTerm L η τ σg B (optMSE s snr h σ α) α := by
  rw [costMatrix_def, costLinear_def, wafelErrorTerm_def, optMSE_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

end Metrics

end

end Papers.arxiv_2409_07822
