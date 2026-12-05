module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Downlink Transmission Model, Capacity, and MSE Derivation for Near-Field SIM-MIMO

This module formalizes the downlink data transmission model, power allocation and feasible power
set, interference-plus-noise covariance, achievable user rate and weighted sum rate, linear
receive combining, and the stochastic mean-square error (MSE) matrix derivation under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for `arXiv:2408.01684v1` (Section III
and Section IV.A through Eq. (18)).

## Main declarations

* Canonical Frobenius norm identities (`norm_sq_eq_re_trace_mul_conjTranspose`,
  `norm_sq_eq_re_trace_conjTranspose_mul`, `norm_sq_diagonal_real`).
* BS-to-layer-1 slicing and block-excluded interference matrices (`bsLayerSlice`,
  `blockExcludedSlices`, `blockExcludedPower`, `blockExcludedPower_eq_reindex_blockDiagonal`,
  `blockExcluded_interference_eq`).
* Square-root diagonal power allocation (`powerAllocMatrix`, `isHermitian_powerAllocMatrix`,
  `powerAllocMatrix_sq`, `norm_sq_powerAllocMatrix`).
* Downlink signal model, feasible power set, covariance, and capacity (`effectiveUserChannel`,
  `downlinkReceivedSignal`, `SatisfiesPowerConstraint`, `powerFeasibleSet`,
  `isClosed_powerFeasibleSet`, `isCompact_powerFeasibleSet`, `convex_powerFeasibleSet`,
  `interferenceNoiseCov`, `posDef_interferenceNoiseCov`, `achievableRateFromCov`,
  `achievableRateFromCov_eq_mimoInstCapacityNats`,
  `achievableRateFromCov_eq_mimoInstCapacityNats_sqrt`, `achievableRateFromCov_nonneg`,
  `userAchievableRate`, `userAchievableRate_nonneg`, `weightedSumRate`, `weightedSumRate_nonneg`).
* Receive combining, MSE matrix, and Bochner expectation derivation (`estimatedSignal`,
  `estimationErrorVec`, `mseMatrixFromCov`, `userMseMatrix`, `userMseMatrix_eq_blockExcluded`,
  `secondMoment_error_eq_userMseMatrix`, `posDef_mseMatrixFromCov`, `posDef_userMseMatrix`,
  `integrable_estimationErrorVec_mul_star`, `integral_estimationErrorVec_eq_mseMatrixFromCov`,
  `integral_estimationErrorVec_eq_userMseMatrix`, `exists_properComplexGaussian_downlink_model`).

## Source correspondence

* Section III.A, Eqs. (10)–(11) & Section IV.A, Eq. (14e): `bsLayerSlice`, `powerAllocMatrix`,
  `effectiveUserChannel`, `downlinkReceivedSignal`, `downlinkReceivedSignal_eq_sum_univ`,
  `SatisfiesPowerConstraint`, `powerFeasibleSet`.
* Section III.B, Eqs. (12)–(13) & Section IV.A, Eq. (14a): `interferenceNoiseCov`,
  `achievableRateFromCov`, `userAchievableRate`, `weightedSumRate`.
* Section IV.A, Eqs. (15) & (18): `estimatedSignal`, `estimationErrorVec`, `mseMatrixFromCov`,
  `userMseMatrix`, `blockExcludedSlices`, `blockExcludedPower`, `userMseMatrix_eq_blockExcluded`,
  `integral_estimationErrorVec_eq_userMseMatrix`, `exists_properComplexGaussian_downlink_model`.

## Formalization notes

* In Eq. (12) of `arXiv:2408.01684v1`, the displayed desired-signal channel factor omits the SIM
  transfer matrix $\mathbf{G}$, whereas Eqs. (10), (13), and (18) include $\mathbf{G}$ via
  $\mathbf{F}_{k,i} = \mathbf{H}_k \mathbf{G} \mathbf{W}_i^1 \mathbf{P}_i$. Parameterizing
  `achievableRateFromCov` and `mseMatrixFromCov` by a general desired channel $\mathbf{F}$ covers
  both $\mathbf{F}_{k,k} = \mathbf{H}_k \mathbf{G} \mathbf{W}_k^1 \mathbf{P}_k$ and the
  $\mathbf{G} = \mathbf{I}_N$ specialization.
* In Eq. (15), the paper writes $\tilde{\mathbf{x}}_k = \mathbf{U}_k^{\mathsf{H}} \mathbf{r}_k$
  for the received vector $\mathbf{y}_k$ from Eq. (10); `estimatedSignal` accepts $\mathbf{y}_k$
  directly.
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix MeasureTheory ProbabilityTheory PaperLib
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### Canonical Frobenius Norm Bridges -/

/-- The squared Frobenius norm of a complex matrix equals the real part of
$\mathrm{tr}(\mathbf{A} \mathbf{A}^{\mathsf{H}})$. -/
theorem norm_sq_eq_re_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ((A * Aᴴ).trace).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) A, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.trace_mul_comm Aᴴ A, RCLike.re_eq_complex_re]

/-- The squared Frobenius norm of a complex matrix equals the real part of
$\mathrm{tr}(\mathbf{A}^{\mathsf{H}} \mathbf{A})$. -/
theorem norm_sq_eq_re_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ((Aᴴ * A).trace).re := by
  rw [norm_sq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm]

/-- For a real diagonal matrix, the squared Frobenius norm equals the sum of squared diagonal
entries. -/
theorem norm_sq_diagonal_real {m : Type*} [Fintype m] [DecidableEq m] (p : m → ℝ) :
    ‖Matrix.diagonal (fun i ↦ (p i : ℂ))‖ ^ 2 = ∑ i : m, (p i) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Complex.normSq_ofReal, sq]
  · intro j _ hji; simp [diagonal_apply_ne _ hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### BS-to-Layer-1 Slicing and Block-Excluded Interference Matrices -/

/-- The $k$-th $N \times M$ column block slice of the BS-to-first-SIM-layer channel matrix
$\mathbf{W}^1 \in \mathbb{C}^{N \times KM}$. -/
def bsLayerSlice {K M N : ℕ} (W1_full : Matrix (Fin N) (Fin (K * M)) ℂ) (k : Fin K) :
    Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m ↦ W1_full n (finProdFinEquiv (k, m))

/-- Definitional equation for `bsLayerSlice`. -/
theorem bsLayerSlice_def {K M N : ℕ} (W1_full : Matrix (Fin N) (Fin (K * M)) ℂ) (k : Fin K) :
    bsLayerSlice W1_full k = Matrix.of fun n m ↦ W1_full n (finProdFinEquiv (k, m)) := by rfl

/-- Entrywise evaluation of `bsLayerSlice`. -/
@[simp, grind =]
theorem bsLayerSlice_apply {K M N : ℕ} (W1_full : Matrix (Fin N) (Fin (K * M)) ℂ) (k : Fin K)
    (n : Fin N) (m : Fin M) :
    bsLayerSlice W1_full k n m = W1_full n (finProdFinEquiv (k, m)) := by rfl

/-- Horizontal concatenation $\mathbf{W}_{\bar{k}}^1$ of all user channel blocks except user
$k$. -/
def blockExcludedSlices {K M N : ℕ} (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (k : Fin K) :
    Matrix (Fin N) ({i : Fin K // i ≠ k} × Fin M) ℂ :=
  Matrix.of fun n p ↦ W1 p.1.1 n p.2

/-- Definitional equation for `blockExcludedSlices`. -/
theorem blockExcludedSlices_def {K M N : ℕ} (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (k : Fin K) :
    blockExcludedSlices W1 k = Matrix.of fun n p ↦ W1 p.1.1 n p.2 := by rfl

/-- Entrywise evaluation of `blockExcludedSlices`. -/
@[simp, grind =]
theorem blockExcludedSlices_apply {K M N : ℕ} (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (k : Fin K)
    (n : Fin N) (p : {i : Fin K // i ≠ k} × Fin M) :
    blockExcludedSlices W1 k n p = W1 p.1.1 n p.2 := by rfl

/-- Block-diagonal matrix $\mathbf{P}_{\bar{k}}$ formed from all user power matrices except user
$k$. -/
def blockExcludedPower {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    Matrix ({i : Fin K // i ≠ k} × Fin M) ({i : Fin K // i ≠ k} × Fin M) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then P p.1.1 p.2 q.2 else 0

/-- Definitional equation for `blockExcludedPower`. -/
theorem blockExcludedPower_def {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    blockExcludedPower P k = Matrix.of fun p q ↦ if p.1 = q.1 then P p.1.1 p.2 q.2 else 0 := by
  rfl

/-- Entrywise evaluation of `blockExcludedPower`. -/
@[simp, grind =]
theorem blockExcludedPower_apply {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    (p q : {i : Fin K // i ≠ k} × Fin M) :
    blockExcludedPower P k p q = if p.1 = q.1 then P p.1.1 p.2 q.2 else 0 := by rfl

/-- If every per-user power matrix $\mathbf{P}_i$ is Hermitian, then $\mathbf{P}_{\bar{k}}$ is
Hermitian. -/
theorem isHermitian_blockExcludedPower {K M : ℕ} {P : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hP : ∀ i, (P i).IsHermitian) (k : Fin K) : (blockExcludedPower P k).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, blockExcludedPower_apply]
  split_ifs with h1 h2 h2
  · rw [h1]
    exact congr_fun (congr_fun (hP p.1.1).eq p.2) q.2
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · simp

/-- `blockExcludedPower` equals `Matrix.blockDiagonal` reindexed to put the user block index
first. -/
theorem blockExcludedPower_eq_reindex_blockDiagonal {K M : ℕ}
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    blockExcludedPower P k =
      Matrix.reindex (Equiv.prodComm (Fin M) {i : Fin K // i ≠ k})
        (Equiv.prodComm (Fin M) {i : Fin K // i ≠ k})
        (Matrix.blockDiagonal fun i : {i : Fin K // i ≠ k} ↦ P i.1) := by
  ext p q
  simp [blockExcludedPower_apply, Matrix.reindex_apply, Matrix.blockDiagonal_apply]

private theorem blockExcludedSlices_mul_blockExcludedPower_mul_conjTranspose {K M N : ℕ}
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    blockExcludedSlices W1 k * (blockExcludedPower P k * (blockExcludedPower P k)ᴴ) *
        (blockExcludedSlices W1 k)ᴴ =
      ∑ i ∈ Finset.univ.erase k, W1 i * P i * (P i)ᴴ * (W1 i)ᴴ := by
  have hhalf (n : Fin N) (i : {j : Fin K // j ≠ k}) (m : Fin M) :
      (blockExcludedSlices W1 k * blockExcludedPower P k) n (i, m) = (W1 i.1 * P i.1) n m := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockExcludedSlices_apply,
      blockExcludedPower_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcore :
      blockExcludedSlices W1 k * (blockExcludedPower P k * (blockExcludedPower P k)ᴴ) *
          (blockExcludedSlices W1 k)ᴴ =
        (blockExcludedSlices W1 k * blockExcludedPower P k) *
          (blockExcludedSlices W1 k * blockExcludedPower P k)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hcore]
  ext n₁ n₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  have hlhs :
      (∑ i : {j : Fin K // j ≠ k}, ∑ m : Fin M,
        (blockExcludedSlices W1 k * blockExcludedPower P k) n₁ (i, m) *
          (blockExcludedSlices W1 k * blockExcludedPower P k)ᴴ (i, m) n₂) =
      ∑ i : {j : Fin K // j ≠ k}, (W1 i.1 * P i.1 * (P i.1)ᴴ * (W1 i.1)ᴴ) n₁ n₂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod :
        W1 i.1 * P i.1 * (P i.1)ᴴ * (W1 i.1)ᴴ = (W1 i.1 * P i.1) * (W1 i.1 * P i.1)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [conjTranspose_apply, conjTranspose_apply, hhalf n₁ i m, hhalf n₂ i m]
  rw [hlhs]
  symm
  exact Finset.sum_subtype (Finset.univ.erase k) (fun i ↦ by simp)
    (fun i ↦ (W1 i * P i * (P i)ᴴ * (W1 i)ᴴ) n₁ n₂)

/-- The block-excluded interference matrix product expands as the sum over all interfering users
$i \neq k$. -/
theorem blockExcluded_interference_eq {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    (U k)ᴴ * H k * G * blockExcludedSlices W1 k *
        (blockExcludedPower P k * (blockExcludedPower P k)ᴴ) *
        (blockExcludedSlices W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k =
      ∑ i ∈ Finset.univ.erase k,
        (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k := by
  have hmid := blockExcludedSlices_mul_blockExcludedPower_mul_conjTranspose W1 P k
  have hreassoc :
      (U k)ᴴ * H k * G * blockExcludedSlices W1 k *
          (blockExcludedPower P k * (blockExcludedPower P k)ᴴ) *
          (blockExcludedSlices W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k =
        ((U k)ᴴ * H k * G) *
          (blockExcludedSlices W1 k * (blockExcludedPower P k * (blockExcludedPower P k)ᴴ) *
            (blockExcludedSlices W1 k)ᴴ) *
          (Gᴴ * (H k)ᴴ * U k) := by
    simp only [Matrix.mul_assoc]
  rw [hreassoc, hmid, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_assoc]

/-! ### Square-Root Diagonal Power Allocation -/

/-- Square-root diagonal power allocation matrix $\mathbf{P}_k = \mathrm{diag}(\sqrt{p_1}, \dots,
\sqrt{p_M})$. -/
noncomputable def powerAllocMatrix {M : ℕ} (p : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun m ↦ (Real.sqrt (p m) : ℂ)

/-- Definitional equation for `powerAllocMatrix`. -/
theorem powerAllocMatrix_def {M : ℕ} (p : Fin M → ℝ) :
    powerAllocMatrix p = Matrix.diagonal fun m ↦ (Real.sqrt (p m) : ℂ) := by rfl

/-- Diagonal entry of `powerAllocMatrix`. -/
@[simp, grind =]
theorem powerAllocMatrix_apply_same {M : ℕ} (p : Fin M → ℝ) (m : Fin M) :
    powerAllocMatrix p m m = (Real.sqrt (p m) : ℂ) := by
  simp [powerAllocMatrix]

/-- Off-diagonal entry of `powerAllocMatrix`. -/
@[simp, grind =]
theorem powerAllocMatrix_apply_ne {M : ℕ} (p : Fin M → ℝ) {i j : Fin M} (h : i ≠ j) :
    powerAllocMatrix p i j = 0 := by
  simp [powerAllocMatrix, diagonal_apply_ne _ h]

/-- The square-root diagonal power allocation matrix is Hermitian. -/
theorem isHermitian_powerAllocMatrix {M : ℕ} (p : Fin M → ℝ) :
    (powerAllocMatrix p).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Squaring `powerAllocMatrix p` for non-negative stream powers $p \ge 0$ recovers the diagonal
power matrix $\mathrm{diag}(p_1, \dots, p_M)$. -/
theorem powerAllocMatrix_sq {M : ℕ} {p : Fin M → ℝ} (hp : ∀ m, 0 ≤ p m) :
    powerAllocMatrix p ^ 2 = Matrix.diagonal fun m ↦ (p m : ℂ) := by
  rw [powerAllocMatrix_def, sq, Matrix.diagonal_mul_diagonal]
  congr 1; ext m
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp m)]

/-- The squared Frobenius norm of `powerAllocMatrix p` equals $\sum_{m=1}^M p_m$ when
$p \ge 0$. -/
theorem norm_sq_powerAllocMatrix {M : ℕ} {p : Fin M → ℝ} (hp : ∀ m, 0 ≤ p m) :
    ‖powerAllocMatrix p‖ ^ 2 = ∑ m : Fin M, p m := by
  rw [powerAllocMatrix_def, norm_sq_diagonal_real]
  exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hp m)

/-! ### Downlink Data Transmission and Power Feasible Set -/

/-- Effective end-to-end downlink channel matrix $\mathbf{F}_{k,i} = \mathbf{H}_k \mathbf{G}
\mathbf{W}_i^1 \mathbf{P}_i$. -/
def effectiveUserChannel {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (P_i : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  H_k * G * W1_i * P_i

/-- Definitional equation for `effectiveUserChannel`. -/
theorem effectiveUserChannel_def {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (P_i : Matrix (Fin M) (Fin M) ℂ) :
    effectiveUserChannel H_k G W1_i P_i = H_k * G * W1_i * P_i := by rfl

/-- Entrywise evaluation of `effectiveUserChannel`. -/
@[simp, grind =]
theorem effectiveUserChannel_apply {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (P_i : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) :
    effectiveUserChannel H_k G W1_i P_i a b = (H_k * G * W1_i * P_i) a b := by rfl

/-- Downlink received signal vector at user $k$, decomposed into desired signal, multi-user
interference, and additive noise $\mathbf{n}_k$. -/
def downlinkReceivedSignal {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (k : Fin K) : Fin M → ℂ :=
  (H_k * G * W1 k * P k) *ᵥ x k +
    (H_k * G) *ᵥ (∑ i ∈ Finset.univ.erase k, (W1 i * P i) *ᵥ x i) + n_k

/-- Definitional equation for `downlinkReceivedSignal`. -/
theorem downlinkReceivedSignal_def {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (k : Fin K) :
    downlinkReceivedSignal H_k G W1 P x n_k k =
      (H_k * G * W1 k * P k) *ᵥ x k +
        (H_k * G) *ᵥ (∑ i ∈ Finset.univ.erase k, (W1 i * P i) *ᵥ x i) + n_k := by rfl

/-- Entrywise evaluation of `downlinkReceivedSignal`. -/
@[simp, grind =]
theorem downlinkReceivedSignal_apply {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (k : Fin K) (m : Fin M) :
    downlinkReceivedSignal H_k G W1 P x n_k k m =
      ((H_k * G * W1 k * P k) *ᵥ x k +
        (H_k * G) *ᵥ (∑ i ∈ Finset.univ.erase k, (W1 i * P i) *ᵥ x i) + n_k) m := by rfl

/-- The downlink received signal expressed in terms of `effectiveUserChannel`. -/
theorem downlinkReceivedSignal_eq_effectiveUserChannel {K M N : ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (x : Fin K → Fin M → ℂ) (n_k : Fin M → ℂ) (k : Fin K) :
    downlinkReceivedSignal H_k G W1 P x n_k k =
      (effectiveUserChannel H_k G (W1 k) (P k)) *ᵥ x k +
        (∑ i ∈ Finset.univ.erase k, (effectiveUserChannel H_k G (W1 i) (P i)) *ᵥ x i) +
        n_k := by
  rw [downlinkReceivedSignal_def, effectiveUserChannel_def]
  simp only [effectiveUserChannel_def, mulVec_sum, mulVec_mulVec, Matrix.mul_assoc]

/-- The separated downlink signal equals the sum over all users plus noise. -/
theorem downlinkReceivedSignal_eq_sum_univ {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (k : Fin K) :
    downlinkReceivedSignal H_k G W1 P x n_k k =
      (∑ i : Fin K, (H_k * G * W1 i * P i) *ᵥ x i) + n_k := by
  rw [downlinkReceivedSignal_eq_effectiveUserChannel]
  simp only [effectiveUserChannel_def]
  rw [Finset.add_sum_erase Finset.univ (fun i ↦ (H_k * G * W1 i * P i) *ᵥ x i)
    (Finset.mem_univ k)]

/-- Base-station total transmit power constraint $\sum_{k=1}^K \|\mathbf{P}_k\|_F^2 \le
P_{\max}$. -/
def SatisfiesPowerConstraint {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (P_max : ℝ) :
    Prop :=
  ∑ k : Fin K, ‖P k‖ ^ 2 ≤ P_max

/-- Equivalence characterizing `SatisfiesPowerConstraint`. -/
@[simp, grind =]
theorem satisfiesPowerConstraint_iff {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (P_max : ℝ) :
    SatisfiesPowerConstraint P P_max ↔ ∑ k : Fin K, ‖P k‖ ^ 2 ≤ P_max := by rfl

/-- Any power budget $P_{\max}$ admitting a feasible allocation is non-negative. -/
theorem satisfiesPowerConstraint_nonneg_budget {K M : ℕ}
    {P : Fin K → Matrix (Fin M) (Fin M) ℂ} {P_max : ℝ}
    (hP : SatisfiesPowerConstraint P P_max) : 0 ≤ P_max :=
  le_trans (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖P k‖) hP

/-- Feasible set of transmit power allocation tuples satisfying the total power budget. -/
def powerFeasibleSet (K M : ℕ) (P_max : ℝ) : Set (Fin K → Matrix (Fin M) (Fin M) ℂ) :=
  {P | SatisfiesPowerConstraint P P_max}

/-- Definitional equation for `powerFeasibleSet`. -/
theorem powerFeasibleSet_def (K M : ℕ) (P_max : ℝ) :
    powerFeasibleSet K M P_max = {P | SatisfiesPowerConstraint P P_max} := by rfl

/-- Membership characterization for `powerFeasibleSet`. -/
@[simp, grind =]
theorem mem_powerFeasibleSet_iff {K M : ℕ} (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (P_max : ℝ) :
    P ∈ powerFeasibleSet K M P_max ↔ SatisfiesPowerConstraint P P_max := by rfl

/-- The feasible power set is closed in the Frobenius product topology. -/
theorem isClosed_powerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    IsClosed (powerFeasibleSet K M P_max) := by
  have hcont : Continuous (fun P : Fin K → Matrix (Fin M) (Fin M) ℂ ↦ ∑ k : Fin K, ‖P k‖ ^ 2) :=
    continuous_finsetSum _ fun k _ ↦ (continuous_norm.comp (continuous_apply k)).pow 2
  rw [powerFeasibleSet_def]
  exact isClosed_Iic.preimage hcont

/-- The feasible power set is compact in the Frobenius product topology. -/
theorem isCompact_powerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    IsCompact (powerFeasibleSet K M P_max) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_powerFeasibleSet K M P_max, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (max P_max 0), fun P hP ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro k
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖P k‖ ^ 2 ≤ ∑ j : Fin K, ‖P j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖P j‖) (Finset.mem_univ k)
    _ ≤ P_max := (mem_powerFeasibleSet_iff P P_max).mp hP
    _ ≤ max P_max 0 := le_max_left _ _

/-- The feasible power set is convex over $\mathbb{R}$. -/
theorem convex_powerFeasibleSet (K M : ℕ) (P_max : ℝ) :
    Convex ℝ (powerFeasibleSet K M P_max) := by
  intro P hP Q hQ a b ha hb hab
  rw [mem_powerFeasibleSet_iff, satisfiesPowerConstraint_iff] at hP hQ ⊢
  have hterm (k : Fin K) : ‖(a • P + b • Q) k‖ ^ 2 ≤ a * ‖P k‖ ^ 2 + b * ‖Q k‖ ^ 2 := by
    have hnorm : ‖a • P k + b • Q k‖ ≤ a * ‖P k‖ + b * ‖Q k‖ := by
      calc ‖a • P k + b • Q k‖ ≤ ‖a • P k‖ + ‖b • Q k‖ := norm_add_le _ _
        _ = a * ‖P k‖ + b * ‖Q k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • P k + b • Q k‖ ^ 2 ≤ (a * ‖P k‖ + b * ‖Q k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hconv : (a * ‖P k‖ + b * ‖Q k‖) ^ 2 ≤ a * ‖P k‖ ^ 2 + b * ‖Q k‖ ^ 2 := by
      have hdiff : (a + b) * (a * ‖P k‖ ^ 2 + b * ‖Q k‖ ^ 2) - (a * ‖P k‖ + b * ‖Q k‖) ^ 2 =
          a * b * (‖P k‖ - ‖Q k‖) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (‖P k‖ - ‖Q k‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      rw [hab, one_mul] at hdiff; linarith
    exact hsq.trans hconv
  calc ∑ k : Fin K, ‖(a • P + b • Q) k‖ ^ 2
      ≤ ∑ k : Fin K, (a * ‖P k‖ ^ 2 + b * ‖Q k‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = a * (∑ k : Fin K, ‖P k‖ ^ 2) + b * (∑ k : Fin K, ‖Q k‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * P_max + b * P_max :=
        add_le_add (mul_le_mul_of_nonneg_left hP ha) (mul_le_mul_of_nonneg_left hQ hb)
    _ = P_max := by rw [← add_mul, hab, one_mul]

/-! ### Interference-Plus-Noise Covariance and Achievable Rate -/

/-- Expansion of $\mathbf{F}_{k,i} \mathbf{F}_{k,i}^{\mathsf{H}}$ for
`effectiveUserChannel`. -/
theorem effectiveUserChannel_mul_conjTranspose {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1_i : Matrix (Fin N) (Fin M) ℂ)
    (P_i : Matrix (Fin M) (Fin M) ℂ) :
    (effectiveUserChannel H_k G W1_i P_i) * (effectiveUserChannel H_k G W1_i P_i)ᴴ =
      H_k * G * W1_i * (P_i * P_iᴴ) * W1_iᴴ * Gᴴ * H_kᴴ := by
  simp only [effectiveUserChannel_def, conjTranspose_mul, Matrix.mul_assoc]

/-- Outer product expansion when $\mathbf{P}_i$ is Hermitian. -/
theorem effectiveUserChannel_mul_conjTranspose_of_isHermitian {M N : ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1_i : Matrix (Fin N) (Fin M) ℂ) {P_i : Matrix (Fin M) (Fin M) ℂ} (hP : P_i.IsHermitian) :
    (effectiveUserChannel H_k G W1_i P_i) * (effectiveUserChannel H_k G W1_i P_i)ᴴ =
      H_k * G * W1_i * P_i ^ 2 * W1_iᴴ * Gᴴ * H_kᴴ := by
  rw [effectiveUserChannel_mul_conjTranspose, hP.eq, sq]

/-- Multi-user interference-plus-noise covariance matrix $\mathbf{Q}_k$ at user $k$. -/
def interferenceNoiseCov {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    Matrix (Fin M) (Fin M) ℂ :=
  (∑ i ∈ Finset.univ.erase k,
    (effectiveUserChannel H_k G (W1 i) (P i)) * (effectiveUserChannel H_k G (W1 i) (P i))ᴴ) +
    ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional equation for `interferenceNoiseCov`. -/
theorem interferenceNoiseCov_def {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    interferenceNoiseCov H_k G W1 P σ k = (∑ i ∈ Finset.univ.erase k,
      (effectiveUserChannel H_k G (W1 i) (P i)) * (effectiveUserChannel H_k G (W1 i) (P i))ᴴ) +
      ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by rfl

/-- Entrywise evaluation of `interferenceNoiseCov`. -/
@[simp, grind =]
theorem interferenceNoiseCov_apply {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) (a b : Fin M) :
    interferenceNoiseCov H_k G W1 P σ k a b =
      ((∑ i ∈ Finset.univ.erase k,
        (effectiveUserChannel H_k G (W1 i) (P i)) * (effectiveUserChannel H_k G (W1 i) (P i))ᴴ) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) a b := by rfl

/-- Expanded form of `interferenceNoiseCov` when every transmit power matrix is Hermitian. -/
theorem interferenceNoiseCov_eq_of_isHermitian {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) (hP : ∀ i, (P i).IsHermitian) :
    interferenceNoiseCov H_k G W1 P σ k = (∑ i ∈ Finset.univ.erase k,
        H_k * G * W1 i * (P i) ^ 2 * (W1 i)ᴴ * Gᴴ * H_kᴴ) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rw [interferenceNoiseCov_def]
  have hsum :
      (∑ i ∈ Finset.univ.erase k,
        effectiveUserChannel H_k G (W1 i) (P i) * (effectiveUserChannel H_k G (W1 i) (P i))ᴴ) =
      ∑ i ∈ Finset.univ.erase k, H_k * G * W1 i * (P i) ^ 2 * (W1 i)ᴴ * Gᴴ * H_kᴴ :=
    Finset.sum_congr rfl fun i _ ↦
      effectiveUserChannel_mul_conjTranspose_of_isHermitian H_k G (W1 i) (hP i)
  rw [hsum]

/-- A real diagonal matrix is Hermitian. -/
theorem isHermitian_real_diagonal {M : ℕ} (p : Fin M → ℝ) :
    (Matrix.diagonal (fun m ↦ (p m : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagonal]
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

/-- Specialization of `interferenceNoiseCov_eq_of_isHermitian` to real diagonal allocations. -/
theorem interferenceNoiseCov_eq_of_real_diagonal {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (p : Fin K → Fin M → ℝ) (σ : ℝ) (k : Fin K) :
    let P : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦ Matrix.diagonal (fun m ↦ (p i m : ℂ))
    interferenceNoiseCov H_k G W1 P σ k = (∑ i ∈ Finset.univ.erase k,
        H_k * G * W1 i * (P i) ^ 2 * (W1 i)ᴴ * Gᴴ * H_kᴴ) +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  interferenceNoiseCov_eq_of_isHermitian H_k G W1 _ σ k fun i ↦ isHermitian_real_diagonal (p i)

/-- If $\mathbf{Q} \succ \mathbf{0}$, then $\mathbf{Q} + \mathbf{F}\mathbf{F}^{\mathsf{H}} \succ
\mathbf{0}$. -/
theorem posDef_add_self_mul_conjTranspose {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) : (Q + F * Fᴴ).PosDef :=
  hQ.add_posSemidef (posSemidef_self_mul_conjTranspose F)

/-- If $\mathbf{Q} \succ \mathbf{0}$, then $\mathbf{Q} + \mathbf{F}\mathbf{F}^{\mathsf{H}}$ is
invertible. -/
theorem isUnit_add_self_mul_conjTranspose {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) : IsUnit (Q + F * Fᴴ) :=
  (posDef_add_self_mul_conjTranspose hQ F).isUnit

/-- If $\mathbf{Q} \succ \mathbf{0}$, then $\mathbf{Q} + \mathbf{F}^{\mathsf{H}}\mathbf{F} \succ
\mathbf{0}$. -/
theorem posDef_add_conjTranspose_mul_self {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) : (Q + Fᴴ * F).PosDef :=
  hQ.add_posSemidef (posSemidef_conjTranspose_mul_self F)

/-- The multi-user interference covariance sum is positive semidefinite. -/
theorem posSemidef_interferenceSum {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    (∑ i ∈ Finset.univ.erase k,
      (effectiveUserChannel H_k G (W1 i) (P i)) *
        (effectiveUserChannel H_k G (W1 i) (P i))ᴴ).PosSemidef :=
  posSemidef_sum _ fun _ _ ↦ posSemidef_self_mul_conjTranspose _

/-- The interference-plus-noise covariance matrix $\mathbf{Q}_k$ is positive semidefinite. -/
theorem posSemidef_interferenceNoiseCov {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    (interferenceNoiseCov H_k G W1 P σ k).PosSemidef := by
  have hsmul : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    ext i j; simp [Algebra.smul_def]
  rw [interferenceNoiseCov_def, hsmul]
  exact (posSemidef_interferenceSum H_k G W1 P k).add (PosSemidef.one.smul (sq_nonneg σ))

/-- The interference-plus-noise covariance matrix $\mathbf{Q}_k$ is Hermitian. -/
theorem isHermitian_interferenceNoiseCov {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    (interferenceNoiseCov H_k G W1 P σ k).IsHermitian :=
  (posSemidef_interferenceNoiseCov H_k G W1 P σ k).isHermitian

/-- Whenever $\sigma > 0$, $\mathbf{Q}_k$ is strictly positive definite. -/
theorem posDef_interferenceNoiseCov {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) {σ : ℝ} (hσ : 0 < σ) :
    (interferenceNoiseCov H_k G W1 P σ k).PosDef := by
  have hsmul : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    ext i j; simp [Algebra.smul_def]
  rw [interferenceNoiseCov_def, hsmul]
  exact PosDef.posSemidef_add (posSemidef_interferenceSum H_k G W1 P k)
    (PosDef.one.smul (sq_pos_of_pos hσ))

/-- Whenever $\sigma > 0$, $\mathbf{Q}_k$ is invertible. -/
theorem isUnit_interferenceNoiseCov {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) {σ : ℝ} (hσ : 0 < σ) :
    IsUnit (interferenceNoiseCov H_k G W1 P σ k) :=
  (posDef_interferenceNoiseCov H_k G W1 P k hσ).isUnit

/-- Achievable rate associated with desired channel $\mathbf{F}$ and covariance $\mathbf{Q}$. -/
noncomputable def achievableRateFromCov {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.log ((1 + F * Fᴴ * Q⁻¹).det).re

/-- Definitional equation for `achievableRateFromCov`. -/
@[simp, grind =]
theorem achievableRateFromCov_def {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    achievableRateFromCov Q F = Real.log ((1 + F * Fᴴ * Q⁻¹).det).re := by rfl

/-- `achievableRateFromCov` equals `mimoInstCapacityNats (F * Fᴴ * Q⁻¹)`. -/
theorem achievableRateFromCov_eq_mimoInstCapacityNats {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    achievableRateFromCov Q F = InformationTheory.mimoInstCapacityNats (F * Fᴴ * Q⁻¹) := by
  rw [achievableRateFromCov_def, InformationTheory.mimoInstCapacityNats_def]

/-- For $\mathbf{Q} \succ \mathbf{0}$, `achievableRateFromCov` equals `mimoInstCapacityNats` of
the whitened positive-semidefinite matrix $\mathbf{Q}^{-1/2} \mathbf{F}\mathbf{F}^{\mathsf{H}}
\mathbf{Q}^{-1/2}$. -/
theorem achievableRateFromCov_eq_mimoInstCapacityNats_sqrt {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    achievableRateFromCov Q F =
      InformationTheory.mimoInstCapacityNats ((CFC.sqrt Q)⁻¹ * (F * Fᴴ) * (CFC.sqrt Q)⁻¹) := by
  classical
  have hunit : IsUnit (CFC.sqrt Q) := hQ.isStrictlyPositive.isUnit_cfcSqrt Q
  have hdet : IsUnit (CFC.sqrt Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hinv_sq : (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc Q * ((CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹)
        = (CFC.sqrt Q * CFC.sqrt Q) * ((CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹) := by rw [hsq]
      _ = CFC.sqrt Q * (CFC.sqrt Q * (CFC.sqrt Q)⁻¹) * (CFC.sqrt Q)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
  rw [achievableRateFromCov_def, InformationTheory.mimoInstCapacityNats_def]
  congr 2
  calc (1 + F * Fᴴ * Q⁻¹).det
      = (1 + (F * Fᴴ * (CFC.sqrt Q)⁻¹) * (CFC.sqrt Q)⁻¹).det := by
        simp only [← hinv_sq, Matrix.mul_assoc]
    _ = (1 + (CFC.sqrt Q)⁻¹ * (F * Fᴴ * (CFC.sqrt Q)⁻¹)).det :=
        InformationTheory.det_one_add_mul_comm _ _
    _ = (1 + (CFC.sqrt Q)⁻¹ * (F * Fᴴ) * (CFC.sqrt Q)⁻¹).det := by
        simp only [Matrix.mul_assoc]

/-- Whenever $\mathbf{Q} \succ \mathbf{0}$, `achievableRateFromCov Q F` is non-negative. -/
theorem achievableRateFromCov_nonneg {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) : 0 ≤ achievableRateFromCov Q F := by
  classical
  rw [achievableRateFromCov_eq_mimoInstCapacityNats_sqrt hQ F]
  have hR : ((CFC.sqrt Q)⁻¹ : Matrix (Fin M) (Fin M) ℂ)ᴴ = (CFC.sqrt Q)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
      (CFC.sqrt_nonneg Q).star_eq]
  have hpsd : ((CFC.sqrt Q)⁻¹ * (F * Fᴴ) * (CFC.sqrt Q)⁻¹).PosSemidef := by
    have hfac : (CFC.sqrt Q)⁻¹ * (F * Fᴴ) * (CFC.sqrt Q)⁻¹ =
        ((CFC.sqrt Q)⁻¹ * F) * ((CFC.sqrt Q)⁻¹ * F)ᴴ := by
      simp only [conjTranspose_mul, hR, Matrix.mul_assoc]
    rw [hfac]
    exact posSemidef_self_mul_conjTranspose _
  exact InformationTheory.mimoInstCapacityNats_nonneg hpsd

/-- Achievable downlink rate $R_k(\mathbf{P}, \mathbf{\Phi})$ of user $k$. -/
noncomputable def userAchievableRate {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) : ℝ :=
  achievableRateFromCov (interferenceNoiseCov (H k) G W1 P σ k)
    (effectiveUserChannel (H k) G (W1 k) (P k))

/-- Definitional equation for `userAchievableRate`. -/
theorem userAchievableRate_def {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    userAchievableRate H G W1 P σ k =
      achievableRateFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) := by rfl

/-- Whenever $\sigma > 0$, each user's achievable rate is non-negative. -/
theorem userAchievableRate_nonneg {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    0 ≤ userAchievableRate H G W1 P σ k := by
  rw [userAchievableRate_def]
  exact achievableRateFromCov_nonneg (posDef_interferenceNoiseCov (H k) G W1 P k hσ) _

/-- Weighted sum-rate objective $\sum_{k=1}^K \eta_k R_k(\mathbf{P}, \mathbf{\Phi})$. -/
noncomputable def weightedSumRate {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) : ℝ :=
  ∑ k : Fin K, η k * userAchievableRate H G W1 P σ k

/-- Definitional equation for `weightedSumRate`. -/
theorem weightedSumRate_def {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) :
    weightedSumRate η H G W1 P σ = ∑ k : Fin K, η k * userAchievableRate H G W1 P σ k := by rfl

/-- Whenever $\sigma > 0$ and priority weights are non-negative, the weighted sum rate is
non-negative. -/
theorem weightedSumRate_nonneg {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k) :
    0 ≤ weightedSumRate η H G W1 P σ := by
  rw [weightedSumRate_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (userAchievableRate_nonneg H G W1 P hσ k)

/-! ### Linear Receive Combining, MSE Matrix, and Stochastic Expectation -/

/-- Estimated symbol vector $\tilde{\mathbf{x}}_k = \mathbf{U}_k^{\mathsf{H}} \mathbf{y}_k$. -/
def estimatedSignal {M : ℕ} (U_k : Matrix (Fin M) (Fin M) ℂ) (y_k : Fin M → ℂ) : Fin M → ℂ :=
  U_kᴴ *ᵥ y_k

/-- Definitional equation for `estimatedSignal`. -/
theorem estimatedSignal_def {M : ℕ} (U_k : Matrix (Fin M) (Fin M) ℂ) (y_k : Fin M → ℂ) :
    estimatedSignal U_k y_k = U_kᴴ *ᵥ y_k := by rfl

/-- Entrywise evaluation of `estimatedSignal`. -/
@[simp, grind =]
theorem estimatedSignal_apply {M : ℕ} (U_k : Matrix (Fin M) (Fin M) ℂ) (y_k : Fin M → ℂ)
    (m : Fin M) : estimatedSignal U_k y_k m = (U_kᴴ *ᵥ y_k) m := by rfl

/-- Estimation error vector $\mathbf{e}_k = \tilde{\mathbf{x}}_k - \mathbf{x}_k$ at user $k$. -/
def estimationErrorVec {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : Fin M → ℂ :=
  estimatedSignal U_k (downlinkReceivedSignal H_k G W1 P x n_k k) - x k

/-- Definitional equation for `estimationErrorVec`. -/
theorem estimationErrorVec_def {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    estimationErrorVec H_k G W1 P x n_k U_k k =
      estimatedSignal U_k (downlinkReceivedSignal H_k G W1 P x n_k k) - x k := by rfl

/-- Entrywise evaluation of `estimationErrorVec`. -/
@[simp, grind =]
theorem estimationErrorVec_apply {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    estimationErrorVec H_k G W1 P x n_k U_k k m =
      (U_kᴴ *ᵥ downlinkReceivedSignal H_k G W1 P x n_k k) m - x k m := by rfl

/-- Algebraic decomposition of `estimationErrorVec`. -/
theorem estimationErrorVec_eq {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    estimationErrorVec H_k G W1 P x n_k U_k k =
      (U_kᴴ * effectiveUserChannel H_k G (W1 k) (P k) - 1) *ᵥ x k +
        (∑ i ∈ Finset.univ.erase k, (U_kᴴ * effectiveUserChannel H_k G (W1 i) (P i)) *ᵥ x i) +
        U_kᴴ *ᵥ n_k := by
  rw [estimationErrorVec_def, downlinkReceivedSignal_eq_effectiveUserChannel, estimatedSignal_def]
  simp only [mulVec_add, mulVec_sum, mulVec_mulVec, sub_mulVec, one_mulVec]
  abel

/-- Mean-square error (MSE) matrix $\mathbf{E}_k(\mathbf{U}_k)$. -/
def mseMatrixFromCov {M : ℕ} (Q F U_k : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (U_kᴴ * F - 1) * (U_kᴴ * F - 1)ᴴ + U_kᴴ * Q * U_k

/-- Definitional equation for `mseMatrixFromCov`. -/
theorem mseMatrixFromCov_def {M : ℕ} (Q F U_k : Matrix (Fin M) (Fin M) ℂ) :
    mseMatrixFromCov Q F U_k = (U_kᴴ * F - 1) * (U_kᴴ * F - 1)ᴴ + U_kᴴ * Q * U_k := by rfl

/-- Entrywise evaluation of `mseMatrixFromCov`. -/
@[simp, grind =]
theorem mseMatrixFromCov_apply {M : ℕ} (Q F U_k : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) :
    mseMatrixFromCov Q F U_k a b =
      (((U_kᴴ * F - 1) * (U_kᴴ * F - 1)ᴴ + U_kᴴ * Q * U_k : Matrix (Fin M) (Fin M) ℂ) a b) := by
  rfl

/-- Quadratic expansion of `mseMatrixFromCov`. -/
theorem mseMatrixFromCov_eq_expanded {M : ℕ} (Q F U_k : Matrix (Fin M) (Fin M) ℂ) :
    mseMatrixFromCov Q F U_k = U_kᴴ * (Q + F * Fᴴ) * U_k - U_kᴴ * F - Fᴴ * U_k + 1 := by
  simp only [mseMatrixFromCov_def, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_one, sub_mul, mul_sub, mul_one, one_mul, mul_add,
    add_mul, mul_assoc]
  abel

/-- Full downlink MSE matrix $\mathbf{E}_k$ of user $k$. -/
def userMseMatrix {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : Matrix (Fin M) (Fin M) ℂ :=
  mseMatrixFromCov (interferenceNoiseCov (H k) G W1 P σ k)
    (effectiveUserChannel (H k) G (W1 k) (P k)) (U k)

/-- Definitional equation for `userMseMatrix`. -/
theorem userMseMatrix_def {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    userMseMatrix H G W1 P σ U k =
      mseMatrixFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) (U k) := by rfl

/-- Entrywise evaluation of `userMseMatrix`. -/
@[simp, grind =]
theorem userMseMatrix_apply {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (a b : Fin M) :
    userMseMatrix H G W1 P σ U k a b =
      mseMatrixFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) (U k) a b := by rfl

/-- Multi-user term-by-term expansion of `userMseMatrix`. -/
theorem userMseMatrix_eq_expanded {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    userMseMatrix H G W1 P σ U k =
      ((U k)ᴴ * (H k * G * W1 k * P k) - 1) * ((U k)ᴴ * (H k * G * W1 k * P k) - 1)ᴴ +
        (∑ i ∈ Finset.univ.erase k,
          (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) +
        ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k) := by
  rw [userMseMatrix_def, mseMatrixFromCov_def, interferenceNoiseCov_def, effectiveUserChannel_def,
    mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    ← add_assoc]
  have hsum :
      (∑ i ∈ Finset.univ.erase k, (U k)ᴴ *
          (effectiveUserChannel (H k) G (W1 i) (P i) *
            (effectiveUserChannel (H k) G (W1 i) (P i))ᴴ) * U k) =
        ∑ i ∈ Finset.univ.erase k,
          (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [effectiveUserChannel_def, conjTranspose_mul, Matrix.mul_assoc]
  rw [hsum]

/-- Term-by-term expansion of `userMseMatrix` when every transmit power matrix is Hermitian. -/
theorem userMseMatrix_eq_expanded_of_isHermitian {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (hP : ∀ i, (P i).IsHermitian) :
    userMseMatrix H G W1 P σ U k =
      ((U k)ᴴ * (H k * G * W1 k * P k) - 1) * ((U k)ᴴ * (H k * G * W1 k * P k) - 1)ᴴ +
        (∑ i ∈ Finset.univ.erase k,
          (U k)ᴴ * H k * G * W1 i * (P i) ^ 2 * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) +
        ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k) := by
  rw [userMseMatrix_eq_expanded]
  have hsum :
      (∑ i ∈ Finset.univ.erase k,
        (U k)ᴴ * H k * G * W1 i * P i * (P i)ᴴ * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) =
      ∑ i ∈ Finset.univ.erase k,
        (U k)ᴴ * H k * G * W1 i * (P i) ^ 2 * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hP i).eq, sq]; simp only [Matrix.mul_assoc]
  rw [hsum]

/-- Block-excluded MSE matrix identity in terms of $\mathbf{W}_{\bar{k}}^1$ and
$\mathbf{P}_{\bar{k}}^2$ when all transmit power matrices are Hermitian. -/
theorem userMseMatrix_eq_blockExcluded {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) (hP : ∀ i, (P i).IsHermitian) :
    userMseMatrix H G W1 P σ U k =
      ((U k)ᴴ * (H k * G * W1 k * P k) - 1) * ((U k)ᴴ * (H k * G * W1 k * P k) - 1)ᴴ +
        (U k)ᴴ * H k * G * blockExcludedSlices W1 k * (blockExcludedPower P k) ^ 2 *
          (blockExcludedSlices W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k +
        ((σ ^ 2 : ℝ) : ℂ) • ((U k)ᴴ * U k) := by
  rw [userMseMatrix_eq_expanded_of_isHermitian H G W1 P σ U k hP]
  have hsq :
      blockExcludedPower P k * (blockExcludedPower P k)ᴴ = (blockExcludedPower P k) ^ 2 := by
    rw [(isHermitian_blockExcludedPower hP k).eq, sq]
  have hsum :
      (∑ i ∈ Finset.univ.erase k,
        (U k)ᴴ * H k * G * W1 i * (P i) ^ 2 * (W1 i)ᴴ * Gᴴ * (H k)ᴴ * U k) =
      (U k)ᴴ * H k * G * blockExcludedSlices W1 k * (blockExcludedPower P k) ^ 2 *
        (blockExcludedSlices W1 k)ᴴ * Gᴴ * (H k)ᴴ * U k := by
    rw [← hsq, blockExcluded_interference_eq H G W1 P U k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hP i).eq, sq]; simp only [Matrix.mul_assoc]
  rw [hsum]

/-- Algebraic second-moment covariance expansion for the estimation error vector. -/
theorem secondMoment_error_eq_userMseMatrix {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    (cov_x : Fin K → Fin K → Matrix (Fin M) (Fin M) ℂ) (cov_n : Matrix (Fin M) (Fin M) ℂ)
    (hcov_x_diag : ∀ i, cov_x i i = 1) (hcov_x_off : ∀ i j, i ≠ j → cov_x i j = 0)
    (hcov_n : cov_n = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :
    let A : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦
      if i = k then (U k)ᴴ * effectiveUserChannel (H k) G (W1 k) (P k) - 1
      else (U k)ᴴ * effectiveUserChannel (H k) G (W1 i) (P i)
    (∑ i : Fin K, ∑ j : Fin K, A i * cov_x i j * (A j)ᴴ) + (U k)ᴴ * cov_n * U k =
      userMseMatrix H G W1 P σ U k := by
  intro A
  have hsum : (∑ i : Fin K, ∑ j : Fin K, A i * cov_x i j * (A j)ᴴ) =
      ∑ i : Fin K, A i * (A i)ᴴ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hcov_x_diag i, mul_one]
    · intro j _ hji; rw [hcov_x_off i j hji.symm, mul_zero, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum, ← Finset.add_sum_erase Finset.univ (fun i ↦ A i * (A i)ᴴ) (Finset.mem_univ k)]
  have hAk : A k = (U k)ᴴ * effectiveUserChannel (H k) G (W1 k) (P k) - 1 := by simp [A]
  have hAi : ∀ i ∈ Finset.univ.erase k,
      A i * (A i)ᴴ =
        (U k)ᴴ * (effectiveUserChannel (H k) G (W1 i) (P i) *
          (effectiveUserChannel (H k) G (W1 i) (P i))ᴴ) * U k := by
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have hAi_eq : A i = (U k)ᴴ * effectiveUserChannel (H k) G (W1 i) (P i) := by simp [A, hik]
    simp only [hAi_eq, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [hAk, Finset.sum_congr rfl hAi, hcov_n]
  simp only [userMseMatrix_def, mseMatrixFromCov_def, interferenceNoiseCov_def, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, mul_assoc,
    add_assoc]

/-- The MSE matrix is positive semidefinite whenever $\mathbf{Q} \succeq \mathbf{0}$. -/
theorem posSemidef_mseMatrixFromCov {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosSemidef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    (mseMatrixFromCov Q F U_k).PosSemidef := by
  rw [mseMatrixFromCov_def]
  exact (posSemidef_self_mul_conjTranspose (U_kᴴ * F - 1)).add (hQ.conjTranspose_mul_mul_same U_k)

/-- The MSE matrix is strictly positive definite for every $\mathbf{F}$ and $\mathbf{U}_k$
whenever $\mathbf{Q} \succ \mathbf{0}$. -/
theorem posDef_mseMatrixFromCov {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) : (mseMatrixFromCov Q F U_k).PosDef := by
  have h1 := posSemidef_self_mul_conjTranspose (U_kᴴ * F - 1)
  have h2 : (U_kᴴ * Q * U_k).PosSemidef := hQ.posSemidef.conjTranspose_mul_mul_same U_k
  refine PosDef.of_dotProduct_mulVec_pos (h1.add h2).isHermitian fun x hx ↦ ?_
  rw [mseMatrixFromCov_def, add_mulVec, dotProduct_add]
  by_cases hUx : U_k *ᵥ x = 0
  · have hMx : (U_kᴴ * F - 1)ᴴ *ᵥ x = -x := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one,
        sub_mulVec, ← mulVec_mulVec, hUx, mulVec_zero, one_mulVec, zero_sub]
    have hMx_star : star x ᵥ* (U_kᴴ * F - 1) = star (-x) := by
      rw [← hMx, star_mulVec, conjTranspose_conjTranspose]
    have hquad1 : star x ⬝ᵥ (((U_kᴴ * F - 1) * (U_kᴴ * F - 1)ᴴ) *ᵥ x) = star x ⬝ᵥ x := by
      rw [← mulVec_mulVec, dotProduct_mulVec, hMx_star, hMx, star_neg, neg_dotProduct_neg]
    have hpos1 : 0 < star x ⬝ᵥ (((U_kᴴ * F - 1) * (U_kᴴ * F - 1)ᴴ) *ᵥ x) := by
      rw [hquad1]
      simpa only [one_mulVec] using
        (PosDef.one : (1 : Matrix (Fin M) (Fin M) ℂ).PosDef).dotProduct_mulVec_pos hx
    exact add_pos_of_pos_of_nonneg hpos1 (h2.dotProduct_mulVec_nonneg x)
  · have hquad2 : star x ⬝ᵥ ((U_kᴴ * Q * U_k) *ᵥ x) = star (U_k *ᵥ x) ⬝ᵥ (Q *ᵥ (U_k *ᵥ x)) := by
      simp only [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    have hpos2 : 0 < star x ⬝ᵥ ((U_kᴴ * Q * U_k) *ᵥ x) := by
      rw [hquad2]; exact hQ.dotProduct_mulVec_pos hUx
    exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg x) hpos2

/-- Whenever $\sigma > 0$, the user MSE matrix is strictly positive definite. -/
theorem posDef_userMseMatrix {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ : ℝ} (hσ : 0 < σ)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    (userMseMatrix H G W1 P σ U k).PosDef :=
  posDef_mseMatrixFromCov (posDef_interferenceNoiseCov (H k) G W1 P k hσ) _ _

/-! #### Genuine Probabilistic Expectation Derivation via Proper Complex Gaussian Law -/

private theorem memLp_two_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : ℕ} {σ : ℝ} {n_k : Ω → Fin M → ℂ}
    (hn_law : ProbabilityTheory.HasLaw n_k
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ)
    (m : Fin M) : MemLp (fun ω ↦ n_k ω m) 2 μ := by
  have hmem := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin M → ℂ) (((σ ^ 2 : ℝ) : ℂ) • 1) m 2 (by simp)
  rw [← hn_law.map_eq] at hmem
  exact (memLp_map_measure_iff (continuous_apply m).aestronglyMeasurable
    hn_law.aemeasurable).mp hmem

private theorem memLp_two_mulVec_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℂ) {u : Ω → Fin M → ℂ}
    (hu : ∀ m, MemLp (fun ω ↦ u ω m) 2 μ) (a : Fin M) :
    MemLp (fun ω ↦ (B *ᵥ u ω) a) 2 μ := by
  have hsum : (fun ω ↦ (B *ᵥ u ω) a) = fun ω ↦ ∑ c : Fin M, B a c * u ω c := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun c _ ↦ (hu c).const_mul (B a c)

private theorem estimationErrorVec_eq_sum {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → Fin M → ℂ)
    (n_k : Fin M → ℂ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    let A : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦
      if i = k then U_kᴴ * effectiveUserChannel H_k G (W1 k) (P k) - 1
      else U_kᴴ * effectiveUserChannel H_k G (W1 i) (P i)
    estimationErrorVec H_k G W1 P x n_k U_k k = (∑ i : Fin K, A i *ᵥ x i) + U_kᴴ *ᵥ n_k := by
  classical
  intro A
  rw [estimationErrorVec_eq]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i *ᵥ x i) (Finset.mem_univ k)]
  congr 1
  · simp [A]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp [A, hik]

private theorem memLp_two_estimationErrorVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) {σ : ℝ}
    {x : Fin K → Ω → Fin M → ℂ} {n_k : Ω → Fin M → ℂ}
    (hx_mem : ∀ i m, MemLp (fun ω ↦ x i ω m) 2 μ)
    (hn_law : ProbabilityTheory.HasLaw n_k
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ)
    (a : Fin M) :
    MemLp (fun ω ↦ estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k a) 2 μ := by
  let A : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦
    if i = k then U_kᴴ * effectiveUserChannel H_k G (W1 k) (P k) - 1
    else U_kᴴ * effectiveUserChannel H_k G (W1 i) (P i)
  have hdecomp :
      (fun ω ↦ estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k a) =
        fun ω ↦ (∑ i : Fin K, (A i *ᵥ x i ω) a) + (U_kᴴ *ᵥ n_k ω) a := by
    ext ω
    rw [estimationErrorVec_eq_sum]
    simp only [Pi.add_apply, Finset.sum_apply, A]
  rw [hdecomp]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ memLp_two_mulVec_apply (A i) (hx_mem i) a).add
    (memLp_two_mulVec_apply U_kᴴ (memLp_two_of_hasLaw_properComplexGaussian hn_law) a)

private theorem integral_mulVec_mul_star_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (B C : Matrix (Fin M) (Fin M) ℂ) {u v : Ω → Fin M → ℂ}
    (hu : ∀ m, MemLp (fun ω ↦ u ω m) 2 μ) (hv : ∀ m, MemLp (fun ω ↦ v ω m) 2 μ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (hcov : ∀ c d : Fin M, ∫ ω, u ω c * star (v ω d) ∂μ = S c d) (a b : Fin M) :
    ∫ ω, (B *ᵥ u ω) a * star ((C *ᵥ v ω) b) ∂μ = (B * S * Cᴴ) a b := by
  have hint (c d : Fin M) :
      Integrable (fun ω ↦ B a c * (u ω c * star (v ω d)) * star (C b d)) μ :=
    (((hu c).integrable_mul (hv d).star).const_mul (B a c)).mul_const (star (C b d))
  have hexp :
      (fun ω ↦ (B *ᵥ u ω) a * star ((C *ᵥ v ω) b)) =
        fun ω ↦ ∑ c : Fin M, ∑ d : Fin M, B a c * (u ω c * star (v ω d)) * star (C b d) := by
    ext ω
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hexp, integral_finsetSum Finset.univ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint c d]
  calc ∑ c : Fin M, ∫ ω, ∑ d : Fin M, B a c * (u ω c * star (v ω d)) * star (C b d) ∂μ
      = ∑ c : Fin M, ∑ d : Fin M,
          ∫ ω, B a c * (u ω c * star (v ω d)) * star (C b d) ∂μ := by
        refine Finset.sum_congr rfl fun c _ ↦ integral_finsetSum Finset.univ fun d _ ↦ hint c d
    _ = ∑ c : Fin M, ∑ d : Fin M, B a c * S c d * star (C b d) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [integral_mul_const, integral_const_mul, hcov c d]
    _ = (B * S * Cᴴ) a b := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]

private theorem integral_noise_mul_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {σ : ℝ} {n_k : Ω → Fin M → ℂ}
    (hn_law : ProbabilityTheory.HasLaw n_k
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ)
    (c d : Fin M) :
    ∫ ω, n_k ω c * star (n_k ω d) ∂μ =
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) c d := by
  have hcont : Continuous (fun z : Fin M → ℂ ↦ z c * star (z d)) :=
    (continuous_apply c).mul (continuous_star.comp (continuous_apply d))
  rw [← integral_map hn_law.aemeasurable hcont.aestronglyMeasurable, hn_law.map_eq]
  have hpsd : ((((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).PosSemidef := by
    have hsmul : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
        (σ ^ 2 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      ext i j; simp [Algebra.smul_def]
    rw [hsmul]
    exact PosSemidef.one.smul (sq_nonneg σ)
  simpa using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin M → ℂ) hpsd c d

/-- Integrability of the entrywise outer-product entries of the downlink estimation error
vector. -/
theorem integrable_estimationErrorVec_mul_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    {x : Fin K → Ω → Fin M → ℂ} {n_k : Ω → Fin M → ℂ}
    (hx_mem : ∀ i m, MemLp (fun ω ↦ x i ω m) 2 μ)
    (hn_law : ProbabilityTheory.HasLaw n_k
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ)
    (a b : Fin M) :
    Integrable (fun ω ↦
      estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k a *
        star (estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k b)) μ :=
  (memLp_two_estimationErrorVec H_k G W1 P U_k k hx_mem hn_law a).integrable_mul
    (memLp_two_estimationErrorVec H_k G W1 P U_k k hx_mem hn_law b).star

/-- Bochner expectation derivation of `mseMatrixFromCov` under uncorrelated unit-covariance
symbols and zero-mean proper complex Gaussian noise. -/
theorem integral_estimationErrorVec_eq_mseMatrixFromCov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K M N : ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (U_k : Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    (x : Fin K → Ω → Fin M → ℂ) (n_k : Ω → Fin M → ℂ)
    (hx_mem : ∀ i m, MemLp (fun ω ↦ x i ω m) 2 μ)
    (hx_cov_diag : ∀ i a b, ∫ ω, x i ω a * star (x i ω b) ∂μ =
      (1 : Matrix (Fin M) (Fin M) ℂ) a b)
    (hx_cov_off : ∀ i j, i ≠ j → ∀ a b, ∫ ω, x i ω a * star (x j ω b) ∂μ = 0)
    (hxn_cross : ∀ i a b, ∫ ω, x i ω a * star (n_k ω b) ∂μ = 0)
    (hnx_cross : ∀ i a b, ∫ ω, n_k ω a * star (x i ω b) ∂μ = 0)
    (hn_law : ProbabilityTheory.HasLaw n_k
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ) :
    ∀ a b : Fin M,
      ∫ ω, estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k a *
          star (estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k b) ∂μ =
        mseMatrixFromCov (interferenceNoiseCov H_k G W1 P σ k)
          (effectiveUserChannel H_k G (W1 k) (P k)) U_k a b := by
  intro a b
  classical
  let A : Fin K → Matrix (Fin M) (Fin M) ℂ := fun i ↦
    if i = k then U_kᴴ * effectiveUserChannel H_k G (W1 k) (P k) - 1
    else U_kᴴ * effectiveUserChannel H_k G (W1 i) (P i)
  have hn_mem := memLp_two_of_hasLaw_properComplexGaussian hn_law
  let f₁ (ω : Ω) := ∑ i : Fin K, ∑ j : Fin K, (A i *ᵥ x i ω) a * star ((A j *ᵥ x j ω) b)
  let f₂ (ω : Ω) := ∑ i : Fin K, (A i *ᵥ x i ω) a * star ((U_kᴴ *ᵥ n_k ω) b)
  let f₃ (ω : Ω) := ∑ j : Fin K, (U_kᴴ *ᵥ n_k ω) a * star ((A j *ᵥ x j ω) b)
  let f₄ (ω : Ω) := (U_kᴴ *ᵥ n_k ω) a * star ((U_kᴴ *ᵥ n_k ω) b)
  have hAx_int (i j : Fin K) :
      Integrable (fun ω ↦ (A i *ᵥ x i ω) a * star ((A j *ᵥ x j ω) b)) μ :=
    (memLp_two_mulVec_apply (A i) (hx_mem i) a).integrable_mul
      (memLp_two_mulVec_apply (A j) (hx_mem j) b).star
  have hAxn_int (i : Fin K) :
      Integrable (fun ω ↦ (A i *ᵥ x i ω) a * star ((U_kᴴ *ᵥ n_k ω) b)) μ :=
    (memLp_two_mulVec_apply (A i) (hx_mem i) a).integrable_mul
      (memLp_two_mulVec_apply U_kᴴ hn_mem b).star
  have hnAx_int (j : Fin K) :
      Integrable (fun ω ↦ (U_kᴴ *ᵥ n_k ω) a * star ((A j *ᵥ x j ω) b)) μ :=
    (memLp_two_mulVec_apply U_kᴴ hn_mem a).integrable_mul
      (memLp_two_mulVec_apply (A j) (hx_mem j) b).star
  have h1_int : Integrable f₁ μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hAx_int i j
  have h2_int : Integrable f₂ μ := integrable_finsetSum _ fun i _ ↦ hAxn_int i
  have h3_int : Integrable f₃ μ := integrable_finsetSum _ fun j _ ↦ hnAx_int j
  have h4_int : Integrable f₄ μ :=
    (memLp_two_mulVec_apply U_kᴴ hn_mem a).integrable_mul
      (memLp_two_mulVec_apply U_kᴴ hn_mem b).star
  have h12_int : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h1_int.add h2_int
  have h123_int : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) μ := h12_int.add h3_int
  have hexp :
      (fun ω ↦ estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k a *
          star (estimationErrorVec H_k G W1 P (fun i ↦ x i ω) (n_k ω) U_k k b)) =
        fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω := by
    ext ω
    rw [estimationErrorVec_eq_sum]
    simp only [Pi.add_apply, Finset.sum_apply, star_add, star_sum, f₁, f₂, f₃, f₄]
    calc ((∑ i, (A i *ᵥ x i ω) a) + (U_kᴴ *ᵥ n_k ω) a) *
          (∑ j, star ((A j *ᵥ x j ω) b) + star ((U_kᴴ *ᵥ n_k ω) b))
        = (∑ i, (A i *ᵥ x i ω) a) * (∑ j, star ((A j *ᵥ x j ω) b)) +
          (∑ i, (A i *ᵥ x i ω) a) * star ((U_kᴴ *ᵥ n_k ω) b) +
          (U_kᴴ *ᵥ n_k ω) a * (∑ j, star ((A j *ᵥ x j ω) b)) +
          (U_kᴴ *ᵥ n_k ω) a * star ((U_kᴴ *ᵥ n_k ω) b) := by ring
      _ = f₁ ω + f₂ ω + f₃ ω + f₄ ω := by
        have h1 : (∑ i, (A i *ᵥ x i ω) a) * (∑ j, star ((A j *ᵥ x j ω) b)) = f₁ ω := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        have h2 : (∑ i, (A i *ᵥ x i ω) a) * star ((U_kᴴ *ᵥ n_k ω) b) = f₂ ω :=
          Finset.sum_mul _ _ _
        have h3 : (U_kᴴ *ᵥ n_k ω) a * (∑ j, star ((A j *ᵥ x j ω) b)) = f₃ ω :=
          Finset.mul_sum _ _ _
        rw [h1, h2, h3]
  rw [hexp, integral_add h123_int h4_int, integral_add h12_int h3_int, integral_add h1_int h2_int]
  have hp1 : ∫ ω, f₁ ω ∂μ = ∑ i : Fin K, (A i * (A i)ᴴ) a b := by
    simp only [f₁]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hAx_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hAx_int i j, Finset.sum_eq_single i]
    · simpa using integral_mulVec_mul_star_mulVec (A i) (A i) (hx_mem i) (hx_mem i) 1
        (hx_cov_diag i) a b
    · intro j _ hji
      simpa using integral_mulVec_mul_star_mulVec (A i) (A j) (hx_mem i) (hx_mem j) 0
        (hx_cov_off i j hji.symm) a b
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hp2 : ∫ ω, f₂ ω ∂μ = 0 := by
    simp only [f₂]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hAxn_int i]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simpa using integral_mulVec_mul_star_mulVec (A i) U_kᴴ (hx_mem i) hn_mem 0
        (hxn_cross i) a b
  have hp3 : ∫ ω, f₃ ω ∂μ = 0 := by
    simp only [f₃]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hnAx_int j]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simpa using integral_mulVec_mul_star_mulVec U_kᴴ (A j) hn_mem (hx_mem j) 0
        (hnx_cross j) a b
  have hp4 : ∫ ω, f₄ ω ∂μ =
      (U_kᴴ * (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * U_k) a b := by
    simpa [f₄] using integral_mulVec_mul_star_mulVec U_kᴴ U_kᴴ hn_mem hn_mem
      (((σ ^ 2 : ℝ) : ℂ) • 1) (integral_noise_mul_star hn_law) a b
  rw [hp1, hp2, hp3, hp4, add_zero, add_zero]
  have hcomb :
      (∑ i : Fin K, A i * (A i)ᴴ) +
          U_kᴴ * (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * U_k =
        mseMatrixFromCov (interferenceNoiseCov H_k G W1 P σ k)
          (effectiveUserChannel H_k G (W1 k) (P k)) U_k := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i * (A i)ᴴ) (Finset.mem_univ k)]
    have hAk : A k = U_kᴴ * effectiveUserChannel H_k G (W1 k) (P k) - 1 := by simp [A]
    have hAi : ∀ i ∈ Finset.univ.erase k,
        A i * (A i)ᴴ =
          U_kᴴ * (effectiveUserChannel H_k G (W1 i) (P i) *
            (effectiveUserChannel H_k G (W1 i) (P i))ᴴ) * U_k := by
      intro i hi
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have hAi_eq : A i = U_kᴴ * effectiveUserChannel H_k G (W1 i) (P i) := by simp [A, hik]
      simp only [hAi_eq, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    rw [hAk, Finset.sum_congr rfl hAi]
    simp only [mseMatrixFromCov_def, interferenceNoiseCov_def, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, mul_assoc, add_assoc]
  rw [← hcomb]
  simp [Matrix.sum_apply]

/-- Specialization of `integral_estimationErrorVec_eq_mseMatrixFromCov` to `userMseMatrix`. -/
theorem integral_estimationErrorVec_eq_userMseMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    (x : Fin K → Ω → Fin M → ℂ) (n_k : Ω → Fin M → ℂ)
    (hx_mem : ∀ i m, MemLp (fun ω ↦ x i ω m) 2 μ)
    (hx_cov_diag : ∀ i a b, ∫ ω, x i ω a * star (x i ω b) ∂μ =
      (1 : Matrix (Fin M) (Fin M) ℂ) a b)
    (hx_cov_off : ∀ i j, i ≠ j → ∀ a b, ∫ ω, x i ω a * star (x j ω b) ∂μ = 0)
    (hxn_cross : ∀ i a b, ∫ ω, x i ω a * star (n_k ω b) ∂μ = 0)
    (hnx_cross : ∀ i a b, ∫ ω, n_k ω a * star (x i ω b) ∂μ = 0)
    (hn_law : ProbabilityTheory.HasLaw n_k
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ) :
    ∀ a b : Fin M,
      ∫ ω, estimationErrorVec (H k) G W1 P (fun i ↦ x i ω) (n_k ω) (U k) k a *
          star (estimationErrorVec (H k) G W1 P (fun i ↦ x i ω) (n_k ω) (U k) k b) ∂μ =
        userMseMatrix H G W1 P σ U k a b :=
  integral_estimationErrorVec_eq_mseMatrixFromCov (H k) G W1 P σ (U k) k x n_k
    hx_mem hx_cov_diag hx_cov_off hxn_cross hnx_cross hn_law

/-- Explicit concrete inhabited joint probability space realizing independent standard proper
complex Gaussian symbol vectors and proper complex Gaussian noise satisfying all stochastic
hypotheses of `integral_estimationErrorVec_eq_userMseMatrix`. -/
theorem exists_properComplexGaussian_downlink_model (K M : ℕ) (σ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (x : Fin K → Ω → Fin M → ℂ) (n_k : Ω → Fin M → ℂ),
      Nonempty Ω ∧ IsProbabilityMeasure μ ∧
      (∀ i m, MemLp (fun ω ↦ x i ω m) 2 μ) ∧
      (∀ i a b, ∫ ω, x i ω a * star (x i ω b) ∂μ = (1 : Matrix (Fin M) (Fin M) ℂ) a b) ∧
      (∀ i j, i ≠ j → ∀ a b, ∫ ω, x i ω a * star (x j ω b) ∂μ = 0) ∧
      (∀ i a b, ∫ ω, x i ω a * star (n_k ω b) ∂μ = 0) ∧
      (∀ i a b, ∫ ω, n_k ω a * star (x i ω b) ∂μ = 0) ∧
      ProbabilityTheory.HasLaw n_k
        (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) μ := by
  let ν₀ : Measure (Fin M → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 1
  let μ_x : Measure (Fin K → Fin M → ℂ) := Measure.pi fun _ : Fin K ↦ ν₀
  let μ_n : Measure (Fin M → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)
  let μ : Measure ((Fin K → Fin M → ℂ) × (Fin M → ℂ)) := μ_x.prod μ_n
  let x : Fin K → ((Fin K → Fin M → ℂ) × (Fin M → ℂ)) → Fin M → ℂ := fun i ω ↦ ω.1 i
  let n_k : ((Fin K → Fin M → ℂ) × (Fin M → ℂ)) → Fin M → ℂ := fun ω ↦ ω.2
  have hprob_ν₀ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure 0 1
  have hprob_μx : IsProbabilityMeasure μ_x :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hprob_μn : IsProbabilityMeasure μ_n :=
    TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure 0 _
  have hprob_μ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (μ_x.prod μ_n))
  have hmp_x (i : Fin K) : MeasurePreserving (x i) μ ν₀ :=
    (measurePreserving_eval (fun _ : Fin K ↦ ν₀) i).comp measurePreserving_fst
  have hmeas_x (i : Fin K) : Measurable (x i) := (measurable_pi_apply i).comp measurable_fst
  have hlaw_x (i : Fin K) : ProbabilityTheory.HasLaw (x i) ν₀ μ :=
    ⟨(hmeas_x i).aemeasurable, (hmp_x i).map_eq⟩
  have hn_law : ProbabilityTheory.HasLaw n_k μ_n μ :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hx_mem : ∀ i m, MemLp (fun ω ↦ x i ω m) 2 μ := by
    intro i m
    have hmem0 := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      (0 : Fin M → ℂ) 1 m 2 (by simp)
    change MemLp (fun z : Fin M → ℂ ↦ z m) 2 ν₀ at hmem0
    rw [← (hlaw_x i).map_eq] at hmem0
    exact (memLp_map_measure_iff (continuous_apply m).aestronglyMeasurable
      (hlaw_x i).aemeasurable).mp hmem0
  have hmean_nu0 (m : Fin M) : ∫ z : Fin M → ℂ, z m ∂ν₀ = 0 := by
    have hid_int : Integrable id ν₀ :=
      integrable_pi_iff.mpr fun j ↦
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 j 1
          (by simp)).integrable le_rfl
    simpa [ν₀, TauCeti.Probability.integral_id_properComplexGaussianMeasure] using
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ ℂ) m).integral_comp_comm
        hid_int
  have hmean_x (i : Fin K) (m : Fin M) : ∫ u : Fin K → Fin M → ℂ, u i m ∂μ_x = 0 := by
    have hmap : Measure.map (fun u : Fin K → Fin M → ℂ ↦ u i) μ_x = ν₀ :=
      (measurePreserving_eval (fun _ : Fin K ↦ ν₀) i).map_eq
    have h := hmean_nu0 m
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (continuous_apply m).aestronglyMeasurable] at h
    exact h
  have hn_mean_zero (m : Fin M) : ∫ v : Fin M → ℂ, v m ∂μ_n = 0 := by
    have hid_int : Integrable id μ_n :=
      integrable_pi_iff.mpr fun j ↦
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ j 1
          (by simp)).integrable le_rfl
    simpa [μ_n, TauCeti.Probability.integral_id_properComplexGaussianMeasure] using
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ ℂ) m).integral_comp_comm
        hid_int
  refine ⟨(Fin K → Fin M → ℂ) × (Fin M → ℂ), inferInstance, μ, x, n_k,
    ⟨(0, 0)⟩, hprob_μ, hx_mem, ?_, ?_, ?_, ?_, hn_law⟩
  · intro i a b
    have hcont : Continuous (fun z : Fin M → ℂ ↦ z a * star (z b)) :=
      (continuous_apply a).mul (continuous_star.comp (continuous_apply b))
    rw [← integral_map (hmeas_x i).aemeasurable hcont.aestronglyMeasurable, (hmp_x i).map_eq]
    simpa using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M → ℂ) Matrix.PosSemidef.one a b
  · intro i j hij a b
    have hcont : Continuous (fun u : Fin K → Fin M → ℂ ↦ u i a * star (u j b)) := by fun_prop
    rw [← integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable,
      measurePreserving_fst.map_eq]
    have hind : iIndepFun (fun k (u : Fin K → Fin M → ℂ) ↦ u k) μ_x :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hind_ij : IndepFun (fun u : Fin K → Fin M → ℂ ↦ u i a)
        (fun u : Fin K → Fin M → ℂ ↦ star (u j b)) μ_x :=
      (hind.indepFun hij).comp (measurable_pi_apply a)
        (continuous_star.measurable.comp (measurable_pi_apply b))
    have hm1 : AEStronglyMeasurable (fun u : Fin K → Fin M → ℂ ↦ u i a) μ_x :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have hm2 : AEStronglyMeasurable (fun u : Fin K → Fin M → ℂ ↦ star (u j b)) μ_x :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [show (fun u : Fin K → Fin M → ℂ ↦ u i a * star (u j b)) =
        (fun u ↦ u i a) * (fun u ↦ star (u j b)) from rfl,
      hind_ij.integral_mul_eq_mul_integral hm1 hm2, hmean_x i a, zero_mul]
  · intro i a b
    rw [integral_prod_mul (fun u : Fin K → Fin M → ℂ ↦ u i a) (fun v : Fin M → ℂ ↦ star (v b)),
      hmean_x i a, zero_mul]
  · intro i a b
    have hprod :
        ∫ ω, n_k ω a * star (x i ω b) ∂μ =
          (∫ u : Fin K → Fin M → ℂ, star (u i b) ∂μ_x) * (∫ v : Fin M → ℂ, v a ∂μ_n) := by
      simpa only [mul_comm] using
        integral_prod_mul (fun u : Fin K → Fin M → ℂ ↦ star (u i b)) (fun v : Fin M → ℂ ↦ v a)
    rw [hprod, hn_mean_zero a, mul_zero]

end Papers.arxiv_2408_01684
