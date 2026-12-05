module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik
   Ranjan Adhikary, Zilong Liu, "Oversampled Low Ambiguity Zone Sequences for Channel Estimation
   over Doubly Selective Channels", arXiv:2409.17707 (v1), https://arxiv.org/abs/2409.17707v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2409_17707.AmbiguityFunction
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Doubly Selective Channel Estimation, Jakes' Model, and Optimal Pilot Design Criteria

This module formalizes the orthogonal frequency-division multiplexing (OFDM) transmission frame and
doubly selective channel (DSC) model, the least-squares (LS) pilot channel estimator, Mostofi and
Cox's midpoint approximation lemma, Jakes' sum-of-sinusoids channel model, the optimal pilot design
criteria $\mathrm{CR}_1$, $\mathrm{CR}_2$, and $\mathrm{CR}_3$ together with their analytical
reduction in Appendix I, and the discrete prolate spheroidal sequence (DPSS) frame channel
reconstruction model in Appendix II (including the transpose repair and counterexample for the
pilot interpolation matrix) of Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik Ranjan Adhikary, and Zilong
Liu, *Oversampled Low Ambiguity Zone Sequences for Channel Estimation over Doubly Selective
Channels* (`arXiv:2409.17707v1`).

## Main declarations

* `Papers.arxiv_2409_17707.ofdmFrameLength`, `receivedSignal`, `pilotCyclicMatrix`,
  `pilotCyclicMatrix_eq_circulant_submatrix`, `gramMatrix`, `lsEstimator`,
  `lsEstimatorOrthogonal`, `lsEstimator_eq_lsEstimatorOrthogonal`: OFDM frame length
  $M = M_P + M_D(M_P - 1)$, time-domain doubly selective channel output model, $N \times L$ cyclic
  pilot matrix $\mathbf{A}_T$, Gram matrix $\mathbf{A}_T^\mathrm{H} \mathbf{A}_T$, and the
  least-squares estimator $\hat{\mathbf{h}} = (\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}
  \mathbf{A}_T^\mathrm{H}\mathbf{y}$.
* `Papers.arxiv_2409_17707.vecNormSq`, `frobNormSq`, `frobNormSq_eq_frobenius_norm_sq`,
  `avgChannelResponse`, `linearChannelTrajectory`, `linearChannelSample`,
  `avgChannelResponse_linearChannelSample`, `vecNormSq_avg_sub_linearChannelTrajectory`,
  `lemma1_midpoint_minimizes_avg_dist`, `lemma1_midpoint_minimizes_ls_dist`: Euclidean vector norm
  squared, matrix Frobenius norm squared bridged to `Matrix.frobeniusInnerProductSpace`,
  symbol-averaged channel response $\mathbf{h}_{\mathrm{avg}}$, and Mostofi and Cox's midpoint
  approximation lemma showing that the time-averaged channel response and any orthogonal
  least-squares estimate best approximate the true linear time-varying channel trajectory at the
  midpoint instant $t = \frac{N-1}{2}$.
* `Papers.arxiv_2409_17707.jakesCoeffC`, `jakesAngleAlpha`, `jakesSymmPhi`, `jakesContinuous`,
  `jakesGain`, `jakesDopplerShift`, `jakesChannel`, `jakesContinuous_sampled_eq`,
  `jakesDopplerShift_mem_Icc`: improved Jakes' sum-of-sinusoids simulator in continuous and discrete
  time and Doppler shift bounds $\omega_q^{(l)} \in [-F_r, F_r]$.
* `Papers.arxiv_2409_17707.dopplerVandermonde`, `receivedSignal_jakesChannel_eq`,
  `receivedSignal_jakesChannel_eq_matrix`, `lsEstimator_jakesChannel_eq`, `gammaVec`,
  `avgChannelResponse_jakesChannel_eq`, `lsEstimationError_jakesChannel_eq`,
  `lsEstimationError_eq_noise_of_unbiased_cond`: matrix representation via `Matrix.hadamard`
  ($\mathbf{y} = \sum_{q=0}^{Q-1}(\mathbf{A}_T \odot \mathbf{\Omega}_q)\mathbf{g}_q + \mathbf{w}$),
  LS estimation error decomposition against $\mathrm{diag}(\mathbf{\Gamma}_q)$, and the sufficient
  condition for unbiased estimation.
* `Papers.arxiv_2409_17707.criterionCR1`, `criterionCR2`, `criterionCR3`,
  `pilotCyclicMatrix_gram_apply`, `IsUnimodular.criterionCR1_eq_sum_opaaf`,
  `IsUnimodular.criterionCR1_eq_zero_iff_isZCZ`, `criterionCR2_eq_eta1_of_criterionCR1_eq_zero`,
  `eta1`, `eta1_matrix_apply`, `eta2`, `eta3`, `IsUnimodular.eta3_diag_eq_zero`,
  `IsUnimodular.eta3_eq_offDiag_sum`, `integral_sum_opaaf_eq_islOAF`: pilot design criteria
  $\mathrm{CR}_1$, $\mathrm{CR}_2$, $\mathrm{CR}_3$ and the Appendix I derivation connecting them to
  the oversampled ambiguity function ISL.
* `Papers.arxiv_2409_17707.dpssChannelModel`, `dpssPilotMatrix`, `dpssChannelModel_at_pilots`,
  `dpss_coeff_recovery_transpose`, `erratum_appendix2_dpss_transpose_counterexample`: DPSS basis
  expansion model, pilot midpoint sampling identity
  $\mathbf{h}_P = \mathbf{B}^\mathrm{T}\mathbf{g}$, repaired coefficient inversion via
  $(\mathbf{B}^\mathrm{T})^{-1}$, and a concrete $2 \times 2$ counterexample to the un-transposed
  inversion formula.

## Source correspondence

* Section II.B (`\label{sec2b}`, denoted II.C in Sec. V), OFDM Frame and Channel Model (lines
  490--520): `ofdmFrameLength`, `receivedSignal`,
  `pilotCyclicMatrix`, `pilotCyclicMatrix_eq_circulant_submatrix`, `gramMatrix`, `lsEstimator`,
  `lsEstimatorOrthogonal`.
* Section II.B (`\label{sec2b}`, denoted II.C in Sec. V), Lemma 1 (lines 524--538):
  `avgChannelResponse`, `linearChannelTrajectory`, `linearChannelSample`,
  `avgChannelResponse_linearChannelSample`, `vecNormSq_avg_sub_linearChannelTrajectory`,
  `lemma1_midpoint_minimizes_avg_dist`, `lemma1_midpoint_minimizes_ls_dist`.
* Section III, Equations (5)--(8): `jakesCoeffC`, `jakesAngleAlpha`,
  `jakesSymmPhi`, `jakesContinuous`, `jakesGain`, `jakesDopplerShift`, `jakesChannel`,
  `jakesContinuous_sampled_eq`, `jakesDopplerShift_mem_Icc`.
* Section III.A, Equations (9)--(14): `Matrix.hadamard`, `dopplerVandermonde`,
  `receivedSignal_jakesChannel_eq`, `receivedSignal_jakesChannel_eq_matrix`,
  `lsEstimator_jakesChannel_eq`, `gammaVec`, `avgChannelResponse_jakesChannel_eq`,
  `lsEstimationError_jakesChannel_eq`, `lsEstimationError_eq_noise_of_unbiased_cond`.
* Section III.A, Equations (15)--(17): `criterionCR1`, `criterionCR2`, `criterionCR3`,
  `criterionCR3_eq_islOAF`.
* Appendix I, Equations (36)--(46): `pilotCyclicMatrix_gram_apply`,
  `IsUnimodular.criterionCR1_eq_sum_opaaf`, `IsUnimodular.criterionCR1_eq_zero_iff_isZCZ`,
  `criterionCR2_eq_eta1_of_criterionCR1_eq_zero`, `eta1`, `eta1_matrix_apply`, `eta2`, `eta3`,
  `IsUnimodular.eta3_diag_eq_zero`, `IsUnimodular.eta3_eq_offDiag_sum`,
  `integral_sum_opaaf_eq_islOAF`.
* Appendix II, Equations (47)--(48): `dpssChannelModel`,
  `dpssPilotMatrix`, `dpssChannelModel_at_pilots`, `dpss_coeff_recovery_transpose`,
  `erratum_appendix2_dpss_transpose_counterexample`.

## Formalization notes

* In Appendix II, Equation (48) (`\label{equation_DPSS}`, lines 1363--1389), the paper writes the
  $B \times B$ sampled DPSS matrix $\mathbf{B}$ with $(k, j)$-entry $b_k[p_j]$ (row index $k$
  ranging over the basis functions $b_0, \ldots, b_{B-1}$ and column index $j$ ranging over the
  pilot midpoints $p_0, \ldots, p_{B-1}$) and states that the coefficient vector
  $\mathbf{g}^{(l)} = [g_0^{(l)}, \ldots, g_{B-1}^{(l)}]^\mathrm{T}$ is recovered from the pilot
  observation vector
  $\mathbf{h}_P = [h_{\mathrm{frame}}^{(l)}[p_0], \ldots,
  h_{\mathrm{frame}}^{(l)}[p_{B-1}]]^\mathrm{T}$
  by $\mathbf{g}^{(l)} = \mathbf{B}^{-1} \mathbf{h}_P$. However, evaluating Equation (47) at $p_j$
  with zero reconstruction error yields
  $h_{\mathrm{frame}}^{(l)}[p_j] = \sum_{k=0}^{B-1} g_k^{(l)} b_k[p_j] =
  (\mathbf{B}^\mathrm{T}\mathbf{g}^{(l)})_j$ (`dpssChannelModel_at_pilots`), so the linear system is
  $\mathbf{h}_P = \mathbf{B}^\mathrm{T}\mathbf{g}^{(l)}$ rather than
  $\mathbf{h}_P = \mathbf{B}\mathbf{g}^{(l)}$. Consequently, the correct inversion formula uses
  $(\mathbf{B}^\mathrm{T})^{-1}$ (`dpss_coeff_recovery_transpose`), whereas multiplying by
  $\mathbf{B}^{-1}$ fails whenever $\mathbf{B}$ is non-symmetric
  (`erratum_appendix2_dpss_transpose_counterexample`).

All proofs in this module are complete and verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_17707

open scoped BigOperators Matrix

/-! ### Section II.B: OFDM System Model and Least-Squares Channel Estimator -/

/-- Total number of OFDM symbols $M = M_P + M_D (M_P - 1)$ in a transmission frame containing
$M_P$ pilot OFDM symbols with $M_D$ data OFDM symbols inserted between each consecutive pair of
pilot symbols. -/
def ofdmFrameLength (M_P M_D : ℕ) : ℕ :=
  M_P + M_D * (M_P - 1)

/-- Definitional unfolding of `ofdmFrameLength`. -/
theorem ofdmFrameLength_def (M_P M_D : ℕ) :
    ofdmFrameLength M_P M_D = M_P + M_D * (M_P - 1) := by rfl

/-- When a frame contains a single pilot symbol ($M_P = 1$), the total frame length is $1$. -/
@[simp]
theorem ofdmFrameLength_one_left (M_D : ℕ) :
    ofdmFrameLength 1 M_D = 1 := by
  simp [ofdmFrameLength]

/-- When no data symbols are inserted between pilots ($M_D = 0$), the frame length equals $M_P$. -/
@[simp]
theorem ofdmFrameLength_zero_right (M_P : ℕ) :
    ofdmFrameLength M_P 0 = M_P := by
  simp [ofdmFrameLength]

/-- Time-domain received signal model over a doubly selective channel with $L$ multipath taps and
$N$ subcarriers after cyclic prefix removal:
$$y[n] = \sum_{l=0}^{L-1} h[l, n]\,x[\lfloor n - l \rfloor_N] + w[n].$$ -/
def receivedSignal {N L : ℕ} [NeZero N]
    (h : Fin L → Fin N → ℂ) (x w : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (∑ l : Fin L, h l n * x (cyclicIdx N ((n : ℤ) - (l : ℤ)))) + w n

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {N L : ℕ} [NeZero N]
    (h : Fin L → Fin N → ℂ) (x w : Fin N → ℂ) :
    receivedSignal h x w =
      fun n : Fin N ↦ (∑ l : Fin L, h l n * x (cyclicIdx N ((n : ℤ) - (l : ℤ)))) + w n := by rfl

/-- Componentwise evaluation of `receivedSignal`. -/
@[simp, grind =]
theorem receivedSignal_apply {N L : ℕ} [NeZero N]
    (h : Fin L → Fin N → ℂ) (x w : Fin N → ℂ) (n : Fin N) :
    receivedSignal h x w n =
      (∑ l : Fin L, h l n * x (cyclicIdx N ((n : ℤ) - (l : ℤ)))) + w n := by rfl

/-- The $N \times L$ cyclic pilot matrix $\mathbf{A}_T$ generated by a length-$N$ pilot sequence
$\mathbf{a}$, with $(n, l)$-entry $[\mathbf{A}_T]_{n, l} = a[\lfloor n - l \rfloor_N]$. -/
def pilotCyclicMatrix {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) :
    Matrix (Fin N) (Fin L) ℂ :=
  fun n l ↦ a (cyclicIdx N ((n : ℤ) - (l : ℤ)))

/-- Definitional unfolding of `pilotCyclicMatrix`. -/
theorem pilotCyclicMatrix_def {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) :
    pilotCyclicMatrix L a =
      fun (n : Fin N) (l : Fin L) ↦ a (cyclicIdx N ((n : ℤ) - (l : ℤ))) := by rfl

/-- Entrywise evaluation of `pilotCyclicMatrix`. -/
@[simp, grind =]
theorem pilotCyclicMatrix_apply {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ)
    (n : Fin N) (l : Fin L) :
    pilotCyclicMatrix L a n l = a (cyclicIdx N ((n : ℤ) - (l : ℤ))) := by rfl

/-- `pilotCyclicMatrix L a` is the $(N, L)$ submatrix of the $N \times N$ circulant matrix
generated by $k \mapsto a[\lfloor k \rfloor_N]$ on $\mathrm{ZMod}\,N$. -/
theorem pilotCyclicMatrix_eq_circulant_submatrix {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) :
    pilotCyclicMatrix L a =
      (Matrix.circulant fun k : ZMod N ↦ a ⟨k.val, ZMod.val_lt k⟩).submatrix
        (fun n : Fin N ↦ ((n : ℕ) : ZMod N))
        (fun l : Fin L ↦ ((l : ℕ) : ZMod N)) := by
  ext n l
  simp only [pilotCyclicMatrix_apply, Matrix.submatrix_apply, Matrix.circulant_apply,
    cyclicIdx_def]
  congr 3; push_cast; rfl

/-- Over a time-invariant channel $h[l, n] = h_0[l]$, the received signal vector coincides with
$\mathbf{A}_T \mathbf{h}_0 + \mathbf{w}$. -/
theorem receivedSignal_timeInvariant_eq_mulVec {N L : ℕ} [NeZero N]
    (h0 : Fin L → ℂ) (a w : Fin N → ℂ) :
    receivedSignal (fun l _ ↦ h0 l) a w =
      (pilotCyclicMatrix L a).mulVec h0 + w := by
  ext n
  simp only [receivedSignal_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    pilotCyclicMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ mul_comm (h0 l) _

/-- The $L \times L$ Gram matrix $\mathbf{A}_T^\mathrm{H} \mathbf{A}_T$ of an $N \times L$ matrix
$\mathbf{A}_T$. -/
def gramMatrix {N L : ℕ} (A_T : Matrix (Fin N) (Fin L) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  A_T.conjTranspose * A_T

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {N L : ℕ} (A_T : Matrix (Fin N) (Fin L) ℂ) :
    gramMatrix A_T = A_T.conjTranspose * A_T := by rfl

/-- Entrywise evaluation of `gramMatrix`. -/
theorem gramMatrix_apply {N L : ℕ} (A_T : Matrix (Fin N) (Fin L) ℂ) (r c : Fin L) :
    gramMatrix A_T r c = ∑ n : Fin N, star (A_T n r) * A_T n c := by
  simp [gramMatrix, Matrix.mul_apply]

/-- Least-squares (LS) channel estimator
$$\hat{\mathbf{h}} = (\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}\mathbf{y}$$
for a pilot sequence $\mathbf{a}$ and received vector $\mathbf{y}$. -/
noncomputable def lsEstimator {N L : ℕ} [NeZero N]
    (a y : Fin N → ℂ) : Fin L → ℂ :=
  ((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose).mulVec y

/-- Definitional unfolding of `lsEstimator`. -/
theorem lsEstimator_def {N L : ℕ} [NeZero N]
    (a y : Fin N → ℂ) :
    lsEstimator a y =
      ((gramMatrix (pilotCyclicMatrix L a))⁻¹ *
        (pilotCyclicMatrix L a).conjTranspose).mulVec y := by rfl

/-- Specialized least-squares channel estimator
$\hat{\mathbf{h}} = \frac{1}{N} \mathbf{A}_T^\mathrm{H}\mathbf{y}$ when the pilot cyclic matrix
satisfies the orthogonality condition $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T = N \mathbf{I}_L$. -/
noncomputable def lsEstimatorOrthogonal {N L : ℕ} [NeZero N]
    (a y : Fin N → ℂ) : Fin L → ℂ :=
  ((1 / (N : ℂ)) • (pilotCyclicMatrix L a).conjTranspose).mulVec y

/-- Definitional unfolding of `lsEstimatorOrthogonal`. -/
theorem lsEstimatorOrthogonal_def {N L : ℕ} [NeZero N] (a y : Fin N → ℂ) :
    lsEstimatorOrthogonal a y =
      ((1 / (N : ℂ)) • (pilotCyclicMatrix L a).conjTranspose).mulVec y := by rfl

/-- When the Gram matrix satisfies $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T = N \mathbf{I}_L$, the
general least-squares estimator `lsEstimator` reduces to `lsEstimatorOrthogonal`. -/
theorem lsEstimator_eq_lsEstimatorOrthogonal {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (y : Fin N → ℂ)
    (hG : gramMatrix (pilotCyclicMatrix L a) = (N : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) :
    lsEstimator (L := L) a y = lsEstimatorOrthogonal (L := L) a y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_eq :
      ((1 / (N : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)) *
        gramMatrix (pilotCyclicMatrix L a) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, one_div_mul_cancel hN,
      one_smul]
  have hinv :
      (gramMatrix (pilotCyclicMatrix L a))⁻¹ =
        (1 / (N : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ) :=
    Matrix.inv_eq_left_inv hinv_eq
  simp only [lsEstimator_def, lsEstimatorOrthogonal_def, hinv, Matrix.smul_mul, Matrix.one_mul]

/-- Over a noiseless time-invariant channel $h[l, n] = h_0[l]$, the least-squares estimator
recovers $\mathbf{h}_0$ exactly whenever the Gram matrix $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T$ is
nonsingular. -/
theorem lsEstimator_timeInvariant_noiseless {N L : ℕ} [NeZero N]
    (h0 : Fin L → ℂ) {a : Fin N → ℂ}
    (hdet : (gramMatrix (pilotCyclicMatrix L a)).det ≠ 0) :
    lsEstimator a (receivedSignal (fun l _ ↦ h0 l) a 0) = h0 := by
  rw [receivedSignal_timeInvariant_eq_mulVec, add_zero, lsEstimator_def, Matrix.mulVec_mulVec]
  have hmul :
      (gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
          pilotCyclicMatrix L a =
        (gramMatrix (pilotCyclicMatrix L a))⁻¹ * gramMatrix (pilotCyclicMatrix L a) := by
    rw [gramMatrix_def, Matrix.mul_assoc]
  rw [hmul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-! ### Section II.B: Norms and Midpoint Approximation (Lemma 1) -/

/-- Squared Euclidean ($\ell^2$) norm $\|\mathbf{v}\|_2^2 = \sum_{i=0}^{m-1} |v_i|^2$ of a complex
vector $\mathbf{v} \in \mathbb{C}^m$. -/
noncomputable def vecNormSq {m : ℕ} (v : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, ‖v i‖ ^ 2

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def {m : ℕ} (v : Fin m → ℂ) :
    vecNormSq v = ∑ i : Fin m, ‖v i‖ ^ 2 := by rfl

/-- `vecNormSq` coincides with `seqEnergy`. -/
theorem vecNormSq_eq_seqEnergy {m : ℕ} (v : Fin m → ℂ) :
    vecNormSq v = seqEnergy v := by
  rw [vecNormSq_def, seqEnergy_def]

/-- The squared Euclidean norm $\|\mathbf{v}\|_2^2$ is always nonnegative. -/
theorem vecNormSq_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖v i‖

/-- The squared Euclidean norm of the zero vector is zero. -/
@[simp]
theorem vecNormSq_zero (m : ℕ) : vecNormSq (0 : Fin m → ℂ) = 0 := by
  simp [vecNormSq]

/-- The squared Euclidean norm $\|\mathbf{v}\|_2^2$ vanishes if and only if $\mathbf{v} = 0$. -/
theorem vecNormSq_eq_zero_iff {m : ℕ} (v : Fin m → ℂ) :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖v i‖)]
  simp [funext_iff]

/-- Squared Frobenius norm $\|\mathbf{M}\|_F^2 = \sum_{i=0}^{m-1}\sum_{j=0}^{n-1} |M_{i,j}|^2$
of an $m \times n$ complex matrix $\mathbf{M}$. -/
noncomputable def frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq M = ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by rfl

/-- The squared Frobenius norm $\|\mathbf{M}\|_F^2$ is always nonnegative. -/
theorem frobNormSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm of the zero matrix is zero. -/
@[simp]
theorem frobNormSq_zero (m n : ℕ) : frobNormSq (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  simp [frobNormSq]

/-- The squared Frobenius norm $\|\mathbf{M}\|_F^2$ vanishes if and only if $\mathbf{M} = 0$. -/
theorem frobNormSq_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq M = 0 ↔ M = 0 := by
  rw [frobNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, norm_eq_zero,
    true_implies]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm `frobNormSq M` coincides with the squared Frobenius norm on
`Matrix (Fin m) (Fin n) ℂ` induced by `Matrix.frobeniusInnerProductSpace`. -/
theorem frobNormSq_eq_frobenius_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq M = ‖M‖ ^ 2 := by
  rw [frobNormSq_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Complex.normSq_eq_norm_sq (M i j)).symm

/-- Time-averaged channel response
$\mathbf{h}_{\mathrm{avg}}[l] = \frac{1}{N} \sum_{n=0}^{N-1} h[l, n]$
over one OFDM symbol duration $n \in \{0, 1, \ldots, N - 1\}$. -/
noncomputable def avgChannelResponse {N L : ℕ} (h : Fin L → Fin N → ℂ) : Fin L → ℂ :=
  fun l ↦ (1 / (N : ℂ)) * ∑ n : Fin N, h l n

/-- Definitional unfolding of `avgChannelResponse`. -/
theorem avgChannelResponse_def {N L : ℕ} (h : Fin L → Fin N → ℂ) :
    avgChannelResponse h = fun l : Fin L ↦ (1 / (N : ℂ)) * ∑ n : Fin N, h l n := by rfl

/-- Componentwise evaluation of `avgChannelResponse`. -/
@[simp, grind =]
theorem avgChannelResponse_apply {N L : ℕ} (h : Fin L → Fin N → ℂ) (l : Fin L) :
    avgChannelResponse h l = (1 / (N : ℂ)) * ∑ n : Fin N, h l n := by rfl

/-- Linear time-varying channel trajectory $\mathbf{h}(t)[l] = h_0[l] + t\,\delta[l]$ over one
OFDM symbol duration as a function of the continuous time parameter $t \in \mathbb{R}$. -/
def linearChannelTrajectory {L : ℕ} (h0 delta : Fin L → ℂ) (t : ℝ) : Fin L → ℂ :=
  fun l ↦ h0 l + (t : ℂ) * delta l

/-- Definitional unfolding of `linearChannelTrajectory`. -/
theorem linearChannelTrajectory_def {L : ℕ} (h0 delta : Fin L → ℂ) (t : ℝ) :
    linearChannelTrajectory h0 delta t = fun l : Fin L ↦ h0 l + (t : ℂ) * delta l := by rfl

/-- Componentwise evaluation of `linearChannelTrajectory`. -/
@[simp, grind =]
theorem linearChannelTrajectory_apply {L : ℕ} (h0 delta : Fin L → ℂ) (t : ℝ) (l : Fin L) :
    linearChannelTrajectory h0 delta t l = h0 l + (t : ℂ) * delta l := by rfl

/-- Discrete samples $h[l, n] = h_0[l] + n\,\delta[l]$ ($n \in \mathrm{Fin}\,N$) of a linear
time-varying channel trajectory over an OFDM symbol of length $N$. -/
def linearChannelSample (N : ℕ) {L : ℕ} (h0 delta : Fin L → ℂ) : Fin L → Fin N → ℂ :=
  fun l n ↦ linearChannelTrajectory h0 delta (n : ℝ) l

/-- Definitional unfolding of `linearChannelSample`. -/
theorem linearChannelSample_def (N : ℕ) {L : ℕ} (h0 delta : Fin L → ℂ) :
    linearChannelSample N h0 delta =
      fun (l : Fin L) (n : Fin N) ↦ linearChannelTrajectory h0 delta (n : ℝ) l := by rfl

/-- Componentwise evaluation of `linearChannelSample`. -/
@[simp, grind =]
theorem linearChannelSample_apply (N : ℕ) {L : ℕ} (h0 delta : Fin L → ℂ)
    (l : Fin L) (n : Fin N) :
    linearChannelSample N h0 delta l n = h0 l + (n : ℂ) * delta l := by rfl

/-- Arithmetic progression sum $\sum_{n=0}^{N-1} n = N(N - 1)/2$ in $\mathbb{R}$. -/
private theorem sum_range_cast_real (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Arithmetic progression sum $\sum_{n \in \mathrm{Fin}\,N} n = N(N - 1)/2$ in $\mathbb{C}$. -/
private theorem sum_fin_cast_complex (N : ℕ) :
    (∑ n : Fin N, (n : ℂ)) = (N : ℂ) * (((N : ℝ) - 1 : ℝ) : ℂ) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (n : ℂ))]
  have hcast :
      (∑ n ∈ Finset.range N, (n : ℂ)) = (((∑ n ∈ Finset.range N, (n : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, sum_range_cast_real]
  push_cast
  ring

/-- The symbol-averaged channel response $\mathbf{h}_{\mathrm{avg}}$ of a linear time-varying
channel coincides exactly with the channel response at the midpoint instant
$t = \frac{N - 1}{2}$. -/
theorem avgChannelResponse_linearChannelSample {N L : ℕ} [NeZero N]
    (h0 delta : Fin L → ℂ) :
    avgChannelResponse (linearChannelSample N h0 delta) =
      linearChannelTrajectory h0 delta (((N : ℝ) - 1) / 2) := by
  ext l
  rw [avgChannelResponse_apply, linearChannelTrajectory_apply]
  simp only [linearChannelSample_apply]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, sum_fin_cast_complex]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  push_cast
  field_simp [hN]

/-- For a linear time-varying channel trajectory
$\mathbf{h}(t) = \mathbf{h}_0 + t\,\boldsymbol{\delta}$, the squared Euclidean distance between the
time-averaged response $\mathbf{h}_{\mathrm{avg}}$ and the response at instant $t \in \mathbb{R}$ is
$\|\mathbf{h}_{\mathrm{avg}} - \mathbf{h}(t)\|_2^2 =
\left(t - \frac{N - 1}{2}\right)^2 \|\boldsymbol{\delta}\|_2^2$. -/
theorem vecNormSq_avg_sub_linearChannelTrajectory {N L : ℕ} [NeZero N]
    (h0 delta : Fin L → ℂ) (t : ℝ) :
    vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N h0 delta) l -
      linearChannelTrajectory h0 delta t l) =
      (t - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq delta := by
  rw [avgChannelResponse_linearChannelSample]
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only
  have hdiff :
      linearChannelTrajectory h0 delta (((N : ℝ) - 1) / 2) l -
        linearChannelTrajectory h0 delta t l =
        (((((N : ℝ) - 1) / 2 - t : ℝ) : ℂ) * delta l) := by
    simp only [linearChannelTrajectory_apply]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Midpoint optimality of the average channel response: the squared Euclidean distance
$\|\mathbf{h}_{\mathrm{avg}} - \mathbf{h}(t)\|_2^2$ between the symbol-averaged response and the
instantaneous linear channel trajectory $\mathbf{h}(t)$ is uniquely minimized at the midpoint
instant $t = \frac{N - 1}{2}$ (where it vanishes). -/
theorem lemma1_midpoint_minimizes_avg_dist {N L : ℕ} [NeZero N]
    (h0 delta : Fin L → ℂ) (t : ℝ) :
    vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N h0 delta) l -
      linearChannelTrajectory h0 delta (((N : ℝ) - 1) / 2) l) = 0 ∧
    vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N h0 delta) l -
      linearChannelTrajectory h0 delta (((N : ℝ) - 1) / 2) l) ≤
      vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N h0 delta) l -
        linearChannelTrajectory h0 delta t l) := by
  have hmid :
      vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N h0 delta) l -
        linearChannelTrajectory h0 delta (((N : ℝ) - 1) / 2) l) = 0 := by
    rw [vecNormSq_avg_sub_linearChannelTrajectory]; ring
  refine ⟨hmid, ?_⟩
  rw [hmid]
  exact vecNormSq_nonneg _

/-- Complex norm-square expansion $\|u + c v\|^2 = \|u\|^2 + c^2 \|v\|^2 + 2 c\,\mathrm{Re}(u v^*)$
for $u, v \in \mathbb{C}$ and $c \in \mathbb{R}$. -/
private theorem norm_add_real_mul_sq (u v : ℂ) (c : ℝ) :
    ‖u + (c : ℂ) * v‖ ^ 2 =
      ‖u‖ ^ 2 + c ^ 2 * ‖v‖ ^ 2 + 2 * c * (u * star v).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (u + (c : ℂ) * v).re * (u + (c : ℂ) * v).re +
      (u + (c : ℂ) * v).im * (u + (c : ℂ) * v).im =
    (u.re * u.re + u.im * u.im) + c ^ 2 * (v.re * v.re + v.im * v.im) +
      2 * c * (u * (starRingEnd ℂ) v).re
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Midpoint optimality for any channel estimate $\hat{\mathbf{h}}$ whose estimation error
$\mathbf{e} = \hat{\mathbf{h}} - \mathbf{h}_{\mathrm{avg}}$ is orthogonal to the channel slope
$\boldsymbol{\delta}$: the squared distance $\|\hat{\mathbf{h}} - \mathbf{h}(t)\|_2^2$ decomposes as
$\|\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{avg}}\|_2^2 +
\left(t - \frac{N - 1}{2}\right)^2 \|\boldsymbol{\delta}\|_2^2$
and is minimized at the midpoint instant $t = \frac{N - 1}{2}$. -/
theorem lemma1_midpoint_minimizes_ls_dist {N L : ℕ} [NeZero N]
    (h0 delta h_hat : Fin L → ℂ)
    (horth :
      (∑ l : Fin L,
        ((h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) *
          star (delta l)).re) = 0)
    (t : ℝ) :
    vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta t l) =
      vecNormSq (fun l ↦ h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) +
        (t - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq delta ∧
    vecNormSq (fun l ↦ h_hat l -
        linearChannelTrajectory h0 delta (((N : ℝ) - 1) / 2) l) ≤
      vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta t l) := by
  have hdecomp :
      ∀ s : ℝ,
        vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta s l) =
          vecNormSq (fun l ↦ h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) +
            (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq delta := by
    intro s
    set c : ℝ := ((N : ℝ) - 1) / 2 - s
    have hterm :
        ∀ l : Fin L,
          ‖h_hat l - linearChannelTrajectory h0 delta s l‖ ^ 2 =
            ‖h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l‖ ^ 2 +
              c ^ 2 * ‖delta l‖ ^ 2 +
              2 * c *
                ((h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) *
                  star (delta l)).re := by
      intro l
      have hsplit :
          h_hat l - linearChannelTrajectory h0 delta s l =
            (h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) +
              (c : ℂ) * delta l := by
        rw [avgChannelResponse_linearChannelSample]
        simp only [linearChannelTrajectory_apply, c]
        push_cast
        ring
      rw [hsplit, norm_add_real_mul_sq]
    unfold vecNormSq
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
    have hc : c ^ 2 = (s - ((N : ℝ) - 1) / 2) ^ 2 := by dsimp [c]; ring
    rw [hc]
  refine ⟨hdecomp t, ?_⟩
  rw [hdecomp (((N : ℝ) - 1) / 2), hdecomp t]
  have hnonneg : 0 ≤ (t - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq delta :=
    mul_nonneg (sq_nonneg _) (vecNormSq_nonneg delta)
  linarith

/-! ### Section III: Jakes' Channel Model for Doubly Selective Channels -/

/-- Complex Doppler path weighting factor $C_q^{(l)} = \frac{e^{i \psi_q^{(l)}}}{\sqrt{Q}}$ in
the improved Jakes' sum-of-sinusoids channel model. -/
noncomputable def jakesCoeffC (Q : ℕ) {L : ℕ}
    (psi : Fin L → Fin Q → ℝ) (l : Fin L) (q : Fin Q) : ℂ :=
  Complex.exp (Complex.I * (psi l q : ℂ)) / (Real.sqrt Q : ℂ)

/-- Definitional unfolding of `jakesCoeffC`. -/
theorem jakesCoeffC_def (Q : ℕ) {L : ℕ}
    (psi : Fin L → Fin Q → ℝ) (l : Fin L) (q : Fin Q) :
    jakesCoeffC Q psi l q =
      Complex.exp (Complex.I * (psi l q : ℂ)) / (Real.sqrt Q : ℂ) := by rfl

/-- Angle of arrival $\alpha_q^{(l)} = \frac{2\pi q - \pi + \theta^{(l)}}{Q}$ of the $q$-th
Doppler ray on the $l$-th multipath tap in the improved Jakes' simulator. -/
noncomputable def jakesAngleAlpha (Q : ℕ) {L : ℕ}
    (theta : Fin L → ℝ) (l : Fin L) (q : Fin Q) : ℝ :=
  (2 * Real.pi * (q : ℝ) - Real.pi + theta l) / (Q : ℝ)

/-- Definitional unfolding of `jakesAngleAlpha`. -/
theorem jakesAngleAlpha_def (Q : ℕ) {L : ℕ}
    (theta : Fin L → ℝ) (l : Fin L) (q : Fin Q) :
    jakesAngleAlpha Q theta l q =
      (2 * Real.pi * (q : ℝ) - Real.pi + theta l) / (Q : ℝ) := by rfl

/-- Symmetrized Jakes phase angles $\phi_q^{(l)} = \phi_{Q/2 + q}^{(l)} = \tilde{\phi}_q^{(l)}$
for an even Doppler ray count $Q = 2 Q_h$. -/
def jakesSymmPhi {L Q_half : ℕ} [NeZero Q_half]
    (phiTilde : Fin L → Fin Q_half → ℝ) : Fin L → Fin (2 * Q_half) → ℝ :=
  fun l q ↦ phiTilde l ⟨(q : ℕ) % Q_half, Nat.mod_lt (q : ℕ) (Nat.pos_of_neZero Q_half)⟩

/-- Definitional unfolding of `jakesSymmPhi`. -/
theorem jakesSymmPhi_def {L Q_half : ℕ} [NeZero Q_half]
    (phiTilde : Fin L → Fin Q_half → ℝ) :
    jakesSymmPhi phiTilde =
      fun (l : Fin L) (q : Fin (2 * Q_half)) ↦
        phiTilde l ⟨(q : ℕ) % Q_half, Nat.mod_lt (q : ℕ) (Nat.pos_of_neZero Q_half)⟩ := by rfl

/-- On the first half $0 \le q < Q_h$, `jakesSymmPhi phiTilde` equals `phiTilde`. -/
theorem jakesSymmPhi_first_half {L Q_half : ℕ} [NeZero Q_half]
    (phiTilde : Fin L → Fin Q_half → ℝ) (l : Fin L) (q : Fin Q_half) :
    jakesSymmPhi phiTilde l ⟨(q : ℕ), by omega⟩ = phiTilde l q := by
  simp only [jakesSymmPhi]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt q.isLt)

/-- On the second half $Q_h + q$, `jakesSymmPhi phiTilde` repeats `phiTilde` periodically. -/
theorem jakesSymmPhi_second_half {L Q_half : ℕ} [NeZero Q_half]
    (phiTilde : Fin L → Fin Q_half → ℝ) (l : Fin L) (q : Fin Q_half) :
    jakesSymmPhi phiTilde l ⟨Q_half + (q : ℕ), by omega⟩ = phiTilde l q := by
  simp only [jakesSymmPhi]
  congr 1
  exact Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt q.isLt])

/-- Continuous-time improved Jakes' sum-of-sinusoids channel response
$$h[l, t] = E_0 \sum_{q=0}^{Q-1} A_l C_q^{(l)}
e^{i(2\pi f_d t \cos \alpha_q^{(l)} + \phi_q^{(l)})}$$
at multipath index $l \in \mathrm{Fin}\,L$ and continuous time $t \in \mathbb{R}$. -/
noncomputable def jakesContinuous {L Q : ℕ}
    (E0 f_d : ℝ) (A : Fin L → ℂ) (psi phi : Fin L → Fin Q → ℝ) (theta : Fin L → ℝ)
    (l : Fin L) (t : ℝ) : ℂ :=
  (E0 : ℂ) * ∑ q : Fin Q,
    A l * jakesCoeffC Q psi l q *
      Complex.exp (Complex.I *
        ((2 * Real.pi * f_d * t * Real.cos (jakesAngleAlpha Q theta l q) + phi l q : ℝ) : ℂ))

/-- Definitional unfolding of `jakesContinuous`. -/
theorem jakesContinuous_def {L Q : ℕ}
    (E0 f_d : ℝ) (A : Fin L → ℂ) (psi phi : Fin L → Fin Q → ℝ) (theta : Fin L → ℝ)
    (l : Fin L) (t : ℝ) :
    jakesContinuous E0 f_d A psi phi theta l t =
      (E0 : ℂ) * ∑ q : Fin Q,
        A l * jakesCoeffC Q psi l q *
          Complex.exp (Complex.I *
            ((2 * Real.pi * f_d * t * Real.cos (jakesAngleAlpha Q theta l q) +
              phi l q : ℝ) : ℂ)) := by rfl

/-- Aggregated complex path gain $g_q^{(l)} = A_l C_q^{(l)} e^{i \phi_q^{(l)}}$ of the $q$-th
Doppler component on the $l$-th delay tap. -/
noncomputable def jakesGain {L Q : ℕ}
    (A : Fin L → ℂ) (psi phi : Fin L → Fin Q → ℝ) (l : Fin L) (q : Fin Q) : ℂ :=
  A l * jakesCoeffC Q psi l q * Complex.exp (Complex.I * (phi l q : ℂ))

/-- Definitional unfolding of `jakesGain`. -/
theorem jakesGain_def {L Q : ℕ}
    (A : Fin L → ℂ) (psi phi : Fin L → Fin Q → ℝ) (l : Fin L) (q : Fin Q) :
    jakesGain A psi phi l q =
      A l * jakesCoeffC Q psi l q * Complex.exp (Complex.I * (phi l q : ℂ)) := by rfl

/-- Normalized Doppler shift $\omega_q^{(l)} = F_r \cos \alpha_q^{(l)}$ of the $q$-th Doppler ray
on the $l$-th multipath tap, where $F_r = f_d T_s$ is the normalized maximum Doppler frequency. -/
noncomputable def jakesDopplerShift {L Q : ℕ}
    (F_r : ℝ) (theta : Fin L → ℝ) (l : Fin L) (q : Fin Q) : ℝ :=
  F_r * Real.cos (jakesAngleAlpha Q theta l q)

/-- Definitional unfolding of `jakesDopplerShift`. -/
theorem jakesDopplerShift_def {L Q : ℕ}
    (F_r : ℝ) (theta : Fin L → ℝ) (l : Fin L) (q : Fin Q) :
    jakesDopplerShift F_r theta l q = F_r * Real.cos (jakesAngleAlpha Q theta l q) := by rfl

/-- For any nonnegative normalized maximum Doppler frequency $F_r \ge 0$, every Jakes Doppler shift
$\omega_q^{(l)} = F_r \cos \alpha_q^{(l)}$ lies in the compact interval $[-F_r, F_r]$. -/
theorem jakesDopplerShift_mem_Icc {L Q : ℕ}
    {F_r : ℝ} (hF : 0 ≤ F_r) (theta : Fin L → ℝ) (l : Fin L) (q : Fin Q) :
    jakesDopplerShift F_r theta l q ∈ Set.Icc (-F_r) F_r := by
  rw [Set.mem_Icc, jakesDopplerShift_def]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (jakesAngleAlpha Q theta l q)) hF
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one (jakesAngleAlpha Q theta l q)) hF
    linarith

/-- Discrete-time Jakes channel response
$$h[l, n] = \sum_{q=0}^{Q-1} g_q^{(l)} \zeta_N^{\omega_q^{(l)} n}$$
at multipath tap $l \in \mathrm{Fin}\,L$ and sampling instant $n \in \mathrm{Fin}\,N$. -/
noncomputable def jakesChannel {N L Q : ℕ}
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ) (l : Fin L) (n : Fin N) : ℂ :=
  ∑ q : Fin Q, g q l * zetaPow N (omega q l * (n : ℝ))

/-- Definitional unfolding of `jakesChannel`. -/
theorem jakesChannel_def {N L Q : ℕ}
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ) (l : Fin L) (n : Fin N) :
    jakesChannel g omega l n =
      ∑ q : Fin Q, g q l * zetaPow N (omega q l * (n : ℝ)) := by rfl

/-- Sampling the continuous-time Jakes channel `jakesContinuous` at $t = n T_s / N$ with normalized
maximum Doppler frequency $F_r = f_d T_s$ and unit scaling $E_0 = 1$ yields the discrete-time
Jakes channel model `jakesChannel`. -/
theorem jakesContinuous_sampled_eq {N L Q : ℕ}
    (f_d T_s : ℝ) (A : Fin L → ℂ) (psi phi : Fin L → Fin Q → ℝ) (theta : Fin L → ℝ)
    (l : Fin L) (n : Fin N) :
    jakesContinuous 1 f_d A psi phi theta l ((n : ℝ) * T_s / (N : ℝ)) =
      jakesChannel
        (fun q l' ↦ jakesGain A psi phi l' q)
        (fun q l' ↦ jakesDopplerShift (f_d * T_s) theta l' q) l n := by
  unfold jakesContinuous jakesChannel jakesGain jakesDopplerShift
  rw [Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [zetaPow_def, mul_assoc (A l * jakesCoeffC Q psi l q), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### Section III.A: Matrix Formulation of Received Signal and LS Estimation Error -/

/-- The $N \times L$ Doppler Vandermonde matrix $\mathbf{\Omega}_q$ associated with the $q$-th
Doppler path, with $(n, l)$-entry $[\mathbf{\Omega}_q]_{n, l} = \zeta_N^{\omega_q^{(l)} n}$. -/
noncomputable def dopplerVandermonde (N : ℕ) {L Q : ℕ}
    (omega : Fin Q → Fin L → ℝ) (q : Fin Q) : Matrix (Fin N) (Fin L) ℂ :=
  fun n l ↦ zetaPow N (omega q l * (n : ℝ))

/-- Definitional unfolding of `dopplerVandermonde`. -/
theorem dopplerVandermonde_def (N : ℕ) {L Q : ℕ}
    (omega : Fin Q → Fin L → ℝ) (q : Fin Q) :
    dopplerVandermonde N omega q =
      fun (n : Fin N) (l : Fin L) ↦ zetaPow N (omega q l * (n : ℝ)) := by rfl

/-- Entrywise evaluation of `dopplerVandermonde`. -/
@[simp, grind =]
theorem dopplerVandermonde_apply (N : ℕ) {L Q : ℕ}
    (omega : Fin Q → Fin L → ℝ) (q : Fin Q) (n : Fin N) (l : Fin L) :
    dopplerVandermonde N omega q n l = zetaPow N (omega q l * (n : ℝ)) := by rfl

/-- Explicit double-sum expansion of the received signal over a Jakes doubly selective channel:
$$y[n] = \sum_{l=0}^{L-1} \sum_{q=0}^{Q-1} g_q^{(l)} \zeta_N^{\omega_q^{(l)} n}
x[\lfloor n - l \rfloor_N] + w[n].$$ -/
theorem receivedSignal_jakesChannel_eq {N L Q : ℕ} [NeZero N]
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ)
    (x w : Fin N → ℂ) (n : Fin N) :
    receivedSignal (jakesChannel (N := N) g omega) x w n =
      (∑ l : Fin L, ∑ q : Fin Q,
        g q l * zetaPow N (omega q l * (n : ℝ)) * x (cyclicIdx N ((n : ℤ) - (l : ℤ)))) +
        w n := by
  rw [receivedSignal_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [jakesChannel_def, Finset.sum_mul]

/-- Matrix-vector representation of the received signal over a Jakes doubly selective channel when
transmitting a pilot sequence $\mathbf{a}$:
$$\mathbf{y} =
\sum_{q=0}^{Q-1} (\mathbf{A}_T \odot \mathbf{\Omega}_q)\mathbf{g}_q + \mathbf{w}.$$ -/
theorem receivedSignal_jakesChannel_eq_matrix {N L Q : ℕ} [NeZero N]
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ)
    (a w : Fin N → ℂ) :
    receivedSignal (jakesChannel (N := N) g omega) a w =
      fun n ↦
        (∑ q : Fin Q,
          (Matrix.hadamard (pilotCyclicMatrix L a)
            (dopplerVandermonde N omega q)).mulVec (g q) n) +
          w n := by
  ext n
  rw [receivedSignal_jakesChannel_eq, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, pilotCyclicMatrix_apply,
    dopplerVandermonde_apply]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Helper lemma distributing `Matrix.mulVec` across a `Finset.sum` of vectors. -/
private theorem mulVec_sum {m n : ℕ} {ι : Type*} (M : Matrix (Fin m) (Fin n) ℂ)
    (s : Finset ι) (v : ι → Fin n → ℂ) :
    M.mulVec (fun j ↦ ∑ i ∈ s, v i j) = ∑ i ∈ s, M.mulVec (v i) := by
  induction s using Finset.cons_induction with
  | empty =>
    ext r
    simp [Matrix.mulVec, dotProduct]
  | cons a s ha ih =>
    have hsplit :
        (fun j : Fin n ↦ ∑ i ∈ Finset.cons a s ha, v i j) =
          v a + (fun j : Fin n ↦ ∑ i ∈ s, v i j) := by
      ext j; simp [Finset.sum_cons]
    rw [hsplit, Matrix.mulVec_add, ih, Finset.sum_cons]

/-- Expansion of the least-squares channel estimate $\hat{\mathbf{h}}$ over a Jakes doubly
selective channel:
$$\hat{\mathbf{h}} = \sum_{q=0}^{Q-1} (\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}
\mathbf{A}_T^\mathrm{H}(\mathbf{A}_T \odot \mathbf{\Omega}_q)\mathbf{g}_q +
(\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}\mathbf{w}.$$ -/
theorem lsEstimator_jakesChannel_eq {N L Q : ℕ} [NeZero N]
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ)
    (a w : Fin N → ℂ) :
    lsEstimator a (receivedSignal (jakesChannel (N := N) g omega) a w) =
      (∑ q : Fin Q,
        ((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
          Matrix.hadamard (pilotCyclicMatrix L a)
            (dopplerVandermonde N omega q)).mulVec (g q)) +
        ((gramMatrix (pilotCyclicMatrix L a))⁻¹ *
          (pilotCyclicMatrix L a).conjTranspose).mulVec w := by
  rw [lsEstimator_def, receivedSignal_jakesChannel_eq_matrix]
  have hsplit :
      (fun n : Fin N ↦
        (∑ q : Fin Q,
          (Matrix.hadamard (pilotCyclicMatrix L a)
            (dopplerVandermonde N omega q)).mulVec (g q) n) +
          w n) =
        (fun n : Fin N ↦
          ∑ q : Fin Q,
            (Matrix.hadamard (pilotCyclicMatrix L a)
              (dopplerVandermonde N omega q)).mulVec (g q) n) +
          w := by rfl
  rw [hsplit, Matrix.mulVec_add, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec_mulVec]

/-- Time-averaged Doppler phase vector $\mathbf{\Gamma}_q \in \mathbb{C}^L$ of the $q$-th Doppler
path, with $l$-th component
$[\mathbf{\Gamma}_q]_l = \frac{1}{N} \sum_{n=0}^{N-1} \zeta_N^{\omega_q^{(l)} n}$. -/
noncomputable def gammaVec (N : ℕ) {L Q : ℕ}
    (omega : Fin Q → Fin L → ℝ) (q : Fin Q) : Fin L → ℂ :=
  fun l ↦ (1 / (N : ℂ)) * ∑ n : Fin N, zetaPow N (omega q l * (n : ℝ))

/-- Definitional unfolding of `gammaVec`. -/
theorem gammaVec_def (N : ℕ) {L Q : ℕ}
    (omega : Fin Q → Fin L → ℝ) (q : Fin Q) :
    gammaVec N omega q =
      fun l : Fin L ↦ (1 / (N : ℂ)) * ∑ n : Fin N, zetaPow N (omega q l * (n : ℝ)) := by rfl

/-- Componentwise evaluation of `gammaVec`. -/
@[simp, grind =]
theorem gammaVec_apply (N : ℕ) {L Q : ℕ}
    (omega : Fin Q → Fin L → ℝ) (q : Fin Q) (l : Fin L) :
    gammaVec N omega q l =
      (1 / (N : ℂ)) * ∑ n : Fin N, zetaPow N (omega q l * (n : ℝ)) := by rfl

/-- The symbol-averaged channel response $\mathbf{h}_{\mathrm{avg}}$ of a Jakes doubly selective
channel decomposes as $\mathbf{h}_{\mathrm{avg}} = \sum_{q=0}^{Q-1}
\mathrm{diag}(\mathbf{\Gamma}_q)\mathbf{g}_q$. -/
theorem avgChannelResponse_jakesChannel_eq {N L Q : ℕ}
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ) :
    avgChannelResponse (jakesChannel (N := N) g omega) =
      ∑ q : Fin Q, (Matrix.diagonal (gammaVec N omega q)).mulVec (g q) := by
  ext l
  rw [avgChannelResponse_apply, Finset.sum_apply]
  simp only [jakesChannel_def]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec_diagonal, gammaVec_apply, ← Finset.mul_sum]
  ring

/-- Exact decomposition of the least-squares estimation error
$\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{avg}}$ over a Jakes doubly selective channel:
$$\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{avg}} =
\sum_{q=0}^{Q-1} \left[(\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}
(\mathbf{A}_T \odot \mathbf{\Omega}_q) - \mathrm{diag}(\mathbf{\Gamma}_q)\right]\mathbf{g}_q +
(\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}\mathbf{w}.$$ -/
theorem lsEstimationError_jakesChannel_eq {N L Q : ℕ} [NeZero N]
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ)
    (a w : Fin N → ℂ) :
    lsEstimator a (receivedSignal (jakesChannel (N := N) g omega) a w) -
      avgChannelResponse (jakesChannel (N := N) g omega) =
      (∑ q : Fin Q,
        (((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
          Matrix.hadamard (pilotCyclicMatrix L a) (dopplerVandermonde N omega q) -
          Matrix.diagonal (gammaVec N omega q)).mulVec (g q))) +
        ((gramMatrix (pilotCyclicMatrix L a))⁻¹ *
          (pilotCyclicMatrix L a).conjTranspose).mulVec w := by
  rw [lsEstimator_jakesChannel_eq, avgChannelResponse_jakesChannel_eq, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.sub_mulVec]

/-- When the pilot sequence satisfies the zero-inter-carrier-interference condition
$(\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}
(\mathbf{A}_T \odot \mathbf{\Omega}_q) - \mathrm{diag}(\mathbf{\Gamma}_q) = \mathbf{0}_L$ for
all $q \in \mathrm{Fin}\,Q$, the least-squares estimation error
$\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{avg}}$ reduces purely to the linearly filtered noise term
$(\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}\mathbf{w}$ (making
$\hat{\mathbf{h}}$ unbiased whenever the noise has zero mean). -/
theorem lsEstimationError_eq_noise_of_unbiased_cond {N L Q : ℕ} [NeZero N]
    (g : Fin Q → Fin L → ℂ) (omega : Fin Q → Fin L → ℝ)
    (a w : Fin N → ℂ)
    (h_unbiased :
      ∀ q : Fin Q,
        (gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
          Matrix.hadamard (pilotCyclicMatrix L a) (dopplerVandermonde N omega q) -
          Matrix.diagonal (gammaVec N omega q) = 0) :
    lsEstimator a (receivedSignal (jakesChannel (N := N) g omega) a w) -
      avgChannelResponse (jakesChannel (N := N) g omega) =
      ((gramMatrix (pilotCyclicMatrix L a))⁻¹ *
        (pilotCyclicMatrix L a).conjTranspose).mulVec w := by
  rw [lsEstimationError_jakesChannel_eq]
  have hsum :
      (∑ q : Fin Q,
        (((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
          Matrix.hadamard (pilotCyclicMatrix L a) (dopplerVandermonde N omega q) -
          Matrix.diagonal (gammaVec N omega q)).mulVec (g q))) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [h_unbiased q, Matrix.zero_mulVec]
  rw [hsum, zero_add]

/-! ### Section III.A: Optimal Pilot Design Criteria ($\mathrm{CR}_1$--$\mathrm{CR}_3$) -/

/-- First pilot design criterion objective
$$\mathrm{CR}_1(\mathbf{a}) = \|\mathbf{A}_T^\mathrm{H}\mathbf{A}_T - N \mathbf{I}_L\|_F^2$$
measuring the deviation of the cyclic pilot Gram matrix from $N \mathbf{I}_L$. -/
noncomputable def criterionCR1 {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) : ℝ :=
  frobNormSq
    ((pilotCyclicMatrix L a).conjTranspose * pilotCyclicMatrix L a -
      (N : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))

/-- Definitional unfolding of `criterionCR1`. -/
theorem criterionCR1_def {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) :
    criterionCR1 L a =
      frobNormSq
        ((pilotCyclicMatrix L a).conjTranspose * pilotCyclicMatrix L a -
          (N : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) := by rfl

/-- The first pilot design criterion $\mathrm{CR}_1(\mathbf{a})$ is always nonnegative. -/
theorem criterionCR1_nonneg {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) :
    0 ≤ criterionCR1 L a :=
  frobNormSq_nonneg _

/-- Single-path $N \times L$ Doppler Vandermonde matrix $\mathbf{\Omega}(\boldsymbol{\omega})$ with
$(n, l)$-entry $\zeta_N^{\omega^{(l)} n}$ for a Doppler frequency tuple
$\boldsymbol{\omega} \in \mathbb{R}^L$. -/
noncomputable def dopplerMatrixSingle (N : ℕ) {L : ℕ}
    (omega_q : Fin L → ℝ) : Matrix (Fin N) (Fin L) ℂ :=
  fun n l ↦ zetaPow N (omega_q l * (n : ℝ))

/-- Definitional unfolding of `dopplerMatrixSingle`. -/
theorem dopplerMatrixSingle_def (N : ℕ) {L : ℕ} (omega_q : Fin L → ℝ) :
    dopplerMatrixSingle N omega_q =
      fun (n : Fin N) (l : Fin L) ↦ zetaPow N (omega_q l * (n : ℝ)) := by rfl

/-- Entrywise evaluation of `dopplerMatrixSingle`. -/
@[simp, grind =]
theorem dopplerMatrixSingle_apply (N : ℕ) {L : ℕ}
    (omega_q : Fin L → ℝ) (n : Fin N) (l : Fin L) :
    dopplerMatrixSingle N omega_q n l = zetaPow N (omega_q l * (n : ℝ)) := by rfl

/-- Single-path time-averaged Doppler vector $\mathbf{\Gamma}(\boldsymbol{\omega}) \in \mathbb{C}^L$
with $l$-th entry $\frac{1}{N}\sum_{n=0}^{N-1} \zeta_N^{\omega^{(l)} n}$. -/
noncomputable def gammaVecSingle (N : ℕ) {L : ℕ} (omega_q : Fin L → ℝ) : Fin L → ℂ :=
  fun l ↦ (1 / (N : ℂ)) * ∑ n : Fin N, zetaPow N (omega_q l * (n : ℝ))

/-- Definitional unfolding of `gammaVecSingle`. -/
theorem gammaVecSingle_def (N : ℕ) {L : ℕ} (omega_q : Fin L → ℝ) :
    gammaVecSingle N omega_q =
      fun l : Fin L ↦ (1 / (N : ℂ)) * ∑ n : Fin N, zetaPow N (omega_q l * (n : ℝ)) := by rfl

/-- Componentwise evaluation of `gammaVecSingle`. -/
@[simp, grind =]
theorem gammaVecSingle_apply (N : ℕ) {L : ℕ} (omega_q : Fin L → ℝ) (l : Fin L) :
    gammaVecSingle N omega_q l =
      (1 / (N : ℂ)) * ∑ n : Fin N, zetaPow N (omega_q l * (n : ℝ)) := by rfl

/-- Second pilot design criterion objective
$$\mathrm{CR}_2(\mathbf{a}; \boldsymbol{\omega}_q) =
\left\|(\mathbf{A}_T^\mathrm{H}\mathbf{A}_T)^{-1}\mathbf{A}_T^\mathrm{H}
(\mathbf{A}_T \odot \mathbf{\Omega}_q) - \mathrm{diag}(\mathbf{\Gamma}_q)\right\|_F^2$$
measuring the inter-carrier-interference distortion matrix for a Doppler frequency vector
$\boldsymbol{\omega}_q \in [-F_r, F_r]^L$. -/
noncomputable def criterionCR2 {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) : ℝ :=
  frobNormSq
    ((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
      Matrix.hadamard (pilotCyclicMatrix L a) (dopplerMatrixSingle N omega_q) -
      Matrix.diagonal (gammaVecSingle N omega_q))

/-- Definitional unfolding of `criterionCR2`. -/
theorem criterionCR2_def {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) :
    criterionCR2 a omega_q =
      frobNormSq
        ((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
          Matrix.hadamard (pilotCyclicMatrix L a) (dopplerMatrixSingle N omega_q) -
          Matrix.diagonal (gammaVecSingle N omega_q)) := by rfl

/-- The second pilot design criterion $\mathrm{CR}_2$ is always nonnegative. -/
theorem criterionCR2_nonneg {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) :
    0 ≤ criterionCR2 a omega_q :=
  frobNormSq_nonneg _

/-- Third pilot design criterion objective
$$\mathrm{CR}_3(\mathbf{a}; Z, F_r) =
\sum_{\substack{\tau = -Z \\ \tau \neq 0}}^Z \int_{-F_r}^{F_r}
|\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\,\mathrm{d}f,$$
which coincides with the integrated sidelobe level $\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a};
Z \times F_r)$ of the oversampled ambiguity function. -/
noncomputable def criterionCR3 {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) : ℝ :=
  islOAF a Z F_r

/-- Definitional unfolding of `criterionCR3` as `islOAF`. -/
theorem criterionCR3_eq_islOAF {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) :
    criterionCR3 a Z F_r = islOAF a Z F_r := by rfl

/-- Explicit sum-of-integrals expansion of `criterionCR3`. -/
theorem criterionCR3_def {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) :
    criterionCR3 a Z F_r =
      ∑ τ ∈ delayZone Z, ∫ f in (-F_r)..F_r, ‖opaaf a τ f‖ ^ 2 := by
  rw [criterionCR3_eq_islOAF, islOAF_def]

/-! ### Appendix I: Relation Between $\mathrm{CR}_1$, $\mathrm{CR}_2$, and $\mathrm{CR}_3$ -/

/-- The $(r, c)$-entry of the cyclic pilot Gram matrix $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T$ equals
the periodic auto-correlation $\phi_{\mathbf{a}}(c - r)$. -/
theorem pilotCyclicMatrix_gram_apply_eq_pacf {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (r c : Fin L) :
    ((pilotCyclicMatrix L a).conjTranspose * pilotCyclicMatrix L a) r c =
      pacf a ((c : ℤ) - (r : ℤ)) := by
  rw [Matrix.mul_apply, pacf_def, pccf_def]
  rw [← (cyclicShiftEquiv N (c : ℤ)).sum_comp
    (fun n : Fin N ↦ (pilotCyclicMatrix L a).conjTranspose r n * pilotCyclicMatrix L a n c)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cyclicShiftEquiv_apply, Matrix.conjTranspose_apply, pilotCyclicMatrix_apply,
    cyclicIdx_coe_sub]
  have h1 : (k : ℤ) + (c : ℤ) - (c : ℤ) = (k : ℤ) := by ring
  have h2 : (k : ℤ) + (c : ℤ) - (r : ℤ) = (k : ℤ) + ((c : ℤ) - (r : ℤ)) := by ring
  rw [h1, h2, cyclicIdx_fin, mul_comm]

/-- The $(r, c)$-entry of the cyclic pilot Gram matrix $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T$ equals
the zero-Doppler oversampled auto-ambiguity value $\widetilde{AF}_{\mathbf{a}}(c - r, 0)$. -/
theorem pilotCyclicMatrix_gram_apply {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (r c : Fin L) :
    ((pilotCyclicMatrix L a).conjTranspose * pilotCyclicMatrix L a) r c =
      opaaf a ((c : ℤ) - (r : ℤ)) 0 := by
  rw [pilotCyclicMatrix_gram_apply_eq_pacf, opaaf_zero_right]

/-- For a unimodular length-$N$ pilot sequence $\mathbf{a}$, the diagonal entries of
$\mathbf{A}_T^\mathrm{H}\mathbf{A}_T$ are all equal to $N$, so the first pilot design criterion
reduces to the sum of off-diagonal zero-Doppler oversampled ambiguity magnitudes:
$$\mathrm{CR}_1(\mathbf{a}) =
\sum_{r=0}^{L-1} \sum_{\substack{c=0 \\ c \neq r}}^{L-1}
|\widetilde{AF}_{\mathbf{a}}(c - r, 0)|^2.$$ -/
theorem IsUnimodular.criterionCR1_eq_sum_opaaf {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) :
    criterionCR1 L a =
      ∑ r : Fin L, ∑ c : Fin L,
        if r = c then 0 else ‖opaaf a ((c : ℤ) - (r : ℤ)) 0‖ ^ 2 := by
  unfold criterionCR1 frobNormSq
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.sub_apply, pilotCyclicMatrix_gram_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs with hrc
  · subst hrc
    rw [sub_self, opaaf_zero_right, pacf_zero_of_isUnimodular ha, smul_eq_mul, mul_one,
      sub_self, norm_zero, sq, mul_zero]
  · rw [smul_eq_mul, mul_zero, sub_zero]

/-- The first pilot design criterion $\mathrm{CR}_1(\mathbf{a})$ vanishes if and only if the cyclic
pilot matrix satisfies the exact orthogonality relation
$\mathbf{A}_T^\mathrm{H}\mathbf{A}_T = N \mathbf{I}_L$. -/
theorem criterionCR1_eq_zero_iff_gram_eq {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) :
    criterionCR1 L a = 0 ↔
      (pilotCyclicMatrix L a).conjTranspose * pilotCyclicMatrix L a =
        (N : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  rw [criterionCR1_def, frobNormSq_eq_zero_iff, sub_eq_zero]

/-- If $\mathrm{CR}_1(\mathbf{a}) = 0$, the cyclic pilot Gram matrix
$\mathbf{A}_T^\mathrm{H}\mathbf{A}_T = N \mathbf{I}_L$ is nonsingular. -/
theorem gramMatrix_det_ne_zero_of_criterionCR1_eq_zero {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (h : criterionCR1 L a = 0) :
    (gramMatrix (pilotCyclicMatrix L a)).det ≠ 0 := by
  have hG : gramMatrix (pilotCyclicMatrix L a) = (N : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) :=
    (criterionCR1_eq_zero_iff_gram_eq a).mp h
  rw [hG, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_ne_zero L (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- For a unimodular length-$N$ sequence $\mathbf{a}$, $\mathrm{CR}_1(\mathbf{a}) = 0$ holds if and
only if $\mathbf{a}$ is a zero correlation zone sequence of width $L - 1$. -/
theorem IsUnimodular.criterionCR1_eq_zero_iff_isZCZ {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) :
    criterionCR1 L a = 0 ↔ IsZCZ a (L - 1) := by
  rw [criterionCR1_eq_sum_opaaf ha, isZCZ_iff_forall_pacf_eq_zero]
  have hinner_nn :
      ∀ r : Fin L, 0 ≤ ∑ c : Fin L, if r = c then 0 else ‖opaaf a ((c : ℤ) - (r : ℤ)) 0‖ ^ 2 :=
    fun r ↦ Finset.sum_nonneg fun c _ ↦ by split_ifs <;> positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hinner_nn r)]
  have hinner_zero :
      ∀ r : Fin L,
        (∑ c : Fin L, if r = c then 0 else ‖opaaf a ((c : ℤ) - (r : ℤ)) 0‖ ^ 2) = 0 ↔
          ∀ c : Fin L, r ≠ c → pacf a ((c : ℤ) - (r : ℤ)) = 0 := by
    intro r
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ by split_ifs <;> positivity)]
    constructor
    · intro hr c hrc
      have hrc' := hr c (Finset.mem_univ c)
      simp only [hrc, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
        norm_eq_zero, opaaf_zero_right] at hrc'
      exact hrc'
    · intro hr c _
      split_ifs with hrc
      · rfl
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
          opaaf_zero_right]
        exact hr c hrc
  simp_rw [Finset.mem_univ, true_implies, hinner_zero]
  constructor
  · intro h τ hτ
    simp only [Finset.mem_Icc] at hτ
    have hLpos : 0 < L := by omega
    let r : Fin L := ⟨0, hLpos⟩
    let c : Fin L := ⟨τ.toNat, by omega⟩
    have hrc : r ≠ c := by
      intro heq
      have h0 : (0 : ℕ) = τ.toNat := congrArg Fin.val heq
      omega
    have hdiff : (c : ℤ) - (r : ℤ) = τ := by
      change (τ.toNat : ℤ) - (0 : ℤ) = τ
      omega
    rw [← hdiff]
    exact h r c hrc
  · intro h r c hrc
    by_cases hlt : (r : ℤ) < (c : ℤ)
    · exact h ((c : ℤ) - (r : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · have hgt : (c : ℤ) < (r : ℤ) := by omega
      have hneg : pacf a ((r : ℤ) - (c : ℤ)) = 0 :=
        h ((r : ℤ) - (c : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hrev : pacf a ((c : ℤ) - (r : ℤ)) = star (pacf a ((r : ℤ) - (c : ℤ))) := by
        have heq : ((c : ℤ) - (r : ℤ)) = -((r : ℤ) - (c : ℤ)) := by ring
        rw [heq, pacf_neg]
      rw [hrev, hneg, star_zero]

/-- The $L \times L$ distortion matrix
$\frac{1}{N} \mathbf{A}_T^\mathrm{H}(\mathbf{A}_T \odot \mathbf{\Omega}_q) -
\mathrm{diag}(\mathbf{\Gamma}_q)$ inside the integrand $\eta_1$. -/
noncomputable def eta1Matrix {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (1 / (N : ℂ)) •
    ((pilotCyclicMatrix L a).conjTranspose *
      Matrix.hadamard (pilotCyclicMatrix L a) (dopplerMatrixSingle N omega_q)) -
    Matrix.diagonal (gammaVecSingle N omega_q)

/-- Definitional unfolding of `eta1Matrix`. -/
theorem eta1Matrix_def {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) :
    eta1Matrix L a omega_q =
      (1 / (N : ℂ)) •
        ((pilotCyclicMatrix L a).conjTranspose *
          Matrix.hadamard (pilotCyclicMatrix L a) (dopplerMatrixSingle N omega_q)) -
        Matrix.diagonal (gammaVecSingle N omega_q) := by rfl

/-- The integrand function
$$\eta_1(\omega_q^{(0)}, \ldots, \omega_q^{(L-1)}) =
\left\|\frac{1}{N} \mathbf{A}_T^\mathrm{H}(\mathbf{A}_T \odot \mathbf{\Omega}_q) -
\mathrm{diag}(\mathbf{\Gamma}_q)\right\|_F^2$$
obtained from $\mathrm{CR}_2$ when $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T = N \mathbf{I}_L$. -/
noncomputable def eta1 {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) : ℝ :=
  frobNormSq (eta1Matrix L a omega_q)

/-- Definitional unfolding of `eta1`. -/
theorem eta1_def {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) :
    eta1 L a omega_q = frobNormSq (eta1Matrix L a omega_q) := by rfl

/-- When the Gram matrix satisfies $\mathbf{A}_T^\mathrm{H}\mathbf{A}_T = N \mathbf{I}_L$, the
second criterion $\mathrm{CR}_2$ coincides with $\eta_1$. -/
theorem criterionCR2_eq_eta1_of_gram_eq {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ)
    (hG : gramMatrix (pilotCyclicMatrix L a) = (N : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) :
    criterionCR2 a omega_q = eta1 L a omega_q := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_eq :
      ((1 / (N : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ)) *
        gramMatrix (pilotCyclicMatrix L a) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, one_div_mul_cancel hN,
      one_smul]
  have hinv :
      (gramMatrix (pilotCyclicMatrix L a))⁻¹ =
        (1 / (N : ℂ)) • (1 : Matrix (Fin L) (Fin L) ℂ) :=
    Matrix.inv_eq_left_inv hinv_eq
  simp [criterionCR2_def, eta1_def, eta1Matrix_def, hinv]

/-- When $\mathrm{CR}_1(\mathbf{a}) = 0$, the second criterion $\mathrm{CR}_2$ reduces directly to
$\eta_1$. -/
theorem criterionCR2_eq_eta1_of_criterionCR1_eq_zero {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (h : criterionCR1 L a = 0) (omega_q : Fin L → ℝ) :
    criterionCR2 a omega_q = eta1 L a omega_q :=
  criterionCR2_eq_eta1_of_gram_eq a omega_q ((criterionCR1_eq_zero_iff_gram_eq a).mp h)

/-- Entrywise expansion of the matrix product $\mathbf{A}_T^\mathrm{H}(\mathbf{A}_T \odot
\mathbf{\Omega}_q)$ inside $\eta_1$:
$$[\mathbf{A}_T^\mathrm{H}(\mathbf{A}_T \odot \mathbf{\Omega}_q)]_{r, c} =
\sum_{k=0}^{N-1} a[\lfloor k - r \rfloor_N]^*\,a[\lfloor k - c \rfloor_N]\,
\zeta_N^{\omega_q^{(c)} k}.$$ -/
theorem eta1_inner_matrix_apply {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) (r c : Fin L) :
    ((pilotCyclicMatrix L a).conjTranspose *
      Matrix.hadamard (pilotCyclicMatrix L a) (dopplerMatrixSingle N omega_q)) r c =
      ∑ k : Fin N,
        star (a (cyclicIdx N ((k : ℤ) - (r : ℤ)))) *
          a (cyclicIdx N ((k : ℤ) - (c : ℤ))) *
          zetaPow N (omega_q c * (k : ℝ)) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, pilotCyclicMatrix_apply, Matrix.hadamard_apply,
    dopplerMatrixSingle_apply, mul_assoc]

/-- Entrywise expansion of `eta1Matrix`:
$$[\text{\texttt{eta1Matrix}}]_{r, c} =
\frac{1}{N} \sum_{k=0}^{N-1} a[\lfloor k - r \rfloor_N]^*\,a[\lfloor k - c \rfloor_N]\,
\zeta_N^{\omega_q^{(c)} k} - [\mathrm{diag}(\mathbf{\Gamma}_q)]_{r, c}.$$ -/
theorem eta1_matrix_apply {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) (r c : Fin L) :
    eta1Matrix L a omega_q r c =
      (1 / (N : ℂ)) *
        (∑ k : Fin N,
          star (a (cyclicIdx N ((k : ℤ) - (r : ℤ)))) *
            a (cyclicIdx N ((k : ℤ) - (c : ℤ))) *
            zetaPow N (omega_q c * (k : ℝ))) -
        Matrix.diagonal (gammaVecSingle N omega_q) r c := by
  rw [eta1Matrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eta1_inner_matrix_apply]

/-- For any unimodular sequence $\mathbf{a}$, every diagonal entry of `eta1Matrix` vanishes
identically because $a[\lfloor k - r \rfloor_N]^* a[\lfloor k - r \rfloor_N] = 1$. -/
theorem IsUnimodular.eta1Matrix_diag_eq_zero {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (omega_q : Fin L → ℝ) (r : Fin L) :
    eta1Matrix L a omega_q r r = 0 := by
  rw [eta1_matrix_apply, Matrix.diagonal_apply_eq, gammaVecSingle_apply]
  have hsum :
      (∑ k : Fin N,
        star (a (cyclicIdx N ((k : ℤ) - (r : ℤ)))) *
          a (cyclicIdx N ((k : ℤ) - (r : ℤ))) *
          zetaPow N (omega_q r * (k : ℝ))) =
        ∑ k : Fin N, zetaPow N (omega_q r * (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ha.star_mul_self _, one_mul]
  rw [hsum, sub_self]

/-- The $L \times L$ O-AF matrix inside $\eta_2$, with $(r, c)$-entry
$\frac{1}{N} \widetilde{AF}_{\mathbf{a}}(r - c, \omega_q^{(c)}) -
[\mathrm{diag}(\mathbf{\Gamma}_q)]_{r, c}$. -/
noncomputable def eta2Matrix {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (1 / (N : ℂ)) •
    (Matrix.of fun r c : Fin L ↦ opaaf a ((r : ℤ) - (c : ℤ)) (omega_q c)) -
    Matrix.diagonal (gammaVecSingle N omega_q)

/-- Definitional unfolding of `eta2Matrix`. -/
theorem eta2Matrix_def {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) :
    eta2Matrix L a omega_q =
      (1 / (N : ℂ)) •
        (Matrix.of fun r c : Fin L ↦ opaaf a ((r : ℤ) - (c : ℤ)) (omega_q c)) -
        Matrix.diagonal (gammaVecSingle N omega_q) := by rfl

/-- Entrywise evaluation of `eta2Matrix`. -/
theorem eta2Matrix_apply {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) (r c : Fin L) :
    eta2Matrix L a omega_q r c =
      (1 / (N : ℂ)) * opaaf a ((r : ℤ) - (c : ℤ)) (omega_q c) -
        Matrix.diagonal (gammaVecSingle N omega_q) r c := by rfl

/-- The O-AF approximation integrand
$$\eta_2(\omega_q^{(0)}, \ldots, \omega_q^{(L-1)}) =
\left\|\frac{1}{N}\left[\widetilde{AF}_{\mathbf{a}}(r - c, \omega_q^{(c)})\right]_{0 \le r, c < L}
- \mathrm{diag}(\mathbf{\Gamma}_q)\right\|_F^2.$$ -/
noncomputable def eta2 {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) : ℝ :=
  frobNormSq (eta2Matrix L a omega_q)

/-- Definitional unfolding of `eta2`. -/
theorem eta2_def {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (omega_q : Fin L → ℝ) :
    eta2 L a omega_q = frobNormSq (eta2Matrix L a omega_q) := by rfl

/-- For any unimodular sequence $\mathbf{a}$, the diagonal entries of `eta2Matrix` vanish
identically because $\widetilde{AF}_{\mathbf{a}}(0, \omega_q^{(r)}) =
\sum_{n=0}^{N-1} \zeta_N^{\omega_q^{(r)} n} = N [\mathbf{\Gamma}_q]_r$. -/
theorem IsUnimodular.eta2Matrix_diag_eq_zero {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (omega_q : Fin L → ℝ) (r : Fin L) :
    eta2Matrix L a omega_q r r = 0 := by
  simp only [eta2Matrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, sub_self,
    ha.opaaf_zero_left_eq_sum, Matrix.diagonal_apply_eq, gammaVecSingle_apply, smul_eq_mul]

/-- The single-frequency $L \times L$ matrix inside $\eta_3(f)$:
$$\frac{1}{N} \left(\left[\widetilde{AF}_{\mathbf{a}}(r - c, f)\right]_{0 \le r, c < L} -
\left(\sum_{n=0}^{N-1} \zeta_N^{f n}\right) \mathbf{I}_L\right).$$ -/
noncomputable def eta3Matrix {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (f : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (1 / (N : ℂ)) •
    ((Matrix.of fun r c : Fin L ↦ opaaf a ((r : ℤ) - (c : ℤ)) f) -
      (∑ n : Fin N, zetaPow N (f * (n : ℝ))) • (1 : Matrix (Fin L) (Fin L) ℂ))

/-- Definitional unfolding of `eta3Matrix`. -/
theorem eta3Matrix_def {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) (f : ℝ) :
    eta3Matrix L a f =
      (1 / (N : ℂ)) •
        ((Matrix.of fun r c : Fin L ↦ opaaf a ((r : ℤ) - (c : ℤ)) f) -
          (∑ n : Fin N, zetaPow N (f * (n : ℝ))) • (1 : Matrix (Fin L) (Fin L) ℂ)) := by rfl

/-- Entrywise evaluation of `eta3Matrix`. -/
theorem eta3Matrix_apply {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (f : ℝ) (r c : Fin L) :
    eta3Matrix L a f r c =
      (1 / (N : ℂ)) *
        (opaaf a ((r : ℤ) - (c : ℤ)) f -
          if r = c then ∑ n : Fin N, zetaPow N (f * (n : ℝ)) else 0) := by
  simp only [eta3Matrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Single-variable O-AF integrand
$$\eta_3(f) = \left\|\frac{1}{N} \left(
\left[\widetilde{AF}_{\mathbf{a}}(r - c, f)\right]_{0 \le r, c < L} -
\left(\sum_{n=0}^{N-1} \zeta_N^{f n}\right) \mathbf{I}_L\right)\right\|_F^2.$$ -/
noncomputable def eta3 {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (f : ℝ) : ℝ :=
  frobNormSq (eta3Matrix L a f)

/-- Definitional unfolding of `eta3`. -/
theorem eta3_def {N : ℕ} [NeZero N] (L : ℕ)
    (a : Fin N → ℂ) (f : ℝ) :
    eta3 L a f = frobNormSq (eta3Matrix L a f) := by rfl

/-- Evaluating `eta2Matrix` on the constant Doppler tuple $\omega_q^{(l)} = f$ yields
`eta3Matrix L a f`. -/
theorem eta2Matrix_const_eq_eta3Matrix {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (f : ℝ) :
    eta2Matrix L a (fun _ ↦ f) = eta3Matrix L a f := by
  ext r c
  simp only [eta2Matrix, eta3Matrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, gammaVecSingle_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Evaluating `eta2` on the constant Doppler tuple $\omega_q^{(l)} = f$ yields `eta3 L a f`. -/
theorem eta2_const_eq_eta3 {N L : ℕ} [NeZero N]
    (a : Fin N → ℂ) (f : ℝ) :
    eta2 L a (fun _ ↦ f) = eta3 L a f := by
  rw [eta2_def, eta3_def, eta2Matrix_const_eq_eta3Matrix]

/-- For any unimodular sequence $\mathbf{a}$, every diagonal entry of `eta3Matrix` vanishes
identically because $\widetilde{AF}_{\mathbf{a}}(0, f) = \sum_{n=0}^{N-1} \zeta_N^{f n}$. -/
theorem IsUnimodular.eta3_diag_eq_zero {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (f : ℝ) (r : Fin L) :
    eta3Matrix L a f r r = 0 := by
  rw [← eta2Matrix_const_eq_eta3Matrix]
  exact ha.eta2Matrix_diag_eq_zero (fun _ ↦ f) r

/-- For any unimodular sequence $\mathbf{a}$ of length $N$, the diagonal of `eta3Matrix` vanishes
and $\eta_3(f)$ reduces to the off-diagonal sum of squared O-AF magnitudes:
$$\eta_3(f) = \frac{1}{N^2} \sum_{r=0}^{L-1} \sum_{\substack{c=0 \\ c \neq r}}^{L-1}
|\widetilde{AF}_{\mathbf{a}}(r - c, f)|^2.$$ -/
theorem IsUnimodular.eta3_eq_offDiag_sum {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (f : ℝ) :
    eta3 L a f =
      (1 / (N : ℝ) ^ 2) *
        ∑ r : Fin L, ∑ c : Fin L,
          if r = c then 0 else ‖opaaf a ((r : ℤ) - (c : ℤ)) f‖ ^ 2 := by
  unfold eta3 frobNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hrc
  · subst hrc
    rw [ha.eta3_diag_eq_zero f r, norm_zero, sq, mul_zero, mul_zero]
  · have hrc_entry :
        eta3Matrix L a f r c = (1 / (N : ℂ)) * opaaf a ((r : ℤ) - (c : ℤ)) f := by
      simp [eta3Matrix, hrc]
    rw [hrc_entry, norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow, div_pow, one_pow]

/-- Sum-integral interchange identity connecting the integrated O-AF sidelobe energy to
$\mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r)$:
$$\int_{-F_r}^{F_r} \frac{1}{N}
\left(\sum_{\substack{\tau = -Z \\ \tau \neq 0}}^Z |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2\right)
\mathrm{d}f =
\frac{1}{N} \mathrm{ISL}_{\widetilde{AF}}(\mathbf{a}; Z \times F_r).$$ -/
theorem integral_sum_opaaf_eq_islOAF {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) (Z : ℕ) (F_r : ℝ) :
    (∫ f in (-F_r)..F_r, (1 / (N : ℝ)) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2) =
      (1 / (N : ℝ)) * islOAF a Z F_r := by
  rw [intervalIntegral.integral_const_mul, islOAF_def]
  congr 1
  exact intervalIntegral.integral_finsetSum fun τ _ ↦
    intervalIntegrable_norm_opaaf_sq a τ (-F_r) F_r

/-! ### Appendix II: DPSS Frame Channel Reconstruction and Transpose Counterexample -/

/-- Discrete prolate spheroidal sequence (DPSS) basis expansion model for the $l$-th multipath tap
across an OFDM frame of $M$ symbols using $B$ DPSS basis vectors $\mathbf{b}_0, \ldots,
\mathbf{b}_{B-1} \in \mathbb{C}^M$, expansion coefficients $\mathbf{g} \in \mathbb{C}^B$, and
reconstruction error $\mathbf{e} \in \mathbb{C}^M$:
$$h_{\mathrm{frame}}^{(l)}[m] = \sum_{k=0}^{B-1} g_k^{(l)} b_k[m] + e^{(l)}[m].$$ -/
def dpssChannelModel {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (g : Fin B → ℂ) (e : Fin M → ℂ) (m : Fin M) : ℂ :=
  (∑ k : Fin B, g k * b k m) + e m

/-- Definitional unfolding of `dpssChannelModel`. -/
theorem dpssChannelModel_def {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (g : Fin B → ℂ) (e : Fin M → ℂ) (m : Fin M) :
    dpssChannelModel b g e m = (∑ k : Fin B, g k * b k m) + e m := by rfl

/-- The $B \times B$ sampled DPSS pilot matrix $\mathbf{B}$ with $(k, j)$-entry
$[\mathbf{B}]_{k, j} = b_k[p_j]$, where row index $k \in \mathrm{Fin}\,B$ indexes the DPSS basis
sequences and column index $j \in \mathrm{Fin}\,B$ indexes the pilot symbol midpoints
$p_0, \ldots, p_{B-1} \in \mathrm{Fin}\,M$. -/
def dpssPilotMatrix {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (p : Fin B → Fin M) : Matrix (Fin B) (Fin B) ℂ :=
  fun k j ↦ b k (p j)

/-- Definitional unfolding of `dpssPilotMatrix`. -/
theorem dpssPilotMatrix_def {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (p : Fin B → Fin M) :
    dpssPilotMatrix b p = fun k j : Fin B ↦ b k (p j) := by rfl

/-- Entrywise evaluation of `dpssPilotMatrix`. -/
@[simp, grind =]
theorem dpssPilotMatrix_apply {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (p : Fin B → Fin M) (k j : Fin B) :
    dpssPilotMatrix b p k j = b k (p j) := by rfl

/-- When the DPSS reconstruction error vanishes at the pilot symbol midpoints ($e[p_j] = 0$ for all
$j \in \mathrm{Fin}\,B$), the vector of pilot midpoint channel responses
$\mathbf{h}_P =
[h_{\mathrm{frame}}^{(l)}[p_0], \ldots, h_{\mathrm{frame}}^{(l)}[p_{B-1}]]^\mathrm{T}$
satisfies $\mathbf{h}_P = \mathbf{B}^\mathrm{T}\mathbf{g}$, where
$[\mathbf{B}]_{k, j} = b_k[p_j]$. -/
theorem dpssChannelModel_at_pilots {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (g : Fin B → ℂ) (e : Fin M → ℂ) (p : Fin B → Fin M)
    (he : ∀ j : Fin B, e (p j) = 0) :
    (fun j : Fin B ↦ dpssChannelModel b g e (p j)) =
      (dpssPilotMatrix b p).transpose.mulVec g := by
  ext j
  simp only [dpssChannelModel_def, he j, add_zero, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, dpssPilotMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm (g k) (b k (p j))

/-- Repaired DPSS coefficient recovery formula: if the reconstruction error vanishes at the pilot
midpoints and $\mathbf{B}$ is nonsingular ($\det \mathbf{B} \neq 0$), then multiplying the pilot
observation vector $\mathbf{h}_P$ by $(\mathbf{B}^\mathrm{T})^{-1}$ recovers the exact DPSS
coefficient vector $\mathbf{g}$. -/
theorem dpss_coeff_recovery_transpose {M B : ℕ}
    (b : Fin B → Fin M → ℂ) (g : Fin B → ℂ) (e : Fin M → ℂ) (p : Fin B → Fin M)
    (he : ∀ j : Fin B, e (p j) = 0)
    (hdet : (dpssPilotMatrix b p).det ≠ 0) :
    ((dpssPilotMatrix b p).transpose)⁻¹.mulVec
        (fun j : Fin B ↦ dpssChannelModel b g e (p j)) = g := by
  have hdetT : ((dpssPilotMatrix b p).transpose).det ≠ 0 := by
    rwa [Matrix.det_transpose]
  rw [dpssChannelModel_at_pilots b g e p he, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT), Matrix.one_mulVec]

/-- Counterexample on $B = 2, M = 2$ showing that inverting the un-transposed sampled DPSS matrix
$\mathbf{B} = [b_k[p_j]]_{k, j}$ fails to recover the DPSS expansion coefficients $\mathbf{g}$ from
the noiseless pilot measurements $h_{\mathrm{frame}}[p_j] = \sum_{k=0}^{B-1} g_k b_k[p_j]$: for the
invertible upper-triangular basis matrix $\mathbf{B} = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$
with inverse $\mathbf{B}^{-1} = \begin{bmatrix} 1 & -1 \\ 0 & 1 \end{bmatrix}$ and coefficient
vector $\mathbf{g} = [1, 0]^\mathrm{T}$, the pilot observation vector is
$\mathbf{h}_P = \mathbf{B}^\mathrm{T}\mathbf{g} = [1, 1]^\mathrm{T}$, so the un-transposed formula
gives $\mathbf{B}^{-1}\mathbf{h}_P = [0, 1]^\mathrm{T} \neq [1, 0]^\mathrm{T} = \mathbf{g}$. -/
theorem erratum_appendix2_dpss_transpose_counterexample :
    ∃ (b : Fin 2 → Fin 2 → ℂ) (p : Fin 2 → Fin 2) (g : Fin 2 → ℂ),
      (dpssPilotMatrix b p).det ≠ 0 ∧
      (fun j : Fin 2 ↦ dpssChannelModel b g 0 (p j)) =
        (dpssPilotMatrix b p).transpose.mulVec g ∧
      ((dpssPilotMatrix b p).transpose)⁻¹.mulVec
          (fun j : Fin 2 ↦ dpssChannelModel b g 0 (p j)) = g ∧
      (dpssPilotMatrix b p)⁻¹.mulVec (fun j : Fin 2 ↦ dpssChannelModel b g 0 (p j)) ≠ g := by
  let b : Fin 2 → Fin 2 → ℂ := fun k m ↦ if (k : ℕ) ≤ (m : ℕ) then 1 else 0
  let p : Fin 2 → Fin 2 := id
  let g : Fin 2 → ℂ := fun k ↦ if (k : ℕ) = 0 then 1 else 0
  let B_inv : Matrix (Fin 2) (Fin 2) ℂ :=
    fun r c ↦ if (r : ℕ) = (c : ℕ) then 1 else if (r : ℕ) = 0 ∧ (c : ℕ) = 1 then -1 else 0
  have hB_inv_mul : B_inv * dpssPilotMatrix b p = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B_inv, dpssPilotMatrix, b, p]
  have hinv : (dpssPilotMatrix b p)⁻¹ = B_inv := Matrix.inv_eq_left_inv hB_inv_mul
  have hdet : (dpssPilotMatrix b p).det ≠ 0 := by
    intro h0
    have hdet_eq : (B_inv * dpssPilotMatrix b p).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hB_inv_mul, Matrix.det_one] at hdet_eq; exact one_ne_zero hdet_eq
  refine ⟨b, p, g, hdet, dpssChannelModel_at_pilots b g 0 p (fun _ ↦ rfl),
    dpss_coeff_recovery_transpose b g 0 p (fun _ ↦ rfl) hdet, ?_⟩
  rw [hinv]; intro h_eq; have h0 := congr_fun h_eq 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dpssChannelModel, Fin.isValue,
    Pi.zero_apply, add_zero, B_inv, b, p, g, id_eq, Fin.val_zero, Fin.val_one] at h0
  norm_num at h0

end Papers.arxiv_2409_17707
