module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Mohammad Shikh-Bahaei,
Zhaohui Yang, Chongwen Huang, Wei Xu, Zhaoyang Zhang, "Joint Semantic Communication and Target
Sensing for 6G Communication System", arXiv:2401.17108 (v1), https://arxiv.org/abs/2401.17108.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# ISSC Signal Model, ULA Steering Vector, Transmit Covariance, and Beampattern

Formalization of the signal model in Section II (`\label{eq1}`–`\label{eq10}`) of
`arXiv:2401.17108v1`:

1. Downlink cellular-user (CU) received signal, target channel vector and
   received signal, uniform linear array (ULA) steering vector,
   steering outer product matrix, and base-station (BS) echo signal.
2. Joint semantic communication and radar transmit waveform, rank-one beamforming
   matrices, transmit covariance matrix, and Bochner-integral derivation of
   $\mathbf{R}_x = \mathbb{E}[\mathbf{x}\mathbf{x}^H]$ under uncorrelated unit-variance signals
   (`\label{eq6}`–`\label{eq9}`).
3. Transmit beampattern $p(\phi) = \mathbf{a}^H(\phi)\mathbf{R}_x\mathbf{a}(\phi)$, its
Frobenius trace-pairing identity, real-valuedness on Hermitian matrices,
   and nonnegativity on positive semidefinite covariance matrices.

## Main declarations

- `Papers.arxiv_2401_17108.cuReceivedSignal`,
  `Papers.arxiv_2401_17108.ulaSteeringVec`,
  `Papers.arxiv_2401_17108.star_ulaSteeringVec_apply`,
  `Papers.arxiv_2401_17108.star_dotProduct_ulaSteeringVec_self`,
  `Papers.arxiv_2401_17108.targetChannelVec`,
  `Papers.arxiv_2401_17108.targetReceivedSignal`,
  `Papers.arxiv_2401_17108.targetReceivedSignal_eq_cuReceivedSignal`.
- `Papers.arxiv_2401_17108.ulaOuterMatrix`,
  `Papers.arxiv_2401_17108.bsEchoSignal`,
  `Papers.arxiv_2401_17108.bsEchoSignal_eq_smul_ulaSteeringVec`,
  `Papers.arxiv_2401_17108.isscTransmitSignal`,
  `Papers.arxiv_2401_17108.beamRankOneMatrix`.
- `Papers.arxiv_2401_17108.transmitCovarianceMatrix`,
  `Papers.arxiv_2401_17108.mul_conjTranspose_add_eq_transmitCovarianceMatrix`,
  `Papers.arxiv_2401_17108.integral_isscTransmitSignal_outer_eq_transmitCovarianceMatrix`.
- `Papers.arxiv_2401_17108.transmitBeampattern`,
  `Papers.arxiv_2401_17108.ofReal_transmitBeampattern_eq_of_isHermitian`,
  `Papers.arxiv_2401_17108.transmitBeampattern_eq_hermTraceInner`,
  `Papers.arxiv_2401_17108.transmitBeampattern_nonneg`.

## Source correspondence

- `\label{eq1}`: `cuReceivedSignal`.
- `\label{eq2}`: `targetChannelVec`, `targetReceivedSignal`,
  `targetReceivedSignal_eq_cuReceivedSignal`.
- `\label{eq3}`: `ulaSteeringVec`, `star_ulaSteeringVec_apply`,
  `star_dotProduct_ulaSteeringVec_self`, `ulaOuterMatrix`.
- `\label{eq4}`: `bsEchoSignal`, `bsEchoSignal_eq_smul_ulaSteeringVec`.
- `\label{eq5}`: `isscTransmitSignal`.
- `\label{eq6}`–`\label{eq9}`: `beamRankOneMatrix`, `transmitCovarianceMatrix`,
  `mul_conjTranspose_add_eq_transmitCovarianceMatrix`,
  `integral_isscTransmitSignal_outer_eq_transmitCovarianceMatrix`.
- `\label{eq10}`: `transmitBeampattern`, `ofReal_transmitBeampattern_eq_of_isHermitian`,
  `transmitBeampattern_eq_hermTraceInner`, `transmitBeampattern_nonneg`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2401_17108

/-! ### Section II: Signal Model and ULA Steering Vector -/

section SignalModel

/-- Received signal $y_k = \mathbf{h}_k^H \mathbf{x} + n_k$ at cellular user $k$ equipped with a
single antenna, given channel vector `h_k : Fin N → ℂ`, BS transmit vector `x : Fin N → ℂ`, and
additive noise `n_k : ℂ`. -/
def cuReceivedSignal {N : ℕ} (h_k x : Fin N → ℂ) (n_k : ℂ) : ℂ := star h_k ⬝ᵥ x + n_k
lemma cuReceivedSignal_def {N : ℕ} (h_k x : Fin N → ℂ) (n_k : ℂ) :
    cuReceivedSignal h_k x n_k = star h_k ⬝ᵥ x + n_k := rfl
@[simp, grind =] lemma cuReceivedSignal_zero_noise {N : ℕ} (h_k x : Fin N → ℂ) :
    cuReceivedSignal h_k x 0 = star h_k ⬝ᵥ x := by simp [cuReceivedSignal_def]
@[simp, grind =] lemma cuReceivedSignal_zero_signal {N : ℕ} (h_k : Fin N → ℂ) (n_k : ℂ) :
    cuReceivedSignal h_k 0 n_k = n_k := by simp [cuReceivedSignal_def]

/-- Uniform linear array (ULA) steering vector $\mathbf{a}(\theta) \in \mathbb{C}^N$ for antenna
count `N`, inter-element spacing `d`, carrier wavelength `lam`, and angle of departure/arrival `θ`,
defined so that its conjugate transpose is
$\mathbf{a}^H(\theta) = [1, e^{j 2\pi \frac{d}{\lambda}\sin\theta}, \dots,
e^{j 2\pi (N-1)\frac{d}{\lambda}\sin\theta}]$. -/
noncomputable def ulaSteeringVec (N : ℕ) (d lam θ : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (-((2 * Real.pi * (n : ℝ) * (d / lam) * Real.sin θ : ℝ) : ℂ) * Complex.I)
lemma ulaSteeringVec_def (N : ℕ) (d lam θ : ℝ) :
    ulaSteeringVec N d lam θ = fun (n : Fin N) ↦
      Complex.exp (-((2 * Real.pi * (n : ℝ) * (d / lam) * Real.sin θ : ℝ) : ℂ) * Complex.I) := rfl
@[simp, grind =] lemma ulaSteeringVec_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    ulaSteeringVec N d lam θ n =
      Complex.exp (-((2 * Real.pi * (n : ℝ) * (d / lam) * Real.sin θ : ℝ) : ℂ) * Complex.I) := rfl

/-- The $n$-th component of the conjugate-transposed ULA steering vector $\mathbf{a}^H(\theta)$ is
$\exp(j 2\pi n \frac{d}{\lambda} \sin\theta)$. -/
theorem star_ulaSteeringVec_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    star (ulaSteeringVec N d lam θ) n =
      Complex.exp (((2 * Real.pi * (n : ℝ) * (d / lam) * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
  simp only [Pi.star_apply, ulaSteeringVec_apply, RCLike.star_def, ← Complex.exp_conj, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]

/-- The reference ($0$-th) antenna component of `ulaSteeringVec` is `1`. -/
theorem ulaSteeringVec_zero (N : ℕ) [NeZero N] (d lam θ : ℝ) :
    ulaSteeringVec N d lam θ 0 = 1 := by simp [ulaSteeringVec_apply]

/-- Every entry of `ulaSteeringVec N d lam θ` lies on the complex unit circle. -/
theorem norm_ulaSteeringVec_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    ‖ulaSteeringVec N d lam θ n‖ = 1 := by
  rw [ulaSteeringVec_apply, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The inner product $\mathbf{a}^H(\theta)\mathbf{a}(\theta)$ of an $N$-element ULA steering
vector with itself equals $N$. -/
@[simp, grind =] theorem star_dotProduct_ulaSteeringVec_self (N : ℕ) (d lam θ : ℝ) :
    star (ulaSteeringVec N d lam θ) ⬝ᵥ ulaSteeringVec N d lam θ = (N : ℂ) := by
  have hterm (n : Fin N) :
      star (ulaSteeringVec N d lam θ n) * ulaSteeringVec N d lam θ n = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_ulaSteeringVec_apply, one_pow, Complex.ofReal_one]
  simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Effective target downlink channel vector $\mathbf{h}_l = \alpha_l^* \mathbf{a}(\theta_l)$ for a
point-like target at direction `θ_l` with complex path-loss coefficient `α_l`, so that
$\mathbf{h}_l^H = \alpha_l \mathbf{a}^H(\theta_l)$. -/
noncomputable def targetChannelVec (N : ℕ) (d lam θ_l : ℝ) (α_l : ℂ) : Fin N → ℂ :=
  star α_l • ulaSteeringVec N d lam θ_l
lemma targetChannelVec_def (N : ℕ) (d lam θ_l : ℝ) (α_l : ℂ) :
    targetChannelVec N d lam θ_l α_l = star α_l • ulaSteeringVec N d lam θ_l := rfl
@[simp, grind =] lemma targetChannelVec_apply (N : ℕ) (d lam θ_l : ℝ) (α_l : ℂ) (n : Fin N) :
    targetChannelVec N d lam θ_l α_l n = star α_l * ulaSteeringVec N d lam θ_l n := rfl

/-- Received signal $y_l = \alpha_l \mathbf{a}^H(\theta_l)\mathbf{x} + n_l$ at the $l$-th target
in direction `θ_l` with path-loss coefficient `α_l`, transmit vector `x`, and sensing noise
`n_l`. -/
noncomputable def targetReceivedSignal (N : ℕ) (d lam θ_l : ℝ) (α_l : ℂ)
    (x : Fin N → ℂ) (n_l : ℂ) : ℂ :=
  α_l * (star (ulaSteeringVec N d lam θ_l) ⬝ᵥ x) + n_l
lemma targetReceivedSignal_def (N : ℕ) (d lam θ_l : ℝ) (α_l : ℂ) (x : Fin N → ℂ) (n_l : ℂ) :
    targetReceivedSignal N d lam θ_l α_l x n_l =
      α_l * (star (ulaSteeringVec N d lam θ_l) ⬝ᵥ x) + n_l := rfl

/-- Target received-signal identity
$\alpha_l \mathbf{a}^H(\theta_l)\mathbf{x} + n_l = \mathbf{h}_l^H \mathbf{x} + n_l$ for
$\mathbf{h}_l = \alpha_l^* \mathbf{a}(\theta_l)$. -/
theorem targetReceivedSignal_eq_cuReceivedSignal (N : ℕ) (d lam θ_l : ℝ) (α_l : ℂ)
    (x : Fin N → ℂ) (n_l : ℂ) :
    targetReceivedSignal N d lam θ_l α_l x n_l =
      cuReceivedSignal (targetChannelVec N d lam θ_l α_l) x n_l := by
  simp [targetReceivedSignal_def, cuReceivedSignal_def, targetChannelVec_def, smul_dotProduct]

/-- Rank-one steering outer product matrix
$\mathbf{A}(\theta) = \mathbf{a}(\theta)\mathbf{a}^H(\theta)$ associated with the ULA steering
vector `ulaSteeringVec N d lam θ`. -/
noncomputable def ulaOuterMatrix (N : ℕ) (d lam θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec (ulaSteeringVec N d lam θ) (star (ulaSteeringVec N d lam θ))
lemma ulaOuterMatrix_def (N : ℕ) (d lam θ : ℝ) :
    ulaOuterMatrix N d lam θ =
      Matrix.vecMulVec (ulaSteeringVec N d lam θ) (star (ulaSteeringVec N d lam θ)) := rfl
@[simp, grind =] lemma ulaOuterMatrix_apply (N : ℕ) (d lam θ : ℝ) (i j : Fin N) :
    ulaOuterMatrix N d lam θ i j =
      ulaSteeringVec N d lam θ i * star (ulaSteeringVec N d lam θ j) := rfl

/-- The steering outer product matrix $\mathbf{a}(\theta)\mathbf{a}^H(\theta)$ is Hermitian. -/
theorem isHermitian_ulaOuterMatrix (N : ℕ) (d lam θ : ℝ) :
    (ulaOuterMatrix N d lam θ).IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star (ulaSteeringVec N d lam θ)).isHermitian

/-- The steering outer product matrix $\mathbf{a}(\theta)\mathbf{a}^H(\theta)$ is positive
semidefinite. -/
theorem posSemidef_ulaOuterMatrix (N : ℕ) (d lam θ : ℝ) :
    (ulaOuterMatrix N d lam θ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (ulaSteeringVec N d lam θ)

/-- The trace of $\mathbf{a}(\theta)\mathbf{a}^H(\theta)$ equals the antenna count $N$. -/
@[simp, grind =] theorem trace_ulaOuterMatrix (N : ℕ) (d lam θ : ℝ) :
    (ulaOuterMatrix N d lam θ).trace = (N : ℂ) := by
  have h := star_dotProduct_ulaSteeringVec_self N d lam θ
  simp only [dotProduct, Pi.star_apply] at h
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, ulaOuterMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Base-station echo signal
$\hat{\mathbf{y}}_l = \beta_l \mathbf{a}(\theta_l)\mathbf{a}^H(\theta_l)\mathbf{x} + \mathbf{n}_l$
reflected from the $l$-th target with round-trip path-loss coefficient `β_l` and receiver noise
vector `n_l`. -/
noncomputable def bsEchoSignal (N : ℕ) (d lam θ_l : ℝ) (β_l : ℂ)
    (x n_l : Fin N → ℂ) : Fin N → ℂ :=
  β_l • (ulaOuterMatrix N d lam θ_l).mulVec x + n_l
lemma bsEchoSignal_def (N : ℕ) (d lam θ_l : ℝ) (β_l : ℂ) (x n_l : Fin N → ℂ) :
    bsEchoSignal N d lam θ_l β_l x n_l =
      β_l • (ulaOuterMatrix N d lam θ_l).mulVec x + n_l := rfl

/-- The BS echo signal factors along the steering vector as
$\hat{\mathbf{y}}_l = (\beta_l \mathbf{a}^H(\theta_l)\mathbf{x})\mathbf{a}(\theta_l) +
\mathbf{n}_l$. -/
theorem bsEchoSignal_eq_smul_ulaSteeringVec (N : ℕ) (d lam θ_l : ℝ) (β_l : ℂ)
    (x n_l : Fin N → ℂ) :
    bsEchoSignal N d lam θ_l β_l x n_l =
      (β_l * (star (ulaSteeringVec N d lam θ_l) ⬝ᵥ x)) • ulaSteeringVec N d lam θ_l + n_l := by
  ext i
  simp only [bsEchoSignal_def, ulaOuterMatrix_def, Pi.add_apply, Pi.smul_apply, Matrix.mulVec,
    dotProduct, Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Joint ISSC transmit waveform $\mathbf{x} = \mathbf{W}\mathbf{c} + \mathbf{R}\mathbf{z}$
combining precoded semantic message vector `c : Fin K → ℂ` under communication precoder
`W : Matrix (Fin N) (Fin K) ℂ` and radar probing waveform `z : Fin L → ℂ` under radar beamformer
`R : Matrix (Fin N) (Fin L) ℂ`. -/
def isscTransmitSignal {N K L : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) (c : Fin K → ℂ)
    (R : Matrix (Fin N) (Fin L) ℂ) (z : Fin L → ℂ) : Fin N → ℂ :=
  W.mulVec c + R.mulVec z
lemma isscTransmitSignal_def {N K L : ℕ} (W : Matrix (Fin N) (Fin K) ℂ) (c : Fin K → ℂ)
    (R : Matrix (Fin N) (Fin L) ℂ) (z : Fin L → ℂ) :
    isscTransmitSignal W c R z = W.mulVec c + R.mulVec z := rfl
@[simp, grind =] lemma isscTransmitSignal_zero_sensing {N K L : ℕ}
    (W : Matrix (Fin N) (Fin K) ℂ) (c : Fin K → ℂ) (R : Matrix (Fin N) (Fin L) ℂ) :
    isscTransmitSignal W c R 0 = W.mulVec c := by simp [isscTransmitSignal_def]
@[simp, grind =] lemma isscTransmitSignal_zero_comm {N K L : ℕ}
    (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ) (z : Fin L → ℂ) :
    isscTransmitSignal W 0 R z = R.mulVec z := by simp [isscTransmitSignal_def]

/-- Rank-one beamforming matrix $\mathbf{W}_k = \mathbf{w}_k \mathbf{w}_k^H$ (or
$\mathbf{R}_l = \mathbf{r}_l \mathbf{r}_l^H$) formed from a beamforming column vector
`w : Fin N → ℂ`. -/
def beamRankOneMatrix {N : ℕ} (w : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec w (star w)
lemma beamRankOneMatrix_def {N : ℕ} (w : Fin N → ℂ) :
    beamRankOneMatrix w = Matrix.vecMulVec w (star w) := rfl
@[simp, grind =] lemma beamRankOneMatrix_apply {N : ℕ} (w : Fin N → ℂ) (i j : Fin N) :
    beamRankOneMatrix w i j = w i * star (w j) := rfl
@[simp, grind =] lemma beamRankOneMatrix_zero {N : ℕ} :
    beamRankOneMatrix (0 : Fin N → ℂ) = 0 := by ext i j; simp

/-- Every rank-one beamforming matrix $\mathbf{w}\mathbf{w}^H$ is Hermitian. -/
theorem isHermitian_beamRankOneMatrix {N : ℕ} (w : Fin N → ℂ) :
    (beamRankOneMatrix w).IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star w).isHermitian

/-- Every rank-one beamforming matrix $\mathbf{w}\mathbf{w}^H$ is positive semidefinite. -/
theorem posSemidef_beamRankOneMatrix {N : ℕ} (w : Fin N → ℂ) :
    (beamRankOneMatrix w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w

/-- The real trace of $\mathbf{w}\mathbf{w}^H$ is the sum of squared moduli
$\sum_{n=1}^N |w_n|^2$. -/
theorem trace_beamRankOneMatrix {N : ℕ} (w : Fin N → ℂ) :
    (beamRankOneMatrix w).trace.re = ∑ n : Fin N, Complex.normSq (w n) := by
  simp only [Matrix.trace, Matrix.diag_apply, beamRankOneMatrix_apply, RCLike.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

/-- Transmit waveform covariance matrix
$\mathbf{R}_x = \sum_{k=1}^K \mathbf{W}_k + \sum_{l=1}^L \mathbf{R}_l$ built from communication
beamforming matrices `W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ` and radar beamforming matrices
`R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ`. -/
def transmitCovarianceMatrix {N K L : ℕ}
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k, W_mat k + ∑ l, R_mat l
lemma transmitCovarianceMatrix_def {N K L : ℕ}
    (W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    transmitCovarianceMatrix W_mat R_mat = ∑ k, W_mat k + ∑ l, R_mat l := rfl
@[simp, grind =] lemma transmitCovarianceMatrix_zero {N K L : ℕ} :
    transmitCovarianceMatrix (0 : Fin K → Matrix (Fin N) (Fin N) ℂ)
      (0 : Fin L → Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [transmitCovarianceMatrix_def]

/-- If all communication and radar beamforming matrices are Hermitian, then
`transmitCovarianceMatrix W_mat R_mat` is Hermitian. -/
theorem isHermitian_transmitCovarianceMatrix {N K L : ℕ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W_mat k).IsHermitian) (hR : ∀ l, (R_mat l).IsHermitian) :
    (transmitCovarianceMatrix W_mat R_mat).IsHermitian := by
  rw [transmitCovarianceMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ hW k)
    (Finset.sum_congr rfl fun l _ ↦ hR l)

/-- If all communication and radar beamforming matrices are positive semidefinite, then
`transmitCovarianceMatrix W_mat R_mat` is positive semidefinite. -/
theorem posSemidef_transmitCovarianceMatrix {N K L : ℕ}
    {W_mat : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {R_mat : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hW : ∀ k, (W_mat k).PosSemidef) (hR : ∀ l, (R_mat l).PosSemidef) :
    (transmitCovarianceMatrix W_mat R_mat).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hW k).add
    (Matrix.posSemidef_sum Finset.univ fun l _ ↦ hR l)

/-- Columnwise rank-one decomposition $\mathbf{W}\mathbf{W}^H + \mathbf{R}\mathbf{R}^H =
\sum_{k=1}^K \mathbf{w}_k \mathbf{w}_k^H + \sum_{l=1}^L \mathbf{r}_l \mathbf{r}_l^H$. -/
theorem mul_conjTranspose_add_eq_transmitCovarianceMatrix {N K L : ℕ}
    (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ) :
    W * Wᴴ + R * Rᴴ =
      transmitCovarianceMatrix (fun k ↦ beamRankOneMatrix (fun n ↦ W n k))
        (fun l ↦ beamRankOneMatrix (fun n ↦ R n l)) := by
  ext i j
  simp [transmitCovarianceMatrix_def, beamRankOneMatrix_def, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

private lemma mulVec_mul_star_mulVec_eq_sum {N M₁ M₂ : ℕ}
    (A : Matrix (Fin N) (Fin M₁) ℂ) (B : Matrix (Fin N) (Fin M₂) ℂ)
    (u : Fin M₁ → ℂ) (v : Fin M₂ → ℂ) (i j : Fin N) :
    A.mulVec u i * star (B.mulVec v j) =
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (A i m₁ * star (B j m₂)) * (u m₁ * star (v m₂)) := by
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m₂ _ ↦ by ring

private lemma integrable_mulVec_mul_star_mulVec {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N M₁ M₂ : ℕ}
    (A : Matrix (Fin N) (Fin M₁) ℂ) (B : Matrix (Fin N) (Fin M₂) ℂ)
    (u : Ω → Fin M₁ → ℂ) (v : Ω → Fin M₂ → ℂ)
    (hInt : ∀ m₁ m₂, MeasureTheory.Integrable (fun ω ↦ u ω m₁ * star (v ω m₂)) μ)
    (i j : Fin N) :
    MeasureTheory.Integrable (fun ω ↦ A.mulVec (u ω) i * star (B.mulVec (v ω) j)) μ := by
  simp_rw [mulVec_mul_star_mulVec_eq_sum]
  exact MeasureTheory.integrable_finsetSum _ fun m₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun m₂ _ ↦ (hInt m₁ m₂).const_mul _

private lemma integral_mulVec_mul_star_mulVec {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N M₁ M₂ : ℕ}
    (A : Matrix (Fin N) (Fin M₁) ℂ) (B : Matrix (Fin N) (Fin M₂) ℂ)
    (u : Ω → Fin M₁ → ℂ) (v : Ω → Fin M₂ → ℂ)
    (hInt : ∀ m₁ m₂, MeasureTheory.Integrable (fun ω ↦ u ω m₁ * star (v ω m₂)) μ)
    (i j : Fin N) :
    ∫ ω, A.mulVec (u ω) i * star (B.mulVec (v ω) j) ∂μ =
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (A i m₁ * star (B j m₂)) * ∫ ω, u ω m₁ * star (v ω m₂) ∂μ := by
  simp_rw [mulVec_mul_star_mulVec_eq_sum]
  rw [MeasureTheory.integral_finsetSum _ fun m₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun m₂ _ ↦ (hInt m₁ m₂).const_mul _]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun m₂ _ ↦ (hInt m₁ m₂).const_mul _]
  exact Finset.sum_congr rfl fun m₂ _ ↦ MeasureTheory.integral_const_mul _ _

/-- **Transmit Covariance Identity (`\label{eq6}`–`\label{eq9}`)**:
Under uncorrelated communication and sensing processes ($\mathbb{E}[\mathbf{c}\mathbf{z}^H] = 0$)
with unit-variance uncorrelated entries ($\mathbb{E}[\mathbf{c}\mathbf{c}^H] = \mathbf{I}_K$ and
$\mathbb{E}[\mathbf{z}\mathbf{z}^H] = \mathbf{I}_L$), the expected outer product
$\mathbb{E}[\mathbf{x}\mathbf{x}^H]$ of $\mathbf{x} = \mathbf{W}\mathbf{c} + \mathbf{R}\mathbf{z}$
equals $\sum_{k=1}^K \mathbf{w}_k \mathbf{w}_k^H + \sum_{l=1}^L \mathbf{r}_l \mathbf{r}_l^H$. -/
theorem integral_isscTransmitSignal_outer_eq_transmitCovarianceMatrix
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {N K L : ℕ}
    (W : Matrix (Fin N) (Fin K) ℂ) (R : Matrix (Fin N) (Fin L) ℂ)
    (c : Ω → Fin K → ℂ) (z : Ω → Fin L → ℂ)
    (hInt_cc : ∀ k k', MeasureTheory.Integrable (fun ω ↦ c ω k * star (c ω k')) μ)
    (hInt_cz : ∀ k l, MeasureTheory.Integrable (fun ω ↦ c ω k * star (z ω l)) μ)
    (hInt_zz : ∀ l l', MeasureTheory.Integrable (fun ω ↦ z ω l * star (z ω l')) μ)
    (hc_z : ∀ k l, ∫ ω, c ω k * star (z ω l) ∂μ = 0)
    (hc_c : ∀ k k', ∫ ω, c ω k * star (c ω k') ∂μ = if k = k' then 1 else 0)
    (hz_z : ∀ l l', ∫ ω, z ω l * star (z ω l') ∂μ = if l = l' then 1 else 0)
    (i j : Fin N) :
    ∫ ω, Matrix.vecMulVec (isscTransmitSignal W (c ω) R (z ω))
        (star (isscTransmitSignal W (c ω) R (z ω))) i j ∂μ =
      transmitCovarianceMatrix (fun k ↦ beamRankOneMatrix (fun n ↦ W n k))
        (fun l ↦ beamRankOneMatrix (fun n ↦ R n l)) i j := by
  have hInt_zc : ∀ l k, MeasureTheory.Integrable (fun ω ↦ z ω l * star (c ω k)) μ := fun l k ↦ by
    have hfun :
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ fun ω ↦ c ω k * star (z ω l)) =
          fun ω ↦ z ω l * star (c ω k) := by
      ext ω; simp [mul_comm]
    exact hfun ▸ (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hInt_cz k l)
  have hz_c : ∀ l k, ∫ ω, z ω l * star (c ω k) ∂μ = 0 := fun l k ↦ by
    have h1 : (fun ω ↦ z ω l * star (c ω k)) = fun ω ↦ conj (c ω k * star (z ω l)) := by
      ext ω; simp [mul_comm]
    rw [h1, integral_conj, hc_z, map_zero]
  have hint_cc := integrable_mulVec_mul_star_mulVec μ W W c c hInt_cc i j
  have hint_cz := integrable_mulVec_mul_star_mulVec μ W R c z hInt_cz i j
  have hint_zc := integrable_mulVec_mul_star_mulVec μ R W z c hInt_zc i j
  have hint_zz := integrable_mulVec_mul_star_mulVec μ R R z z hInt_zz i j
  have hint_left : MeasureTheory.Integrable
      (fun ω ↦ W.mulVec (c ω) i * star (W.mulVec (c ω) j) +
        W.mulVec (c ω) i * star (R.mulVec (z ω) j)) μ := hint_cc.add hint_cz
  have hint_right : MeasureTheory.Integrable
      (fun ω ↦ R.mulVec (z ω) i * star (W.mulVec (c ω) j) +
        R.mulVec (z ω) i * star (R.mulVec (z ω) j)) μ := hint_zc.add hint_zz
  have hsplit (ω : Ω) :
      Matrix.vecMulVec (isscTransmitSignal W (c ω) R (z ω))
        (star (isscTransmitSignal W (c ω) R (z ω))) i j =
      (W.mulVec (c ω) i * star (W.mulVec (c ω) j) +
          W.mulVec (c ω) i * star (R.mulVec (z ω) j)) +
        (R.mulVec (z ω) i * star (W.mulVec (c ω) j) +
          R.mulVec (z ω) i * star (R.mulVec (z ω) j)) := by
    simp only [Matrix.vecMulVec_apply, isscTransmitSignal_def, Pi.add_apply, Pi.star_apply,
      star_add]
    ring
  simp_rw [hsplit]
  rw [MeasureTheory.integral_add hint_left hint_right,
    MeasureTheory.integral_add hint_cc hint_cz,
    MeasureTheory.integral_add hint_zc hint_zz,
    integral_mulVec_mul_star_mulVec μ W W c c hInt_cc i j,
    integral_mulVec_mul_star_mulVec μ W R c z hInt_cz i j,
    integral_mulVec_mul_star_mulVec μ R W z c hInt_zc i j,
    integral_mulVec_mul_star_mulVec μ R R z z hInt_zz i j]
  simp_rw [hc_c, hc_z, hz_c, hz_z]
  simp [transmitCovarianceMatrix_def, beamRankOneMatrix_def, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

/-- Transmit beampattern $p(\phi) = \mathrm{Re}(\mathbf{a}^H(\phi)\mathbf{R}_x\mathbf{a}(\phi))$
in direction `ϕ` for transmit covariance matrix `R_x`. -/
noncomputable def transmitBeampattern {N : ℕ} (d lam : ℝ)
    (R_x : Matrix (Fin N) (Fin N) ℂ) (ϕ : ℝ) : ℝ :=
  (star (ulaSteeringVec N d lam ϕ) ⬝ᵥ R_x.mulVec (ulaSteeringVec N d lam ϕ)).re
lemma transmitBeampattern_def {N : ℕ} (d lam : ℝ)
    (R_x : Matrix (Fin N) (Fin N) ℂ) (ϕ : ℝ) :
    transmitBeampattern d lam R_x ϕ =
      (star (ulaSteeringVec N d lam ϕ) ⬝ᵥ R_x.mulVec (ulaSteeringVec N d lam ϕ)).re := rfl

/-- When `R_x` is Hermitian, the quadratic form $\mathbf{a}^H(\phi)\mathbf{R}_x\mathbf{a}(\phi)$
is purely real and coincides with the real-valued `transmitBeampattern`. -/
theorem ofReal_transmitBeampattern_eq_of_isHermitian {N : ℕ} (d lam : ℝ)
    {R_x : Matrix (Fin N) (Fin N) ℂ} (hR : R_x.IsHermitian) (ϕ : ℝ) :
    (transmitBeampattern d lam R_x ϕ : ℂ) =
      star (ulaSteeringVec N d lam ϕ) ⬝ᵥ R_x.mulVec (ulaSteeringVec N d lam ϕ) := by
  rw [transmitBeampattern_def]
  have hstar :
      star (star (ulaSteeringVec N d lam ϕ) ⬝ᵥ R_x.mulVec (ulaSteeringVec N d lam ϕ)) =
        star (ulaSteeringVec N d lam ϕ) ⬝ᵥ R_x.mulVec (ulaSteeringVec N d lam ϕ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (R_x j i) = R_x i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hR i) j
    rw [hij]
    ring
  exact Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hstar)

/-- The transmit beampattern equals the Frobenius trace pairing
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{a}(\phi)\mathbf{a}^H(\phi)\mathbf{R}_x)$. -/
theorem transmitBeampattern_eq_hermTraceInner {N : ℕ} (d lam : ℝ)
    (R_x : Matrix (Fin N) (Fin N) ℂ) (ϕ : ℝ) :
    transmitBeampattern d lam R_x ϕ =
      Matrix.hermTraceInner (ulaOuterMatrix N d lam ϕ) R_x := by
  rw [transmitBeampattern_def, Matrix.hermTraceInner_def, ulaOuterMatrix_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any positive semidefinite covariance matrix `R_x`, the transmit beampattern is nonnegative
at every angle `ϕ`. -/
theorem transmitBeampattern_nonneg {N : ℕ} (d lam : ℝ)
    {R_x : Matrix (Fin N) (Fin N) ℂ} (hR : R_x.PosSemidef) (ϕ : ℝ) :
    0 ≤ transmitBeampattern d lam R_x ϕ := by
  rw [transmitBeampattern_eq_hermTraceInner]
  exact (posSemidef_ulaOuterMatrix N d lam ϕ).hermTraceInner_nonneg hR

@[simp, grind =] lemma transmitBeampattern_add {N : ℕ} (d lam : ℝ)
    (R₁ R₂ : Matrix (Fin N) (Fin N) ℂ) (ϕ : ℝ) :
    transmitBeampattern d lam (R₁ + R₂) ϕ =
      transmitBeampattern d lam R₁ ϕ + transmitBeampattern d lam R₂ ϕ := by
  simp [transmitBeampattern_eq_hermTraceInner]
@[simp, grind =] lemma transmitBeampattern_smul {N : ℕ} (d lam : ℝ) (r : ℝ)
    (R_x : Matrix (Fin N) (Fin N) ℂ) (ϕ : ℝ) :
    transmitBeampattern d lam (r • R_x) ϕ = r * transmitBeampattern d lam R_x ϕ := by
  simp [transmitBeampattern_eq_hermTraceInner]

end SignalModel

end Papers.arxiv_2401_17108
