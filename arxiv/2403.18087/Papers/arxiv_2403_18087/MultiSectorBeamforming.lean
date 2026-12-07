module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Yumeng Zhang, Bruno
   Clerckx, "Channel Estimation and Beamforming for Beyond Diagonal Reconfigurable Intelligent
   Surfaces", arXiv:2403.18087 (v2), https://arxiv.org/abs/2403.18087v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_18087.MimoBeamforming
public import Papers.arxiv_2403_18087.OrthogonalTrainingDesign

/-!
# Hybrid and Multi-Sector BD-RIS Aided MU-MISO Beamforming

Formalizes Section IV-B (system model, FP surrogate, `V10.tex:665` scaling counterexample, and
Step-S5 BD-RIS quadratic/Stiefel reformulation) of Li, Shen, Zhang, and Clerckx
(`arXiv:2403.18087v2`): the multi-sector MU-MISO signal/SINR model (`multiSectorReceivedSignal`,
`userSinr`), sum spectral efficiency (`multiSectorSpectralEfficiency`), the fractional-programming /
WMMSE surrogate (`fpSurrogate` and literal `rawPaperFpSurrogate`), closed-form optimality
(`fpSurrogate_le_optimal_tau`, `fpSurrogate_le_optimal_iota_tau`,
`fpSurrogate_at_optimal_eq_sumRate`), the `V10.tex:665` counterexample
(`erratum_fpSurrogate_scaling_counterexample`), and the Step-S5 BD-RIS quadratic reformulation,
single-tile Stiefel decomposition, and ascent (`fpSurrogate_risTerm_eq_quadForm`,
`multiSectorRisObj_eq_singleTileObjective`, `isMultiSectorUnitary_update`,
`multiSectorSingleTileUpdate_monotone`, `multiSectorStiefel_iff_sum_unitary`). Step-S4 precoder
KKT optimality and Steps S1–S6 four-block ascent are formalized in `MultiSectorAlgorithm`.

## Source correspondence
* `V10.tex` (`sec:beamforming`, Section IV-B, Eqs. `(31)`–`(34)`,
  inline surrogate at line 665).

## Formalization Notes
* The inline expression at `V10.tex:665` (between Eqs. `(32)` and `(33)`) mixes
  $\log_2(1 + \iota_k)$ with an unscaled $\ln$-based bracket missing $1/\ln 2$ for base-2
  stationarity at $\iota_k^\star = \gamma_k$; both `rawPaperFpSurrogate` and the normalized
  `fpSurrogate` are provided, together with the explicit counterexample
  `Papers.arxiv_2403_18087.erratum_fpSurrogate_scaling_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18087

open scoped Matrix ComplexOrder

section MultiSectorSystemModel

variable {L K N Mbar G₂ : Type*}

/-- Sector-wise stacked tile pattern
$\tilde{\bm{\theta}}_l = [\mathrm{vec}^T(\mathbf{\Theta}_{l,1}^T), \ldots,
\mathrm{vec}^T(\mathbf{\Theta}_{l,G_2}^T)]^T$ for sector $l \in \mathcal{L}$. -/
def sectorThetaVec (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (l : L) : (Mbar × Mbar) × G₂ → ℂ :=
  stackedTileThetaVec (Θ l)

theorem sectorThetaVec_def (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (l : L) :
    sectorThetaVec Θ l = stackedTileThetaVec (Θ l) := by
  rfl

@[simp]
theorem sectorThetaVec_apply (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (l : L) (ab : Mbar × Mbar)
    (i : G₂) : sectorThetaVec Θ l (ab, i) = Θ l i ab.1 ab.2 := by
  simp [sectorThetaVec_def, stackedTileThetaVec_apply, tileThetaVec_apply]

/-- Horizontally concatenated user tile channel matrix
$\tilde{\mathbf{Q}}_k = [\widehat{\mathbf{Q}}_{k,1}, \ldots, \widehat{\mathbf{Q}}_{k,G_2}]$
for user $k \in \mathcal{K}$ (with $1 \times N$ rows collapsed to `N`). -/
def userStackedChannel (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (k : K) :
    Matrix N ((Mbar × Mbar) × G₂) ℂ :=
  Matrix.of fun n x ↦ Qhat k x.2 n x.1

theorem userStackedChannel_def (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (k : K) :
    userStackedChannel Qhat k = Matrix.of fun n x ↦ Qhat k x.2 n x.1 := by
  rfl

@[simp]
theorem userStackedChannel_apply (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (k : K)
    (n : N) (ab : Mbar × Mbar) (i : G₂) : userStackedChannel Qhat k n (ab, i) = Qhat k i n ab := by
  rfl

/-- Effective scalar channel coefficient
$h_{l,k}^{\mathrm{eff}} = \tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T \mathbf{p}_{k'}$
from BS precoder $\mathbf{p}_{k'}$ through sector $l$ to user $k$. -/
def effectiveUserChannel [Fintype N] [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (l : L) (k : K) (p_k' : N → ℂ) : ℂ :=
  sectorThetaVec Θ l ⬝ᵥ ((userStackedChannel Qhat k)ᵀ *ᵥ p_k')

theorem effectiveUserChannel_def [Fintype N] [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (l : L) (k : K) (p_k' : N → ℂ) : effectiveUserChannel Θ Qhat l k p_k' =
      sectorThetaVec Θ l ⬝ᵥ ((userStackedChannel Qhat k)ᵀ *ᵥ p_k') := by
  rfl

/-- Tile-sum expansion of the effective scalar channel:
$\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T \mathbf{p}_{k'} =
\sum_{i \in \mathcal{G}_2} \mathrm{vec}^T(\mathbf{\Theta}_{l,i}^T)
\widehat{\mathbf{Q}}_{k,i}^T \mathbf{p}_{k'}$. -/
theorem effectiveUserChannel_eq_sum [Fintype N] [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (l : L) (k : K) (p_k' : N → ℂ) : effectiveUserChannel Θ Qhat l k p_k' =
      ∑ i : G₂, tileThetaVec (Θ l) i ⬝ᵥ ((Qhat k i)ᵀ *ᵥ p_k') := by
  simp only [effectiveUserChannel_def, dotProduct, Matrix.mulVec]
  rw [Fintype.sum_prod_type' (fun ab i ↦ sectorThetaVec Θ l (ab, i) *
    ∑ n : N, (userStackedChannel Qhat k)ᵀ (ab, i) n * p_k' n),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [sectorThetaVec_apply, userStackedChannel_apply, tileThetaVec_apply]

/-- Received signal $y_k$ at user $k \in \mathcal{K}_l$ covered by sector $l$ (Eq. `(31)`). -/
def multiSectorReceivedSignal [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (s : K → ℂ) (n : K → ℂ) (l : L) (k : K) : ℂ :=
  effectiveUserChannel Θ Qhat l k (p k) * s k +
    ∑ k' ∈ Finset.univ.erase k, effectiveUserChannel Θ Qhat l k (p k') * s k' + n k

theorem multiSectorReceivedSignal_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (s : K → ℂ) (n : K → ℂ)
    (l : L) (k : K) : multiSectorReceivedSignal Θ Qhat p s n l k =
      effectiveUserChannel Θ Qhat l k (p k) * s k +
        ∑ k' ∈ Finset.univ.erase k, effectiveUserChannel Θ Qhat l k (p k') * s k' + n k := by
  rfl

/-- Interference-plus-noise denominator for user $k$ in sector $l$:
$\sum_{k' \ne k} |\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T \mathbf{p}_{k'}|^2 +
\sigma'^2$. -/
def userInterferencePlusNoise [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    (σ'sq : ℝ) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (l : L) (k : K) : ℝ :=
  (∑ k' ∈ Finset.univ.erase k, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) + σ'sq

theorem userInterferencePlusNoise_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (σ'sq : ℝ) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (l : L) (k : K) :
    userInterferencePlusNoise σ'sq Θ Qhat p l k = (∑ k' ∈ Finset.univ.erase k,
      Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) + σ'sq := by
  rfl

/-- Total received signal power plus noise for user $k$ in sector $l$:
$\sum_{k' \in \mathcal{K}} |\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T \mathbf{p}_{k'}|^2 +
\sigma'^2$. -/
def userTotalSignalPlusNoise [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] (σ'sq : ℝ)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (l : L) (k : K) : ℝ :=
  (∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) + σ'sq

theorem userTotalSignalPlusNoise_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (σ'sq : ℝ) (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (l : L) (k : K) : userTotalSignalPlusNoise σ'sq Θ Qhat p l k =
      (∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) + σ'sq := by
  rfl

/-- Relation between total power-plus-noise and interference-plus-noise:
$\sum_{k'} |\cdots|^2 + \sigma'^2 = |\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T
\mathbf{p}_k|^2 + \bigl(\sum_{k' \ne k} |\cdots|^2 + \sigma'^2\bigr)$. -/
theorem userTotalSignalPlusNoise_eq_add [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (σ'sq : ℝ) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (l : L) (k : K) :
    userTotalSignalPlusNoise σ'sq Θ Qhat p l k =
      Complex.normSq (effectiveUserChannel Θ Qhat l k (p k)) +
        userInterferencePlusNoise σ'sq Θ Qhat p l k := by
  rw [userTotalSignalPlusNoise_def, userInterferencePlusNoise_def, ← Finset.add_sum_erase
    Finset.univ (fun k' ↦ Complex.normSq (effectiveUserChannel Θ Qhat l k (p k')))
    (Finset.mem_univ k)]
  ring

theorem userInterferencePlusNoise_pos [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (l : L) (k : K) :
    0 < userInterferencePlusNoise σ'sq Θ Qhat p l k := by
  rw [userInterferencePlusNoise_def]
  linarith [Finset.sum_nonneg (s := Finset.univ.erase k)
    fun k' _ ↦ Complex.normSq_nonneg (effectiveUserChannel Θ Qhat l k (p k'))]

theorem userTotalSignalPlusNoise_pos [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    {σ'sq : ℝ} (hσ : 0 < σ'sq) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (l : L) (k : K) :
    0 < userTotalSignalPlusNoise σ'sq Θ Qhat p l k := by
  rw [userTotalSignalPlusNoise_def]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun k' _ ↦ Complex.normSq_nonneg (effectiveUserChannel Θ Qhat l k (p k'))]

/-- User SINR $\gamma_k =
\frac{|\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T \mathbf{p}_k|^2}
{\sum_{k' \ne k} |\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T \mathbf{p}_{k'}|^2 +
\sigma'^2}$ for user $k \in \mathcal{K}_l$. -/
def userSinr [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq K] (σ'sq : ℝ)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (l : L) (k : K) : ℝ :=
  Complex.normSq (effectiveUserChannel Θ Qhat l k (p k)) /
    userInterferencePlusNoise σ'sq Θ Qhat p l k

theorem userSinr_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    (σ'sq : ℝ) (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (l : L) (k : K) : userSinr σ'sq Θ Qhat p l k =
      Complex.normSq (effectiveUserChannel Θ Qhat l k (p k)) /
        userInterferencePlusNoise σ'sq Θ Qhat p l k := by
  rfl

theorem userSinr_nonneg [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq K]
    {σ'sq : ℝ} (hσ : 0 < σ'sq) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (l : L) (k : K) :
    0 ≤ userSinr σ'sq Θ Qhat p l k :=
  div_nonneg (Complex.normSq_nonneg _) (userInterferencePlusNoise_pos hσ Θ Qhat p l k).le

/-- Unscaled multi-sector sum rate $\sum_{l \in \mathcal{L}} \sum_{k \in \mathcal{K}_l}
\log_2(1 + \gamma_k)$. -/
def multiSectorSumRate [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (σ'sq : ℝ) (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) : ℝ :=
  ∑ l : L, ∑ k ∈ sectorUsers l, Real.logb 2 (1 + userSinr σ'sq Θ Qhat p l k)

theorem multiSectorSumRate_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (σ'sq : ℝ) (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) :
    multiSectorSumRate σ'sq sectorUsers Θ Qhat p =
      ∑ l : L, ∑ k ∈ sectorUsers l, Real.logb 2 (1 + userSinr σ'sq Θ Qhat p l k) := by
  rfl

/-- Multi-sector spectral efficiency objective (`eq:opt_phi_multi`, Eq. `(32a)`):
$\bigl(1 - \frac{T_1 + T_2}{T}\bigr) \sum_{l \in \mathcal{L}} \sum_{k \in \mathcal{K}_l}
\log_2(1 + \gamma_k)$. -/
def multiSectorSpectralEfficiency [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] (T₁ T₂ T σ'sq : ℝ) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) : ℝ :=
  spectralEfficiencyPrefactor T₁ T₂ T * multiSectorSumRate σ'sq sectorUsers Θ Qhat p

theorem multiSectorSpectralEfficiency_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] (T₁ T₂ T σ'sq : ℝ) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) : multiSectorSpectralEfficiency T₁ T₂ T σ'sq sectorUsers Θ Qhat p =
      spectralEfficiencyPrefactor T₁ T₂ T * multiSectorSumRate σ'sq sectorUsers Θ Qhat p := by
  rfl

/-- Total BS transmit power constraint $\sum_{k \in \mathcal{K}} \|\mathbf{p}_k\|_2^2 \le
P_\mathrm{d}$ (Eq. `(32c)`). -/
def SatisfiesSumPowerConstraint [Fintype K] [Fintype N] (Pd : ℝ) (p : K → N → ℂ) : Prop :=
  ∑ k : K, ∑ n : N, Complex.normSq (p k n) ≤ Pd

theorem satisfiesSumPowerConstraint_iff [Fintype K] [Fintype N] (Pd : ℝ) (p : K → N → ℂ) :
    SatisfiesSumPowerConstraint Pd p ↔ ∑ k : K, ∑ n : N, Complex.normSq (p k n) ≤ Pd := Iff.rfl

end MultiSectorSystemModel

section FractionalProgrammingSurrogate

variable {L K N Mbar G₂ : Type*}

/-- Literal unscaled expression from `V10.tex:665` (between Eqs. `(32)` and `(33)`), which mixes
$\log_2(1 + \iota_k)$ with an unscaled $\ln$-based quadratic-transform bracket. -/
def rawPaperFpSurrogate [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (σ'sq : ℝ) (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) : ℝ :=
  ∑ l : L, ∑ k ∈ sectorUsers l, (Real.logb 2 (1 + ι k) - ι k +
    2 * Real.sqrt (1 + ι k) * (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
    Complex.normSq (τ k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k)

theorem rawPaperFpSurrogate_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (σ'sq : ℝ) (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) :
    rawPaperFpSurrogate σ'sq sectorUsers Θ Qhat p ι τ = ∑ l : L, ∑ k ∈ sectorUsers l,
      (Real.logb 2 (1 + ι k) - ι k + 2 * Real.sqrt (1 + ι k) *
        (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k) := by
  rfl

/-- Base-2 normalized Lagrangian quadratic-transform surrogate for `V10.tex:665`, inserting the
$\frac{1}{\ln 2}$ scaling on the quadratic-transform bracket so that stationary points coincide
with $\iota_k^\star = \gamma_k$ and the optimal value equals `multiSectorSumRate`. -/
def fpSurrogate [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] (σ'sq : ℝ)
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) : ℝ :=
  ∑ l : L, ∑ k ∈ sectorUsers l, (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ *
    (-ι k + 2 * Real.sqrt (1 + ι k) * (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
      Complex.normSq (τ k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k))

theorem fpSurrogate_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] (σ'sq : ℝ)
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) :
    fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ = ∑ l : L, ∑ k ∈ sectorUsers l,
      (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k + 2 * Real.sqrt (1 + ι k) *
        (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k)) := by
  rfl

/-- Closed-form optimal quadratic-transform auxiliary variable for user $k \in \mathcal{K}_l$:
$\tau_k^\star = \frac{\sqrt{1 + \iota_k} \tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T
\mathbf{p}_k}{\sum_{k' \in \mathcal{K}} |\tilde{\bm{\theta}}_l^T \tilde{\mathbf{Q}}_k^T
\mathbf{p}_{k'}|^2 + \sigma'^2}$. -/
def optimalTau [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] (σ'sq : ℝ)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (l : L) (k : K) : ℂ :=
  ((Real.sqrt (1 + ι k) / userTotalSignalPlusNoise σ'sq Θ Qhat p l k : ℝ) : ℂ) *
    effectiveUserChannel Θ Qhat l k (p k)

theorem optimalTau_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] (σ'sq : ℝ)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (l : L) (k : K) : optimalTau σ'sq Θ Qhat p ι l k =
      ((Real.sqrt (1 + ι k) / userTotalSignalPlusNoise σ'sq Θ Qhat p l k : ℝ) : ℂ) *
        effectiveUserChannel Θ Qhat l k (p k) := by
  rfl

private theorem quad_term_le_complete_square (a : ℝ) (h : ℂ) (D : ℝ) (hD : 0 < D) (τ : ℂ) :
    2 * a * (star τ * h).re - Complex.normSq τ * D ≤ a ^ 2 * Complex.normSq h / D := by
  have hsq : 0 ≤ D * Complex.normSq (τ - ((a / D : ℝ) : ℂ) * h) :=
    mul_nonneg hD.le (Complex.normSq_nonneg _)
  have hnorm : Complex.normSq (τ - ((a / D : ℝ) : ℂ) * h) =
      Complex.normSq τ - 2 * (a / D) * (star τ * h).re + (a / D) ^ 2 * Complex.normSq h := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have hexp : D * (Complex.normSq τ - 2 * (a / D) * (star τ * h).re +
        (a / D) ^ 2 * Complex.normSq h) =
      a ^ 2 * Complex.normSq h / D - (2 * a * (star τ * h).re - Complex.normSq τ * D) := by
    field_simp [hD.ne']; ring
  rw [hnorm, hexp] at hsq; linarith

private theorem quad_term_at_optimal (a : ℝ) (h : ℂ) (D : ℝ) (hD : 0 < D) :
    2 * a * (star (((a / D : ℝ) : ℂ) * h) * h).re -
        Complex.normSq (((a / D : ℝ) : ℂ) * h) * D = a ^ 2 * Complex.normSq h / D := by
  have hre : (star (((a / D : ℝ) : ℂ) * h) * h).re = (a / D) * Complex.normSq h := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hre, Complex.normSq_mul, Complex.normSq_ofReal]; field_simp [hD.ne']; ring

/-- Closed-form optimality of $\tau_k^\star$ for `fpSurrogate`: for any partition of users
across sectors $\mathcal{K}_l$ (`∀ k, ∃! l, k ∈ sectorUsers l`, or using per-sector
choices $\tau_k^\star(l)$), replacing $\tau_k$ on sector $l$ by `optimalTau` never decreases any
summand of `fpSurrogate`. -/
theorem fpSurrogate_term_le_optimal_tau [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    {σ'sq : ℝ} (hσ : 0 < σ'sq) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : ℂ)
    (l : L) (k : K) :
    Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k + 2 * Real.sqrt (1 + ι k) *
        (star τ * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq τ * userTotalSignalPlusNoise σ'sq Θ Qhat p l k) ≤
      Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k + 2 * Real.sqrt (1 + ι k) *
        (star (optimalTau σ'sq Θ Qhat p ι l k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (optimalTau σ'sq Θ Qhat p ι l k) *
          userTotalSignalPlusNoise σ'sq Θ Qhat p l k) := by
  have hD := userTotalSignalPlusNoise_pos hσ Θ Qhat p l k
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  have h1 := quad_term_le_complete_square (Real.sqrt (1 + ι k))
    (effectiveUserChannel Θ Qhat l k (p k)) (userTotalSignalPlusNoise σ'sq Θ Qhat p l k) hD τ
  have h2 := quad_term_at_optimal (Real.sqrt (1 + ι k))
    (effectiveUserChannel Θ Qhat l k (p k)) (userTotalSignalPlusNoise σ'sq Θ Qhat p l k) hD
  rw [← optimalTau_def σ'sq Θ Qhat p ι l k] at h2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hlog2)

/-- Global optimality of $\tau^\star$ in `fpSurrogate` when each user belongs to a designated
sector (`userSector k`). -/
theorem fpSurrogate_le_optimal_tau [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] {σ'sq : ℝ} (hσ : 0 < σ'sq) (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) : fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ ≤
      fpSurrogate σ'sq sectorUsers Θ Qhat p ι
        (fun k ↦ optimalTau σ'sq Θ Qhat p ι (userSector k) k) := by
  rw [fpSurrogate_def, fpSurrogate_def]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
  simpa [hpart l k hk] using fpSurrogate_term_le_optimal_tau hσ Θ Qhat p ι (τ k) l k

/-- Evaluated at $\tau_k^\star$, the single-user term in `fpSurrogate` simplifies to
$\log_2(1 + \iota_k) + \frac{1}{\ln 2}\left(-\iota_k +
(1 + \iota_k)\frac{\gamma_k}{1 + \gamma_k}\right)$ for $\iota_k \ge -1$. -/
theorem fpSurrogate_term_at_optimal_tau [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ)
    {ι : K → ℝ} {l : L} {k : K} (hι : -1 ≤ ι k) :
    Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k + 2 * Real.sqrt (1 + ι k) *
        (star (optimalTau σ'sq Θ Qhat p ι l k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (optimalTau σ'sq Θ Qhat p ι l k) *
          userTotalSignalPlusNoise σ'sq Θ Qhat p l k) =
      Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k + (1 + ι k) *
        (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k))) := by
  have hD := userTotalSignalPlusNoise_pos hσ Θ Qhat p l k
  have hI := userInterferencePlusNoise_pos hσ Θ Qhat p l k
  have h2 := quad_term_at_optimal (Real.sqrt (1 + ι k))
    (effectiveUserChannel Θ Qhat l k (p k)) (userTotalSignalPlusNoise σ'sq Θ Qhat p l k) hD
  rw [← optimalTau_def σ'sq Θ Qhat p ι l k] at h2
  have hsq : Real.sqrt (1 + ι k) ^ 2 = 1 + ι k := Real.sq_sqrt (by linarith)
  have hsinr_ratio : Complex.normSq (effectiveUserChannel Θ Qhat l k (p k)) /
      userTotalSignalPlusNoise σ'sq Θ Qhat p l k =
      userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k) := by
    rw [userSinr_def, userTotalSignalPlusNoise_eq_add]
    have h1g : 1 + Complex.normSq (effectiveUserChannel Θ Qhat l k (p k)) /
        userInterferencePlusNoise σ'sq Θ Qhat p l k ≠ 0 := by
      linarith [div_nonneg (Complex.normSq_nonneg (effectiveUserChannel Θ Qhat l k (p k))) hI.le]
    have hsum_ne : Complex.normSq (effectiveUserChannel Θ Qhat l k (p k)) +
        userInterferencePlusNoise σ'sq Θ Qhat p l k ≠ 0 := by
      linarith [Complex.normSq_nonneg (effectiveUserChannel Θ Qhat l k (p k))]
    field_simp [hI.ne', h1g, hsum_ne]
    rw [add_comm (userInterferencePlusNoise σ'sq Θ Qhat p l k), mul_div_cancel_right₀ _ hsum_ne]
  rw [add_sub_assoc, h2, hsq, mul_div_assoc, hsinr_ratio]

private theorem logb_add_inv_log_le_logb {ι γ : ℝ} (hι : -1 < ι) (hγ : 0 ≤ γ) :
    Real.logb 2 (1 + ι) + (Real.log 2)⁻¹ * (-ι + (1 + ι) * (γ / (1 + γ))) ≤
      Real.logb 2 (1 + γ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ι : 0 < 1 + ι := by linarith
  have h1γ : 0 < 1 + γ := by linarith
  have hbracket : -ι + (1 + ι) * (γ / (1 + γ)) = 1 - (1 + ι) / (1 + γ) := by
    field_simp [h1γ.ne']; ring
  have hlog_inv := Real.log_le_sub_one_of_pos (div_pos h1ι h1γ)
  have hlog_inv_eq := Real.log_div h1ι.ne' h1γ.ne'
  have hstep : Real.log (1 + ι) + (1 - (1 + ι) / (1 + γ)) ≤ Real.log (1 + γ) := by linarith
  rw [hbracket, Real.logb, Real.logb]
  have hdiv := div_le_div_of_nonneg_right hstep hlog2.le
  linarith [show Real.log (1 + ι) / Real.log 2 + (Real.log 2)⁻¹ * (1 - (1 + ι) / (1 + γ)) =
      (Real.log (1 + ι) + (1 - (1 + ι) / (1 + γ))) / Real.log 2 by ring]

/-- Tightness and global optimality of $(\iota^\star, \tau^\star)$ where $\iota_k^\star = \gamma_k$
and $\tau_k^\star$ is given by `optimalTau`: at $(\iota^\star, \tau^\star)$, `fpSurrogate` equals
the multi-sector sum rate $\sum_l \sum_{k \in \mathcal{K}_l} \log_2(1 + \gamma_k)$. -/
theorem fpSurrogate_at_optimal_eq_sumRate [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq) (sectorUsers : L → Finset K)
    (userSector : K → L) (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) :
    let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
    let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
    fpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar =
      multiSectorSumRate σ'sq sectorUsers Θ Qhat p := by
  intro ιStar τStar; rw [fpSurrogate_def, multiSectorSumRate_def]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hl := hpart l k hk; have hγ := userSinr_nonneg hσ Θ Qhat p l k
  have hι : -1 ≤ ιStar k := by simp only [ιStar, hl]; linarith
  have hterm := fpSurrogate_term_at_optimal_tau hσ Θ Qhat p (ι := ιStar) (l := l) (k := k) hι
  have hcancel : -userSinr σ'sq Θ Qhat p l k + (1 + userSinr σ'sq Θ Qhat p l k) *
      (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k)) = 0 := by
    have h1γne : 1 + userSinr σ'sq Θ Qhat p l k ≠ 0 := by linarith
    field_simp [h1γne]; ring
  simpa [τStar, ιStar, hl, hcancel] using hterm

/-- Global upper bound `fpSurrogate ... ι τ ≤ multiSectorSumRate` for any $\iota_k > -1$ and
$\tau_k \in \mathbb{C}$, showing that $(\iota^\star, \tau^\star)$ globally maximizes `fpSurrogate`
with optimal value equal to `multiSectorSumRate`. -/
theorem fpSurrogate_le_sumRate [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) {ι : K → ℝ} (hι : ∀ l, ∀ k ∈ sectorUsers l, -1 < ι k) (τ : K → ℂ) :
    fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ ≤ multiSectorSumRate σ'sq sectorUsers Θ Qhat p := by
  rw [fpSurrogate_def, multiSectorSumRate_def]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
  have hιk := hι l k hk
  linarith [fpSurrogate_term_le_optimal_tau hσ Θ Qhat p ι (τ k) l k,
    fpSurrogate_term_at_optimal_tau hσ Θ Qhat p (ι := ι) (l := l) (k := k) hιk.le,
    logb_add_inv_log_le_logb hιk (userSinr_nonneg hσ Θ Qhat p l k)]

/-- Joint optimality of $(\iota^\star, \tau^\star)$ for `fpSurrogate` over all $\iota_k > -1$
and $\tau_k \in \mathbb{C}$. -/
theorem fpSurrogate_le_optimal_iota_tau [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq) (sectorUsers : L → Finset K)
    (userSector : K → L) (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) {ι : K → ℝ} (hι : ∀ l, ∀ k ∈ sectorUsers l, -1 < ι k) (τ : K → ℂ) :
    let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
    let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
    fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ ≤
      fpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar := by
  intro ιStar τStar
  rw [fpSurrogate_at_optimal_eq_sumRate hσ sectorUsers userSector hpart Θ Qhat p]
  exact fpSurrogate_le_sumRate hσ sectorUsers Θ Qhat p hι τ


private theorem rawPaperFpSurrogate_term_at_optimal_tau [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ)
    {ι : K → ℝ} {l : L} {k : K} (hι : -1 ≤ ι k) :
    Real.logb 2 (1 + ι k) - ι k + 2 * Real.sqrt (1 + ι k) *
        (star (optimalTau σ'sq Θ Qhat p ι l k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (optimalTau σ'sq Θ Qhat p ι l k) *
          userTotalSignalPlusNoise σ'sq Θ Qhat p l k =
      Real.logb 2 (1 + ι k) - ι k +
        (1 + ι k) * (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k)) := by
  have h := fpSurrogate_term_at_optimal_tau hσ Θ Qhat p (ι := ι) (l := l) (k := k) hι
  have hlog2 : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (Real.log_pos (by norm_num)).ne'
  have hsub : (Real.log 2)⁻¹ * (-ι k + 2 * Real.sqrt (1 + ι k) *
        (star (optimalTau σ'sq Θ Qhat p ι l k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (optimalTau σ'sq Θ Qhat p ι l k) *
          userTotalSignalPlusNoise σ'sq Θ Qhat p l k) =
      (Real.log 2)⁻¹ *
        (-ι k + (1 + ι k) * (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k))) :=
    add_left_cancel h
  have hbr := mul_left_cancel₀ hlog2 hsub
  linarith

/-- At $(\iota^\star, \tau^\star)$, the literal expression `rawPaperFpSurrogate` still coincides
with `multiSectorSumRate` because the unscaled quadratic bracket vanishes. -/
theorem rawPaperFpSurrogate_eq_sumRate_at_optimal [Fintype L] [Fintype K] [Fintype N]
    [Fintype Mbar] [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq)
    (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) :
    let ιStar : K → ℝ := fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k
    let τStar : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ιStar (userSector k) k
    rawPaperFpSurrogate σ'sq sectorUsers Θ Qhat p ιStar τStar =
      multiSectorSumRate σ'sq sectorUsers Θ Qhat p := by
  intro ιStar τStar
  rw [rawPaperFpSurrogate_def, multiSectorSumRate_def]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hl := hpart l k hk
  have hγ := userSinr_nonneg hσ Θ Qhat p l k
  have hι : -1 ≤ ιStar k := by simp only [ιStar, hl]; linarith
  have hterm := rawPaperFpSurrogate_term_at_optimal_tau hσ Θ Qhat p (ι := ιStar) (l := l) (k := k)
    hι
  have hcancel : -userSinr σ'sq Θ Qhat p l k + (1 + userSinr σ'sq Θ Qhat p l k) *
      (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k)) = 0 := by
    have h1γne : 1 + userSinr σ'sq Θ Qhat p l k ≠ 0 := by linarith
    field_simp [h1γne]; ring
  have heq : Real.logb 2 (1 + ιStar k) - ιStar k +
      (1 + ιStar k) * (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k)) =
      Real.logb 2 (1 + userSinr σ'sq Θ Qhat p l k) := by
    simp only [ιStar, hl]
    linarith
  simpa [τStar, ιStar, hl] using hterm.trans heq

/-- Whenever at least one user is present, evaluating `rawPaperFpSurrogate` at
$\iota_k' = \frac{3}{2}(1 + \gamma_k) - 1 > -1$ and $\tau_k' = \tau_k^\star(\iota')$ yields
a value strictly above `multiSectorSumRate` (since $\log_2(3/2) > 1/2$). -/
theorem rawPaperFpSurrogate_strict_gt_sumRate_at_scaled [Fintype L] [Fintype K] [Fintype N]
    [Fintype Mbar] [Fintype G₂] [DecidableEq K] {σ'sq : ℝ} (hσ : 0 < σ'sq)
    (sectorUsers : L → Finset K) (userSector : K → L)
    (hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (hne : ∃ l, (sectorUsers l).Nonempty) :
    let ι' : K → ℝ := fun k ↦ (3 / 2 : ℝ) * (1 + userSinr σ'sq Θ Qhat p (userSector k) k) - 1
    let τ' : K → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ι' (userSector k) k
    (∀ l, ∀ k ∈ sectorUsers l, -1 < ι' k) ∧
      multiSectorSumRate σ'sq sectorUsers Θ Qhat p <
        rawPaperFpSurrogate σ'sq sectorUsers Θ Qhat p ι' τ' := by
  intro ι' τ'
  have hι' : ∀ l, ∀ k ∈ sectorUsers l, -1 < ι' k := by
    intro l k hk
    have hl := hpart l k hk
    have hγ := userSinr_nonneg hσ Θ Qhat p l k
    simp only [ι', hl]
    linarith
  have hgap : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : Real.log 2 < ((2 : ℕ) : ℝ) * Real.log (3 / 2) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.logb]
    exact (lt_div_iff₀ hlog2).mpr (by norm_num at h2; linarith)
  have hterm_eq : ∀ l, ∀ k ∈ sectorUsers l,
      Real.logb 2 (1 + ι' k) - ι' k + 2 * Real.sqrt (1 + ι' k) *
        (star (τ' k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ' k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k =
        Real.logb 2 (1 + userSinr σ'sq Θ Qhat p l k) + (Real.logb 2 (3 / 2) - 1 / 2) := by
    intro l k hk
    have hl := hpart l k hk
    have hγ := userSinr_nonneg hσ Θ Qhat p l k
    have hterm := rawPaperFpSurrogate_term_at_optimal_tau hσ Θ Qhat p (ι := ι') (l := l) (k := k)
      (hι' l k hk).le
    have h1γ : 0 < 1 + userSinr σ'sq Θ Qhat p l k := by linarith
    have hιval : 1 + ι' k = (3 / 2 : ℝ) * (1 + userSinr σ'sq Θ Qhat p l k) := by
      simp only [ι', hl]; ring
    have hlogmul : Real.logb 2 (1 + ι' k) =
        Real.logb 2 (3 / 2) + Real.logb 2 (1 + userSinr σ'sq Θ Qhat p l k) := by
      rw [hιval, Real.logb_mul (by norm_num) h1γ.ne']
    have halg : -ι' k + (1 + ι' k) *
        (userSinr σ'sq Θ Qhat p l k / (1 + userSinr σ'sq Θ Qhat p l k)) = -(1 / 2 : ℝ) := by
      have h1 : ι' k = (3 / 2 : ℝ) * (1 + userSinr σ'sq Θ Qhat p l k) - 1 := by
        simp only [ι', hl]
      rw [h1]
      field_simp [h1γ.ne']
      ring
    simp only [τ', hl] at hterm ⊢
    linarith
  refine ⟨hι', ?_⟩
  rw [multiSectorSumRate_def, rawPaperFpSurrogate_def]
  obtain ⟨l₀, k₀, hk₀⟩ := hne
  refine Finset.sum_lt_sum (fun l _ ↦ Finset.sum_le_sum fun k hk ↦ ?_)
    ⟨l₀, Finset.mem_univ l₀, Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩⟩
  · rw [hterm_eq l k hk]; linarith
  · rw [hterm_eq l₀ k hk]; linarith
  · rw [hterm_eq l₀ k₀ hk₀]; linarith

/-- Erratum counterexample for the inline FP surrogate at `V10.tex:665` (between Eqs. `(32)` and
`(33)`):
On a non-degenerate 2-sector, 2-user BD-RIS system satisfying `IsMultiSectorUnitary Θ`,
`SatisfiesSumPowerConstraint Pd p`, and strictly positive SINRs $\gamma_k > 0$, the literal
unscaled expression `rawPaperFpSurrogate` matches `multiSectorSumRate` at
$(\iota^\star, \tau^\star)$ yet strictly exceeds `multiSectorSumRate` at
$\iota_k' = \frac{3}{2}(1 + \gamma_k) - 1 > -1$, $\tau_k' = \tau_k^\star(\iota')$
(breaking the quadratic-transform surrogate upper bound), whereas the base-2 normalized
surrogate `fpSurrogate` obeys `fpSurrogate ... ι' τ' ≤ multiSectorSumRate`. -/
theorem erratum_fpSurrogate_scaling_counterexample :
    ∃ (σ'sq Pd : ℝ) (sectorUsers : Fin 2 → Finset (Fin 2)) (userSector : Fin 2 → Fin 2)
      (Θ : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (Qhat : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1 × Fin 1) ℂ)
      (p : Fin 2 → Fin 1 → ℂ) (ι' : Fin 2 → ℝ) (τ' : Fin 2 → ℂ),
      0 < σ'sq ∧ 0 < Pd ∧
      (∀ l k, k ∈ sectorUsers l → userSector k = l) ∧
      (∀ l, (sectorUsers l).Nonempty) ∧
      IsMultiSectorUnitary Θ ∧
      SatisfiesSumPowerConstraint Pd p ∧
      (∀ l, ∀ k ∈ sectorUsers l, 0 < userSinr σ'sq Θ Qhat p l k) ∧
      rawPaperFpSurrogate σ'sq sectorUsers Θ Qhat p
          (fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k)
          (fun k ↦ optimalTau σ'sq Θ Qhat p
            (fun k ↦ userSinr σ'sq Θ Qhat p (userSector k) k) (userSector k) k) =
        multiSectorSumRate σ'sq sectorUsers Θ Qhat p ∧
      (∀ l, ∀ k ∈ sectorUsers l, -1 < ι' k) ∧
      multiSectorSumRate σ'sq sectorUsers Θ Qhat p <
        rawPaperFpSurrogate σ'sq sectorUsers Θ Qhat p ι' τ' ∧
      fpSurrogate σ'sq sectorUsers Θ Qhat p ι' τ' ≤
        multiSectorSumRate σ'sq sectorUsers Θ Qhat p := by
  let σ'sq : ℝ := 1
  let Pd : ℝ := 1
  let sectorUsers : Fin 2 → Finset (Fin 2) := fun l ↦ {l}
  let userSector : Fin 2 → Fin 2 := id
  let Θ : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ :=
    fun l _ ↦ if l = 0 then ((3 / 5 : ℝ) : ℂ) • 1 else ((4 / 5 : ℝ) : ℂ) • 1
  let Qhat : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1 × Fin 1) ℂ :=
    fun _ _ ↦ Matrix.of fun _ _ ↦ 1
  let p : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ ((1 / 2 : ℝ) : ℂ)
  let ι' : Fin 2 → ℝ := fun k ↦ (3 / 2 : ℝ) * (1 + userSinr σ'sq Θ Qhat p (userSector k) k) - 1
  let τ' : Fin 2 → ℂ := fun k ↦ optimalTau σ'sq Θ Qhat p ι' (userSector k) k
  have hpart : ∀ l k, k ∈ sectorUsers l → userSector k = l := by
    intro l k hk
    simp only [sectorUsers, Finset.mem_singleton] at hk
    exact hk
  have hne : ∀ l : Fin 2, (sectorUsers l).Nonempty := fun l ↦ ⟨l, Finset.mem_singleton_self l⟩
  have hΘ : IsMultiSectorUnitary Θ := by
    rw [isMultiSectorUnitary_iff]
    intro _
    ext a b
    fin_cases a; fin_cases b
    simp [Θ, Fin.sum_univ_two]
    norm_num
  have hp : SatisfiesSumPowerConstraint Pd p := by
    rw [satisfiesSumPowerConstraint_iff]
    simp [p, Pd]
    norm_num
  have hsinr_pos : ∀ l, ∀ k ∈ sectorUsers l, 0 < userSinr σ'sq Θ Qhat p l k := by
    intro l k hk
    have hkl : k = l := by simpa [sectorUsers] using hk
    subst k
    rw [userSinr_def]
    refine div_pos ?_ (userInterferencePlusNoise_pos one_pos Θ Qhat p l l)
    have heff : effectiveUserChannel Θ Qhat l l (p l) ≠ 0 := by
      fin_cases l
      · simp [effectiveUserChannel_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          Θ, Qhat, p]
      · simp [effectiveUserChannel_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          Θ, Qhat, p]
    exact Complex.normSq_pos.mpr heff
  obtain ⟨hι', hgt⟩ := rawPaperFpSurrogate_strict_gt_sumRate_at_scaled one_pos sectorUsers
    userSector hpart Θ Qhat p ⟨0, hne 0⟩
  refine ⟨σ'sq, Pd, sectorUsers, userSector, Θ, Qhat, p, ι', τ', one_pos, one_pos, hpart, hne,
    hΘ, hp, hsinr_pos,
    rawPaperFpSurrogate_eq_sumRate_at_optimal one_pos sectorUsers userSector hpart Θ Qhat p,
    hι', hgt, fpSurrogate_le_sumRate one_pos sectorUsers Θ Qhat p hι' τ'⟩

end FractionalProgrammingSurrogate

section MultiSectorQuadraticReformulation

variable {L K N Mbar G₂ : Type*}

/-- Sector linear vector $\mathbf{v}_l = \sum_{k \in \mathcal{K}_l} \sqrt{1+\iota_k} \tau_k^*
\tilde{\mathbf{Q}}_k^T \mathbf{p}_k$ (line 679). -/
def sectorLinearVec [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (l : L) : (Mbar × Mbar) × G₂ → ℂ :=
  ∑ k ∈ sectorUsers l,
    ((Real.sqrt (1 + ι k) : ℂ) * star (τ k)) • ((userStackedChannel Qhat k)ᵀ *ᵥ p k)

theorem sectorLinearVec_def [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (l : L) : sectorLinearVec sectorUsers Qhat p ι τ l = ∑ k ∈ sectorUsers l,
      ((Real.sqrt (1 + ι k) : ℂ) * star (τ k)) • ((userStackedChannel Qhat k)ᵀ *ᵥ p k) := by
  rfl

/-- Total precoder covariance $\mathbf{R}_p = \sum_{k' \in \mathcal{K}}
\mathbf{p}_{k'}\mathbf{p}_{k'}^H$. -/
def precoderCovariance [Fintype K] (p : K → N → ℂ) : Matrix N N ℂ :=
  ∑ k' : K, Matrix.vecMulVec (p k') (star (p k'))

theorem precoderCovariance_def [Fintype K] (p : K → N → ℂ) :
    precoderCovariance p = ∑ k' : K, Matrix.vecMulVec (p k') (star (p k')) := by
  rfl

@[simp]
theorem precoderCovariance_apply [Fintype K] (p : K → N → ℂ) (n₁ n₂ : N) :
    precoderCovariance p n₁ n₂ = ∑ k' : K, p k' n₁ * star (p k' n₂) := by
  simp [precoderCovariance_def, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]

/-- Sector quadratic matrix $\mathbf{V}_l = \sum_{k \in \mathcal{K}_l} |\tau_k|^2
\tilde{\mathbf{Q}}_k^T \left(\sum_{k' \in \mathcal{K}} \mathbf{p}_{k'}\mathbf{p}_{k'}^H\right)
\tilde{\mathbf{Q}}_k^*$ (line 679). -/
def sectorQuadMatrix [Fintype K] [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (τ : K → ℂ) (l : L) :
    Matrix ((Mbar × Mbar) × G₂) ((Mbar × Mbar) × G₂) ℂ :=
  ∑ k ∈ sectorUsers l, ((Complex.normSq (τ k) : ℝ) : ℂ) •
    ((userStackedChannel Qhat k)ᵀ * precoderCovariance p * (userStackedChannel Qhat k).map star)

theorem sectorQuadMatrix_def [Fintype K] [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (τ : K → ℂ) (l : L) :
    sectorQuadMatrix sectorUsers Qhat p τ l = ∑ k ∈ sectorUsers l,
      ((Complex.normSq (τ k) : ℝ) : ℂ) • ((userStackedChannel Qhat k)ᵀ * precoderCovariance p *
        (userStackedChannel Qhat k).map star) := by
  rfl

private theorem normSq_dotProduct_mulVec [Fintype N] [Fintype Mbar] [Fintype G₂]
    (θ : (Mbar × Mbar) × G₂ → ℂ) (Q : Matrix N ((Mbar × Mbar) × G₂) ℂ) (p : N → ℂ) :
    (Complex.normSq (θ ⬝ᵥ (Qᵀ *ᵥ p)) : ℂ) =
      θ ⬝ᵥ ((Qᵀ * Matrix.vecMulVec p (star p) * Q.map star) *ᵥ star θ) := by
  have hz : (Complex.normSq (θ ⬝ᵥ (Qᵀ *ᵥ p)) : ℂ) =
      (θ ⬝ᵥ (Qᵀ *ᵥ p)) * star (θ ⬝ᵥ (Qᵀ *ᵥ p)) := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
  rw [hz]; simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset N))
    (t := (Finset.univ : Finset ((Mbar × Mbar) × G₂)))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr (M := ℂ) rfl fun x _ ↦ Finset.sum_congr (M := ℂ) rfl fun y _ ↦ ?_
  refine Finset.sum_congr (M := ℂ) rfl fun n₂ _ ↦ Finset.sum_congr (M := ℂ) rfl fun n₁ _ ↦ ?_
  ring

private theorem normSq_userSum [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (l : L) (k : K) :
    ((∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k')) : ℝ) : ℂ) =
      sectorThetaVec Θ l ⬝ᵥ (((userStackedChannel Qhat k)ᵀ * precoderCovariance p *
        (userStackedChannel Qhat k).map star) *ᵥ star (sectorThetaVec Θ l)) := by
  push_cast; simp_rw [effectiveUserChannel_def, normSq_dotProduct_mulVec]
  simp only [precoderCovariance_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec,
    dotProduct_sum]

/-- Quadratic reformulation of the BD-RIS-dependent terms in `fpSurrogate` (`eq:solving_phi_multi`,
Eq. `(33)`). -/
theorem fpSurrogate_risTerm_eq_quadForm
    [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) :
    ∑ l : L, ∑ k ∈ sectorUsers l, (2 * Real.sqrt (1 + ι k) *
        (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re - Complex.normSq (τ k) *
        ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) =
      ∑ l : L, (2 * (sectorThetaVec Θ l ⬝ᵥ sectorLinearVec sectorUsers Qhat p ι τ l).re -
        (sectorThetaVec Θ l ⬝ᵥ
          (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l))).re) := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlin : ∑ k ∈ sectorUsers l, 2 * Real.sqrt (1 + ι k) *
        (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re =
      2 * (sectorThetaVec Θ l ⬝ᵥ sectorLinearVec sectorUsers Qhat p ι τ l).re := by
    rw [sectorLinearVec_def, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, ← effectiveUserChannel_def, mul_assoc (2 : ℝ),
      mul_assoc (Real.sqrt (1 + ι k) : ℂ), Complex.re_ofReal_mul]
  have hquad : ∑ k ∈ sectorUsers l, Complex.normSq (τ k) *
        ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k')) =
      (sectorThetaVec Θ l ⬝ᵥ
        (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l))).re := by
    rw [sectorQuadMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← normSq_userSum,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Finset.sum_sub_distrib, hlin, hquad]

/-- Multi-sector BD-RIS objective from `eq:solving_phi_multi`:
$\sum_{l \in \mathcal{L}} \bigl(2\Re\{\tilde{\bm{\theta}}_l^T \mathbf{v}_l\} -
\Re(\tilde{\bm{\theta}}_l^T \mathbf{V}_l \tilde{\bm{\theta}}_l^*)\bigr)$. -/
def multiSectorRisObj [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) : ℝ :=
  ∑ l : L, (2 * (sectorThetaVec Θ l ⬝ᵥ sectorLinearVec sectorUsers Qhat p ι τ l).re -
    (sectorThetaVec Θ l ⬝ᵥ
      (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l))).re)

theorem multiSectorRisObj_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) :
    multiSectorRisObj sectorUsers Θ Qhat p ι τ = ∑ l : L,
      (2 * (sectorThetaVec Θ l ⬝ᵥ sectorLinearVec sectorUsers Qhat p ι τ l).re -
        (sectorThetaVec Θ l ⬝ᵥ
          (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l))).re) := by
  rfl

/-- Tile-$i$ block $\mathbf{v}_{l,i} = [\mathbf{v}_l]_{\mathcal{I}_i}$ (line 679). -/
def sectorTileLinear [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (l : L) (i : G₂) : Mbar × Mbar → ℂ :=
  fun ab ↦ sectorLinearVec sectorUsers Qhat p ι τ l (ab, i)

theorem sectorTileLinear_def [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (l : L) (i : G₂) : sectorTileLinear sectorUsers Qhat p ι τ l i =
      fun ab ↦ sectorLinearVec sectorUsers Qhat p ι τ l (ab, i) := by
  rfl

/-- Tile $(i, i')$ block $\mathbf{V}_{l,i,i'} = [\mathbf{V}_l]_{\mathcal{I}_i, \mathcal{I}_{i'}}$
(line 679). -/
def sectorTileQuad [Fintype K] [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (τ : K → ℂ) (l : L)
    (i i' : G₂) : Matrix (Mbar × Mbar) (Mbar × Mbar) ℂ :=
  Matrix.of fun ab cd ↦ sectorQuadMatrix sectorUsers Qhat p τ l (ab, i) (cd, i')

theorem sectorTileQuad_def [Fintype K] [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (τ : K → ℂ) (l : L)
    (i i' : G₂) : sectorTileQuad sectorUsers Qhat p τ l i i' =
      Matrix.of fun ab cd ↦ sectorQuadMatrix sectorUsers Qhat p τ l (ab, i) (cd, i') := by
  rfl

@[simp]
theorem sectorTileQuad_apply [Fintype K] [Fintype N] (sectorUsers : L → Finset K)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (τ : K → ℂ) (l : L)
    (i i' : G₂) (ab cd : Mbar × Mbar) : sectorTileQuad sectorUsers Qhat p τ l i i' ab cd =
      sectorQuadMatrix sectorUsers Qhat p τ l (ab, i) (cd, i') := by
  rfl

/-- Multi-sector single-tile linear vector $\bm{\chi}_{l,i} = \mathbf{v}_{l,i} -
\sum_{i' \ne i} \mathbf{V}_{l,i,i'}\bm{\theta}_{l,i'}^*$ (line 681). -/
def multiSectorTileChi [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (l : L) (i : G₂) : Mbar × Mbar → ℂ :=
  sectorTileLinear sectorUsers Qhat p ι τ l i - ∑ i' ∈ Finset.univ.erase i,
    sectorTileQuad sectorUsers Qhat p τ l i i' *ᵥ star (tileThetaVec (Θ l) i')

theorem multiSectorTileChi_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq G₂] (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (l : L) (i : G₂) : multiSectorTileChi sectorUsers Θ Qhat p ι τ l i =
      sectorTileLinear sectorUsers Qhat p ι τ l i - ∑ i' ∈ Finset.univ.erase i,
        sectorTileQuad sectorUsers Qhat p τ l i i' *ᵥ star (tileThetaVec (Θ l) i') := by
  rfl

/-- Stacked multi-sector linear vector
$\ddot{\bm{\chi}}_i = [\bm{\chi}_{1,i}^T, \ldots, \bm{\chi}_{L,i}^T]^T$ (line 681). -/
def stackedTileChi [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (i : G₂) : (Mbar × Mbar) × L → ℂ :=
  fun x ↦ multiSectorTileChi sectorUsers Θ Qhat p ι τ x.2 i x.1

theorem stackedTileChi_def [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂] [DecidableEq G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (i : G₂) : stackedTileChi sectorUsers Θ Qhat p ι τ i =
      fun x ↦ multiSectorTileChi sectorUsers Θ Qhat p ι τ x.2 i x.1 := by
  rfl

/-- Stacked multi-sector tile pattern vector
$\ddot{\bm{\theta}}_i = \mathrm{vec}([\mathbf{\Theta}_{1,i}^T, \ldots,
\mathbf{\Theta}_{L,i}^T])$ (line 682). -/
def stackedTilePatternVec (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (i : G₂) : (Mbar × Mbar) × L → ℂ :=
  Matrix.vec (Matrix.of fun (l : L) (ab : Mbar × Mbar) ↦ tileThetaVec (Θ l) i ab)

theorem stackedTilePatternVec_def (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    stackedTilePatternVec Θ i =
      Matrix.vec (Matrix.of fun (l : L) (ab : Mbar × Mbar) ↦ tileThetaVec (Θ l) i ab) := by
  rfl

@[simp]
theorem stackedTilePatternVec_apply (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (i : G₂)
    (ab : Mbar × Mbar) (l : L) : stackedTilePatternVec Θ i (ab, l) = tileThetaVec (Θ l) i ab := by
  rfl

/-- Stacked multi-sector block-diagonal quadratic matrix $\ddot{\mathbf{V}}_i =
\mathrm{blkdiag}(\mathbf{V}_{1,i,i}, \ldots, \mathbf{V}_{L,i,i})$ (line 681). -/
def stackedTileQuadMatrix [Fintype K] [Fintype N] [DecidableEq L]
    (sectorUsers : L → Finset K) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ)
    (τ : K → ℂ) (i : G₂) : Matrix ((Mbar × Mbar) × L) ((Mbar × Mbar) × L) ℂ :=
  Matrix.blockDiagonal fun l : L ↦ sectorTileQuad sectorUsers Qhat p τ l i i

theorem stackedTileQuadMatrix_def [Fintype K] [Fintype N] [DecidableEq L]
    (sectorUsers : L → Finset K) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (τ : K → ℂ) (i : G₂) : stackedTileQuadMatrix sectorUsers Qhat p τ i =
      Matrix.blockDiagonal fun l : L ↦ sectorTileQuad sectorUsers Qhat p τ l i i := by
  rfl

/-- Single-tile multi-sector objective from `eq:sub_phi_i` (Eq. `(34a)`):
$2\Re\{\ddot{\bm{\theta}}_i^T \ddot{\bm{\chi}}_i\} -
\Re(\ddot{\bm{\theta}}_i^T \ddot{\mathbf{V}}_i \ddot{\bm{\theta}}_i^*)$. -/
def multiSectorSingleTileObjective [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq L] [DecidableEq G₂] (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) (i : G₂) (θdot : (Mbar × Mbar) × L → ℂ) : ℝ :=
  2 * (θdot ⬝ᵥ stackedTileChi sectorUsers Θ Qhat p ι τ i).re -
    (θdot ⬝ᵥ (stackedTileQuadMatrix sectorUsers Qhat p τ i *ᵥ star θdot)).re

theorem multiSectorSingleTileObjective_def [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq L] [DecidableEq G₂] (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) (i : G₂) (θdot : (Mbar × Mbar) × L → ℂ) :
    multiSectorSingleTileObjective sectorUsers Θ Qhat p ι τ i θdot =
      2 * (θdot ⬝ᵥ stackedTileChi sectorUsers Θ Qhat p ι τ i).re -
        (θdot ⬝ᵥ (stackedTileQuadMatrix sectorUsers Qhat p τ i *ᵥ star θdot)).re := by
  rfl

private theorem sectorTileQuad_conj_symm [Fintype K] [Fintype N] [Fintype Mbar]
    (sectorUsers : L → Finset K) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (τ : K → ℂ) (l : L) (i i' : G₂) (x y : Mbar × Mbar → ℂ) :
    star (y ⬝ᵥ (sectorTileQuad sectorUsers Qhat p τ l i' i *ᵥ star x)) =
      x ⬝ᵥ (sectorTileQuad sectorUsers Qhat p τ l i i' *ᵥ star y) := by
  simp only [dotProduct, Matrix.mulVec, sectorTileQuad_apply, sectorQuadMatrix_def,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, precoderCovariance_apply, star_sum, star_mul', Complex.star_def,
    Complex.conj_ofReal, Pi.star_apply, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr (M := ℂ) rfl fun ab _ ↦ Finset.sum_congr (M := ℂ) rfl fun cd _ ↦
    Finset.sum_congr (M := ℂ) rfl fun k _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr (M := ℂ) rfl fun n₂ _ ↦ Finset.sum_congr (M := ℂ) rfl fun n₁ _ ↦
    Finset.sum_congr (M := ℂ) rfl fun k' _ ↦ by ring

/-- Single-tile multi-sector decomposition isolating tile $i$ (`eq:sub_phi_i`, Eq. `(34a)`):
`multiSectorRisObj` equals `multiSectorSingleTileObjective` at $\ddot{\bm{\theta}}_i$ plus
terms independent of tile $i$. -/
theorem multiSectorRisObj_eq_singleTileObjective
    [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar] [Fintype G₂]
    [DecidableEq L] [DecidableEq G₂]
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ)
    (ι : K → ℝ) (τ : K → ℂ) (i : G₂) :
    multiSectorRisObj sectorUsers Θ Qhat p ι τ =
      multiSectorSingleTileObjective sectorUsers Θ Qhat p ι τ i (stackedTilePatternVec Θ i) +
        ∑ l : L, (2 * (∑ i' ∈ Finset.univ.erase i,
            (tileThetaVec (Θ l) i' ⬝ᵥ sectorTileLinear sectorUsers Qhat p ι τ l i').re) -
          (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, tileThetaVec (Θ l) a ⬝ᵥ
            (sectorTileQuad sectorUsers Qhat p τ l a b *ᵥ star (tileThetaVec (Θ l) b))).re) := by
  have hlin_sum : ∀ l : L, (sectorThetaVec Θ l ⬝ᵥ sectorLinearVec sectorUsers Qhat p ι τ l).re =
      (tileThetaVec (Θ l) i ⬝ᵥ sectorTileLinear sectorUsers Qhat p ι τ l i).re +
        ∑ i' ∈ Finset.univ.erase i,
          (tileThetaVec (Θ l) i' ⬝ᵥ sectorTileLinear sectorUsers Qhat p ι τ l i').re := by
    intro l
    rw [dotProduct, Fintype.sum_prod_type' (fun ab j ↦ sectorThetaVec Θ l (ab, j) *
      sectorLinearVec sectorUsers Qhat p ι τ l (ab, j)), Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Complex.add_re, Complex.re_sum, Complex.re_sum]
    simp only [sectorThetaVec_apply, sectorTileLinear_def, dotProduct, tileThetaVec_apply,
      Complex.re_sum]
  have hquad_split : ∀ l : L, (sectorThetaVec Θ l ⬝ᵥ
          (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l))).re =
        (tileThetaVec (Θ l) i ⬝ᵥ
            (sectorTileQuad sectorUsers Qhat p τ l i i *ᵥ star (tileThetaVec (Θ l) i))).re +
          2 * (tileThetaVec (Θ l) i ⬝ᵥ (∑ i' ∈ Finset.univ.erase i,
            sectorTileQuad sectorUsers Qhat p τ l i i' *ᵥ star (tileThetaVec (Θ l) i'))).re +
          (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, tileThetaVec (Θ l) a ⬝ᵥ
            (sectorTileQuad sectorUsers Qhat p τ l a b *ᵥ star (tileThetaVec (Θ l) b))).re := by
    intro l
    set g : G₂ → G₂ → ℂ := fun a b ↦ tileThetaVec (Θ l) a ⬝ᵥ
      (sectorTileQuad sectorUsers Qhat p τ l a b *ᵥ star (tileThetaVec (Θ l) b))
    have hfull : sectorThetaVec Θ l ⬝ᵥ
          (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l)) =
        ∑ a : G₂, ∑ b : G₂, g a b := by
      rw [dotProduct, Fintype.sum_prod_type' (fun ab a ↦ sectorThetaVec Θ l (ab, a) *
        (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l)) (ab, a)),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
      have hinner : ∀ ab : Mbar × Mbar,
          (sectorQuadMatrix sectorUsers Qhat p τ l *ᵥ star (sectorThetaVec Θ l)) (ab, a) =
            ∑ b : G₂, ∑ cd : Mbar × Mbar,
              sectorTileQuad sectorUsers Qhat p τ l a b ab cd * star (tileThetaVec (Θ l) b cd) := by
        intro ab
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type' (fun cd b ↦
          sectorQuadMatrix sectorUsers Qhat p τ l (ab, a) (cd, b) *
            star (sectorThetaVec Θ l) (cd, b)), Finset.sum_comm]
        simp [sectorTileQuad_apply, sectorThetaVec_apply, tileThetaVec_apply]
      simp_rw [hinner, Finset.mul_sum (s := Finset.univ)]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact Finset.sum_congr (M := ℂ) rfl fun b _ ↦ by
        simp [g, dotProduct, Matrix.mulVec, ← Finset.mul_sum, tileThetaVec_apply]
    have hsplit : ∑ a : G₂, ∑ b : G₂, g a b = g i i + (∑ b ∈ Finset.univ.erase i,
        (g i b + g b i)) + ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, g a b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        (Finset.add_sum_erase Finset.univ (g i) (Finset.mem_univ i)).symm]
      have hrest : ∑ a ∈ Finset.univ.erase i, ∑ b : G₂, g a b = (∑ a ∈ Finset.univ.erase i, g a i) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, g a b := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦
          (Finset.add_sum_erase Finset.univ (g a) (Finset.mem_univ i)).symm
      rw [hrest, Finset.sum_add_distrib]; ring
    have hcross : (∑ b ∈ Finset.univ.erase i, (g i b + g b i)).re =
        2 * (tileThetaVec (Θ l) i ⬝ᵥ (∑ i' ∈ Finset.univ.erase i,
          sectorTileQuad sectorUsers Qhat p τ l i i' *ᵥ star (tileThetaVec (Θ l) i'))).re := by
      have hpair : ∑ b ∈ Finset.univ.erase i, (g i b + g b i) =
          ∑ b ∈ Finset.univ.erase i, (g i b + star (g i b)) :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [show g b i = star (g i b) by
            simpa [g] using congrArg star (sectorTileQuad_conj_symm sectorUsers Qhat p τ l i b
              (tileThetaVec (Θ l) i) (tileThetaVec (Θ l) b))]
      rw [hpair, dotProduct_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [g, two_mul]
    rw [hfull, hsplit, Complex.add_re, Complex.add_re, hcross]
  have hchi_dot : (stackedTilePatternVec Θ i ⬝ᵥ stackedTileChi sectorUsers Θ Qhat p ι τ i).re =
      ∑ l : L, ((tileThetaVec (Θ l) i ⬝ᵥ sectorTileLinear sectorUsers Qhat p ι τ l i).re -
        (tileThetaVec (Θ l) i ⬝ᵥ (∑ i' ∈ Finset.univ.erase i,
          sectorTileQuad sectorUsers Qhat p τ l i i' *ᵥ star (tileThetaVec (Θ l) i'))).re) := by
    rw [dotProduct, Fintype.sum_prod_type' (fun ab l ↦
      stackedTilePatternVec Θ i (ab, l) * stackedTileChi sectorUsers Θ Qhat p ι τ i (ab, l)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [stackedTilePatternVec_apply, stackedTileChi_def, multiSectorTileChi_def,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]; rfl
  have hblk_dot : (stackedTilePatternVec Θ i ⬝ᵥ
        (stackedTileQuadMatrix sectorUsers Qhat p τ i *ᵥ star (stackedTilePatternVec Θ i))).re =
      ∑ l : L, (tileThetaVec (Θ l) i ⬝ᵥ
        (sectorTileQuad sectorUsers Qhat p τ l i i *ᵥ star (tileThetaVec (Θ l) i))).re := by
    rw [dotProduct, Fintype.sum_prod_type' (fun ab l ↦ stackedTilePatternVec Θ i (ab, l) *
        (stackedTileQuadMatrix sectorUsers Qhat p τ i *ᵥ star (stackedTilePatternVec Θ i))
          (ab, l)), Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmv : ∀ ab : Mbar × Mbar, (stackedTileQuadMatrix sectorUsers Qhat p τ i *ᵥ
          star (stackedTilePatternVec Θ i)) (ab, l) =
        (sectorTileQuad sectorUsers Qhat p τ l i i *ᵥ star (tileThetaVec (Θ l) i)) ab := by
      intro ab
      rw [stackedTileQuadMatrix_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        Fintype.sum_prod_type' (fun cd l' ↦
          (Matrix.blockDiagonal fun l₀ : L ↦ sectorTileQuad sectorUsers Qhat p τ l₀ i i)
            (ab, l) (cd, l') * star (stackedTilePatternVec Θ i) (cd, l')),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp [Matrix.blockDiagonal_apply, stackedTilePatternVec_apply]
    simp_rw [hmv, stackedTilePatternVec_apply]; rfl
  rw [multiSectorRisObj_def, multiSectorSingleTileObjective_def, hchi_dot, hblk_dot,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hlin_sum l, hquad_split l]; ring

/-- Reshapes $\ddot{\bm{\theta}}_i = \mathrm{vec}([\mathbf{\Theta}_{1,i}^T, \ldots,
\mathbf{\Theta}_{L,i}^T]) \in \mathbb{C}^{L\bar{M}^2}$ into the
$\bar{M} \times (L \bar{M})$ matrix $[\mathbf{\Theta}_{1,i}^T, \ldots,
\mathbf{\Theta}_{L,i}^T]$ via `Matrix.unvecCol` (Eq. `(34b)`). -/
def unvecMultiSector (v : (Mbar × Mbar) × L → ℂ) : Matrix Mbar (Mbar × L) ℂ :=
  Matrix.unvecCol fun p : (Mbar × L) × Mbar ↦ v ((p.1.1, p.2), p.1.2)

theorem unvecMultiSector_def (v : (Mbar × Mbar) × L → ℂ) :
    unvecMultiSector v =
      Matrix.unvecCol fun p : (Mbar × L) × Mbar ↦ v ((p.1.1, p.2), p.1.2) := by
  rfl

@[simp]
theorem unvecMultiSector_apply (v : (Mbar × Mbar) × L → ℂ) (a : Mbar) (bl : Mbar × L) :
    unvecMultiSector v a bl = v ((bl.1, a), bl.2) := by
  rfl

/-- Unvectorizing $\ddot{\bm{\theta}}_i$ yields $[\mathbf{\Theta}_{1,i}^T, \ldots,
\mathbf{\Theta}_{L,i}^T]$. -/
theorem unvecMultiSector_stackedTilePatternVec (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    unvecMultiSector (stackedTilePatternVec Θ i) =
      Matrix.of fun (a : Mbar) (bl : Mbar × L) ↦ (Θ bl.2 i)ᵀ a bl.1 := by
  ext a ⟨b, l⟩; simp [unvecMultiSector_apply, stackedTilePatternVec_apply, tileThetaVec_apply]

/-- Multi-sector Stiefel constraint equivalence (`eq:constraint_ris_multi`, Eq. `(34b)`):
$\mathrm{unvec}^*(\ddot{\bm{\theta}}_i)\mathrm{unvec}^T(\ddot{\bm{\theta}}_i) =
\mathbf{I}_{\bar{M}} \iff \sum_{l \in \mathcal{L}} \mathbf{\Theta}_{l,i}^H \mathbf{\Theta}_{l,i} =
\mathbf{I}_{\bar{M}}$. -/
theorem multiSectorStiefel_iff_sum_unitary [Fintype L] [Fintype Mbar] [DecidableEq Mbar]
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (i : G₂) :
    (unvecMultiSector (stackedTilePatternVec Θ i)).map star *
        (unvecMultiSector (stackedTilePatternVec Θ i))ᵀ = 1 ↔
      ∑ l : L, (Θ l i)ᴴ * Θ l i = 1 := by
  have hprod : (unvecMultiSector (stackedTilePatternVec Θ i)).map star *
        (unvecMultiSector (stackedTilePatternVec Θ i))ᵀ = ∑ l : L, (Θ l i)ᴴ * Θ l i := by
    rw [unvecMultiSector_stackedTilePatternVec]; ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
  rw [hprod]

/-- Updating tile $i$ across all $L$ sectors with matrices satisfying $\sum_{l \in \mathcal{L}}
(\mathbf{\Theta}_{l,i}^{\mathrm{new}})^H \mathbf{\Theta}_{l,i}^{\mathrm{new}} =
\mathbf{I}_{\bar{M}}$ preserves `IsMultiSectorUnitary`. -/
theorem isMultiSectorUnitary_update [Fintype L] [Fintype Mbar] [DecidableEq Mbar]
    [DecidableEq G₂] {Θ : L → G₂ → Matrix Mbar Mbar ℂ} (hΘ : IsMultiSectorUnitary Θ)
    (i : G₂) {Θ_i_new : L → Matrix Mbar Mbar ℂ}
    (hnew : ∑ l : L, (Θ_i_new l)ᴴ * Θ_i_new l = 1) :
    IsMultiSectorUnitary (fun l j ↦ if j = i then Θ_i_new l else Θ l j) := by
  rw [isMultiSectorUnitary_iff]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hnew
  · simp [hj, (isMultiSectorUnitary_iff Θ).mp hΘ j]

theorem fpSurrogate_eq_add_inv_log_mul_risObj [Fintype L] [Fintype K] [Fintype N]
    [Fintype Mbar] [Fintype G₂] (σ'sq : ℝ) (sectorUsers : L → Finset K)
    (Θ : L → G₂ → Matrix Mbar Mbar ℂ) (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ)
    (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ) :
    fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ =
      (∑ l : L, ∑ k ∈ sectorUsers l,
        (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k - Complex.normSq (τ k) * σ'sq))) +
      (Real.log 2)⁻¹ * multiSectorRisObj sectorUsers Θ Qhat p ι τ := by
  rw [fpSurrogate_def]
  have hsplit : ∀ l : L,
      ∑ k ∈ sectorUsers l, (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k +
        2 * Real.sqrt (1 + ι k) * (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ k) * userTotalSignalPlusNoise σ'sq Θ Qhat p l k)) =
      (∑ k ∈ sectorUsers l,
        (Real.logb 2 (1 + ι k) + (Real.log 2)⁻¹ * (-ι k - Complex.normSq (τ k) * σ'sq))) +
      (Real.log 2)⁻¹ * ∑ k ∈ sectorUsers l, (2 * Real.sqrt (1 + ι k) *
        (star (τ k) * effectiveUserChannel Θ Qhat l k (p k)).re -
        Complex.normSq (τ k) *
          ∑ k' : K, Complex.normSq (effectiveUserChannel Θ Qhat l k (p k'))) := by
    intro l
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userTotalSignalPlusNoise_def]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [fpSurrogate_risTerm_eq_quadForm, ← multiSectorRisObj_def]

/-- Multi-sector block-coordinate ascent monotonicity (Step S5): updating tile $i$ across all
$L$ sectors to $\{\mathbf{\Theta}_{l,i}'\}_{l \in \mathcal{L}}$ without decreasing
`multiSectorSingleTileObjective` never decreases either `multiSectorRisObj` or `fpSurrogate`. -/
theorem multiSectorSingleTileUpdate_monotone [Fintype L] [Fintype K] [Fintype N] [Fintype Mbar]
    [Fintype G₂] [DecidableEq L] [DecidableEq G₂] {σ'sq : ℝ}
    (sectorUsers : L → Finset K) (Θ : L → G₂ → Matrix Mbar Mbar ℂ)
    (Qhat : K → G₂ → Matrix N (Mbar × Mbar) ℂ) (p : K → N → ℂ) (ι : K → ℝ) (τ : K → ℂ)
    (i : G₂) (Θ_i_new : L → Matrix Mbar Mbar ℂ)
    (hstep :
      multiSectorSingleTileObjective sectorUsers Θ Qhat p ι τ i (stackedTilePatternVec Θ i) ≤
        multiSectorSingleTileObjective sectorUsers Θ Qhat p ι τ i
          (stackedTilePatternVec (fun l j ↦ if j = i then Θ_i_new l else Θ l j) i)) :
    let Θ' : L → G₂ → Matrix Mbar Mbar ℂ := fun l j ↦ if j = i then Θ_i_new l else Θ l j
    multiSectorRisObj sectorUsers Θ Qhat p ι τ ≤ multiSectorRisObj sectorUsers Θ' Qhat p ι τ ∧
      fpSurrogate σ'sq sectorUsers Θ Qhat p ι τ ≤
        fpSurrogate σ'sq sectorUsers Θ' Qhat p ι τ := by
  intro Θ'
  have hchi : ∀ l : L,
      multiSectorTileChi sectorUsers Θ' Qhat p ι τ l i =
        multiSectorTileChi sectorUsers Θ Qhat p ι τ l i := by
    intro l
    rw [multiSectorTileChi_def, multiSectorTileChi_def]
    congr 1
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
    have hupd : Θ' l i' = Θ l i' := by simp [Θ', hne]
    simp [tileThetaVec_def, hupd]
  have hstchi :
      stackedTileChi sectorUsers Θ' Qhat p ι τ i = stackedTileChi sectorUsers Θ Qhat p ι τ i := by
    ext ⟨ab, l⟩
    simp [stackedTileChi_def, hchi l]
  have hobj :
      multiSectorSingleTileObjective sectorUsers Θ' Qhat p ι τ i (stackedTilePatternVec Θ' i) =
        multiSectorSingleTileObjective sectorUsers Θ Qhat p ι τ i (stackedTilePatternVec Θ' i) := by
    rw [multiSectorSingleTileObjective_def, multiSectorSingleTileObjective_def, hstchi]
  have hrest :
      ∑ l : L, (2 * (∑ i' ∈ Finset.univ.erase i,
          (tileThetaVec (Θ l) i' ⬝ᵥ sectorTileLinear sectorUsers Qhat p ι τ l i').re) -
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, tileThetaVec (Θ l) a ⬝ᵥ
          (sectorTileQuad sectorUsers Qhat p τ l a b *ᵥ star (tileThetaVec (Θ l) b))).re) =
      ∑ l : L, (2 * (∑ i' ∈ Finset.univ.erase i,
          (tileThetaVec (Θ' l) i' ⬝ᵥ sectorTileLinear sectorUsers Qhat p ι τ l i').re) -
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, tileThetaVec (Θ' l) a ⬝ᵥ
          (sectorTileQuad sectorUsers Qhat p τ l a b *ᵥ star (tileThetaVec (Θ' l) b))).re) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
      have hupd : Θ' l i' = Θ l i' := by simp [Θ', hne]
      simp [tileThetaVec_def, hupd]
    · congr 1
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have ha_ne : a ≠ i := Finset.ne_of_mem_erase ha
      have hb_ne : b ≠ i := Finset.ne_of_mem_erase hb
      have hupda : Θ' l a = Θ l a := by simp [Θ', ha_ne]
      have hupdb : Θ' l b = Θ l b := by simp [Θ', hb_ne]
      simp [tileThetaVec_def, hupda, hupdb]
  have hris :
      multiSectorRisObj sectorUsers Θ Qhat p ι τ ≤ multiSectorRisObj sectorUsers Θ' Qhat p ι τ := by
    rw [multiSectorRisObj_eq_singleTileObjective sectorUsers Θ Qhat p ι τ i,
      multiSectorRisObj_eq_singleTileObjective sectorUsers Θ' Qhat p ι τ i]
    linarith
  refine ⟨hris, ?_⟩
  rw [fpSurrogate_eq_add_inv_log_mul_risObj, fpSurrogate_eq_add_inv_log_mul_risObj]
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hris hlog2)

end MultiSectorQuadraticReformulation

end Papers.arxiv_2403_18087
