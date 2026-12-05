module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenghong Bian, Kaitao Meng, Huihui Wu,
   Yumeng Zhang, Deniz Gunduz, "CRC-Assisted Channel Codes for Integrated Passive Sensing and
   Communications", arXiv:2411.05531 (v1), https://arxiv.org/abs/2411.05531v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_05531/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Independence.Integration
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# SIMO-OFDM System Model, Sensing Pipeline, and RCS Estimation

Formalizes the SIMO-OFDM passive ISAC system model, performance metrics, and parameter sensing
pipeline from Sections II and III.C of Bian, Meng, Wu, Zhang, and Gündüz, *CRC-Assisted Channel
Codes for Integrated Passive Sensing and Communications* (`arXiv:2411.05531v1`).

## Main declarations

* `Papers.arxiv_2411_05531.delayGrid`, `dopplerGrid`, `delayDopplerGrid`: the discrete
  delay-Doppler parameter grids and their cardinalities (`card_delayDopplerGrid`,
  `zero_mem_delayDopplerGrid`).
* `Papers.arxiv_2411_05531.simoOfdmSignal`, `simoOfdmReceived`, `reconstructedChannel`:
  multi-target SIMO-OFDM frequency-domain received signal and reconstructed CSI.
* `Papers.arxiv_2411_05531.pilot_snr_eq_inv_sigma_sq`: exact pilot SNR identity
  $\mathrm{SNR}_p = 1 / \sigma_p^2$ under unit-energy pilots and $\mathcal{CN}(0, 1/L)$ RCS gains.
* `Papers.arxiv_2411_05531.packetErrorRate`, `overallMse`: communication PER and normalized
  sensing MSE metrics with basic bounds (`packetErrorRate_nonneg`, `packetErrorRate_le_one`,
  `overallMse_nonneg`).
* `Papers.arxiv_2411_05531.musicCovariance`, `musicSpectrum`: MUSIC sample covariance matrix
  (proved Hermitian positive semidefinite in `musicCovariance_posSemidef`) and pseudospectrum.
* `Papers.arxiv_2411_05531.spatialFilter`, `dataSubstitute`, `dataEqualize`: spatial filtering,
  CRC-guided data substitution, and equalization, together with Remark 1 (`doppler_phase_scaling`)
  and Remark 2 (`dataSubstitute_all_failed_zero`).
* `Papers.arxiv_2411_05531.rcsMmseEstimator`, `rcsMmseEstimator_woodbury_eq`: RCS MMSE
  estimation formula, its well-posedness (`rcsMmse_gram_posDef`), and its Woodbury dual identity.

## Source correspondence

* Section II (`sec:System_Model`, `main.tex:111-218`): Eqs. `equ:est_dd`, `equ:real_dd`,
  `equ:simo_channel`, `equ:def_snr`, `equ:real_yd`, `equ:def_csi`, `equ:per_define`,
  `equ:individual_mse`, `equ:overall_mse`.
* Section III.C (`sec:sense_alg`, `main.tex:448-567`): Eqs. `equ:music_alg`, `eqqu:def_tilde_Z`,
  `equ:def_tilde_Z`, `equ:def_Z`, `equ:real_y`, `equ:gen_s`, `equ:est_alpha`, and Remarks 1–2
  (`main.tex:533-539`).

## Formalization Notes

* Section II.A (`equ:est_dd`, `main.tex:126`) prints `m_\ell \in \{-M_p/2, \ldots, -M_p/2 - 1\}`
  instead of `M_p/2 - 1` (corrected in `equ:real_dd`, `main.tex:135`).
* Section II.C (`main.tex:192`) verbally describes `\bm{1}(\bm{b}_b \neq \hat{\bm{b}}_b)` in
  `equ:per_define` as 1 when the sequences are identical rather than distinct.
* Section III.C (`equ:est_alpha`, `main.tex:562`) writes the MMSE estimator for unit-covariance RCS
  `R_\alpha = I_L`; under `R_\alpha = (1/L) I_L` (`main.tex:161`), the noise covariance term scales
  by `L`. Both `rcsMmseEstimator` and the general-prior form are verified here.
-/

public section

namespace Papers.arxiv_2411_05531

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

/-! ### Delay-Doppler grids and phase factors -/

/-- The delay index grid $\{0, \ldots, N_G - 1\} \subset \mathbb{Z}$. -/
def delayGrid (N_G : ℕ) : Finset ℤ :=
  Finset.Ico 0 (N_G : ℤ)

theorem delayGrid_def (N_G : ℕ) : delayGrid N_G = Finset.Ico 0 (N_G : ℤ) := by rfl

@[simp]
theorem mem_delayGrid {N_G : ℕ} {n : ℤ} :
    n ∈ delayGrid N_G ↔ 0 ≤ n ∧ n < (N_G : ℤ) := by
  simp [delayGrid_def]

@[simp]
theorem card_delayGrid (N_G : ℕ) : (delayGrid N_G).card = N_G := by
  rw [delayGrid_def, Int.card_Ico]
  omega

/-- The symmetric Doppler index grid $\{-M/2, \ldots, M/2 - 1\} \subset \mathbb{Z}$ for even $M$. -/
def dopplerGrid (M : ℕ) : Finset ℤ :=
  Finset.Ico (-(M / 2 : ℕ) : ℤ) ((M / 2 : ℕ) : ℤ)

theorem dopplerGrid_def (M : ℕ) :
    dopplerGrid M = Finset.Ico (-(M / 2 : ℕ) : ℤ) ((M / 2 : ℕ) : ℤ) := by rfl

@[simp]
theorem mem_dopplerGrid {M : ℕ} {v : ℤ} :
    v ∈ dopplerGrid M ↔ -((M / 2 : ℕ) : ℤ) ≤ v ∧ v < ((M / 2 : ℕ) : ℤ) := by
  simp [dopplerGrid_def]

/-- For even $M$, the symmetric Doppler grid has cardinality exactly $M$. -/
theorem card_dopplerGrid {M : ℕ} (hM : Even M) : (dopplerGrid M).card = M := by
  rw [dopplerGrid_def, Int.card_Ico]
  obtain ⟨k, rfl⟩ := hM
  omega

/-- The two-dimensional delay-Doppler index grid
$\{0, \ldots, N_G - 1\} \times \{-M/2, \ldots, M/2 - 1\}$. -/
def delayDopplerGrid (N_G M : ℕ) : Finset (ℤ × ℤ) :=
  delayGrid N_G ×ˢ dopplerGrid M

theorem delayDopplerGrid_def (N_G M : ℕ) :
    delayDopplerGrid N_G M = delayGrid N_G ×ˢ dopplerGrid M := by rfl

@[simp]
theorem mem_delayDopplerGrid {N_G M : ℕ} {p : ℤ × ℤ} :
    p ∈ delayDopplerGrid N_G M ↔ p.1 ∈ delayGrid N_G ∧ p.2 ∈ dopplerGrid M := by
  simp [delayDopplerGrid_def]

/-- For even $M$, the delay-Doppler grid has cardinality $N_G M$. -/
theorem card_delayDopplerGrid {N_G M : ℕ} (hM : Even M) :
    (delayDopplerGrid N_G M).card = N_G * M := by
  rw [delayDopplerGrid_def, Finset.card_product, card_delayGrid, card_dopplerGrid hM]

/-- The origin $(0, 0)$ lies in the delay-Doppler grid whenever $1 \le N_G$ and $2 \le M$. -/
theorem zero_mem_delayDopplerGrid {N_G M : ℕ} (hNG : 1 ≤ N_G) (hM : 2 ≤ M) :
    ((0 : ℤ), (0 : ℤ)) ∈ delayDopplerGrid N_G M := by
  rw [mem_delayDopplerGrid, mem_delayGrid, mem_dopplerGrid]
  refine ⟨⟨le_rfl, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Complex delay phase factor $e^{-j 2\pi n_\ell n / N}$. -/
noncomputable def delayPhase (N : ℕ) (n_l : ℤ) (n : Fin N) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (n_l : ℝ) * (n.val : ℝ) / (N : ℝ)))

theorem delayPhase_def (N : ℕ) (n_l : ℤ) (n : Fin N) :
    delayPhase N n_l n =
      Complex.exp (-Complex.I * (2 * Real.pi * (n_l : ℝ) * (n.val : ℝ) / (N : ℝ))) := by rfl

/-- Complex Doppler phase factor $e^{j 2\pi m_\ell m / M}$. -/
noncomputable def dopplerPhase (M : ℕ) (m_l : ℤ) (m : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (m_l : ℝ) * (m : ℝ) / (M : ℝ)))

theorem dopplerPhase_def (M : ℕ) (m_l : ℤ) (m : ℕ) :
    dopplerPhase M m_l m =
      Complex.exp (Complex.I * (2 * Real.pi * (m_l : ℝ) * (m : ℝ) / (M : ℝ))) := by rfl

/-- Complex ULA AoA phase factor $e^{j \pi r \cos(\theta_\ell)}$ for half-wavelength spacing. -/
noncomputable def aoaPhase (θ : ℝ) (r : ℕ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi * (r : ℝ) * Real.cos θ))

theorem aoaPhase_def (θ : ℝ) (r : ℕ) :
    aoaPhase θ r = Complex.exp (Complex.I * (Real.pi * (r : ℝ) * Real.cos θ)) := by rfl

/-- The uniform linear array steering vector $\bm{a}(\psi) \in \mathbb{C}^{N_r}$. -/
noncomputable def ulaSteeringVector (N_r : ℕ) (ψ : ℝ) : Fin N_r → ℂ :=
  fun r ↦ aoaPhase ψ r.val

theorem ulaSteeringVector_def (N_r : ℕ) (ψ : ℝ) :
    ulaSteeringVector N_r ψ = fun r ↦ aoaPhase ψ r.val := by rfl

@[simp]
theorem ulaSteeringVector_apply (N_r : ℕ) (ψ : ℝ) (r : Fin N_r) :
    ulaSteeringVector N_r ψ r = aoaPhase ψ r.val := by rfl

@[simp]
theorem norm_delayPhase (N : ℕ) (n_l : ℤ) (n : Fin N) : ‖delayPhase N n_l n‖ = 1 := by
  rw [delayPhase_def]
  have harg : -Complex.I * (2 * Real.pi * (n_l : ℝ) * (n.val : ℝ) / (N : ℝ)) =
      ((-(2 * Real.pi * (n_l : ℝ) * (n.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem norm_dopplerPhase (M : ℕ) (m_l : ℤ) (m : ℕ) : ‖dopplerPhase M m_l m‖ = 1 := by
  rw [dopplerPhase_def]
  have harg : Complex.I * (2 * Real.pi * (m_l : ℝ) * (m : ℝ) / (M : ℝ)) =
      ((2 * Real.pi * (m_l : ℝ) * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem norm_aoaPhase (θ : ℝ) (r : ℕ) : ‖aoaPhase θ r‖ = 1 := by
  rw [aoaPhase_def]
  have harg : Complex.I * (Real.pi * (r : ℝ) * Real.cos θ) =
      ((Real.pi * (r : ℝ) * Real.cos θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Scaling property for Doppler estimation (Remark 1): when $M_{\mathrm{tot}} = r M$ with
$r \ge 1$, the Doppler phase at index $m_\ell$ on resolution $M$ coincides with the phase at
scaled index $r m_\ell$ on resolution $r M$. -/
theorem doppler_phase_scaling {M r : ℕ} (hM : 0 < M) (hr : 0 < r) (m_l : ℤ) (m : ℕ) :
    dopplerPhase M m_l m = dopplerPhase (r * M) ((r : ℤ) * m_l) m := by
  rw [dopplerPhase_def, dopplerPhase_def]
  congr 1
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  push_cast
  field_simp [hMC, hrC]

/-! ### SIMO-OFDM channel model and pilot SNR identity -/

/-- Noiseless received SIMO-OFDM signal $S[r, n, m]$ across $L$ targets. -/
noncomputable def simoOfdmSignal {N_r N M_sym L : ℕ} (M : ℕ)
    (α : Fin L → ℂ) (n_t m_t : Fin L → ℤ) (θ : Fin L → ℝ)
    (X : Fin N → Fin M_sym → ℂ) (r : Fin N_r) (n : Fin N) (m : Fin M_sym) : ℂ :=
  ∑ l : Fin L,
    α l * X n m * delayPhase N (n_t l) n * dopplerPhase M (m_t l) m.val * aoaPhase (θ l) r.val

theorem simoOfdmSignal_def {N_r N M_sym L : ℕ} (M : ℕ)
    (α : Fin L → ℂ) (n_t m_t : Fin L → ℤ) (θ : Fin L → ℝ)
    (X : Fin N → Fin M_sym → ℂ) (r : Fin N_r) (n : Fin N) (m : Fin M_sym) :
    simoOfdmSignal M α n_t m_t θ X r n m =
      ∑ l : Fin L, α l * X n m * delayPhase N (n_t l) n *
        dopplerPhase M (m_t l) m.val * aoaPhase (θ l) r.val := by rfl

/-- Noisy received SIMO-OFDM signal $Y[r, n, m] = S[r, n, m] + W[r, n, m]$. -/
noncomputable def simoOfdmReceived {N_r N M_sym L : ℕ} (M : ℕ)
    (α : Fin L → ℂ) (n_t m_t : Fin L → ℤ) (θ : Fin L → ℝ)
    (X : Fin N → Fin M_sym → ℂ) (W : Fin N_r → Fin N → Fin M_sym → ℂ)
    (r : Fin N_r) (n : Fin N) (m : Fin M_sym) : ℂ :=
  simoOfdmSignal M α n_t m_t θ X r n m + W r n m

theorem simoOfdmReceived_def {N_r N M_sym L : ℕ} (M : ℕ)
    (α : Fin L → ℂ) (n_t m_t : Fin L → ℤ) (θ : Fin L → ℝ)
    (X : Fin N → Fin M_sym → ℂ) (W : Fin N_r → Fin N → Fin M_sym → ℂ)
    (r : Fin N_r) (n : Fin N) (m : Fin M_sym) :
    simoOfdmReceived M α n_t m_t θ X W r n m =
      simoOfdmSignal M α n_t m_t θ X r n m + W r n m := by rfl

/-- Reconstructed SIMO-OFDM channel estimate $\hat{H}_d[r, n, m]$ from estimated target
parameters $\{\hat{\alpha}_\ell, \hat{n}_\ell, \hat{m}_\ell, \hat{\theta}_\ell\}$. -/
noncomputable def reconstructedChannel {N_r N M_d L : ℕ} (M : ℕ)
    (α_hat : Fin L → ℂ) (n_hat m_hat : Fin L → ℤ) (θ_hat : Fin L → ℝ)
    (r : Fin N_r) (n : Fin N) (m : Fin M_d) : ℂ :=
  ∑ l : Fin L,
    α_hat l * delayPhase N (n_hat l) n * dopplerPhase M (m_hat l) m.val * aoaPhase (θ_hat l) r.val

theorem reconstructedChannel_def {N_r N M_d L : ℕ} (M : ℕ)
    (α_hat : Fin L → ℂ) (n_hat m_hat : Fin L → ℤ) (θ_hat : Fin L → ℝ)
    (r : Fin N_r) (n : Fin N) (m : Fin M_d) :
    reconstructedChannel M α_hat n_hat m_hat θ_hat r n m =
      ∑ l : Fin L, α_hat l * delayPhase N (n_hat l) n *
        dopplerPhase M (m_hat l) m.val * aoaPhase (θ_hat l) r.val := by rfl

/-- Target-indexed basis signal $S_\ell[r, n, m]$ used for RCS estimation. -/
noncomputable def rcsBasisSignal {N_r N M_sym : ℕ} (M : ℕ)
    (n_l m_l : ℤ) (θ_l : ℝ) (X : Fin N → Fin M_sym → ℂ)
    (r : Fin N_r) (n : Fin N) (m : Fin M_sym) : ℂ :=
  X n m * delayPhase N n_l n * dopplerPhase M m_l m.val * aoaPhase θ_l r.val

theorem rcsBasisSignal_def {N_r N M_sym : ℕ} (M : ℕ)
    (n_l m_l : ℤ) (θ_l : ℝ) (X : Fin N → Fin M_sym → ℂ)
    (r : Fin N_r) (n : Fin N) (m : Fin M_sym) :
    rcsBasisSignal M n_l m_l θ_l X r n m =
      X n m * delayPhase N n_l n * dopplerPhase M m_l m.val * aoaPhase θ_l r.val := by rfl

/-- The multi-target SIMO-OFDM signal is the linear combination of target basis signals weighted
by the RCS vector $\bm{\alpha}$. -/
theorem simoOfdmSignal_eq_sum_rcsBasis {N_r N M_sym L : ℕ} (M : ℕ)
    (α : Fin L → ℂ) (n_t m_t : Fin L → ℤ) (θ : Fin L → ℝ)
    (X : Fin N → Fin M_sym → ℂ) (r : Fin N_r) (n : Fin N) (m : Fin M_sym) :
    simoOfdmSignal M α n_t m_t θ X r n m =
      ∑ l : Fin L, α l * rcsBasisSignal M (n_t l) (m_t l) (θ l) X r n m := by
  simp only [simoOfdmSignal_def, rcsBasisSignal_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Squared Frobenius norm of a 3D SIMO-OFDM tensor
$\bm{A} \in \mathbb{C}^{N_r \times N \times M_s}$. -/
noncomputable def tensorFrobNormSq {N_r N M_s : ℕ}
    (A : Fin N_r → Fin N → Fin M_s → ℂ) : ℝ :=
  ∑ r : Fin N_r, ∑ n : Fin N, ∑ m : Fin M_s, ‖A r n m‖ ^ 2

theorem tensorFrobNormSq_def {N_r N M_s : ℕ}
    (A : Fin N_r → Fin N → Fin M_s → ℂ) :
    tensorFrobNormSq A = ∑ r : Fin N_r, ∑ n : Fin N, ∑ m : Fin M_s, ‖A r n m‖ ^ 2 := by rfl

private lemma complex_norm_sq_eq_re_mul_conj (z : ℂ) :
    ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_re _).symm

private lemma complex_norm_sq_sum_eq_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i * conj (f j)).re := by
  rw [complex_norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

/-- Exact pilot SNR identity: under uncorrelated zero-mean RCS gains with variance $1/L$
independent of the pilot signal, average pilot symbol energy $\mathbb{E}\|\bm{X}_{p,m}\|_2^2 = N$,
and i.i.d. AWGN with per-entry variance $\sigma_p^2 > 0$, the ratio of expected squared Frobenius
norms equals $1 / \sigma_p^2$. -/
theorem pilot_snr_eq_inv_sigma_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_r N M_p L : ℕ} (M : ℕ)
    (hNr : 0 < N_r) (hN : 0 < N) (hMp : 0 < M_p) (hL : 0 < L)
    (n_t m_t : Fin L → ℤ) (θ : Fin L → ℝ)
    (α : Fin L → Ω → ℂ) (X_p : Fin N → Fin M_p → Ω → ℂ)
    (W_p : Fin N_r → Fin N → Fin M_p → Ω → ℂ) {σ_p : ℝ} (hσ : 0 < σ_p)
    (hα_meas : ∀ l, AEStronglyMeasurable (α l) μ)
    (hX_meas : ∀ n m, AEStronglyMeasurable (X_p n m) μ)
    (hα_int : ∀ l l', Integrable (fun ω ↦ α l ω * conj (α l' ω)) μ)
    (hX_int : ∀ n m, Integrable (fun ω ↦ ‖X_p n m ω‖ ^ 2) μ)
    (hW_int : ∀ r n m, Integrable (fun ω ↦ ‖W_p r n m ω‖ ^ 2) μ)
    (hα_indep_X : ∀ l l' n m,
      IndepFun (fun ω ↦ α l ω * conj (α l' ω)) (fun ω ↦ ‖X_p n m ω‖ ^ 2) μ)
    (hα_cov : ∀ l l',
      ∫ ω, α l ω * conj (α l' ω) ∂μ = if l = l' then ((1 / (L : ℝ) : ℝ) : ℂ) else 0)
    (hX_energy : ∀ m : Fin M_p,
      ∫ ω, (∑ n : Fin N, ‖X_p n m ω‖ ^ 2) ∂μ = (N : ℝ))
    (hW_var : ∀ r n m, ∫ ω, ‖W_p r n m ω‖ ^ 2 ∂μ = σ_p ^ 2) :
    (∫ ω, tensorFrobNormSq (simoOfdmSignal (N_r := N_r) M (fun l ↦ α l ω) n_t m_t θ
        (fun n m ↦ X_p n m ω)) ∂μ) /
      (∫ ω, tensorFrobNormSq (fun r n m ↦ W_p r n m ω) ∂μ) = 1 / σ_p ^ 2 := by
  have hS_pt : ∀ (r : Fin N_r) (n : Fin N) (m : Fin M_p) (ω : Ω),
      let φ : Fin L → ℂ := fun l ↦
        delayPhase N (n_t l) n * dopplerPhase M (m_t l) m.val * aoaPhase (θ l) r.val
      ‖simoOfdmSignal M (fun l ↦ α l ω) n_t m_t θ (fun n' m' ↦ X_p n' m' ω) r n m‖ ^ 2 =
      ∑ l : Fin L, ∑ l' : Fin L,
        ((α l ω * conj (α l' ω)) * (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l')))).re := by
    intro r n m ω φ
    have hsum : simoOfdmSignal M (fun l ↦ α l ω) n_t m_t θ (fun n' m' ↦ X_p n' m' ω) r n m =
        ∑ l : Fin L, α l ω * X_p n m ω * φ l := by
      simp only [simoOfdmSignal_def, φ]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsum, complex_norm_sq_sum_eq_re]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    congr 1
    have hXsq : X_p n m ω * conj (X_p n m ω) = ((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (α l ω * X_p n m ω * φ l) * conj (α l' ω * X_p n m ω * φ l')
        = (α l ω * conj (α l' ω)) * ((X_p n m ω * conj (X_p n m ω)) * (φ l * conj (φ l'))) := by
            simp only [map_mul]
            ring
      _ = (α l ω * conj (α l' ω)) * (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l'))) := by
            rw [hXsq]
  have hterm_cint : ∀ (r : Fin N_r) (n : Fin N) (m : Fin M_p) (l l' : Fin L),
      let φ : Fin L → ℂ := fun k ↦
        delayPhase N (n_t k) n * dopplerPhase M (m_t k) m.val * aoaPhase (θ k) r.val
      Integrable (fun ω ↦
        (α l ω * conj (α l' ω)) *
          (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l')))) μ := by
    intro r n m l l' φ
    have hind : IndepFun (fun ω ↦ α l ω * conj (α l' ω))
        (fun ω ↦ ((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ)) μ :=
      (hα_indep_X l l' n m).comp measurable_id Complex.continuous_ofReal.measurable
    have h1 := hind.integrable_mul (hα_int l l') (hX_int n m).ofReal
    exact (h1.mul_const (φ l * conj (φ l'))).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.mul_apply]
        ring)
  have hS_entry : ∀ (r : Fin N_r) (n : Fin N) (m : Fin M_p),
      ∫ ω, ‖simoOfdmSignal M (fun l ↦ α l ω) n_t m_t θ
        (fun n' m' ↦ X_p n' m' ω) r n m‖ ^ 2 ∂μ =
      ∫ ω, ‖X_p n m ω‖ ^ 2 ∂μ := by
    intro r n m
    let φ : Fin L → ℂ := fun l ↦
      delayPhase N (n_t l) n * dopplerPhase M (m_t l) m.val * aoaPhase (θ l) r.val
    have hφ_norm : ∀ l, ‖φ l‖ = 1 := fun l ↦ by simp [φ]
    have hterm_int : ∀ l l' : Fin L,
        Integrable (fun ω ↦
          ((α l ω * conj (α l' ω)) *
            (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l')))).re) μ :=
      fun l l' ↦ Complex.reCLM.integrable_comp (hterm_cint r n m l l')
    simp_rw [hS_pt r n m]
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun l' _ ↦ hterm_int l l']
    have hinner : ∀ l : Fin L,
        ∫ ω, ∑ l' : Fin L,
          ((α l ω * conj (α l' ω)) *
            (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l')))).re ∂μ =
        (1 / (L : ℝ)) * ∫ ω, ‖X_p n m ω‖ ^ 2 ∂μ := by
      intro l
      rw [integral_finsetSum _ fun l' _ ↦ hterm_int l l']
      have heach : ∀ l' : Fin L,
          ∫ ω, ((α l ω * conj (α l' ω)) *
            (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l')))).re ∂μ =
          if l = l' then (1 / (L : ℝ)) * ∫ ω, ‖X_p n m ω‖ ^ 2 ∂μ else 0 := by
        intro l'
        have hre :
            ∫ ω, ((α l ω * conj (α l' ω)) *
              (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l')))).re ∂μ =
            (∫ ω, (α l ω * conj (α l' ω)) *
              (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l'))) ∂μ).re :=
          Complex.reCLM.integral_comp_comm (hterm_cint r n m l l')
        rw [hre]
        have hfactor :
            ∫ ω, (α l ω * conj (α l' ω)) *
              (((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) * (φ l * conj (φ l'))) ∂μ =
            (∫ ω, (α l ω * conj (α l' ω)) * ((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) ∂μ) *
              (φ l * conj (φ l')) := by
          rw [← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
        rw [hfactor]
        have hind : IndepFun (fun ω ↦ α l ω * conj (α l' ω))
            (fun ω ↦ ((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ)) μ :=
          (hα_indep_X l l' n m).comp measurable_id Complex.continuous_ofReal.measurable
        have hm1 : AEStronglyMeasurable (fun ω ↦ α l ω * conj (α l' ω)) μ :=
          (hα_meas l).mul (Complex.continuous_conj.comp_aestronglyMeasurable (hα_meas l'))
        have hm2 : AEStronglyMeasurable (fun ω ↦ ((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ)) μ :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable ((hX_meas n m).norm.pow 2)
        rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2, hα_cov l l']
        split_ifs with hll
        · subst hll
          have hφ1 : φ l * conj (φ l) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ_norm l]
            simp
          have hofR : ∫ ω, ((‖X_p n m ω‖ ^ 2 : ℝ) : ℂ) ∂μ =
              ((∫ ω, ‖X_p n m ω‖ ^ 2 ∂μ : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm (hX_int n m)
          rw [hφ1, mul_one, hofR]
          simp
        · simp
      simp_rw [heach]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
    field_simp [hLne]
  have hS_entry_int : ∀ (r : Fin N_r) (n : Fin N) (m : Fin M_p),
      Integrable (fun ω ↦ ‖simoOfdmSignal M (fun l ↦ α l ω) n_t m_t θ
        (fun n' m' ↦ X_p n' m' ω) r n m‖ ^ 2) μ := by
    intro r n m
    simp_rw [hS_pt r n m]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun l' _ ↦
      Complex.reCLM.integrable_comp (hterm_cint r n m l l')
  have hS_total :
      ∫ ω, tensorFrobNormSq (simoOfdmSignal (N_r := N_r) M (fun l ↦ α l ω) n_t m_t θ
        (fun n m ↦ X_p n m ω)) ∂μ = (N_r : ℝ) * (M_p : ℝ) * (N : ℝ) := by
    simp only [tensorFrobNormSq_def]
    rw [integral_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hS_entry_int r n m]
    have hinner : ∀ r : Fin N_r,
        ∫ ω, (∑ n : Fin N, ∑ m : Fin M_p,
          ‖simoOfdmSignal M (fun l ↦ α l ω) n_t m_t θ
            (fun n' m' ↦ X_p n' m' ω) r n m‖ ^ 2) ∂μ = (M_p : ℝ) * (N : ℝ) := by
      intro r
      rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hS_entry_int r n m]
      have h1 : ∑ n : Fin N, ∫ ω, (∑ m : Fin M_p,
          ‖simoOfdmSignal M (fun l ↦ α l ω) n_t m_t θ
            (fun n' m' ↦ X_p n' m' ω) r n m‖ ^ 2) ∂μ =
          ∑ n : Fin N, ∑ m : Fin M_p, ∫ ω, ‖X_p n m ω‖ ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_finsetSum _ fun m _ ↦ hS_entry_int r n m]
        exact Finset.sum_congr rfl fun m _ ↦ hS_entry r n m
      rw [h1, Finset.sum_comm]
      have hcol : ∀ m : Fin M_p, (∑ n : Fin N, ∫ ω, ‖X_p n m ω‖ ^ 2 ∂μ) = (N : ℝ) := by
        intro m
        rw [← integral_finsetSum _ fun n _ ↦ hX_int n m, hX_energy m]
      simp_rw [hcol]
      simp
    simp_rw [hinner]
    simp [mul_assoc]
  have hW_total :
      ∫ ω, tensorFrobNormSq (fun r n m ↦ W_p r n m ω) ∂μ =
        (N_r : ℝ) * (N : ℝ) * (M_p : ℝ) * σ_p ^ 2 := by
    simp only [tensorFrobNormSq_def]
    rw [integral_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hW_int r n m]
    have h1 : ∀ r : Fin N_r,
        ∫ ω, (∑ n : Fin N, ∑ m : Fin M_p, ‖W_p r n m ω‖ ^ 2) ∂μ =
          (N : ℝ) * (M_p : ℝ) * σ_p ^ 2 := by
      intro r
      rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hW_int r n m]
      have h2 : ∀ n : Fin N, ∫ ω, (∑ m : Fin M_p, ‖W_p r n m ω‖ ^ 2) ∂μ = (M_p : ℝ) * σ_p ^ 2 := by
        intro n
        rw [integral_finsetSum _ fun m _ ↦ hW_int r n m]
        simp [hW_var]
      simp [h2, mul_assoc]
    simp [h1, mul_assoc]
  rw [hS_total, hW_total]
  have hNr0 : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNr)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hMp0 : (M_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMp)
  have hσ0 : σ_p ≠ 0 := ne_of_gt hσ
  field_simp [hNr0, hN0, hMp0, hσ0]

/-! ### Performance metrics (PER and normalized sensing MSE) -/

/-- Packet error rate (PER) across $M_d$ data packets. -/
noncomputable def packetErrorRate {Ω : Type*} [MeasurableSpace Ω] {M_d N_b : ℕ}
    (μ : Measure Ω) (b b_hat : Fin M_d → Ω → Fin N_b → Bool) : ℝ :=
  ∫ ω, (1 / (M_d : ℝ)) *
    ∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0) ∂μ

theorem packetErrorRate_def {Ω : Type*} [MeasurableSpace Ω] {M_d N_b : ℕ}
    (μ : Measure Ω) (b b_hat : Fin M_d → Ω → Fin N_b → Bool) :
    packetErrorRate μ b b_hat =
      ∫ ω, (1 / (M_d : ℝ)) *
        ∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0) ∂μ := by rfl

/-- The packet error rate is non-negative. -/
theorem packetErrorRate_nonneg {Ω : Type*} [MeasurableSpace Ω] {M_d N_b : ℕ}
    (μ : Measure Ω) (b b_hat : Fin M_d → Ω → Fin N_b → Bool) :
    0 ≤ packetErrorRate μ b b_hat := by
  rw [packetErrorRate_def]
  refine integral_nonneg fun ω ↦ mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> norm_num

/-- The packet error rate is at most $1$ on a probability space when $M_d \ge 1$. -/
theorem packetErrorRate_le_one {Ω : Type*} [MeasurableSpace Ω] {M_d N_b : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hMd : 0 < M_d)
    (b b_hat : Fin M_d → Ω → Fin N_b → Bool)
    (hint : Integrable (fun ω ↦ (1 / (M_d : ℝ)) *
      ∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0)) μ) :
    packetErrorRate μ b b_hat ≤ 1 := by
  rw [packetErrorRate_def]
  calc ∫ ω, (1 / (M_d : ℝ)) *
          ∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0) ∂μ
      ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
        refine integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ ?_
        have hsum : (∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0)) ≤ (M_d : ℝ) := by
          calc (∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0))
              ≤ ∑ _ : Fin M_d, (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                split_ifs <;> norm_num
            _ = (M_d : ℝ) := by simp
        have hMdpos : (0 : ℝ) < (M_d : ℝ) := Nat.cast_pos.mpr hMd
        calc (1 / (M_d : ℝ)) * ∑ j : Fin M_d, (if b j ω ≠ b_hat j ω then (1 : ℝ) else 0)
            ≤ (1 / (M_d : ℝ)) * (M_d : ℝ) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := one_div_mul_cancel (ne_of_gt hMdpos)
    _ = 1 := by simp

/-- Normalized delay MSE across $L$ targets. -/
noncomputable def normalizedDelayMse {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (N_G : ℕ) (n_t n_hat : Fin L → Ω → ℤ) : ℝ :=
  ∫ ω, ∑ l : Fin L, ((n_t l ω - n_hat l ω : ℤ) : ℝ) ^ 2 / (N_G : ℝ) ^ 2 ∂μ

theorem normalizedDelayMse_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (N_G : ℕ) (n_t n_hat : Fin L → Ω → ℤ) :
    normalizedDelayMse μ N_G n_t n_hat =
      ∫ ω, ∑ l : Fin L, ((n_t l ω - n_hat l ω : ℤ) : ℝ) ^ 2 / (N_G : ℝ) ^ 2 ∂μ := by rfl

/-- Normalized Doppler MSE across $L$ targets. -/
noncomputable def normalizedDopplerMse {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (M : ℕ) (m_t m_hat : Fin L → Ω → ℤ) : ℝ :=
  ∫ ω, ∑ l : Fin L, ((m_t l ω - m_hat l ω : ℤ) : ℝ) ^ 2 / (M : ℝ) ^ 2 ∂μ

theorem normalizedDopplerMse_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (M : ℕ) (m_t m_hat : Fin L → Ω → ℤ) :
    normalizedDopplerMse μ M m_t m_hat =
      ∫ ω, ∑ l : Fin L, ((m_t l ω - m_hat l ω : ℤ) : ℝ) ^ 2 / (M : ℝ) ^ 2 ∂μ := by rfl

/-- Normalized AoA MSE across $L$ targets. -/
noncomputable def normalizedAoaMse {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (θ θ_hat : Fin L → Ω → ℝ) : ℝ :=
  ∫ ω, ∑ l : Fin L, (θ l ω - θ_hat l ω) ^ 2 / Real.pi ^ 2 ∂μ

theorem normalizedAoaMse_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (θ θ_hat : Fin L → Ω → ℝ) :
    normalizedAoaMse μ θ θ_hat =
      ∫ ω, ∑ l : Fin L, (θ l ω - θ_hat l ω) ^ 2 / Real.pi ^ 2 ∂μ := by rfl

/-- Overall normalized sensing MSE combining delay, Doppler, and AoA MSEs. -/
noncomputable def overallMse {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (N_G M : ℕ)
    (n_t n_hat m_t m_hat : Fin L → Ω → ℤ) (θ θ_hat : Fin L → Ω → ℝ) : ℝ :=
  normalizedDelayMse μ N_G n_t n_hat +
    normalizedDopplerMse μ M m_t m_hat +
    normalizedAoaMse μ θ θ_hat

theorem overallMse_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (N_G M : ℕ)
    (n_t n_hat m_t m_hat : Fin L → Ω → ℤ) (θ θ_hat : Fin L → Ω → ℝ) :
    overallMse μ N_G M n_t n_hat m_t m_hat θ θ_hat =
      normalizedDelayMse μ N_G n_t n_hat +
        normalizedDopplerMse μ M m_t m_hat +
        normalizedAoaMse μ θ θ_hat := by rfl

/-- The overall normalized sensing MSE is non-negative. -/
theorem overallMse_nonneg {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : Measure Ω) (N_G M : ℕ)
    (n_t n_hat m_t m_hat : Fin L → Ω → ℤ) (θ θ_hat : Fin L → Ω → ℝ) :
    0 ≤ overallMse μ N_G M n_t n_hat m_t m_hat θ θ_hat := by
  rw [overallMse_def, normalizedDelayMse_def, normalizedDopplerMse_def, normalizedAoaMse_def]
  have h1 : 0 ≤ ∫ ω, ∑ l : Fin L, ((n_t l ω - n_hat l ω : ℤ) : ℝ) ^ 2 / (N_G : ℝ) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have h2 : 0 ≤ ∫ ω, ∑ l : Fin L, ((m_t l ω - m_hat l ω : ℤ) : ℝ) ^ 2 / (M : ℝ) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have h3 : 0 ≤ ∫ ω, ∑ l : Fin L, (θ l ω - θ_hat l ω) ^ 2 / Real.pi ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-! ### MUSIC covariance, spatial filtering, data substitution, and equalization -/

/-- Sample spatial covariance matrix $\bm{R} = \frac{1}{K} \bm{Y}_r \bm{Y}_r^\dagger$ for MUSIC
AoA estimation, where $K = (M_p + M_d) N$. -/
noncomputable def musicCovariance {N_r K : ℕ} (Y_r : Matrix (Fin N_r) (Fin K) ℂ) :
    Matrix (Fin N_r) (Fin N_r) ℂ :=
  ((1 / (K : ℝ) : ℝ) : ℂ) • (Y_r * Y_rᴴ)

theorem musicCovariance_def {N_r K : ℕ} (Y_r : Matrix (Fin N_r) (Fin K) ℂ) :
    musicCovariance Y_r = ((1 / (K : ℝ) : ℝ) : ℂ) • (Y_r * Y_rᴴ) := by rfl

/-- The MUSIC sample covariance matrix is Hermitian positive semidefinite. -/
theorem musicCovariance_posSemidef {N_r K : ℕ} (Y_r : Matrix (Fin N_r) (Fin K) ℂ) :
    (musicCovariance Y_r).PosSemidef := by
  rw [musicCovariance_def]
  have hgram : (Y_r * Y_rᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Y_r
  have hc : (0 : ℂ) ≤ ((1 / (K : ℝ) : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  exact hgram.smul hc

/-- Denominator $\bm{a}(\psi)^\dagger \bm{E}^\dagger \bm{E} \bm{a}(\psi)$ of the MUSIC spectrum
as a real number. -/
noncomputable def musicSpectrumDenom {N_r N_noise : ℕ}
    (E : Matrix (Fin N_noise) (Fin N_r) ℂ) (ψ : ℝ) : ℝ :=
  (star (ulaSteeringVector N_r ψ) ⬝ᵥ ((Eᴴ * E) *ᵥ ulaSteeringVector N_r ψ)).re

theorem musicSpectrumDenom_def {N_r N_noise : ℕ}
    (E : Matrix (Fin N_noise) (Fin N_r) ℂ) (ψ : ℝ) :
    musicSpectrumDenom E ψ =
      (star (ulaSteeringVector N_r ψ) ⬝ᵥ ((Eᴴ * E) *ᵥ ulaSteeringVector N_r ψ)).re := by rfl

/-- The MUSIC spectrum denominator equals the squared norm $\|\bm{E}\bm{a}(\psi)\|_2^2$. -/
theorem musicSpectrumDenom_eq_sum_norm_sq {N_r N_noise : ℕ}
    (E : Matrix (Fin N_noise) (Fin N_r) ℂ) (ψ : ℝ) :
    musicSpectrumDenom E ψ = ∑ k : Fin N_noise, ‖(E *ᵥ ulaSteeringVector N_r ψ) k‖ ^ 2 := by
  rw [musicSpectrumDenom_def]
  let a := ulaSteeringVector N_r ψ
  have hdot : star a ⬝ᵥ ((Eᴴ * E) *ᵥ a) = star (E *ᵥ a) ⬝ᵥ (E *ᵥ a) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp
  rw [hdot, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, ← complex_norm_sq_eq_re_mul_conj]

/-- MUSIC spatial pseudospectrum $\mathrm{Spec}(\psi) = 1 / \|\bm{E}\bm{a}(\psi)\|_2^2$. -/
noncomputable def musicSpectrum {N_r N_noise : ℕ}
    (E : Matrix (Fin N_noise) (Fin N_r) ℂ) (ψ : ℝ) : ℝ :=
  (musicSpectrumDenom E ψ)⁻¹

theorem musicSpectrum_def {N_r N_noise : ℕ}
    (E : Matrix (Fin N_noise) (Fin N_r) ℂ) (ψ : ℝ) :
    musicSpectrum E ψ = (musicSpectrumDenom E ψ)⁻¹ := by rfl

/-- The MUSIC spectrum is non-negative at every angle $\psi$. -/
theorem musicSpectrum_nonneg {N_r N_noise : ℕ}
    (E : Matrix (Fin N_noise) (Fin N_r) ℂ) (ψ : ℝ) :
    0 ≤ musicSpectrum E ψ := by
  rw [musicSpectrum_def, musicSpectrumDenom_eq_sum_norm_sq]
  exact inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Spatial filtering output $\widetilde{\bm{Z}}_\ell \in \mathbb{C}^{N \times M_{\mathrm{tot}}}$
for an estimated AoA $\hat{\theta}_\ell$. -/
noncomputable def spatialFilter {N_r N M_tot : ℕ}
    (Y : Fin N_r → Fin N → Fin M_tot → ℂ) (θ_hat : ℝ) :
    Fin N → Fin M_tot → ℂ :=
  fun n m ↦ ∑ r : Fin N_r, Y r n m * conj (aoaPhase θ_hat r.val)

theorem spatialFilter_def {N_r N M_tot : ℕ}
    (Y : Fin N_r → Fin N → Fin M_tot → ℂ) (θ_hat : ℝ) :
    spatialFilter Y θ_hat = fun n m ↦ ∑ r : Fin N_r, Y r n m * conj (aoaPhase θ_hat r.val) := by rfl

@[simp]
theorem spatialFilter_apply {N_r N M_tot : ℕ}
    (Y : Fin N_r → Fin N → Fin M_tot → ℂ) (θ_hat : ℝ) (n : Fin N) (m : Fin M_tot) :
    spatialFilter Y θ_hat n m = ∑ r : Fin N_r, Y r n m * conj (aoaPhase θ_hat r.val) := by rfl

/-- CRC-guided data substitution $\widetilde{\bm{Z}}^*_\ell$: pilot columns and CRC-passed data
columns (`T = true`) are preserved, while CRC-failed data columns (`T = false`) are replaced by
$\bm{u}_m \in \mathbb{C}^N$. -/
def dataSubstitute {N M_p M_d : ℕ}
    (Z_tilde : Fin N → Fin (M_p + M_d) → ℂ) (T : Fin M_d → Bool)
    (u : Fin M_d → Fin N → ℂ) : Fin N → Fin (M_p + M_d) → ℂ :=
  fun n m ↦
    if h : m.val < M_p then
      Z_tilde n m
    else
      let b : Fin M_d := ⟨m.val - M_p, by omega⟩
      if T b then Z_tilde n m else u b n

theorem dataSubstitute_def {N M_p M_d : ℕ}
    (Z_tilde : Fin N → Fin (M_p + M_d) → ℂ) (T : Fin M_d → Bool)
    (u : Fin M_d → Fin N → ℂ) :
    dataSubstitute Z_tilde T u = fun n m ↦
      if h : m.val < M_p then Z_tilde n m
      else
        let b : Fin M_d := ⟨m.val - M_p, by omega⟩
        if T b then Z_tilde n m else u b n := by rfl

/-- Remark 2: when no data packet passes CRC ($T_b = 0$ for all $b$) and zero substitution
$\bm{u}_b = \bm{0}_N$ is used, `dataSubstitute` zero-pads the $M_p$ pilot columns to width
$M_p + M_d$. -/
theorem dataSubstitute_all_failed_zero {N M_p M_d : ℕ}
    (Z_tilde : Fin N → Fin (M_p + M_d) → ℂ) (n : Fin N) (m : Fin (M_p + M_d)) :
    dataSubstitute Z_tilde (fun _ ↦ false) (fun _ _ ↦ 0) n m =
      if m.val < M_p then Z_tilde n m else 0 := by
  simp only [dataSubstitute_def, Bool.false_eq_true, ↓reduceIte, dite_eq_ite]

/-- Entrywise data equalization $\bm{Z}_\ell$ using pilot symbols $\bm{X}_p$ and estimated data
symbols $\hat{\bm{X}}_d$. -/
noncomputable def dataEqualize {N M_p M_d : ℕ}
    (Z_star : Fin N → Fin (M_p + M_d) → ℂ)
    (X_p : Fin N → Fin M_p → ℂ) (X_d_hat : Fin N → Fin M_d → ℂ) :
    Fin N → Fin (M_p + M_d) → ℂ :=
  fun n m ↦
    if h : m.val < M_p then
      Z_star n m / X_p n ⟨m.val, h⟩
    else
      Z_star n m / X_d_hat n ⟨m.val - M_p, by omega⟩

theorem dataEqualize_def {N M_p M_d : ℕ}
    (Z_star : Fin N → Fin (M_p + M_d) → ℂ)
    (X_p : Fin N → Fin M_p → ℂ) (X_d_hat : Fin N → Fin M_d → ℂ) :
    dataEqualize Z_star X_p X_d_hat = fun n m ↦
      if h : m.val < M_p then Z_star n m / X_p n ⟨m.val, h⟩
      else Z_star n m / X_d_hat n ⟨m.val - M_p, by omega⟩ := by rfl

/-- With zero substitution $\bm{u}_b = \bm{0}_N$, CRC-failed columns remain identically zero
after data equalization whenever the estimated symbol entry $\hat{\bm{X}}_d[n, m - M_p]$ is
nonzero. -/
theorem dataEqualize_failed_zero {N M_p M_d : ℕ}
    (Z_tilde : Fin N → Fin (M_p + M_d) → ℂ) (T : Fin M_d → Bool)
    (X_p : Fin N → Fin M_p → ℂ) (X_d_hat : Fin N → Fin M_d → ℂ)
    (n : Fin N) (m : Fin (M_p + M_d)) (hm : M_p ≤ m.val)
    (hT : T ⟨m.val - M_p, by omega⟩ = false)
    (hX_ne : X_d_hat n ⟨m.val - M_p, by omega⟩ ≠ 0) :
    dataEqualize (dataSubstitute Z_tilde T (fun _ _ ↦ 0)) X_p X_d_hat n m = 0 := by
  rw [dataEqualize_def, dataSubstitute_def]
  have hnot : ¬ m.val < M_p := Nat.not_lt.mpr hm
  simp only [hnot, ↓reduceDIte, hT, Bool.false_eq_true, ↓reduceIte]
  rw [div_eq_iff hX_ne, zero_mul]

/-! ### RCS MMSE estimator and Woodbury duality -/

/-- General-prior RCS MMSE estimator $\hat{\bm{\alpha}} = \bm{R}_{\bm{\alpha}}
\widetilde{\bm{S}}^\dagger (\widetilde{\bm{S}} \bm{R}_{\bm{\alpha}} \widetilde{\bm{S}}^\dagger +
\bm{R}_{\widetilde{\bm{W}}})^{-1} \tilde{\bm{y}}$ for any positive-definite prior covariance
$\bm{R}_{\bm{\alpha}}$ (e.g. $\bm{R}_{\bm{\alpha}} = \frac{1}{L}\bm{I}_L$ in `main.tex:161` or
$\bm{R}_{\bm{\alpha}} = \bm{I}_L$ in `equ:est_alpha`). -/
noncomputable def rcsMmseEstimatorGeneral {M_obs L : ℕ}
    (R_α : Matrix (Fin L) (Fin L) ℂ)
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    (R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ)
    (y_tilde : Fin M_obs → ℂ) : Fin L → ℂ :=
  (R_α * S_tildeᴴ * (S_tilde * R_α * S_tildeᴴ + R_W)⁻¹) *ᵥ y_tilde

theorem rcsMmseEstimatorGeneral_def {M_obs L : ℕ}
    (R_α : Matrix (Fin L) (Fin L) ℂ)
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    (R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ)
    (y_tilde : Fin M_obs → ℂ) :
    rcsMmseEstimatorGeneral R_α S_tilde R_W y_tilde =
      (R_α * S_tildeᴴ * (S_tilde * R_α * S_tildeᴴ + R_W)⁻¹) *ᵥ y_tilde := by rfl

/-- Dual (Woodbury) form of the general-prior RCS MMSE estimator:
$\bm{R}_{\bm{\alpha}} \widetilde{\bm{S}}^\dagger (\widetilde{\bm{S}} \bm{R}_{\bm{\alpha}}
\widetilde{\bm{S}}^\dagger + \bm{R}_{\widetilde{\bm{W}}})^{-1} \tilde{\bm{y}} =
(\bm{R}_{\bm{\alpha}}^{-1} + \widetilde{\bm{S}}^\dagger \bm{R}_{\widetilde{\bm{W}}}^{-1}
\widetilde{\bm{S}})^{-1} \widetilde{\bm{S}}^\dagger \bm{R}_{\widetilde{\bm{W}}}^{-1}
\tilde{\bm{y}}$. -/
theorem rcsMmseEstimatorGeneral_woodbury_eq {M_obs L : ℕ}
    {R_α : Matrix (Fin L) (Fin L) ℂ} (hRα : R_α.PosDef)
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    {R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ} (hR : R_W.PosDef)
    (y_tilde : Fin M_obs → ℂ) :
    rcsMmseEstimatorGeneral R_α S_tilde R_W y_tilde =
      ((R_α⁻¹ + S_tildeᴴ * R_W⁻¹ * S_tilde)⁻¹ * S_tildeᴴ * R_W⁻¹) *ᵥ y_tilde := by
  rw [rcsMmseEstimatorGeneral_def]
  congr 1
  have hcap_pos : (R_α⁻¹ + S_tildeᴴ * R_W⁻¹ * S_tilde).PosDef :=
    hRα.inv.add_conjTranspose_mul_posSemidef_mul hR.inv.posSemidef S_tilde
  have hmul := Matrix.mul_woodbury_inv_eq (A₁ := R_W) (A₂ := S_tilde)
    (A₃ := R_α) (A₄ := S_tildeᴴ) hR.isUnit hRα.isUnit hcap_pos.isUnit
  have hmul' := congrArg (R_α * ·) hmul
  have hRα_cancel : R_α * R_α⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R_α).mp hRα.isUnit)
  calc R_α * S_tildeᴴ * (S_tilde * R_α * S_tildeᴴ + R_W)⁻¹
      = R_α * (S_tildeᴴ * (R_W + S_tilde * R_α * S_tildeᴴ)⁻¹) := by
        rw [add_comm, Matrix.mul_assoc]
    _ = (R_α * R_α⁻¹) * ((R_α⁻¹ + S_tildeᴴ * R_W⁻¹ * S_tilde)⁻¹ * S_tildeᴴ * R_W⁻¹) := by
        simpa [Matrix.mul_assoc] using hmul'
    _ = (R_α⁻¹ + S_tildeᴴ * R_W⁻¹ * S_tilde)⁻¹ * S_tildeᴴ * R_W⁻¹ := by
        rw [hRα_cancel, Matrix.one_mul]

/-- The RCS MMSE estimator $\hat{\bm{\alpha}} = \widetilde{\bm{S}}^\dagger
(\widetilde{\bm{S}} \widetilde{\bm{S}}^\dagger + \bm{R}_{\widetilde{\bm{W}}})^{-1} \tilde{\bm{y}}$
from Section III.C (for unit-covariance prior $\bm{R}_{\bm{\alpha}} = \bm{I}_L$). -/
noncomputable def rcsMmseEstimator {M_obs L : ℕ}
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    (R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ)
    (y_tilde : Fin M_obs → ℂ) : Fin L → ℂ :=
  (S_tildeᴴ * (S_tilde * S_tildeᴴ + R_W)⁻¹) *ᵥ y_tilde

theorem rcsMmseEstimator_def {M_obs L : ℕ}
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    (R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ)
    (y_tilde : Fin M_obs → ℂ) :
    rcsMmseEstimator S_tilde R_W y_tilde =
      (S_tildeᴴ * (S_tilde * S_tildeᴴ + R_W)⁻¹) *ᵥ y_tilde := by rfl

theorem rcsMmseEstimatorGeneral_one {M_obs L : ℕ}
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    (R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ)
    (y_tilde : Fin M_obs → ℂ) :
    rcsMmseEstimatorGeneral (1 : Matrix (Fin L) (Fin L) ℂ) S_tilde R_W y_tilde =
      rcsMmseEstimator S_tilde R_W y_tilde := by
  simp [rcsMmseEstimatorGeneral_def, rcsMmseEstimator_def]

/-- The Gram-plus-noise matrix $\widetilde{\bm{S}}\widetilde{\bm{S}}^\dagger +
\bm{R}_{\widetilde{\bm{W}}}$ is positive definite whenever $\bm{R}_{\widetilde{\bm{W}}}$ is
positive definite. -/
theorem rcsMmse_gram_posDef {M_obs L : ℕ}
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    {R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ} (hR : R_W.PosDef) :
    (S_tilde * S_tildeᴴ + R_W).PosDef := by
  rw [add_comm]
  have h1 : (1 : Matrix (Fin L) (Fin L) ℂ).PosDef := Matrix.PosDef.one
  simpa [mul_one] using hR.add_mul_posSemidef_mul_conjTranspose h1.posSemidef S_tilde

/-- Dual (Woodbury) form of the RCS MMSE estimator:
$\widetilde{\bm{S}}^\dagger (\widetilde{\bm{S}}\widetilde{\bm{S}}^\dagger +
\bm{R}_{\widetilde{\bm{W}}})^{-1} \tilde{\bm{y}} =
(\bm{I}_L + \widetilde{\bm{S}}^\dagger \bm{R}_{\widetilde{\bm{W}}}^{-1} \widetilde{\bm{S}})^{-1}
\widetilde{\bm{S}}^\dagger \bm{R}_{\widetilde{\bm{W}}}^{-1} \tilde{\bm{y}}$,
reducing inversion dimension from $N_r N (M_p + n)$ to $L$. -/
theorem rcsMmseEstimator_woodbury_eq {M_obs L : ℕ}
    (S_tilde : Matrix (Fin M_obs) (Fin L) ℂ)
    {R_W : Matrix (Fin M_obs) (Fin M_obs) ℂ} (hR : R_W.PosDef)
    (y_tilde : Fin M_obs → ℂ) :
    rcsMmseEstimator S_tilde R_W y_tilde =
      (((1 : Matrix (Fin L) (Fin L) ℂ) + S_tildeᴴ * R_W⁻¹ * S_tilde)⁻¹ *
        S_tildeᴴ * R_W⁻¹) *ᵥ y_tilde := by
  rw [← rcsMmseEstimatorGeneral_one]
  simpa [inv_one] using rcsMmseEstimatorGeneral_woodbury_eq Matrix.PosDef.one S_tilde hR y_tilde

end Papers.arxiv_2411_05531

end
