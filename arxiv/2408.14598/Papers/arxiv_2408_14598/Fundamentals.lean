module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Zahra Mobini, Hien
   Quoc Ngo, Michail Matthaiou, "Next Generation Multiple Access with Cell-Free Massive MIMO",
   arXiv:2408.14598 (v1), https://arxiv.org/abs/2408.14598. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Cell-Free Massive MIMO: Fundamentals and Moment Preliminaries

This module formalizes the system fundamentals, time-division duplex (TDD) coherence block and
downlink/uplink/user-centric signal models, and the probability/moment preliminary lemmas (Lemmas 2,
4, 5, and 7) of Mohammadi, Mobini, Ngo, and Matthaiou, *Next Generation Multiple Access with
Cell-Free Massive MIMO* (`arXiv:2408.14598v1`), under standard Lean axioms. The random-matrix
preliminary lemmas (Lemmas 1, 3, and 6) live in
`Papers.arxiv_2408_14598.RandomMatrixLemmas`.

## Main declarations

* `Papers.arxiv_2408_14598.avgChannelGain`, `Papers.arxiv_2408_14598.coherenceBlockSamples`,
  `Papers.arxiv_2408_14598.IsValidTDDCoherenceBlock`: spatial correlation average channel gain
  $\beta_{\ell k} = \frac{1}{N} \mathrm{tr}(\mathbf{R}_{\ell, k})$ and TDD coherence block model.
* `Papers.arxiv_2408_14598.dlTransmitSignal`, `Papers.arxiv_2408_14598.dlExpectedTransmitPower`,
  `Papers.arxiv_2408_14598.SatisfiesDLPowerConstraint`,
  `Papers.arxiv_2408_14598.dlEffectiveChannelGain`, `Papers.arxiv_2408_14598.dlReceivedSignal`,
  `Papers.arxiv_2408_14598.dlReceivedSignal_eq_desired_add_interference_add_noise`,
  `Papers.arxiv_2408_14598.ulReceivedSignal`, `Papers.arxiv_2408_14598.ulLocalCombined`,
  `Papers.arxiv_2408_14598.ulLocalCombined_eq_desired_add_interference_add_noise`,
  `Papers.arxiv_2408_14598.ucServingAPs`, `Papers.arxiv_2408_14598.ucMaskedVectors`: downlink,
  uplink, and user-centric signal models and desired/interference/noise decompositions.
* `Papers.arxiv_2408_14598.lemma2_chebyshev_sampleMean_le`,
  `Papers.arxiv_2408_14598.lemma2_chebyshev_tendsto_in_prob`,
  `Papers.arxiv_2408_14598.lemma4_integral_quadForm_eq`,
  `Papers.arxiv_2408_14598.lemma5_properComplexGaussian_norm_quadForm_sq_eq`,
  `Papers.arxiv_2408_14598.lemma7_properComplexGaussian_quadForm_mul_eq`: Lemmas 2, 4, 5, and 7
  (Chebyshev law of large numbers, first and second moments of Hermitian quadratic forms, and
  product expectation of two quadratic forms).

## Source correspondence

* `Final_CameraReady.tex`, Section II (`\label{sec:fundamentals}`,
  lines 912–1087): Sections II-B (`\label{sec:TDD}`, Equations 1–4), II-C (user-centric clusters),
  and II-D (Lemmas 2, 4, 5, and 7: `\label{lemma:Tchebyshev}`, `\label{lemma:expxhAx}`,
  `\label{lemma:expxhAxsq}`, `\label{Lemma:xMxxNx}`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.Elementwise ComplexOrder Topology

namespace Papers.arxiv_2408_14598

/-! ### Section II & II-B: Spatial Correlation and TDD Coherence Block -/

/-- Average channel gain $\beta_{\ell k} = \frac{1}{N}\mathrm{tr}(\mathbf{R}_{\ell, k})$ from an
antenna at AP $\ell$ to UE $k$ for an $N \times N$ spatial correlation matrix. -/
def avgChannelGain {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) : ℂ := (N : ℂ)⁻¹ * R.trace

theorem avgChannelGain_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) :
    avgChannelGain R = (N : ℂ)⁻¹ * R.trace := by rfl

/-- For uncorrelated Rayleigh fading $\mathbf{R}_{\ell, k} = \beta \mathbf{I}_N$ with $N \neq 0$,
the average channel gain recovers the large-scale fading coefficient $\beta$. -/
@[simp, grind =]
theorem avgChannelGain_smul_one {N : ℕ} (hN : N ≠ 0) (β : ℂ) :
    avgChannelGain (β • (1 : Matrix (Fin N) (Fin N) ℂ)) = β := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [avgChannelGain, Matrix.trace_smul, Matrix.trace_one, mul_comm β, inv_mul_cancel_left₀ hNC]

/-- Under $\mathbf{h} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ with positive semidefinite
$\mathbf{R}$, the expected squared Euclidean norm equals $\mathrm{Re}(\mathrm{tr}(\mathbf{R}))$. -/
theorem integral_norm_sq_properComplexGaussianMeasure_zero_eq_trace_re {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    ∫ z : Fin N → ℂ, (∑ i : Fin N, ‖z i‖ ^ 2) ∂properComplexGaussianMeasure 0 R = R.trace.re := by
  have hint (i : Fin N) :
      Integrable (fun z : Fin N → ℂ ↦ ‖z i‖ ^ 2) (properComplexGaussianMeasure 0 R) := by
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ) R i
  have hterm (i : Fin N) :
      ∫ z : Fin N → ℂ, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure 0 R = (R i i).re := by
    simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ) hR i
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp_rw [hterm]; simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

/-- The per-antenna expected channel power under $\mathcal{CN}(\mathbf{0}, \mathbf{R})$ equals the
real part of `avgChannelGain R`. -/
theorem inv_mul_integral_norm_sq_properComplexGaussianMeasure_zero_eq_avgChannelGain_re {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    (N : ℝ)⁻¹ * (∫ z : Fin N → ℂ, (∑ i : Fin N, ‖z i‖ ^ 2) ∂properComplexGaussianMeasure 0 R) =
      (avgChannelGain R).re := by
  rw [integral_norm_sq_properComplexGaussianMeasure_zero_eq_trace_re hR, avgChannelGain_def]
  have hcast : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ ∧ ((N : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  rw [Complex.mul_re, hcast.1, hcast.2, zero_mul, sub_zero]

/-- Number of samples $\tau_c = T_c B_c$ in a TDD coherence block. -/
def coherenceBlockSamples (Tc Bc : ℝ) : ℝ := Tc * Bc
theorem coherenceBlockSamples_def (Tc Bc : ℝ) : coherenceBlockSamples Tc Bc = Tc * Bc := by rfl
@[simp, grind =]
theorem coherenceBlockSamples_apply (Tc Bc : ℝ) : coherenceBlockSamples Tc Bc = Tc * Bc := by rfl

/-- Validity predicate for a three-phase TDD coherence block of total length $\tau_c$ samples split
into uplink training ($\tau_{u,p}$), downlink data ($\tau_d$), and uplink data ($\tau_u$). -/
def IsValidTDDCoherenceBlock (τc τup τd τu : ℕ) : Prop :=
  0 < τup ∧ τup < τc ∧ τup + τd + τu ≤ τc
theorem isValidTDDCoherenceBlock_def (τc τup τd τu : ℕ) :
    IsValidTDDCoherenceBlock τc τup τd τu ↔ 0 < τup ∧ τup < τc ∧ τup + τd + τu ≤ τc := by rfl
@[simp, grind =]
theorem isValidTDDCoherenceBlock_iff (τc τup τd τu : ℕ) :
    IsValidTDDCoherenceBlock τc τup τd τu ↔ 0 < τup ∧ τup < τc ∧ τup + τd + τu ≤ τc := by rfl
theorem IsValidTDDCoherenceBlock.τd_lt_τc {τc τup τd τu : ℕ}
    (h : IsValidTDDCoherenceBlock τc τup τd τu) : τd < τc := by rcases h with ⟨_, _, _⟩; omega
theorem IsValidTDDCoherenceBlock.τu_lt_τc {τc τup τd τu : ℕ}
    (h : IsValidTDDCoherenceBlock τc τup τd τu) : τu < τc := by rcases h with ⟨_, _, _⟩; omega

/-! ### Section II-B1, II-B2 & II-C: Downlink, Uplink, and User-Centric Signal Models -/

/-- Normalized transmit signal-to-noise ratio $\rho = p / \sigma_n^2$. -/
def normalizedSNR (p σnSq : ℝ) : ℝ := p / σnSq
theorem normalizedSNR_def (p σnSq : ℝ) : normalizedSNR p σnSq = p / σnSq := by rfl
@[simp, grind =]
theorem normalizedSNR_apply (p σnSq : ℝ) : normalizedSNR p σnSq = p / σnSq := by rfl
theorem normalizedSNR_nonneg {p σnSq : ℝ} (hp : 0 ≤ p) (hσ : 0 ≤ σnSq) :
    0 ≤ normalizedSNR p σnSq := div_nonneg hp hσ

/-- Downlink signal $\mathbf{s}_\ell = \sum_{k=1}^K \sqrt{\rho_d \eta_{\ell k}}
\mathbf{w}_{\ell k} x_k$ transmitted by an $N$-antenna AP $\ell$ serving $K$ single-antenna UEs. -/
def dlTransmitSignal {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ) (w : Fin K → Fin N → ℂ)
    (x : Fin K → ℂ) : Fin N → ℂ :=
  ∑ k : Fin K, ((Real.sqrt (ρd * η k) : ℝ) : ℂ) • (x k • w k)
theorem dlTransmitSignal_def {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ) (w : Fin K → Fin N → ℂ)
    (x : Fin K → ℂ) :
    dlTransmitSignal ρd η w x =
      ∑ k : Fin K, ((Real.sqrt (ρd * η k) : ℝ) : ℂ) • (x k • w k) := by rfl
@[simp, grind =]
theorem dlTransmitSignal_apply {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ) (w : Fin K → Fin N → ℂ)
    (x : Fin K → ℂ) (n : Fin N) :
    dlTransmitSignal ρd η w x n =
      ∑ k : Fin K, ((Real.sqrt (ρd * η k) : ℝ) : ℂ) * (x k * w k n) := by
  simp [dlTransmitSignal, Finset.sum_apply, smul_eq_mul]

/-- Expected downlink transmit power $\sum_{k=1}^K \rho_d \eta_{\ell k} \|\mathbf{w}_{\ell k}\|^2$
at AP $\ell$ for mutually uncorrelated unit-variance data symbols $x_k$. -/
def dlExpectedTransmitPower {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ) (w : Fin K → Fin N → ℂ) : ℝ :=
  ∑ k : Fin K, ρd * η k * ∑ n : Fin N, ‖w k n‖ ^ 2
theorem dlExpectedTransmitPower_def {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ) (w : Fin K → Fin N → ℂ) :
    dlExpectedTransmitPower ρd η w = ∑ k : Fin K, ρd * η k * ∑ n : Fin N, ‖w k n‖ ^ 2 := by rfl

/-- Average downlink transmit power constraint $\mathbb{E}[\|\mathbf{s}_\ell\|^2] \le \rho_d$. -/
def SatisfiesDLPowerConstraint {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ)
    (w : Fin K → Fin N → ℂ) : Prop := dlExpectedTransmitPower ρd η w ≤ ρd
theorem satisfiesDLPowerConstraint_def {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ)
    (w : Fin K → Fin N → ℂ) :
    SatisfiesDLPowerConstraint ρd η w ↔ dlExpectedTransmitPower ρd η w ≤ ρd := by rfl
@[simp, grind =]
theorem satisfiesDLPowerConstraint_iff {N K : ℕ} (ρd : ℝ) (η : Fin K → ℝ)
    (w : Fin K → Fin N → ℂ) :
    SatisfiesDLPowerConstraint ρd η w ↔ dlExpectedTransmitPower ρd η w ≤ ρd := by rfl

/-- For $\rho_d > 0$, the downlink transmit power constraint is equivalent to
$\sum_{k=1}^K \eta_{\ell k} \|\mathbf{w}_{\ell k}\|^2 \le 1$. -/
theorem satisfiesDLPowerConstraint_iff_sum_le_one {N K : ℕ} {ρd : ℝ} (hρ : 0 < ρd)
    (η : Fin K → ℝ) (w : Fin K → Fin N → ℂ) :
    SatisfiesDLPowerConstraint ρd η w ↔ ∑ k : Fin K, η k * (∑ n : Fin N, ‖w k n‖ ^ 2) ≤ 1 := by
  rw [satisfiesDLPowerConstraint_iff, dlExpectedTransmitPower_def]
  have hfactor : (∑ k : Fin K, ρd * η k * ∑ n : Fin N, ‖w k n‖ ^ 2) =
      ρd * ∑ k : Fin K, η k * ∑ n : Fin N, ‖w k n‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For pairwise uncorrelated unit-power data symbols ($\mathbb{E}[\overline{x_k} x_j] =
\delta_{kj}$) and $\rho_d, \eta_k \ge 0$, the expected squared norm of $\mathbf{s}_\ell$ equals
`dlExpectedTransmitPower ρd η w`. -/
theorem integral_norm_sq_dlTransmitSignal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N K : ℕ} {ρd : ℝ} {η : Fin K → ℝ}
    (hρ : 0 ≤ ρd) (hη : ∀ k : Fin K, 0 ≤ η k) (w : Fin K → Fin N → ℂ) (x : Ω → Fin K → ℂ)
    (hint : ∀ k j : Fin K, Integrable (fun ω ↦ star (x ω k) * x ω j) P)
    (horth : ∀ k j : Fin K, ∫ ω, star (x ω k) * x ω j ∂P = if k = j then 1 else 0) :
    ∫ ω, (∑ n : Fin N, ‖dlTransmitSignal ρd η w (x ω) n‖ ^ 2) ∂P =
      dlExpectedTransmitPower ρd η w := by
  have hcoord (n : Fin N) :
      Integrable (fun ω ↦ ‖dlTransmitSignal ρd η w (x ω) n‖ ^ 2) P ∧
        ∫ ω, ‖dlTransmitSignal ρd η w (x ω) n‖ ^ 2 ∂P =
          ∑ k : Fin K, ρd * η k * ‖w k n‖ ^ 2 := by
    let c : Fin K → ℂ := fun k ↦ ((Real.sqrt (ρd * η k) : ℝ) : ℂ) * w k n
    have hexp (ω : Ω) : ((‖dlTransmitSignal ρd η w (x ω) n‖ ^ 2 : ℝ) : ℂ) =
        ∑ k : Fin K, ∑ j : Fin K, (star (c k) * c j) * (star (x ω k) * x ω j) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, ← Complex.star_def,
        dlTransmitSignal_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [c, star_mul]; ring
    have hint_c : Integrable (fun ω ↦ ((‖dlTransmitSignal ρd η w (x ω) n‖ ^ 2 : ℝ) : ℂ)) P := by
      simp_rw [hexp]
      exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
        (hint k j).const_mul (star (c k) * c j)
    refine ⟨by simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hint_c.re, ?_⟩
    have hcalc : ∫ ω, ((‖dlTransmitSignal ρd η w (x ω) n‖ ^ 2 : ℝ) : ℂ) ∂P =
        ((∑ k : Fin K, ρd * η k * ‖w k n‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hexp]
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
        (hint k j).const_mul _]
      simp_rw [integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _, integral_const_mul, horth]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : (Real.sqrt (ρd * η k)) ^ 2 = ρd * η k := Real.sq_sqrt (mul_nonneg hρ (hη k))
      have hw : star (w k n) * w k n = ((‖w k n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star (c k) * c k
            = (((Real.sqrt (ρd * η k)) ^ 2 : ℝ) : ℂ) * (star (w k n) * w k n) := by
              simp only [c, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
              ring
        _ = (ρd : ℂ) * (η k : ℂ) * ((‖w k n‖ ^ 2 : ℝ) : ℂ) := by
              rw [hsq, hw]; simp [Complex.ofReal_mul, mul_assoc]
    have hre := congrArg Complex.re hcalc
    rw [← RCLike.re_eq_complex_re, ← integral_re hint_c] at hre
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hre
  rw [integral_finsetSum Finset.univ (fun n _ ↦ (hcoord n).1)]
  simp_rw [(hcoord _).2]; rw [Finset.sum_comm, dlExpectedTransmitPower_def]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

/-- Downlink effective channel gain $a_{kk'} \triangleq \sum_{\ell=1}^M \sqrt{\eta_{\ell k'}}
\mathbf{h}_{\ell k}^H \mathbf{w}_{\ell k'}$ from all $M$ APs to UE $k$ for symbol $k'$. -/
def dlEffectiveChannelGain {M N K : ℕ} (η : Fin M → Fin K → ℝ)
    (h w : Fin M → Fin K → Fin N → ℂ) (k k' : Fin K) : ℂ :=
  ∑ ℓ : Fin M, ((Real.sqrt (η ℓ k') : ℝ) : ℂ) * (star (h ℓ k) ⬝ᵥ w ℓ k')
theorem dlEffectiveChannelGain_def {M N K : ℕ} (η : Fin M → Fin K → ℝ)
    (h w : Fin M → Fin K → Fin N → ℂ) (k k' : Fin K) :
    dlEffectiveChannelGain η h w k k' =
      ∑ ℓ : Fin M, ((Real.sqrt (η ℓ k') : ℝ) : ℂ) * (star (h ℓ k) ⬝ᵥ w ℓ k') := by rfl

/-- Total downlink received signal $r_k^{\mathrm{dl}} = \sum_{\ell=1}^M \mathbf{h}_{\ell k}^H
\mathbf{s}_\ell + n_k$ at UE $k$. -/
def dlReceivedSignal {M N K : ℕ} (ρd : ℝ) (η : Fin M → Fin K → ℝ)
    (h w : Fin M → Fin K → Fin N → ℂ) (x : Fin K → ℂ) (nk : ℂ) (k : Fin K) : ℂ :=
  (∑ ℓ : Fin M, star (h ℓ k) ⬝ᵥ dlTransmitSignal ρd (η ℓ) (w ℓ) x) + nk
theorem dlReceivedSignal_def {M N K : ℕ} (ρd : ℝ) (η : Fin M → Fin K → ℝ)
    (h w : Fin M → Fin K → Fin N → ℂ) (x : Fin K → ℂ) (nk : ℂ) (k : Fin K) :
    dlReceivedSignal ρd η h w x nk k =
      (∑ ℓ : Fin M, star (h ℓ k) ⬝ᵥ dlTransmitSignal ρd (η ℓ) (w ℓ) x) + nk := by rfl

/-- Decomposition of $r_k^{\mathrm{dl}}$ into desired signal, multi-user interference, and noise. -/
theorem dlReceivedSignal_eq_desired_add_interference_add_noise {M N K : ℕ} {ρd : ℝ}
    (hρ : 0 ≤ ρd) (η : Fin M → Fin K → ℝ) (h w : Fin M → Fin K → Fin N → ℂ)
    (x : Fin K → ℂ) (nk : ℂ) (k : Fin K) :
    dlReceivedSignal ρd η h w x nk k =
      ((Real.sqrt ρd : ℝ) : ℂ) * dlEffectiveChannelGain η h w k k * x k +
        (∑ k' ∈ Finset.univ.erase k,
          ((Real.sqrt ρd : ℝ) : ℂ) * dlEffectiveChannelGain η h w k k' * x k') + nk := by
  rw [dlReceivedSignal_def]; congr 1
  have hsum : (∑ ℓ : Fin M, star (h ℓ k) ⬝ᵥ dlTransmitSignal ρd (η ℓ) (w ℓ) x) =
      ∑ k' : Fin K, ((Real.sqrt ρd : ℝ) : ℂ) * dlEffectiveChannelGain η h w k k' * x k' := by
    simp only [dlTransmitSignal_def, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [dlEffectiveChannelGain_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Real.sqrt_mul hρ (η ℓ k'), Complex.ofReal_mul]; ring
  rw [hsum, ← Finset.add_sum_erase Finset.univ
    (fun k' : Fin K ↦ ((Real.sqrt ρd : ℝ) : ℂ) * dlEffectiveChannelGain η h w k k' * x k')
    (Finset.mem_univ k)]

/-- Uplink received signal $\mathbf{y}_\ell^{\mathrm{ul}} = \sqrt{\rho_u} \sum_{k=1}^K
\sqrt{\varsigma_k} \mathbf{h}_{k\ell} s_k + \mathbf{n}_\ell$ at AP $\ell$. -/
def ulReceivedSignal {N K : ℕ} (ρu : ℝ) (ς : Fin K → ℝ) (h : Fin K → Fin N → ℂ)
    (s : Fin K → ℂ) (nℓ : Fin N → ℂ) : Fin N → ℂ :=
  ((Real.sqrt ρu : ℝ) : ℂ) • (∑ k : Fin K, ((Real.sqrt (ς k) : ℝ) : ℂ) • (s k • h k)) + nℓ
theorem ulReceivedSignal_def {N K : ℕ} (ρu : ℝ) (ς : Fin K → ℝ) (h : Fin K → Fin N → ℂ)
    (s : Fin K → ℂ) (nℓ : Fin N → ℂ) :
    ulReceivedSignal ρu ς h s nℓ =
      ((Real.sqrt ρu : ℝ) : ℂ) • (∑ k : Fin K, ((Real.sqrt (ς k) : ℝ) : ℂ) • (s k • h k)) +
        nℓ := by rfl
@[simp, grind =]
theorem ulReceivedSignal_apply {N K : ℕ} (ρu : ℝ) (ς : Fin K → ℝ) (h : Fin K → Fin N → ℂ)
    (s : Fin K → ℂ) (nℓ : Fin N → ℂ) (n : Fin N) :
    ulReceivedSignal ρu ς h s nℓ n =
      ((Real.sqrt ρu : ℝ) : ℂ) * (∑ k : Fin K, ((Real.sqrt (ς k) : ℝ) : ℂ) * (s k * h k n)) +
        nℓ n := by simp [ulReceivedSignal, Finset.sum_apply, smul_eq_mul]

/-- Local uplink receive combining output $\mathbf{v}_{k\ell}^H \mathbf{y}_\ell^{\mathrm{ul}}$. -/
def ulLocalCombined {N K : ℕ} (v : Fin N → ℂ) (ρu : ℝ) (ς : Fin K → ℝ)
    (h : Fin K → Fin N → ℂ) (s : Fin K → ℂ) (nℓ : Fin N → ℂ) : ℂ :=
  star v ⬝ᵥ ulReceivedSignal ρu ς h s nℓ
theorem ulLocalCombined_def {N K : ℕ} (v : Fin N → ℂ) (ρu : ℝ) (ς : Fin K → ℝ)
    (h : Fin K → Fin N → ℂ) (s : Fin K → ℂ) (nℓ : Fin N → ℂ) :
    ulLocalCombined v ρu ς h s nℓ = star v ⬝ᵥ ulReceivedSignal ρu ς h s nℓ := by rfl

/-- Decomposition of $\mathbf{v}_{k\ell}^H \mathbf{y}_\ell^{\mathrm{ul}}$ into desired signal,
multi-user interference, and filtered noise. -/
theorem ulLocalCombined_eq_desired_add_interference_add_noise {N K : ℕ} (v : Fin N → ℂ)
    (ρu : ℝ) (ς : Fin K → ℝ) (h : Fin K → Fin N → ℂ) (s : Fin K → ℂ) (nℓ : Fin N → ℂ)
    (k : Fin K) :
    ulLocalCombined v ρu ς h s nℓ =
      ((Real.sqrt ρu : ℝ) : ℂ) * ((Real.sqrt (ς k) : ℝ) : ℂ) * (star v ⬝ᵥ h k) * s k +
        (∑ k' ∈ Finset.univ.erase k,
          ((Real.sqrt ρu : ℝ) : ℂ) * ((Real.sqrt (ς k') : ℝ) : ℂ) * (star v ⬝ᵥ h k') * s k') +
        (star v ⬝ᵥ nℓ) := by
  rw [ulLocalCombined_def, ulReceivedSignal_def, dotProduct_add, dotProduct_smul,
    dotProduct_sum, smul_eq_mul, Finset.mul_sum]; congr 1
  have hrew : (∑ k' : Fin K, ((Real.sqrt ρu : ℝ) : ℂ) *
      (star v ⬝ᵥ (((Real.sqrt (ς k') : ℝ) : ℂ) • (s k' • h k')))) =
      ∑ k' : Fin K,
        ((Real.sqrt ρu : ℝ) : ℂ) * ((Real.sqrt (ς k') : ℝ) : ℂ) * (star v ⬝ᵥ h k') * s k' :=
    Finset.sum_congr rfl fun k' _ ↦ by simp only [dotProduct_smul, smul_eq_mul]; ring
  rw [hrew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]

/-- Subset of APs $\mathcal{M}_k = \{\ell \mid k \in \mathcal{D}_\ell\}$ serving UE $k$. -/
def ucServingAPs {M K : ℕ} (D : Fin M → Finset (Fin K)) (k : Fin K) : Finset (Fin M) :=
  Finset.univ.filter (fun ℓ ↦ k ∈ D ℓ)
theorem ucServingAPs_def {M K : ℕ} (D : Fin M → Finset (Fin K)) (k : Fin K) :
    ucServingAPs D k = Finset.univ.filter (fun ℓ ↦ k ∈ D ℓ) := by rfl
@[simp, grind =]
theorem mem_ucServingAPs_iff {M K : ℕ} (D : Fin M → Finset (Fin K)) (k : Fin K) (ℓ : Fin M) :
    ℓ ∈ ucServingAPs D k ↔ k ∈ D ℓ := by simp [ucServingAPs]

/-- User-centric clustering condition $\mathbf{w}_{\ell k} = \mathbf{0}_N$ for
$k \notin \mathcal{D}_\ell$. -/
def ucMaskedVectors {M N K : ℕ} (D : Fin M → Finset (Fin K))
    (w : Fin M → Fin K → Fin N → ℂ) : Prop := ∀ ℓ k, k ∉ D ℓ → w ℓ k = 0
theorem ucMaskedVectors_def {M N K : ℕ} (D : Fin M → Finset (Fin K))
    (w : Fin M → Fin K → Fin N → ℂ) :
    ucMaskedVectors D w ↔ ∀ ℓ k, k ∉ D ℓ → w ℓ k = 0 := by rfl

/-- Under user-centric masking, the downlink transmit signal at AP $\ell$ sums over
$\mathcal{D}_\ell$. -/
theorem dlTransmitSignal_eq_sum_cluster {M N K : ℕ} {D : Fin M → Finset (Fin K)}
    {w : Fin M → Fin K → Fin N → ℂ} (hw : ucMaskedVectors D w) (ρd : ℝ)
    (η : Fin M → Fin K → ℝ) (x : Fin K → ℂ) (ℓ : Fin M) :
    dlTransmitSignal ρd (η ℓ) (w ℓ) x =
      ∑ k ∈ D ℓ, ((Real.sqrt (ρd * η ℓ k) : ℝ) : ℂ) • (x k • w ℓ k) := by
  rw [dlTransmitSignal_def]; symm
  refine Finset.sum_subset (Finset.subset_univ (D ℓ)) fun k _ hk ↦ ?_
  rw [hw ℓ k hk, smul_zero, smul_zero]

/-- Under user-centric masking, $a_{kk'}$ sums over the serving AP cluster $\mathcal{M}_{k'}$. -/
theorem dlEffectiveChannelGain_eq_sum_ucServingAPs {M N K : ℕ} {D : Fin M → Finset (Fin K)}
    {w : Fin M → Fin K → Fin N → ℂ} (hw : ucMaskedVectors D w) (η : Fin M → Fin K → ℝ)
    (h : Fin M → Fin K → Fin N → ℂ) (k k' : Fin K) :
    dlEffectiveChannelGain η h w k k' =
      ∑ ℓ ∈ ucServingAPs D k', ((Real.sqrt (η ℓ k') : ℝ) : ℂ) * (star (h ℓ k) ⬝ᵥ w ℓ k') := by
  rw [dlEffectiveChannelGain_def]; symm
  refine Finset.sum_subset (Finset.subset_univ (ucServingAPs D k')) fun ℓ _ hℓ ↦ ?_
  rw [mem_ucServingAPs_iff] at hℓ; rw [hw ℓ k' hℓ, dotProduct_zero, mul_zero]

/-! ### Section II-D: Preliminary Mathematical Results (Lemmas 1–7) -/

/-- Mean vector $\boldsymbol{\mu} = \mathbb{E}[\mathbf{u}]$ of a complex random vector. -/
def complexMeanVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (u : Ω → Fin n → ℂ) : Fin n → ℂ := fun i ↦ ∫ ω, u ω i ∂P
theorem complexMeanVec_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (u : Ω → Fin n → ℂ) : complexMeanVec P u = fun i ↦ ∫ ω, u ω i ∂P := by rfl
@[simp, grind =]
theorem complexMeanVec_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (u : Ω → Fin n → ℂ) (i : Fin n) : complexMeanVec P u i = ∫ ω, u ω i ∂P := by rfl

/-- Covariance matrix $\boldsymbol{\Sigma} = \mathbb{E}[(\mathbf{u} - \boldsymbol{\mu})
(\mathbf{u} - \boldsymbol{\mu})^H]$ of a complex random vector. -/
def complexCovMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (u : Ω → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ∫ ω, (u ω i - complexMeanVec P u i) * star (u ω j - complexMeanVec P u j) ∂P
theorem complexCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (u : Ω → Fin n → ℂ) :
    complexCovMatrix P u = Matrix.of fun i j ↦
      ∫ ω, (u ω i - complexMeanVec P u i) * star (u ω j - complexMeanVec P u j) ∂P := by rfl
@[simp, grind =]
theorem complexCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (u : Ω → Fin n → ℂ) (i j : Fin n) :
    complexCovMatrix P u i j =
      ∫ ω, (u ω i - complexMeanVec P u i) * star (u ω j - complexMeanVec P u j) ∂P := by rfl

private theorem dotProduct_mulVec_eq_sum {N : ℕ} (x y : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = ∑ i : Fin N, ∑ j : Fin N, M i j * (star (x i) * y j) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem sum_mul_sum_four {N : ℕ} (f g : Fin N → Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) * (∑ k : Fin N, ∑ l : Fin N, g k l) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, f i j * g k l := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]

/-- For any complex random vector $\mathbf{u} : \Omega \to \mathrm{Fin}\,n \to \mathbb{C}$ with
square-integrable coordinates on a probability space $(\Omega, P)$ and any matrix
$\mathbf{B} \in \mathbb{C}^{n \times n}$,
$\mathbb{E}[\mathbf{u}^H \mathbf{B} \mathbf{u}] =
\boldsymbol{\mu}^H \mathbf{B} \boldsymbol{\mu} + \mathrm{tr}(\mathbf{B}\boldsymbol{\Sigma})$. -/
theorem lemma4_integral_quadForm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (u : Ω → Fin n → ℂ)
    (hu : ∀ i : Fin n, MemLp (fun ω ↦ u ω i) 2 P) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ω, star (u ω) ⬝ᵥ (B *ᵥ u ω) ∂P =
      star (complexMeanVec P u) ⬝ᵥ (B *ᵥ complexMeanVec P u) +
        (B * complexCovMatrix P u).trace := by
  let μ := complexMeanVec P u
  have hint_u (i : Fin n) : Integrable (fun ω ↦ u ω i) P := (hu i).integrable one_le_two
  have hint_s (i : Fin n) : Integrable (fun ω ↦ star (u ω i)) P :=
    (hu i).star.integrable one_le_two
  have hint_prod (i j : Fin n) : Integrable (fun ω ↦ star (u ω i) * u ω j) P :=
    (hu i).star.integrable_mul (hu j)
  have hcov (i j : Fin n) :
      ∫ ω, star (u ω i) * u ω j ∂P = star (μ i) * μ j + complexCovMatrix P u j i := by
    have hsub (ω : Ω) :
        (u ω j - complexMeanVec P u j) * star (u ω i - complexMeanVec P u i) =
          ((star (u ω i) * u ω j - u ω j * star (μ i)) - μ j * star (u ω i)) +
            μ j * star (μ i) := by
      change (u ω j - μ j) * star (u ω i - μ i) = _
      simp only [star_sub]; ring
    have h1 : Integrable (fun ω ↦ star (u ω i) * u ω j - u ω j * star (μ i)) P :=
      (hint_prod i j).sub ((hint_u j).mul_const (star (μ i)))
    have h2 : Integrable
        (fun ω ↦ (star (u ω i) * u ω j - u ω j * star (μ i)) - μ j * star (u ω i)) P :=
      h1.sub ((hint_s i).const_mul (μ j))
    have hstar_int : ∫ ω, star (u ω i) ∂P = star (μ i) := by
      simpa [μ, complexMeanVec] using integral_conj (f := fun ω ↦ u ω i) (μ := P)
    rw [complexCovMatrix_apply]; simp_rw [hsub]
    rw [integral_add h2 (integrable_const _), integral_sub h1 ((hint_s i).const_mul (μ j)),
      integral_sub (hint_prod i j) ((hint_u j).mul_const (star (μ i))),
      integral_mul_const, integral_const_mul, integral_const, hstar_int, probReal_univ, one_smul]
    dsimp only [μ, complexMeanVec]; ring
  simp_rw [dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint_prod i j).const_mul (B i j)]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hint_prod _ j).const_mul _, integral_const_mul, hcov]
  simp only [mul_add, Finset.sum_add_distrib]; congr 1

/-- Integrability of a quadratic form $\mathbf{z}^H \mathbf{B} \mathbf{z}$ under
$\mathcal{CN}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
theorem integrable_quadForm_properComplexGaussianMeasure {n : ℕ} (μ : Fin n → ℂ)
    (C B : Matrix (Fin n) (Fin n) ℂ) :
    Integrable (fun z : Fin n → ℂ ↦ star z ⬝ᵥ (B *ᵥ z)) (properComplexGaussianMeasure μ C) := by
  have hu (i : Fin n) : MemLp (fun z : Fin n → ℂ ↦ z i) 2 (properComplexGaussianMeasure μ C) :=
    memLp_apply_properComplexGaussianMeasure μ C i 2 (by simp)
  simp_rw [dotProduct_mulVec_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hu i).star.integrable_mul (hu j)).const_mul (B i j)

/-- For $\mathbf{z} \sim \mathcal{CN}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with positive
semidefinite $\boldsymbol{\Sigma}$, $\mathbb{E}[\mathbf{z}^H \mathbf{B} \mathbf{z}] =
\boldsymbol{\mu}^H \mathbf{B} \boldsymbol{\mu} + \mathrm{tr}(\mathbf{B}\boldsymbol{\Sigma})$. -/
theorem lemma4_properComplexGaussian_quadForm_eq {n : ℕ} (μ : Fin n → ℂ)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ z : Fin n → ℂ, star z ⬝ᵥ (B *ᵥ z) ∂properComplexGaussianMeasure μ C =
      star μ ⬝ᵥ (B *ᵥ μ) + (B * C).trace := by
  have hu (i : Fin n) : MemLp (fun z : Fin n → ℂ ↦ z i) 2 (properComplexGaussianMeasure μ C) :=
    memLp_apply_properComplexGaussianMeasure μ C i 2 (by simp)
  have hmean : complexMeanVec (properComplexGaussianMeasure μ C) (fun z ↦ z) = μ := by
    ext i; rw [complexMeanVec_apply,
      ← eval_integral (f := fun z : Fin n → ℂ ↦ z) (fun j ↦ (hu j).integrable one_le_two) i,
      integral_id_properComplexGaussianMeasure]
  have hcov : complexCovMatrix (properComplexGaussianMeasure μ C) (fun z ↦ z) = C := by
    ext i j; rw [complexCovMatrix_apply, hmean]
    exact integral_mul_conj_sub_properComplexGaussianMeasure μ hC i j
  exact (lemma4_integral_quadForm_eq (fun z : Fin n → ℂ ↦ z) hu B).trans (by rw [hmean, hcov])

/-- Integrability of $(\mathbf{x}^H \mathbf{M} \mathbf{x})(\mathbf{x}^H \mathbf{N} \mathbf{x})$
under $\mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}})$. -/
theorem integrable_quadForm_mul_properComplexGaussianMeasure_zero {N : ℕ}
    (Rbar M N_mat : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun x : Fin N → ℂ ↦ (star x ⬝ᵥ (M *ᵥ x)) * (star x ⬝ᵥ (N_mat *ᵥ x)))
      (properComplexGaussianMeasure 0 Rbar) := by
  have hexp (x : Fin N → ℂ) : (star x ⬝ᵥ (M *ᵥ x)) * (star x ⬝ᵥ (N_mat *ᵥ x)) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (M i j * N_mat k l) * (x j * star (x i) * x l * star (x k)) := by
    rw [dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum, sum_mul_sum_four]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  have h4 := integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    (0 : Fin N → ℂ) Rbar (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    ![j, l] ![i, k] 0 0
  have h4' : Integrable (fun x : Fin N → ℂ ↦ x j * star (x i) * x l * star (x k))
      (properComplexGaussianMeasure 0 Rbar) := by
    refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero]
    ring
  exact h4'.const_mul (M i j * N_mat k l)

/-- For $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}})$ with positive semidefinite
$\bar{\mathbf{R}}$, $\mathbb{E}[\mathbf{x}^H \mathbf{M} \mathbf{x} \mathbf{x}^H \mathbf{N}
\mathbf{x}] = \mathrm{tr}(\bar{\mathbf{R}}\mathbf{M}\bar{\mathbf{R}}\mathbf{N}) +
\mathrm{tr}(\bar{\mathbf{R}}\mathbf{M})\mathrm{tr}(\bar{\mathbf{R}}\mathbf{N})$. -/
theorem lemma7_properComplexGaussian_quadForm_mul_eq {N : ℕ}
    {Rbar : Matrix (Fin N) (Fin N) ℂ} (hR : Rbar.PosSemidef)
    (M N_mat : Matrix (Fin N) (Fin N) ℂ) :
    ∫ x : Fin N → ℂ, (star x ⬝ᵥ (M *ᵥ x)) * (star x ⬝ᵥ (N_mat *ᵥ x))
        ∂properComplexGaussianMeasure 0 Rbar =
      (Rbar * M * Rbar * N_mat).trace + (Rbar * M).trace * (Rbar * N_mat).trace := by
  have hterm_int (i j k l : Fin N) :
      Integrable (fun x : Fin N → ℂ ↦
        (M i j * N_mat k l) * (x j * star (x i) * x l * star (x k)))
        (properComplexGaussianMeasure 0 Rbar) := by
    have h4 := integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      (0 : Fin N → ℂ) Rbar (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
      ![j, l] ![i, k] 0 0
    have h4' : Integrable (fun x : Fin N → ℂ ↦ x j * star (x i) * x l * star (x k))
        (properComplexGaussianMeasure 0 Rbar) := by
      refine h4.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero]
      ring
    exact h4'.const_mul (M i j * N_mat k l)
  have hterm_val (i j k l : Fin N) :
      ∫ x : Fin N → ℂ, (M i j * N_mat k l) * (x j * star (x i) * x l * star (x k))
          ∂properComplexGaussianMeasure 0 Rbar =
        (M i j * N_mat k l) * (Rbar j i * Rbar l k + Rbar j k * Rbar l i) := by
    rw [integral_const_mul]
    have h4 := integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
      (0 : Fin N → ℂ) hR ![j, l] ![i, k]
    have hfun : (fun x : Fin N → ℂ ↦ x j * star (x i) * x l * star (x k)) =
        fun x ↦ (∏ a : Fin 2, (x (![j, l] a) - (0 : Fin N → ℂ) (![j, l] a))) *
          ∏ b : Fin 2, star (x (![i, k] b) - (0 : Fin N → ℂ) (![i, k] b)) := by
      ext x
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero]
      ring
    rw [hfun, h4, Matrix.permanent_succ_column _ 0, Fin.sum_univ_two]
    simp only [Matrix.permanent_unique, Matrix.submatrix_apply, Fin.default_eq_zero,
      Fin.succAbove_zero, Fin.succ_zero_eq_one,
      show Fin.succAbove (1 : Fin 2) 0 = 0 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hexp (x : Fin N → ℂ) : (star x ⬝ᵥ (M *ᵥ x)) * (star x ⬝ᵥ (N_mat *ᵥ x)) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (M i j * N_mat k l) * (x j * star (x i) * x l * star (x k)) := by
    rw [dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum, sum_mul_sum_four]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int i j k l]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hterm_int _ j k l]
  simp_rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm_int _ _ k l]
  simp_rw [integral_finsetSum _ fun l _ ↦ hterm_int _ _ _ l,
    hterm_val, mul_add, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  · have htr4 : (Rbar * M * Rbar * N_mat).trace =
        ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
          (M i j * Rbar j k) * (N_mat k l * Rbar l i) := by
      calc
        (Rbar * M * Rbar * N_mat).trace
            = (Rbar * (M * Rbar * N_mat)).trace := by simp only [Matrix.mul_assoc]
        _ = (M * Rbar * N_mat * Rbar).trace := Matrix.trace_mul_comm _ _
        _ = ((M * Rbar) * (N_mat * Rbar)).trace := by simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin N, ∑ k : Fin N, ((M * Rbar) i k) * ((N_mat * Rbar) k i) := by
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
              (M i j * Rbar j k) * (N_mat k l * Rbar l i) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.mul_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    rw [htr4]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [Matrix.trace_mul_comm Rbar M, Matrix.trace_mul_comm Rbar N_mat]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [sum_mul_sum_four]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- `HasLaw` form of `lemma7_properComplexGaussian_quadForm_mul_eq`. -/
theorem lemma7_hasLaw_quadForm_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : Ω → Fin N → ℂ} {Rbar : Matrix (Fin N) (Fin N) ℂ} (hR : Rbar.PosSemidef)
    (hX : HasLaw X (properComplexGaussianMeasure 0 Rbar) P)
    (M N_mat : Matrix (Fin N) (Fin N) ℂ) :
    ∫ ω, (star (X ω) ⬝ᵥ (M *ᵥ X ω)) * (star (X ω) ⬝ᵥ (N_mat *ᵥ X ω)) ∂P =
      (Rbar * M * Rbar * N_mat).trace + (Rbar * M).trace * (Rbar * N_mat).trace := by
  let f : (Fin N → ℂ) → ℂ := fun x ↦ (star x ⬝ᵥ (M *ᵥ x)) * (star x ⬝ᵥ (N_mat *ᵥ x))
  have hcont : Continuous f := by simp only [f, dotProduct, mulVec, Pi.star_apply]; fun_prop
  change ∫ ω, (f ∘ X) ω ∂P = _; rw [hX.integral_comp hcont.aestronglyMeasurable]
  exact lemma7_properComplexGaussian_quadForm_mul_eq hR M N_mat

private theorem star_dotProduct_mulVec {n : ℕ} (u : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    star (star u ⬝ᵥ (B *ᵥ u)) = star u ⬝ᵥ (Bᴴ *ᵥ u) := by
  simp only [dotProduct_mulVec_eq_sum, star_sum, star_mul, star_star, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem trace_mul_conjTranspose_eq_star_trace {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian) (B : Matrix (Fin n) (Fin n) ℂ) :
    (C * Bᴴ).trace = star ((C * B).trace) := by
  calc
    (C * Bᴴ).trace = (Bᴴ * C).trace := Matrix.trace_mul_comm C Bᴴ
    _ = (Bᴴ * Cᴴ).trace := by rw [hC.eq]
    _ = (C * B)ᴴ.trace := by rw [Matrix.conjTranspose_mul]
    _ = star ((C * B).trace) := Matrix.trace_conjTranspose (C * B)

/-- For $\mathbf{u} \sim \mathcal{CN}(\mathbf{0}, \boldsymbol{\Sigma})$ with positive semidefinite
$\boldsymbol{\Sigma}$, $\mathbb{E}[|\mathbf{u}^H \mathbf{B} \mathbf{u}|^2] =
|\mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B})|^2 +
\mathrm{tr}(\boldsymbol{\Sigma}\mathbf{B}\boldsymbol{\Sigma}\mathbf{B}^H)$ (in $\mathbb{C}$). -/
theorem lemma5_properComplexGaussian_norm_quadForm_sq_eq {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ u : Fin n → ℂ, ((‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 : ℝ) : ℂ) ∂properComplexGaussianMeasure 0 C =
      ((‖(C * B).trace‖ ^ 2 : ℝ) : ℂ) + (C * B * C * Bᴴ).trace := by
  have hrew (u : Fin n → ℂ) : ((‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 : ℝ) : ℂ) =
      (star u ⬝ᵥ (B *ᵥ u)) * (star u ⬝ᵥ (Bᴴ *ᵥ u)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_dotProduct_mulVec]
  simp_rw [hrew]
  rw [lemma7_properComplexGaussian_quadForm_mul_eq hC B Bᴴ,
    trace_mul_conjTranspose_eq_star_trace hC.isHermitian B,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, add_comm]

/-- Real Bochner integral form of `lemma5_properComplexGaussian_norm_quadForm_sq_eq`. -/
theorem lemma5_properComplexGaussian_norm_quadForm_sq_re_eq {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ u : Fin n → ℂ, ‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      ‖(C * B).trace‖ ^ 2 + (C * B * C * Bᴴ).trace.re := by
  have hint_c : Integrable (fun u : Fin n → ℂ ↦ ((‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 : ℝ) : ℂ))
      (properComplexGaussianMeasure 0 C) := by
    have hrew : (fun u : Fin n → ℂ ↦ ((‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 : ℝ) : ℂ)) =
        fun u ↦ (star u ⬝ᵥ (B *ᵥ u)) * (star u ⬝ᵥ (Bᴴ *ᵥ u)) := by
      ext u; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
        star_dotProduct_mulVec]
    rw [hrew]; exact integrable_quadForm_mul_properComplexGaussianMeasure_zero C B Bᴴ
  have hre := congrArg Complex.re (lemma5_properComplexGaussian_norm_quadForm_sq_eq hC B)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint_c] at hre
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.add_re] using hre

/-- `HasLaw` form of `lemma5_properComplexGaussian_norm_quadForm_sq_eq`. -/
theorem lemma5_hasLaw_norm_quadForm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {U : Ω → Fin n → ℂ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef)
    (hU : HasLaw U (properComplexGaussianMeasure 0 C) P) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ ω, ((‖star (U ω) ⬝ᵥ (B *ᵥ U ω)‖ ^ 2 : ℝ) : ℂ) ∂P =
      ((‖(C * B).trace‖ ^ 2 : ℝ) : ℂ) + (C * B * C * Bᴴ).trace := by
  let f : (Fin n → ℂ) → ℂ := fun u ↦ ((‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 : ℝ) : ℂ)
  have hcont : Continuous f := by simp only [f, dotProduct, mulVec, Pi.star_apply]; fun_prop
  change ∫ ω, (f ∘ U) ω ∂P = _; rw [hU.integral_comp hcont.aestronglyMeasurable]
  exact lemma5_properComplexGaussian_norm_quadForm_sq_eq hC B

/-- Counterexample to Lemma 5 when $\boldsymbol{\mu} \neq \mathbf{0}$ ($n = 1$,
$\boldsymbol{\mu} = (1)$, $\boldsymbol{\Sigma} = \mathbf{B} = \mathbf{I}_1 \succ 0$). -/
theorem lemma5_nonzero_mean_counterexample :
    let μ : Fin 1 → ℂ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    μ ≠ 0 ∧ C.PosDef ∧ B.PosDef ∧ B.IsHermitian ∧
      ∫ u : Fin 1 → ℂ, ((‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 : ℝ) : ℂ) ∂properComplexGaussianMeasure μ C ≠
        ((‖(C * B).trace‖ ^ 2 : ℝ) : ℂ) + (C * B * C * Bᴴ).trace := by
  dsimp only
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0),
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.isHermitian_one, ?_⟩
  intro heq
  let μ : Fin 1 → ℂ := fun _ ↦ 1
  let P := properComplexGaussianMeasure μ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let g : (Fin 1 → ℂ) → ℝ := fun u ↦ ‖star u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ u)‖
  have hg_val (u : Fin 1 → ℂ) : g u = ‖u 0‖ ^ 2 := by simp [g, dotProduct, mulVec, sq]
  have hquad_val (u : Fin 1 → ℂ) :
      star u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ u) = ((g u : ℝ) : ℂ) := by
    rw [hg_val u]; simp [dotProduct, mulVec, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint_gc : Integrable (fun u : Fin 1 → ℂ ↦ ((g u : ℝ) : ℂ)) P := by
    simpa only [hquad_val] using integrable_quadForm_properComplexGaussianMeasure μ 1 1
  have hint_g : Integrable g P := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hint_gc.re
  have hint_g_val : ∫ u, g u ∂P = 2 := by
    have h4 : ∫ z : Fin 1 → ℂ, star z ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ z) ∂P =
        star μ ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ μ) +
          ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1).trace :=
      lemma4_properComplexGaussian_quadForm_eq μ Matrix.PosDef.one.posSemidef 1
    simp_rw [hquad_val] at h4
    have hre := congrArg Complex.re h4
    have h1 := integral_re hint_gc; rw [RCLike.re_eq_complex_re] at h1
    change ∫ u, ((g u : ℝ) : ℂ).re ∂P = (∫ u, ((g u : ℝ) : ℂ) ∂P).re at h1
    simp only [Complex.ofReal_re] at h1; rw [h1, hre]; simp [μ, hg_val, Matrix.trace]; norm_num
  have hrhs_re : ((((‖((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1).trace‖ ^ 2 : ℝ) : ℂ) +
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 * 1 * 1ᴴ).trace).re) = 2 := by
    simp [Matrix.trace]; norm_num
  have hint_c : Integrable (fun u : Fin 1 → ℂ ↦ (((g u) ^ 2 : ℝ) : ℂ)) P := by
    by_contra hnot
    have hundef : ∫ u : Fin 1 → ℂ, (((g u) ^ 2 : ℝ) : ℂ) ∂P = 0 := integral_undef hnot
    have hre := congrArg Complex.re heq
    change (∫ u : Fin 1 → ℂ, (((g u) ^ 2 : ℝ) : ℂ) ∂P).re = _ at hre
    rw [hundef, hrhs_re] at hre; norm_num at hre
  have hint_gsq : Integrable (fun u ↦ (g u) ^ 2) P := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hint_c.re
  have hlhs_re : ∫ u, (g u) ^ 2 ∂P = 2 := by
    have hre := congrArg Complex.re heq
    change (∫ u : Fin 1 → ℂ, (((g u) ^ 2 : ℝ) : ℂ) ∂P).re = _ at hre; rw [hrhs_re] at hre
    have h1 := integral_re hint_c; rw [RCLike.re_eq_complex_re] at h1
    change ∫ u, ((((g u) ^ 2 : ℝ) : ℂ)).re ∂P = (∫ u, (((g u) ^ 2 : ℝ) : ℂ) ∂P).re at h1
    simp only [Complex.ofReal_re] at h1; rw [h1, hre]
  have hvar_nonneg : 0 ≤ ∫ u, (((g u) ^ 2 - 4 * g u) + 4) ∂P :=
    integral_nonneg fun u ↦ by
      have h : (g u) ^ 2 - 4 * g u + 4 = (g u - 2) ^ 2 := by ring
      rw [h]; exact sq_nonneg _
  have hsub_int : Integrable (fun u ↦ (g u) ^ 2 - 4 * g u) P := hint_gsq.sub (hint_g.const_mul 4)
  rw [integral_add hsub_int (integrable_const 4),
    integral_sub hint_gsq (hint_g.const_mul 4), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hlhs_re, hint_g_val] at hvar_nonneg
  linarith

/-- Non-asymptotic Chebyshev sample-mean tail inequality for pairwise independent random
variables with $\mathrm{Var}(X_i) \le c_i$. -/
theorem lemma2_chebyshev_sampleMean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (c : Fin n → ℝ) {ε : ℝ}
    (hX : ∀ i : Fin n, MemLp (X i) 2 P) (hindep : Pairwise fun i j : Fin n ↦ X i ⟂ᵢ[P] X j)
    (hvar : ∀ i : Fin n, Var[X i; P] ≤ c i) (hε : 0 < ε) :
    P.real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) -
      (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω', X i ω' ∂P)|} ≤
      (∑ i : Fin n, c i) / ((n : ℝ) ^ 2 * ε ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hempty : {ω : Ω | ε ≤ |((0 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 0, X i ω) -
        ((0 : ℕ) : ℝ)⁻¹ * (∑ i : Fin 0, ∫ ω', X i ω' ∂P)|} = ∅ := by
      ext ω; simp [not_le_of_gt hε]
    rw [hempty]; simp
  · let S : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω
    have hS_Lp : MemLp S 2 P :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hX i).const_mul (n : ℝ)⁻¹
    have hS_mean : ∫ ω, S ω ∂P = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω', X i ω' ∂P := by
      simp only [S]
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (fun i _ ↦ (hX i).integrable one_le_two)]
    have hS_var : Var[S; P] ≤ (∑ i : Fin n, c i) / (n : ℝ) ^ 2 := by
      have h1 : Var[S; P] = ((n : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ ∑ i : Fin n, X i ω; P] :=
        variance_const_mul (n : ℝ)⁻¹ (fun ω ↦ ∑ i : Fin n, X i ω) P
      have hsum_fn : (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i ∈ Finset.univ, X i := by ext ω; simp
      have h2 : Var[fun ω ↦ ∑ i : Fin n, X i ω; P] = ∑ i : Fin n, Var[X i; P] := by
        rw [hsum_fn]
        exact IndepFun.variance_sum (fun i _ ↦ hX i) (fun i _ j _ hij ↦ hindep hij)
      rw [h1, h2]
      calc ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Var[X i; P])
            ≤ ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, c i) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hvar i) (sq_nonneg _)
        _ = (∑ i : Fin n, c i) / (n : ℝ) ^ 2 := by ring
    have hcheb_real : P.real {ω | ε ≤ |S ω - ∫ ω', S ω' ∂P|} ≤ Var[S; P] / ε ^ 2 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hS_Lp hε)).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S P) (sq_nonneg ε)))
    rw [← hS_mean]
    exact hcheb_real.trans ((div_le_div_of_nonneg_right hS_var (sq_nonneg ε)).trans_eq
      (div_div _ _ _))

/-- Chebyshev law of large numbers in probability under
$\frac{1}{n^2}\sum_{i=1}^n c_{n, i} \to 0$. -/
theorem lemma2_chebyshev_tendsto_in_prob {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ) (c : ∀ n, Fin n → ℝ)
    (hX : ∀ n (i : Fin n), MemLp (X n i) 2 (P n))
    (hindep : ∀ n, Pairwise fun i j : Fin n ↦ X n i ⟂ᵢ[P n] X n j)
    (hvar : ∀ n (i : Fin n), Var[X n i; P n] ≤ c n i)
    (hc : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, c n i) / (n : ℝ) ^ 2) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (P n).real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X n i ω) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω', X n i ω' ∂(P n))|}) atTop (nhds 0) := by
  have hub : Tendsto (fun n : ℕ ↦ (∑ i : Fin n, c n i) / ((n : ℝ) ^ 2 * ε ^ 2))
      atTop (nhds 0) := by
    have hrew : (fun n : ℕ ↦ (∑ i : Fin n, c n i) / ((n : ℝ) ^ 2 * ε ^ 2)) =
        fun n : ℕ ↦ ((∑ i : Fin n, c n i) / (n : ℝ) ^ 2) / ε ^ 2 := by ext n; rw [div_div]
    rw [hrew, ← zero_div (ε ^ 2)]; exact hc.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ lemma2_chebyshev_sampleMean_le (X n) (c n) (hX n) (hindep n) (hvar n) hε)

/-- Uniform-variance specialization of `lemma2_chebyshev_tendsto_in_prob`. -/
theorem lemma2_chebyshev_tendsto_in_prob_of_uniform {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Fin n → Ω n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hX : ∀ n (i : Fin n), MemLp (X n i) 2 (P n))
    (hindep : ∀ n, Pairwise fun i j : Fin n ↦ X n i ⟂ᵢ[P n] X n j)
    (hvar : ∀ n (i : Fin n), Var[X n i; P n] ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (P n).real {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X n i ω) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ ω', X n i ω' ∂(P n))|}) atTop (nhds 0) := by
  refine lemma2_chebyshev_tendsto_in_prob X (fun _ _ ↦ C) hX hindep hvar ?_ hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat C) (fun _ ↦ by positivity) (fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [hnR.ne'])

private theorem sum_four_pow_fin (n : ℕ) :
    (∑ i : Fin n, (4 : ℝ) ^ (i : ℕ)) = ((4 : ℝ) ^ n - 1) / 3 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih, pow_succ]; ring

private theorem nat_add_one_le_four_pow (n : ℕ) : (n : ℝ) + 1 ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih => push_cast; rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ m by positivity]

/-- Counterexample to Lemma 2 when $c_i = 16^i < \infty$ grows without a rate constraint. -/
theorem lemma2_unbounded_variance_counterexample :
    ∃ (c : ℕ → ℝ) (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (X : ∀ n, Fin (n + 1) → Ω n → ℝ),
      (∀ n (i : Fin (n + 1)), MemLp (X n i) 2 (P n)) ∧
      (∀ n, Pairwise fun i j : Fin (n + 1) ↦ X n i ⟂ᵢ[P n] X n j) ∧
      (∀ n (i : Fin (n + 1)), Var[X n i; P n] ≤ c (i : ℕ)) ∧
      ¬ Tendsto
        (fun n : ℕ ↦ (P n).real
          {ω | (1 / 2 : ℝ) ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), X n i ω) -
            ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), ∫ ω', X n i ω' ∂(P n))|})
        atTop (nhds 0) := by
  let μBool : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμBool : IsProbabilityMeasure μBool := ⟨by simp [μBool, ENNReal.inv_two_add_inv_two]⟩
  let P (n : ℕ) : Measure (Fin (n + 1) → Bool) := Measure.pi (fun _ : Fin (n + 1) ↦ μBool)
  have hP (n : ℕ) : IsProbabilityMeasure (P n) := inferInstance
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hrad_abs (b : Bool) : |rad b| = 1 := by cases b <;> norm_num [rad]
  have hrad_sq (b : Bool) : (rad b) ^ 2 = 1 := by cases b <;> norm_num [rad]
  let c : ℕ → ℝ := fun k ↦ (16 : ℝ) ^ k
  let X (n : ℕ) (i : Fin (n + 1)) (ω : Fin (n + 1) → Bool) : ℝ := rad (ω i) * (4 : ℝ) ^ (i : ℕ)
  have hX_meas (n : ℕ) (i : Fin (n + 1)) : Measurable (X n i) := Measurable.of_discrete
  have hX_abs (n : ℕ) (i : Fin (n + 1)) (ω : Fin (n + 1) → Bool) :
      |X n i ω| = (4 : ℝ) ^ (i : ℕ) := by simp [X, abs_mul, hrad_abs]
  have hX_Lp (n : ℕ) (i : Fin (n + 1)) : MemLp (X n i) 2 (P n) :=
    MemLp.of_bound (hX_meas n i).aestronglyMeasurable ((4 : ℝ) ^ (i : ℕ))
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, hX_abs])
  have hX_indep (n : ℕ) : Pairwise fun i j : Fin (n + 1) ↦ X n i ⟂ᵢ[P n] X n j := by
    intro i j hij
    have hpi := iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ μBool)
      (X := fun k : Fin (n + 1) ↦ fun b : Bool ↦ rad b * (4 : ℝ) ^ (k : ℕ))
      (fun k ↦ Measurable.aemeasurable (by fun_prop))
    exact hpi.indepFun hij
  have hX_mean (n : ℕ) (i : Fin (n + 1)) : ∫ ω, X n i ω ∂(P n) = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ μBool) i
    let f : Bool → ℝ := fun b ↦ rad b * (4 : ℝ) ^ (i : ℕ)
    have hf : Measurable f := Measurable.of_discrete
    have hmap : ∫ ω, X n i ω ∂(P n) = ∫ b, f b ∂μBool := by
      rw [← hmp.map_eq, integral_map hmp.aemeasurable hf.aestronglyMeasurable]
    rw [hmap]
    have h2ne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
    have hint_t : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
    have hint_f : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
    rw [integral_add_measure (hint_t.smul_measure h2ne) (hint_f.smul_measure h2ne)]
    simp [integral_smul_measure, integral_dirac, f, rad]
  have hX_var (n : ℕ) (i : Fin (n + 1)) : Var[X n i; P n] ≤ c (i : ℕ) := by
    calc Var[X n i; P n] ≤ ∫ ω, (X n i ω) ^ 2 ∂(P n) :=
          variance_le_expectation_sq (hX_meas n i).aestronglyMeasurable
      _ = ∫ _ω, c (i : ℕ) ∂(P n) := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp only [X, c, mul_pow, hrad_sq, one_mul]
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ = c (i : ℕ) := by simp [probReal_univ]
  refine ⟨c, fun n ↦ Fin (n + 1) → Bool, inferInstance, P, hP, X,
    hX_Lp, hX_indep, hX_var, ?_⟩
  have hevent (n : ℕ) :
      {ω : Fin (n + 1) → Bool |
        (1 / 2 : ℝ) ≤ |((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), X n i ω) -
          ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), ∫ ω', X n i ω' ∂(P n))|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hX_mean, Finset.sum_const_zero,
      mul_zero, sub_zero]; rw [Fin.sum_univ_castSucc]
    have hprev : |∑ i : Fin n, X n i.castSucc ω| ≤ ((4 : ℝ) ^ n - 1) / 3 := by
      calc |∑ i : Fin n, X n i.castSucc ω|
            ≤ ∑ i : Fin n, |X n i.castSucc ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, (4 : ℝ) ^ (i : ℕ) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hX_abs, Fin.val_castSucc]
        _ = ((4 : ℝ) ^ n - 1) / 3 := sum_four_pow_fin n
    have hlast : |X n (Fin.last n) ω| = (4 : ℝ) ^ n := by rw [hX_abs, Fin.val_last]
    have htri : |X n (Fin.last n) ω| - |∑ i : Fin n, X n i.castSucc ω| ≤
        |(∑ i : Fin n, X n i.castSucc ω) + X n (Fin.last n) ω| := by
      simpa [sub_neg_eq_add, add_comm] using
        abs_sub_abs_le_abs_sub (X n (Fin.last n) ω) (-(∑ i : Fin n, X n i.castSucc ω))
    have hpow := nat_add_one_le_four_pow n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hn_cast, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; linarith
  simp_rw [hevent, probReal_univ]
  exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end Papers.arxiv_2408_14598
