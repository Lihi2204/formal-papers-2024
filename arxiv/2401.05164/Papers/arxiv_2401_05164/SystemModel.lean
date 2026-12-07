module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Tarable, Laura Dossi, Giuseppe
   Virone, Alessandro Nordio, "IRS Configuration Techniques for Ultra Wideband Signals and THz
   Communications", arXiv:2401.05164 (v1), https://arxiv.org/abs/2401.05164v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# System Model, Physical THz Channel, and Multi-Beam Signal Architecture

This module formalizes the system model, physical terahertz (THz) propagation model,
rate-maximization objective, received-power quadratic structure, and multi-beam sub-band transmit
signal model of Alberto Tarable, Laura Dossi, Giuseppe Virone, and Alessandro Nordio,
*IRS Configuration Techniques for Ultra Wideband Signals and THz Communications*
(`arXiv:2401.05164v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_05164.irsElementResponse`, `Papers.arxiv_2401_05164.phaseShiftVector`,
  and `Papers.arxiv_2401_05164.IsUnimodular`: frequency-dependent IRS meta-atom response
  $\zeta_\ell(f) = \widetilde{\zeta}(f) e^{j \theta_\ell}$, phase-shift configuration vector
  $\gamma_\ell = e^{j \theta_\ell}$, and unimodular constraint $|\gamma_\ell| = 1$ with phase
  parametrization equivalence.
* `Papers.arxiv_2401_05164.transmitPower`: total base-station transmit power
  $P^{\mathrm{tx}} = \int_{\mathcal{B}} \mathrm{tr}\{\mathbf{G}(f)\}\,\mathrm{d}f$ and its
  nonnegativity for positive-semidefinite input power spectral density (PSD) matrices.
* `Papers.arxiv_2401_05164.channelMatrixFromGamma`, `Papers.arxiv_2401_05164.channelMatrix`,
  `Papers.arxiv_2401_05164.irsPathMatrix`, `Papers.arxiv_2401_05164.irsReceiveVector`,
  `Papers.arxiv_2401_05164.irsTransmitVector`, `Papers.arxiv_2401_05164.reflectorPathMatrix`,
  and `Papers.arxiv_2401_05164.multipathMatrix`: end-to-end frequency-dependent MIMO channel
  matrix $\mathbf{H}(f, \boldsymbol{\theta}) = \sum_{\ell=1}^L e^{j\theta_\ell}\mathbf{H}_\ell(f)
  + \bar{\mathbf{H}}(f)$, physical THz IRS path matrix with molecular absorption and effective
  meta-atom areas, rank-$1$ outer-product factorization
  $\mathbf{H}_\ell(f) = \mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$
  (`irsPathMatrix_eq_vecMulVec`, `rank_irsPathMatrix_le_one`), and image-theorem specular reflector
  multipath model.
* `Papers.arxiv_2401_05164.receivedCovariance`, `Papers.arxiv_2401_05164.achievableRate`,
  `Papers.arxiv_2401_05164.receivedPowerFromGamma`, `Papers.arxiv_2401_05164.receivedPower`,
  `Papers.arxiv_2401_05164.irsCorrelationMatrix`, `Papers.arxiv_2401_05164.multipathPower`,
  `Papers.arxiv_2401_05164.crossCorrelationVector`, `Papers.arxiv_2401_05164.rankModeMeasure`,
  and `Papers.arxiv_2401_05164.ucqpObjective`: received spatial covariance
  $\mathbf{Q}(f,\boldsymbol{\theta}) = \mathbf{H}(f,\boldsymbol{\theta})\mathbf{G}(f)
  \mathbf{H}^{\mathsf{H}}(f,\boldsymbol{\theta})$, achievable rate $R(\boldsymbol{\theta})$,
  received power $P^{\mathrm{rx}}(\boldsymbol{\theta})$, IRS spatial-frequency correlation matrix
  $\mathbf{T}$, multipath power $w$, IRS-multipath cross-correlation vector $\mathbf{q}$, spatial
  mode measure $B_m$, and the Unimodular-Constraint Quadratic Problem (UCQP) objective.
* `Papers.arxiv_2401_05164.multiBeamPsd`, `Papers.arxiv_2401_05164.rectPulse`,
  `Papers.arxiv_2401_05164.subbandCenterFreq`, `Papers.arxiv_2401_05164.subbandPsd`,
  `Papers.arxiv_2401_05164.equalPowerLoading`, and
  `Papers.arxiv_2401_05164.ulaSteeringVector`: $K$-beam transmit PSD matrix
  $\mathbf{G}(f) = \sum_{k=1}^K g_k(f)\mathbf{v}_k(f)\mathbf{v}_k^{\mathsf{H}}(f)$, sub-band
  rectangular pulse allocation, equal power loading across allocated sub-bands, and uniform linear
  array (ULA) central and sub-band adapted beamforming vectors.

## Source correspondence

* Section II, Equation `Eq:Pt` (line 523): `transmitPower`, `transmitPower_nonneg`.
* Section II-A, Equation `eq:zeta_ell_approx` (line 549): `irsElementResponse`,
  `phaseShiftVector`, `IsUnimodular`, `exists_phaseShiftVector_of_isUnimodular`,
  `norm_sq_sum_of_isUnimodular`.
* Section II-B, Equations `eq:H_f`, `eq:Hl_f`, `eq:barH` (lines 594–646) and Appendix A (line
  1764): `channelMatrixFromGamma`, `channelMatrix`, `effectiveArea`, `pathDistance`, `pathDelay`,
  `irsPathMatrix`, `irsReceiveVector`, `irsTransmitVector`, `irsPathMatrix_eq_vecMulVec`,
  `rank_irsPathMatrix_le_one`, `reflectorPathMatrix`, `multipathMatrix`.
* Section II-C, Equations `eq:R`, `eq:problem` (lines 665–673) and Appendix A (line 1654):
  `receivedCovariance`, `posSemidef_receivedCovariance`, `rank_receivedCovariance_le`,
  `achievableRate`.
* Section III & Section IV, Equations `eq:P_r`, `eq:Tm`, `eq:B_m`, `eq:q_ell`, `eq:UCQP`
  (lines 686–760): `receivedPowerFromGamma`, `receivedPower`, `irsCorrelationMatrix`,
  `multipathPower`, `crossCorrelationVector`, `rankModeMeasure`, `ucqpObjective`.
* Section V-B, Equations `eq:G_simulations`, `eq:gk`, `eq:central_bf`, `eq:adapted_bf`
  (lines 1079–1160): `multiBeamPsd`, `posSemidef_multiBeamPsd`, `rank_multiBeamPsd_le`,
  `trace_multiBeamPsd`, `transmitPower_multiBeamPsd`, `rectPulse`, `subbandCenterFreq`,
  `subbandPsd`, `integral_rectPulse`, `integral_subbandPsd`, `equalPowerLoading`,
  `sum_equalPowerLoading`, `ulaSteeringVector`, `star_dotProduct_ulaSteeringVector_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05164

open MeasureTheory Matrix Complex
open scoped Matrix ComplexOrder

/-! ### Section II-A: IRS Element Frequency Response and Unimodular Phase Shifts -/

/-- Frequency response $\zeta_\ell(f) = \widetilde{\zeta}(f) e^{j \theta}$ of an intelligent
reflecting surface (IRS) element with controllable phase shift $\theta \in \mathbb{R}$ and
non-controllable base complex frequency response $\widetilde{\zeta}(f)$. -/
@[expose] noncomputable def irsElementResponse (ζTilde : ℝ → ℂ) (θ : ℝ) (f : ℝ) : ℂ :=
  ζTilde f * Complex.exp (Complex.I * (θ : ℂ))

theorem irsElementResponse_def (ζTilde : ℝ → ℂ) (θ : ℝ) (f : ℝ) :
    irsElementResponse ζTilde θ f = ζTilde f * Complex.exp (Complex.I * (θ : ℂ)) := rfl

/-- The magnitude of the IRS element frequency response equals the magnitude of the base frequency
response $\widetilde{\zeta}(f)$, independently of the phase shift $\theta$. -/
@[simp, grind =]
theorem norm_irsElementResponse (ζTilde : ℝ → ℂ) (θ : ℝ) (f : ℝ) :
    ‖irsElementResponse ζTilde θ f‖ = ‖ζTilde f‖ := by
  rw [irsElementResponse_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For an ideal phase shifter ($\widetilde{\zeta}(f) = 1$), the element response reduces to the
pure phase factor $e^{j \theta}$. -/
@[simp]
theorem irsElementResponse_one (θ : ℝ) (f : ℝ) :
    irsElementResponse (fun _ ↦ 1) θ f = Complex.exp (Complex.I * (θ : ℂ)) := by
  simp [irsElementResponse_def]

/-- Vector of complex phase-shift coefficients $\gamma_\ell = e^{j \theta_\ell}$ across the $L$
reflective elements of the IRS. -/
@[expose] noncomputable def phaseShiftVector {L : ℕ} (θ : Fin L → ℝ) : Fin L → ℂ :=
  fun ℓ ↦ Complex.exp (Complex.I * (θ ℓ : ℂ))

theorem phaseShiftVector_def {L : ℕ} (θ : Fin L → ℝ) :
    phaseShiftVector θ = fun ℓ ↦ Complex.exp (Complex.I * (θ ℓ : ℂ)) := rfl

@[simp, grind =]
theorem phaseShiftVector_apply {L : ℕ} (θ : Fin L → ℝ) (ℓ : Fin L) :
    phaseShiftVector θ ℓ = Complex.exp (Complex.I * (θ ℓ : ℂ)) := rfl

/-- Each entry of `phaseShiftVector θ` has unit complex norm. -/
theorem norm_phaseShiftVector {L : ℕ} (θ : Fin L → ℝ) (ℓ : Fin L) :
    ‖phaseShiftVector θ ℓ‖ = 1 := by
  rw [phaseShiftVector_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem phaseShiftVector_ne_zero {L : ℕ} (θ : Fin L → ℝ) (ℓ : Fin L) :
    phaseShiftVector θ ℓ ≠ 0 := Complex.exp_ne_zero _

/-- Conjugating `phaseShiftVector θ` negates the phase angles. -/
theorem star_phaseShiftVector_apply {L : ℕ} (θ : Fin L → ℝ) (ℓ : Fin L) :
    star (phaseShiftVector θ ℓ) = Complex.exp (-Complex.I * (θ ℓ : ℂ)) := by
  rw [phaseShiftVector_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [neg_mul]

/-- The unimodular constraint $|\gamma_\ell| = 1$ for all $\ell \in \{1, \dots, L\}$ on an IRS
reflection coefficient vector $\boldsymbol{\gamma} \in \mathbb{C}^L$. -/
@[expose] def IsUnimodular {L : ℕ} (γ : Fin L → ℂ) : Prop :=
  ∀ ℓ : Fin L, ‖γ ℓ‖ = 1

theorem isUnimodular_def {L : ℕ} (γ : Fin L → ℂ) :
    IsUnimodular γ = (∀ ℓ : Fin L, ‖γ ℓ‖ = 1) := rfl

@[simp, grind =]
theorem isUnimodular_iff {L : ℕ} {γ : Fin L → ℂ} :
    IsUnimodular γ ↔ ∀ ℓ : Fin L, ‖γ ℓ‖ = 1 := Iff.rfl

theorem IsUnimodular.norm_eq_one {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) (ℓ : Fin L) :
    ‖γ ℓ‖ = 1 := hγ ℓ

theorem IsUnimodular.ne_zero {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) (ℓ : Fin L) :
    γ ℓ ≠ 0 := by
  intro h0
  have h1 := hγ ℓ
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem IsUnimodular.star_mul_self {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) (ℓ : Fin L) :
    star (γ ℓ) * γ ℓ = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hγ ℓ, Complex.ofReal_one, one_pow]

theorem IsUnimodular.mul_star_self {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) (ℓ : Fin L) :
    γ ℓ * star (γ ℓ) = 1 := by
  rw [mul_comm, hγ.star_mul_self ℓ]

/-- Complex conjugation preserves the unimodular constraint. -/
theorem IsUnimodular.star {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    IsUnimodular (star γ) := fun ℓ ↦ by simpa using hγ ℓ

/-- Every phase-shift vector $\gamma_\ell = e^{j \theta_\ell}$ satisfies the unimodular
constraint. -/
theorem isUnimodular_phaseShiftVector {L : ℕ} (θ : Fin L → ℝ) :
    IsUnimodular (phaseShiftVector θ) := fun ℓ ↦ norm_phaseShiftVector θ ℓ

/-- Every unimodular vector $\boldsymbol{\gamma} \in \mathbb{C}^L$ arises as
`phaseShiftVector θ` for an explicit real phase vector $\boldsymbol{\theta} \in \mathbb{R}^L$
(namely $\theta_\ell = \arg(\gamma_\ell)$). -/
theorem exists_phaseShiftVector_of_isUnimodular {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    ∃ θ : Fin L → ℝ, phaseShiftVector θ = γ := by
  refine ⟨fun ℓ ↦ Complex.arg (γ ℓ), funext fun ℓ ↦ ?_⟩
  rw [phaseShiftVector_apply, mul_comm Complex.I]
  have h := Complex.norm_mul_exp_arg_mul_I (γ ℓ)
  rwa [hγ ℓ, Complex.ofReal_one, one_mul] at h

/-- A complex vector $\boldsymbol{\gamma} \in \mathbb{C}^L$ is unimodular if and only if it is
of the form `phaseShiftVector θ` for some $\boldsymbol{\theta} \in \mathbb{R}^L$. -/
theorem isUnimodular_iff_exists_phaseShiftVector {L : ℕ} {γ : Fin L → ℂ} :
    IsUnimodular γ ↔ ∃ θ : Fin L → ℝ, phaseShiftVector θ = γ :=
  ⟨exists_phaseShiftVector_of_isUnimodular, fun ⟨θ, hθ⟩ ↦ hθ ▸ isUnimodular_phaseShiftVector θ⟩

/-- Any unimodular vector $\boldsymbol{\gamma} \in \mathbb{C}^L$ has total squared Euclidean norm
$\sum_{\ell=1}^L |\gamma_\ell|^2 = L$ and Hermitian inner product
$\boldsymbol{\gamma}^{\mathsf{H}}\boldsymbol{\gamma} = L$. -/
theorem norm_sq_sum_of_isUnimodular {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    (∑ ℓ : Fin L, ‖γ ℓ‖ ^ 2 = (L : ℝ)) ∧ star γ ⬝ᵥ γ = (L : ℂ) := by
  constructor
  · simp [hγ.norm_eq_one]
  · simp only [dotProduct, Pi.star_apply, hγ.star_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem star_dotProduct_self_of_isUnimodular {L : ℕ} {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    star γ ⬝ᵥ γ = (L : ℂ) := (norm_sq_sum_of_isUnimodular hγ).2

@[simp]
theorem star_dotProduct_phaseShiftVector_self {L : ℕ} (θ : Fin L → ℝ) :
    star (phaseShiftVector θ) ⬝ᵥ phaseShiftVector θ = (L : ℂ) :=
  star_dotProduct_self_of_isUnimodular (isUnimodular_phaseShiftVector θ)

/-! ### Section II: Base-Station Transmit Power -/

/-- Helper lemma: a function that is nonnegative on a set $B \subseteq \mathbb{R}$ has nonnegative
Bochner set integral over $B$. -/
private theorem setIntegral_nonneg_of_forall_mem {B : Set ℝ} {g : ℝ → ℝ}
    (hg : ∀ f ∈ B, 0 ≤ g f) : 0 ≤ ∫ f in B, g f := by
  by_cases hInt : IntegrableOn g B
  · apply integral_nonneg_of_ae
    change (volume.restrict B) {f | ¬ 0 ≤ g f} = 0
    have hNull : NullMeasurableSet {f | ¬ 0 ≤ g f} (volume.restrict B) := by
      have hSet : {f | ¬ 0 ≤ g f} = g ⁻¹' Set.Iio 0 := by ext f; simp [Set.mem_ofPred_eq]
      rw [hSet]
      exact hInt.aemeasurable.nullMeasurable measurableSet_Iio
    rw [Measure.restrict_apply₀ hNull]
    have hEmpty : {f | ¬ 0 ≤ g f} ∩ B = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun f ⟨hf, hB⟩ ↦ hf (hg f hB)
    rw [hEmpty, measure_empty]
  · rw [IntegrableOn] at hInt
    rw [integral_undef hInt]

/-- Total base-station transmit power
$P^{\mathrm{tx}} = \int_{\mathcal{B}} \mathrm{tr}\{\mathbf{G}(f)\}\,\mathrm{d}f$ over the signal
frequency support $\mathcal{B} \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def transmitPower {M₁ : ℕ} (B : Set ℝ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) : ℝ :=
  ∫ f in B, (G f).trace.re

theorem transmitPower_def {M₁ : ℕ} (B : Set ℝ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) :
    transmitPower B G = ∫ f in B, (G f).trace.re := rfl

/-- The trace of a positive-semidefinite complex matrix has nonnegative real part and zero
imaginary part. -/
theorem trace_re_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1

theorem trace_im_eq_zero_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    A.trace.im = 0 := (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm

/-- When the transmit power spectral density matrix $\mathbf{G}(f)$ is positive semidefinite for
all $f \in \mathcal{B}$, the total transmit power $P^{\mathrm{tx}}$ is nonnegative. -/
theorem transmitPower_nonneg {M₁ : ℕ} (B : Set ℝ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef) : 0 ≤ transmitPower B G :=
  setIntegral_nonneg_of_forall_mem fun f hf ↦ trace_re_nonneg_of_posSemidef (hG f hf)

/-! ### Section II-B: End-to-End Channel Matrix and Physical THz Propagation Model -/

/-- Overall BS-to-UE channel transfer matrix
$\mathbf{H}(f, \boldsymbol{\gamma}) = \sum_{\ell=1}^L \gamma_\ell \mathbf{H}_\ell(f)
+ \bar{\mathbf{H}}(f)$ parameterized by the complex IRS coefficient vector
$\boldsymbol{\gamma} \in \mathbb{C}^L$. Row indices in `Fin M₂` represent the $M_2$ user-equipment
(UE) receive antennas and column indices in `Fin M₁` represent the $M_1$ base-station (BS) transmit
antennas, matching $\mathbf{Q}(f,\boldsymbol{\theta}) = \mathbf{H}(f,\boldsymbol{\theta})
\mathbf{G}(f)\mathbf{H}^{\mathsf{H}}(f,\boldsymbol{\theta}) \in \mathbb{C}^{M_2 \times M_2}$. -/
@[expose] def channelMatrixFromGamma {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (γ : Fin L → ℂ) :
    Matrix (Fin M₂) (Fin M₁) ℂ :=
  ∑ ℓ : Fin L, γ ℓ • H ℓ f + HBar f

theorem channelMatrixFromGamma_def {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (γ : Fin L → ℂ) :
    channelMatrixFromGamma H HBar f γ = ∑ ℓ : Fin L, γ ℓ • H ℓ f + HBar f := rfl

@[simp, grind =]
theorem channelMatrixFromGamma_apply {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (γ : Fin L → ℂ) (j : Fin M₂) (i : Fin M₁) :
    channelMatrixFromGamma H HBar f γ j i = (∑ ℓ : Fin L, γ ℓ * H ℓ f j i) + HBar f j i := by
  simp [channelMatrixFromGamma_def, Matrix.sum_apply]

@[simp]
theorem channelMatrixFromGamma_zero_multipath {M₁ M₂ L : ℕ}
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (γ : Fin L → ℂ) :
    channelMatrixFromGamma H 0 f γ = ∑ ℓ : Fin L, γ ℓ • H ℓ f := by
  simp [channelMatrixFromGamma_def]

/-- Overall BS-to-UE channel transfer matrix
$\mathbf{H}(f, \boldsymbol{\theta}) = \sum_{\ell=1}^L e^{j \theta_\ell} \mathbf{H}_\ell(f)
+ \bar{\mathbf{H}}(f)$ as a function of the IRS phase-shift vector
$\boldsymbol{\theta} \in \mathbb{R}^L$. -/
@[expose] noncomputable def channelMatrix {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (θ : Fin L → ℝ) :
    Matrix (Fin M₂) (Fin M₁) ℂ :=
  channelMatrixFromGamma H HBar f (phaseShiftVector θ)

theorem channelMatrix_def {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (θ : Fin L → ℝ) :
    channelMatrix H HBar f θ = channelMatrixFromGamma H HBar f (phaseShiftVector θ) := rfl

theorem channelMatrix_eq_sum {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (θ : Fin L → ℝ) :
    channelMatrix H HBar f θ =
      ∑ ℓ : Fin L, Complex.exp (Complex.I * (θ ℓ : ℂ)) • H ℓ f + HBar f := rfl

@[simp, grind =]
theorem channelMatrix_apply {M₁ M₂ L : ℕ} (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (θ : Fin L → ℝ) (j : Fin M₂) (i : Fin M₁) :
    channelMatrix H HBar f θ j i =
      (∑ ℓ : Fin L, Complex.exp (Complex.I * (θ ℓ : ℂ)) * H ℓ f j i) + HBar f j i := by
  simp [channelMatrix_def]

/-- Effective area $A \cos(\phi)$ of an IRS meta-atom of physical area $A$ observed at angle
$\phi$ measured with respect to the surface normal. -/
@[expose] noncomputable def effectiveArea (A φ : ℝ) : ℝ := A * Real.cos φ

theorem effectiveArea_def (A φ : ℝ) : effectiveArea A φ = A * Real.cos φ := rfl

theorem effectiveArea_nonneg {A φ : ℝ} (hA : 0 ≤ A)
    (hφ₁ : -(Real.pi / 2) ≤ φ) (hφ₂ : φ ≤ Real.pi / 2) : 0 ≤ effectiveArea A φ :=
  mul_nonneg hA (Real.cos_nonneg_of_mem_Icc ⟨hφ₁, hφ₂⟩)

/-- Total cascade path length $d_{i,j,\ell} = d^{(1)}_{i,\ell} + d^{(2)}_{j,\ell}$ from BS antenna
$i$ to UE antenna $j$ through IRS element $\ell$. -/
@[expose] def pathDistance (d₁ d₂ : ℝ) : ℝ := d₁ + d₂

theorem pathDistance_def (d₁ d₂ : ℝ) : pathDistance d₁ d₂ = d₁ + d₂ := rfl

/-- Total cascade propagation delay $\tau_{i,j,\ell} = (d^{(1)}_{i,\ell} + d^{(2)}_{j,\ell}) / c$
at propagation speed $c$. -/
@[expose] noncomputable def pathDelay (c d₁ d₂ : ℝ) : ℝ := (d₁ + d₂) / c

theorem pathDelay_def (c d₁ d₂ : ℝ) : pathDelay c d₁ d₂ = (d₁ + d₂) / c := rfl

theorem pathDelay_eq_pathDistance_div (c d₁ d₂ : ℝ) :
    pathDelay c d₁ d₂ = pathDistance d₁ d₂ / c := rfl

theorem pathDelay_add_eq (c d₁ d₂ : ℝ) : pathDelay c d₁ d₂ = d₁ / c + d₂ / c := add_div d₁ d₂ c

/-- Physical THz channel matrix $\mathbf{H}_\ell(f) \in \mathbb{C}^{M_2 \times M_1}$ for the path
through the $\ell$-th IRS element, incorporating antenna gains and shadowing
($\alpha^{(1)}_{i,\ell}$, $\alpha^{(2)}_{j,\ell}$), base IRS frequency response
$\widetilde{\zeta}(f)$, propagation phase delay $\tau_{i,j,\ell} = (d^{(1)}_{i,\ell} +
d^{(2)}_{j,\ell}) / c$, molecular absorption coefficient $\kappa(f)$, and effective meta-atom
areas $A^{(1)}_{i,\ell}$, $A^{(2)}_{j,\ell}$. -/
@[expose] noncomputable def irsPathMatrix {M₁ M₂ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (A₂ : Fin M₂ → Fin L → ℝ)
    (d₁ : Fin M₁ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) :
    Matrix (Fin M₂) (Fin M₁) ℂ :=
  Matrix.of fun j i ↦
    α₁ i ℓ * α₂ j ℓ * ζTilde f *
      Complex.exp (-Complex.I * (2 * Real.pi * f * pathDelay c (d₁ i ℓ) (d₂ j ℓ)) -
        (κ f * pathDistance (d₁ i ℓ) (d₂ j ℓ) : ℝ)) *
      ((Real.sqrt (A₁ i ℓ * A₂ j ℓ) / (4 * Real.pi * d₁ i ℓ * d₂ j ℓ) : ℝ) : ℂ)

theorem irsPathMatrix_def {M₁ M₂ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (A₂ : Fin M₂ → Fin L → ℝ)
    (d₁ : Fin M₁ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) :
    irsPathMatrix α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂ ℓ f =
      Matrix.of fun j i ↦
        α₁ i ℓ * α₂ j ℓ * ζTilde f *
          Complex.exp (-Complex.I * (2 * Real.pi * f * pathDelay c (d₁ i ℓ) (d₂ j ℓ)) -
            (κ f * pathDistance (d₁ i ℓ) (d₂ j ℓ) : ℝ)) *
          ((Real.sqrt (A₁ i ℓ * A₂ j ℓ) / (4 * Real.pi * d₁ i ℓ * d₂ j ℓ) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem irsPathMatrix_apply {M₁ M₂ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (A₂ : Fin M₂ → Fin L → ℝ)
    (d₁ : Fin M₁ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ)
    (ℓ : Fin L) (f : ℝ) (j : Fin M₂) (i : Fin M₁) :
    irsPathMatrix α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂ ℓ f j i =
      α₁ i ℓ * α₂ j ℓ * ζTilde f *
        Complex.exp (-Complex.I * (2 * Real.pi * f * pathDelay c (d₁ i ℓ) (d₂ j ℓ)) -
          (κ f * pathDistance (d₁ i ℓ) (d₂ j ℓ) : ℝ)) *
        ((Real.sqrt (A₁ i ℓ * A₂ j ℓ) / (4 * Real.pi * d₁ i ℓ * d₂ j ℓ) : ℝ) : ℂ) := rfl

/-- IRS-to-UE hop factor vector $\mathbf{v}_\ell(f) \in \mathbb{C}^{M_2}$ in the rank-$1$
decomposition $\mathbf{H}_\ell(f) = \mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$ of the
$\ell$-th IRS path matrix. -/
@[expose] noncomputable def irsReceiveVector {M₂ L : ℕ}
    (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₂ : Fin M₂ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) : Fin M₂ → ℂ :=
  fun j ↦
    α₂ j ℓ * ζTilde f *
      Complex.exp (-Complex.I * (2 * Real.pi * f * (d₂ j ℓ / c)) - (κ f * d₂ j ℓ : ℝ)) *
      ((Real.sqrt (A₂ j ℓ) / (4 * Real.pi * d₂ j ℓ) : ℝ) : ℂ)

theorem irsReceiveVector_def {M₂ L : ℕ}
    (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₂ : Fin M₂ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) :
    irsReceiveVector α₂ ζTilde κ c A₂ d₂ ℓ f =
      fun j ↦
        α₂ j ℓ * ζTilde f *
          Complex.exp (-Complex.I * (2 * Real.pi * f * (d₂ j ℓ / c)) - (κ f * d₂ j ℓ : ℝ)) *
          ((Real.sqrt (A₂ j ℓ) / (4 * Real.pi * d₂ j ℓ) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem irsReceiveVector_apply {M₂ L : ℕ}
    (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₂ : Fin M₂ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) (j : Fin M₂) :
    irsReceiveVector α₂ ζTilde κ c A₂ d₂ ℓ f j =
      α₂ j ℓ * ζTilde f *
        Complex.exp (-Complex.I * (2 * Real.pi * f * (d₂ j ℓ / c)) - (κ f * d₂ j ℓ : ℝ)) *
        ((Real.sqrt (A₂ j ℓ) / (4 * Real.pi * d₂ j ℓ) : ℝ) : ℂ) := rfl

/-- BS-to-IRS hop factor vector $\mathbf{w}_\ell(f) \in \mathbb{C}^{M_1}$ in the rank-$1$
decomposition $\mathbf{H}_\ell(f) = \mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$ of the
$\ell$-th IRS path matrix. -/
@[expose] noncomputable def irsTransmitVector {M₁ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (d₁ : Fin M₁ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) : Fin M₁ → ℂ :=
  fun i ↦
    α₁ i ℓ *
      Complex.exp (-Complex.I * (2 * Real.pi * f * (d₁ i ℓ / c)) - (κ f * d₁ i ℓ : ℝ)) *
      ((Real.sqrt (A₁ i ℓ) / d₁ i ℓ : ℝ) : ℂ)

theorem irsTransmitVector_def {M₁ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (d₁ : Fin M₁ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) :
    irsTransmitVector α₁ κ c A₁ d₁ ℓ f =
      fun i ↦
        α₁ i ℓ *
          Complex.exp (-Complex.I * (2 * Real.pi * f * (d₁ i ℓ / c)) - (κ f * d₁ i ℓ : ℝ)) *
          ((Real.sqrt (A₁ i ℓ) / d₁ i ℓ : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem irsTransmitVector_apply {M₁ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (d₁ : Fin M₁ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ) (i : Fin M₁) :
    irsTransmitVector α₁ κ c A₁ d₁ ℓ f i =
      α₁ i ℓ *
        Complex.exp (-Complex.I * (2 * Real.pi * f * (d₁ i ℓ / c)) - (κ f * d₁ i ℓ : ℝ)) *
        ((Real.sqrt (A₁ i ℓ) / d₁ i ℓ : ℝ) : ℂ) := rfl

/-- Every physical IRS path matrix $\mathbf{H}_\ell(f)$ factors as the outer product
$\mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$ of the IRS-to-UE vector `irsReceiveVector`
and the BS-to-IRS vector `irsTransmitVector` whenever the BS-to-IRS effective areas are
nonnegative. -/
theorem irsPathMatrix_eq_vecMulVec {M₁ M₂ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (A₂ : Fin M₂ → Fin L → ℝ)
    (d₁ : Fin M₁ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ)
    (hA₁ : ∀ i : Fin M₁, 0 ≤ A₁ i ℓ) :
    irsPathMatrix α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂ ℓ f =
      Matrix.vecMulVec (irsReceiveVector α₂ ζTilde κ c A₂ d₂ ℓ f)
        (irsTransmitVector α₁ κ c A₁ d₁ ℓ f) := by
  ext j i
  rw [irsPathMatrix_apply, Matrix.vecMulVec_apply, irsReceiveVector_apply, irsTransmitVector_apply,
    pathDelay_add_eq, pathDistance_def, Real.sqrt_mul (hA₁ i)]
  have hExp :
      Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f * ↑(d₁ i ℓ / c + d₂ j ℓ / c)) -
          ↑(κ f * (d₁ i ℓ + d₂ j ℓ))) =
        Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f * (↑(d₂ j ℓ) / ↑c)) - ↑(κ f * d₂ j ℓ)) *
          Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f * (↑(d₁ i ℓ) / ↑c)) - ↑(κ f * d₁ i ℓ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    α₁ i ℓ * α₂ j ℓ * ζTilde f *
        Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f * ↑(d₁ i ℓ / c + d₂ j ℓ / c)) -
          ↑(κ f * (d₁ i ℓ + d₂ j ℓ))) *
        ↑(Real.sqrt (A₁ i ℓ) * Real.sqrt (A₂ j ℓ) / (4 * Real.pi * d₁ i ℓ * d₂ j ℓ))
      = α₁ i ℓ * α₂ j ℓ * ζTilde f *
          (Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f * (↑(d₂ j ℓ) / ↑c)) - ↑(κ f * d₂ j ℓ)) *
            Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f * (↑(d₁ i ℓ) / ↑c)) - ↑(κ f * d₁ i ℓ))) *
          ↑(Real.sqrt (A₁ i ℓ) * Real.sqrt (A₂ j ℓ) / (4 * Real.pi * d₁ i ℓ * d₂ j ℓ)) := by
        rw [hExp]
    _ = _ := by push_cast; ring

/-- Because $\mathbf{H}_\ell(f) = \mathbf{v}_\ell(f)\mathbf{w}_\ell(f)^{\mathsf{T}}$ is an outer
product of two vectors, its matrix rank is at most $1$. -/
theorem rank_irsPathMatrix_le_one {M₁ M₂ L : ℕ}
    (α₁ : Fin M₁ → Fin L → ℂ) (α₂ : Fin M₂ → Fin L → ℂ) (ζTilde : ℝ → ℂ) (κ : ℝ → ℝ) (c : ℝ)
    (A₁ : Fin M₁ → Fin L → ℝ) (A₂ : Fin M₂ → Fin L → ℝ)
    (d₁ : Fin M₁ → Fin L → ℝ) (d₂ : Fin M₂ → Fin L → ℝ) (ℓ : Fin L) (f : ℝ)
    (hA₁ : ∀ i : Fin M₁, 0 ≤ A₁ i ℓ) :
    (irsPathMatrix α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂ ℓ f).rank ≤ 1 := by
  rw [irsPathMatrix_eq_vecMulVec α₁ α₂ ζTilde κ c A₁ A₂ d₁ d₂ ℓ f hA₁]
  exact Matrix.rank_vecMulVec_le _ _

/-- Specular non-line-of-sight (NLoS) reflected ray channel matrix
$\bar{\mathbf{H}}_p(f) \in \mathbb{C}^{M_2 \times M_1}$ for reflector $p \in \{1, \dots, P\}$
derived from the image theorem, with reflection coefficient $\rho_p$, shadowing factors
$\alpha_{p,j,i}$, path length $d_{p,j,i}$, travel time $\tau_{p,j,i} = d_{p,j,i} / c$, and
molecular absorption $\kappa(f)$. -/
@[expose] noncomputable def reflectorPathMatrix {M₁ M₂ P : ℕ}
    (ρ : Fin P → ℂ) (α : Fin P → Fin M₂ → Fin M₁ → ℂ)
    (d : Fin P → Fin M₂ → Fin M₁ → ℝ) (κ : ℝ → ℝ) (c : ℝ) (p : Fin P) (f : ℝ) :
    Matrix (Fin M₂) (Fin M₁) ℂ :=
  Matrix.of fun j i ↦
    ρ p * α p j i * ((c / (4 * Real.pi * f * d p j i) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (2 * Real.pi * f * (d p j i / c))) *
      Complex.exp (-(κ f * d p j i : ℝ))

theorem reflectorPathMatrix_def {M₁ M₂ P : ℕ}
    (ρ : Fin P → ℂ) (α : Fin P → Fin M₂ → Fin M₁ → ℂ)
    (d : Fin P → Fin M₂ → Fin M₁ → ℝ) (κ : ℝ → ℝ) (c : ℝ) (p : Fin P) (f : ℝ) :
    reflectorPathMatrix ρ α d κ c p f =
      Matrix.of fun j i ↦
        ρ p * α p j i * ((c / (4 * Real.pi * f * d p j i) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * f * (d p j i / c))) *
          Complex.exp (-(κ f * d p j i : ℝ)) := rfl

@[simp, grind =]
theorem reflectorPathMatrix_apply {M₁ M₂ P : ℕ}
    (ρ : Fin P → ℂ) (α : Fin P → Fin M₂ → Fin M₁ → ℂ)
    (d : Fin P → Fin M₂ → Fin M₁ → ℝ) (κ : ℝ → ℝ) (c : ℝ)
    (p : Fin P) (f : ℝ) (j : Fin M₂) (i : Fin M₁) :
    reflectorPathMatrix ρ α d κ c p f j i =
      ρ p * α p j i * ((c / (4 * Real.pi * f * d p j i) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi * f * (d p j i / c))) *
        Complex.exp (-(κ f * d p j i : ℝ)) := rfl

/-- Total NLoS multipath channel matrix
$\bar{\mathbf{H}}(f) = \sum_{p=1}^P \bar{\mathbf{H}}_p(f)$ aggregated over $P$ reflected rays. -/
@[expose] def multipathMatrix {M₁ M₂ P : ℕ}
    (HBarP : Fin P → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) : Matrix (Fin M₂) (Fin M₁) ℂ :=
  ∑ p : Fin P, HBarP p f

theorem multipathMatrix_def {M₁ M₂ P : ℕ}
    (HBarP : Fin P → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) :
    multipathMatrix HBarP f = ∑ p : Fin P, HBarP p f := rfl

@[simp, grind =]
theorem multipathMatrix_apply {M₁ M₂ P : ℕ}
    (HBarP : Fin P → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (f : ℝ) (j : Fin M₂) (i : Fin M₁) :
    multipathMatrix HBarP f j i = ∑ p : Fin P, HBarP p f j i := by
  simp [multipathMatrix_def, Matrix.sum_apply]

/-! ### Section II-C & Section III: Received Covariance, Achievable Rate, and UCQP Matrices -/

/-- Received signal spatial covariance matrix
$\mathbf{Q} = \mathbf{H}\mathbf{G}\mathbf{H}^{\mathsf{H}} \in \mathbb{C}^{M_2 \times M_2}$ at the
$M_2$ UE antennas for channel transfer matrix $\mathbf{H} \in \mathbb{C}^{M_2 \times M_1}$ and
transmit PSD matrix $\mathbf{G} \in \mathbb{C}^{M_1 \times M_1}$. -/
@[expose] def receivedCovariance {M₁ M₂ : ℕ}
    (H : Matrix (Fin M₂) (Fin M₁) ℂ) (G : Matrix (Fin M₁) (Fin M₁) ℂ) :
    Matrix (Fin M₂) (Fin M₂) ℂ :=
  H * G * Hᴴ

theorem receivedCovariance_def {M₁ M₂ : ℕ}
    (H : Matrix (Fin M₂) (Fin M₁) ℂ) (G : Matrix (Fin M₁) (Fin M₁) ℂ) :
    receivedCovariance H G = H * G * Hᴴ := rfl

@[simp]
theorem receivedCovariance_zero_left {M₁ M₂ : ℕ} (G : Matrix (Fin M₁) (Fin M₁) ℂ) :
    receivedCovariance (0 : Matrix (Fin M₂) (Fin M₁) ℂ) G = 0 := by simp [receivedCovariance_def]

@[simp]
theorem receivedCovariance_zero_right {M₁ M₂ : ℕ} (H : Matrix (Fin M₂) (Fin M₁) ℂ) :
    receivedCovariance H (0 : Matrix (Fin M₁) (Fin M₁) ℂ) = 0 := by simp [receivedCovariance_def]

/-- When the transmit PSD matrix $\mathbf{G}$ is positive semidefinite, the received spatial
covariance matrix $\mathbf{Q} = \mathbf{H}\mathbf{G}\mathbf{H}^{\mathsf{H}}$ is positive
semidefinite. -/
theorem posSemidef_receivedCovariance {M₁ M₂ : ℕ}
    (H : Matrix (Fin M₂) (Fin M₁) ℂ) {G : Matrix (Fin M₁) (Fin M₁) ℂ}
    (hG : G.PosSemidef) : (receivedCovariance H G).PosSemidef :=
  hG.mul_mul_conjTranspose_same H

/-- When the transmit PSD matrix $\mathbf{G}$ is Hermitian, the received spatial covariance matrix
$\mathbf{Q} = \mathbf{H}\mathbf{G}\mathbf{H}^{\mathsf{H}}$ is Hermitian. -/
theorem isHermitian_receivedCovariance {M₁ M₂ : ℕ}
    (H : Matrix (Fin M₂) (Fin M₁) ℂ) {G : Matrix (Fin M₁) (Fin M₁) ℂ}
    (hG : G.IsHermitian) : (receivedCovariance H G).IsHermitian := by
  simpa [receivedCovariance_def] using isHermitian_mul_mul_conjTranspose H hG

/-- The trace of $\mathbf{Q} = \mathbf{H}\mathbf{G}\mathbf{H}^{\mathsf{H}}$ has nonnegative real
part whenever $\mathbf{G}$ is positive semidefinite. -/
theorem trace_receivedCovariance_re_nonneg {M₁ M₂ : ℕ}
    (H : Matrix (Fin M₂) (Fin M₁) ℂ) {G : Matrix (Fin M₁) (Fin M₁) ℂ}
    (hG : G.PosSemidef) : 0 ≤ (receivedCovariance H G).trace.re :=
  trace_re_nonneg_of_posSemidef (posSemidef_receivedCovariance H hG)

/-- The rank of the received spatial covariance matrix
$\mathbf{Q} = \mathbf{H}\mathbf{G}\mathbf{H}^{\mathsf{H}} \in \mathbb{C}^{M_2 \times M_2}$ is
bounded above by $\min(M_2, \min(\mathrm{rank}(\mathbf{H}), \mathrm{rank}(\mathbf{G})))$. -/
theorem rank_receivedCovariance_le {M₁ M₂ : ℕ}
    (H : Matrix (Fin M₂) (Fin M₁) ℂ) (G : Matrix (Fin M₁) (Fin M₁) ℂ) :
    (receivedCovariance H G).rank ≤ min M₂ (min H.rank G.rank) := by
  rw [receivedCovariance_def, le_min_iff, le_min_iff]
  refine ⟨Matrix.rank_le_height _, ?_, ?_⟩
  · exact (Matrix.rank_mul_le_left (H * G) Hᴴ).trans (Matrix.rank_mul_le_left H G)
  · exact (Matrix.rank_mul_le_left (H * G) Hᴴ).trans (Matrix.rank_mul_le_right H G)

/-- End-to-end achievable communication rate
$R(\boldsymbol{\theta}) = \int_{\mathcal{B}} \log \left|\mathbf{I}_{M_2} +
\frac{1}{N_0}\mathbf{H}(f,\boldsymbol{\theta})\mathbf{G}(f)
\mathbf{H}^{\mathsf{H}}(f,\boldsymbol{\theta})\right|\,\mathrm{d}f$ with noise power spectral
density $N_0$. -/
@[expose] noncomputable def achievableRate {M₁ M₂ L : ℕ} (B : Set ℝ) (N₀ : ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (θ : Fin L → ℝ) : ℝ :=
  ∫ f in B,
    Real.log ((1 + ((N₀ : ℂ)⁻¹ • receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re)

theorem achievableRate_def {M₁ M₂ L : ℕ} (B : Set ℝ) (N₀ : ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (θ : Fin L → ℝ) :
    achievableRate B N₀ H HBar G θ =
      ∫ f in B,
        Real.log ((1 + ((N₀ : ℂ)⁻¹ •
          receivedCovariance (channelMatrix H HBar f θ) (G f))).det.re) := rfl

/-- Total received signal power
$P^{\mathrm{rx}}(\boldsymbol{\gamma}) = \int_{\mathcal{B}}
\mathrm{tr}\{\mathbf{H}(f,\boldsymbol{\gamma})\mathbf{G}(f)
\mathbf{H}^{\mathsf{H}}(f,\boldsymbol{\gamma})\}\,\mathrm{d}f$ parameterized by complex IRS
reflection coefficients $\boldsymbol{\gamma} \in \mathbb{C}^L$. -/
@[expose] noncomputable def receivedPowerFromGamma {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (γ : Fin L → ℂ) : ℝ :=
  ∫ f in B, (receivedCovariance (channelMatrixFromGamma H HBar f γ) (G f)).trace.re

theorem receivedPowerFromGamma_def {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (γ : Fin L → ℂ) :
    receivedPowerFromGamma B H HBar G γ =
      ∫ f in B, (receivedCovariance (channelMatrixFromGamma H HBar f γ) (G f)).trace.re := rfl

theorem receivedPowerFromGamma_nonneg {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (γ : Fin L → ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef) : 0 ≤ receivedPowerFromGamma B H HBar G γ :=
  setIntegral_nonneg_of_forall_mem fun f hf ↦ trace_receivedCovariance_re_nonneg _ (hG f hf)

/-- Total received signal power
$P^{\mathrm{rx}}(\boldsymbol{\theta}) = \int_{\mathcal{B}}
\mathrm{tr}\{\mathbf{H}(f,\boldsymbol{\theta})\mathbf{G}(f)
\mathbf{H}^{\mathsf{H}}(f,\boldsymbol{\theta})\}\,\mathrm{d}f$ as a function of the IRS phase-shift
vector $\boldsymbol{\theta} \in \mathbb{R}^L$. -/
@[expose] noncomputable def receivedPower {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (θ : Fin L → ℝ) : ℝ :=
  receivedPowerFromGamma B H HBar G (phaseShiftVector θ)

theorem receivedPower_def {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (θ : Fin L → ℝ) :
    receivedPower B H HBar G θ = receivedPowerFromGamma B H HBar G (phaseShiftVector θ) := rfl

theorem receivedPower_eq_integral {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (θ : Fin L → ℝ) :
    receivedPower B H HBar G θ =
      ∫ f in B, (receivedCovariance (channelMatrix H HBar f θ) (G f)).trace.re := rfl

theorem receivedPower_nonneg {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (θ : Fin L → ℝ)
    (hG : ∀ f ∈ B, (G f).PosSemidef) : 0 ≤ receivedPower B H HBar G θ :=
  receivedPowerFromGamma_nonneg B H HBar G (phaseShiftVector θ) hG

/-- $L \times L$ IRS spatial-frequency correlation matrix $\mathbf{T}$ with entries
$[\mathbf{T}]_{\ell, \ell'} = \int_{\mathcal{B}}
\mathrm{tr}\{\mathbf{H}_\ell(f)\mathbf{G}(f)\mathbf{H}_{\ell'}^{\mathsf{H}}(f)\}\,\mathrm{d}f$. -/
@[expose] noncomputable def irsCorrelationMatrix {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun ℓ ℓ' ↦ ∫ f in B, (H ℓ f * G f * (H ℓ' f)ᴴ).trace

theorem irsCorrelationMatrix_def {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) :
    irsCorrelationMatrix B H G =
      Matrix.of fun ℓ ℓ' ↦ ∫ f in B, (H ℓ f * G f * (H ℓ' f)ᴴ).trace := rfl

@[simp, grind =]
theorem irsCorrelationMatrix_apply {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (ℓ ℓ' : Fin L) :
    irsCorrelationMatrix B H G ℓ ℓ' = ∫ f in B, (H ℓ f * G f * (H ℓ' f)ᴴ).trace := rfl

/-- When $\mathbf{G}(f)$ is Hermitian for all $f$, the IRS correlation matrix $\mathbf{T}$ is
Hermitian. -/
theorem isHermitian_irsCorrelationMatrix {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (hG : ∀ f, (G f).IsHermitian) :
    (irsCorrelationMatrix B H G).IsHermitian := by
  ext ℓ ℓ'
  rw [conjTranspose_apply, irsCorrelationMatrix_apply, irsCorrelationMatrix_apply,
    Complex.star_def, ← integral_conj]
  congr 1 with f
  rw [← Complex.star_def, ← trace_conjTranspose]
  congr 1
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, (hG f).eq]

/-- Total NLoS multipath power contribution
$w = \int_{\mathcal{B}}
\mathrm{tr}\{\bar{\mathbf{H}}(f)\mathbf{G}(f)\bar{\mathbf{H}}^{\mathsf{H}}(f)\}\,\mathrm{d}f$. -/
@[expose] noncomputable def multipathPower {M₁ M₂ : ℕ} (B : Set ℝ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) : ℝ :=
  ∫ f in B, (receivedCovariance (HBar f) (G f)).trace.re

theorem multipathPower_def {M₁ M₂ : ℕ} (B : Set ℝ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) :
    multipathPower B HBar G = ∫ f in B, (receivedCovariance (HBar f) (G f)).trace.re := rfl

theorem multipathPower_nonneg {M₁ M₂ : ℕ} (B : Set ℝ)
    (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (hG : ∀ f ∈ B, (G f).PosSemidef) : 0 ≤ multipathPower B HBar G :=
  setIntegral_nonneg_of_forall_mem fun f hf ↦
    trace_receivedCovariance_re_nonneg (HBar f) (hG f hf)

@[simp]
theorem multipathPower_zero {M₁ M₂ : ℕ} (B : Set ℝ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) :
    multipathPower B (0 : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) G = 0 := by simp [multipathPower_def]

/-- Length-$L$ IRS-multipath cross-correlation vector $\mathbf{q} \in \mathbb{C}^L$ defined by
$q_\ell^* = \int_{\mathcal{B}}
\mathrm{tr}\{\mathbf{H}_\ell(f)\mathbf{G}(f)\bar{\mathbf{H}}^{\mathsf{H}}(f)\}\,\mathrm{d}f$. -/
@[expose] noncomputable def crossCorrelationVector {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) : Fin L → ℂ :=
  fun ℓ ↦ star (∫ f in B, (H ℓ f * G f * (HBar f)ᴴ).trace)

theorem crossCorrelationVector_def {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) :
    crossCorrelationVector B H HBar G =
      fun ℓ ↦ star (∫ f in B, (H ℓ f * G f * (HBar f)ᴴ).trace) := rfl

@[simp, grind =]
theorem crossCorrelationVector_apply {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (ℓ : Fin L) :
    crossCorrelationVector B H HBar G ℓ = star (∫ f in B, (H ℓ f * G f * (HBar f)ᴴ).trace) := rfl

theorem star_crossCorrelationVector_apply {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (HBar : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (ℓ : Fin L) :
    star (crossCorrelationVector B H HBar G ℓ) =
      ∫ f in B, (H ℓ f * G f * (HBar f)ᴴ).trace := by
  simp [crossCorrelationVector_apply]

@[simp]
theorem crossCorrelationVector_zero {M₁ M₂ L : ℕ} (B : Set ℝ)
    (H : Fin L → ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) :
    crossCorrelationVector B H (0 : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) G = 0 := by
  ext ℓ; simp [crossCorrelationVector_apply]

/-- Measure $B_m = \int_{\mathcal{B}} \mathbf{1}\{r_Q(f) \ge m\}\,\mathrm{d}f$ of the subset of
frequencies in $\mathcal{B}$ supporting at least $m$ spatial eigenmodes under a frequency-dependent
rank bound $r_Q(f)$. -/
@[expose] noncomputable def rankModeMeasure (B : Set ℝ) (rQ : ℝ → ℕ) (m : ℕ) : ℝ :=
  ∫ f in B, if m ≤ rQ f then (1 : ℝ) else 0

theorem rankModeMeasure_def (B : Set ℝ) (rQ : ℝ → ℕ) (m : ℕ) :
    rankModeMeasure B rQ m = ∫ f in B, if m ≤ rQ f then (1 : ℝ) else 0 := rfl

theorem rankModeMeasure_nonneg (B : Set ℝ) (rQ : ℝ → ℕ) (m : ℕ) :
    0 ≤ rankModeMeasure B rQ m :=
  setIntegral_nonneg_of_forall_mem fun f _ ↦ by split_ifs <;> norm_num

/-- If the rank bound $r_Q(f)$ is strictly less than $m$ throughout $\mathcal{B}$, then the $m$-th
mode bandwidth measure $B_m$ vanishes. -/
theorem rankModeMeasure_eq_zero_of_lt {B : Set ℝ} {rQ : ℝ → ℕ} {m : ℕ}
    (h : ∀ f ∈ B, rQ f < m) (hB : MeasurableSet B) :
    rankModeMeasure B rQ m = 0 := by
  rw [rankModeMeasure_def]
  have hZero : ∀ f ∈ B, (if m ≤ rQ f then (1 : ℝ) else 0) = 0 := by
    intro f hf; have hlt := h f hf; split_ifs with hle <;> [omega; rfl]
  rw [setIntegral_congr_fun hB hZero, integral_zero]

/-- Unimodular-Constraint Quadratic Problem (UCQP) objective
$\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}\mathbf{T}\boldsymbol{\gamma}\} + w
+ 2\,\mathrm{Re}\{\mathbf{q}^{\mathsf{H}}\boldsymbol{\gamma}\}$. -/
@[expose] def ucqpObjective {L : ℕ} (T : Matrix (Fin L) (Fin L) ℂ) (w : ℝ) (q γ : Fin L → ℂ) : ℝ :=
  (star γ ⬝ᵥ (T *ᵥ γ)).re + w + 2 * (star q ⬝ᵥ γ).re

theorem ucqpObjective_def {L : ℕ} (T : Matrix (Fin L) (Fin L) ℂ) (w : ℝ) (q γ : Fin L → ℂ) :
    ucqpObjective T w q γ = (star γ ⬝ᵥ (T *ᵥ γ)).re + w + 2 * (star q ⬝ᵥ γ).re := rfl

@[simp]
theorem ucqpObjective_zero_multipath {L : ℕ} (T : Matrix (Fin L) (Fin L) ℂ) (γ : Fin L → ℂ) :
    ucqpObjective T 0 0 γ = (star γ ⬝ᵥ (T *ᵥ γ)).re := by simp [ucqpObjective_def]

/-! ### Section V-B: Multi-Beam Transmit PSD, Sub-Band Allocation, and ULA Beamforming -/

/-- Matrix factorization identity for any linear combination of $K$ outer products:
$\sum_{k=1}^K c_k \mathbf{u}_k \mathbf{w}_k^{\mathsf{T}} = \mathbf{U}\,\mathrm{diag}(\mathbf{c})
\mathbf{W}^{\mathsf{T}}$. -/
theorem sum_smul_vecMulVec_eq_mul_diagonal_mul_transpose {m n K : ℕ}
    (c : Fin K → ℂ) (u : Fin K → Fin m → ℂ) (w : Fin K → Fin n → ℂ) :
    (∑ k : Fin K, c k • Matrix.vecMulVec (u k) (w k)) =
      Matrix.of (fun i k ↦ u k i) * Matrix.diagonal c * (Matrix.of (fun j k ↦ w k j))ᵀ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_left_comm, mul_comm]

/-- Multi-beam transmit power spectral density matrix
$\mathbf{G}(f) = \sum_{k=1}^K g_k(f)\mathbf{v}_k(f)\mathbf{v}_k^{\mathsf{H}}(f) \in
\mathbb{C}^{M_1 \times M_1}$ generated by $K$ beams with scalar PSDs $g_k(f)$ and beamforming
vectors $\mathbf{v}_k(f) \in \mathbb{C}^{M_1}$. -/
@[expose] def multiBeamPsd {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ) : Matrix (Fin M₁) (Fin M₁) ℂ :=
  ∑ k : Fin K, (g k f : ℂ) • Matrix.vecMulVec (v k f) (star (v k f))

theorem multiBeamPsd_def {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ) :
    multiBeamPsd g v f = ∑ k : Fin K, (g k f : ℂ) • Matrix.vecMulVec (v k f) (star (v k f)) := rfl

@[simp, grind =]
theorem multiBeamPsd_apply {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ) (i j : Fin M₁) :
    multiBeamPsd g v f i j = ∑ k : Fin K, (g k f : ℂ) * (v k f i * star (v k f j)) := by
  simp [multiBeamPsd_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- When all beam scalar PSDs $g_k(f)$ are nonnegative at frequency $f$, the multi-beam transmit
PSD matrix $\mathbf{G}(f)$ is positive semidefinite. -/
theorem posSemidef_multiBeamPsd {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ) (hg : ∀ k : Fin K, 0 ≤ g k f) :
    (multiBeamPsd g v f).PosSemidef := by
  rw [multiBeamPsd_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hg' : (0 : ℂ) ≤ (g k f : ℂ) := Complex.nonneg_iff.mpr ⟨hg k, rfl⟩
  exact (Matrix.posSemidef_vecMulVec_self_star (v k f)).smul hg'

theorem isHermitian_multiBeamPsd {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ) :
    (multiBeamPsd g v f).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, multiBeamPsd_apply, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The rank of the $K$-beam transmit PSD matrix $\mathbf{G}(f)$ is at most $K$. -/
theorem rank_multiBeamPsd_le {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ) :
    (multiBeamPsd g v f).rank ≤ K := by
  rw [multiBeamPsd_def,
    sum_smul_vecMulVec_eq_mul_diagonal_mul_transpose (fun k ↦ (g k f : ℂ))
      (fun k ↦ v k f) (fun k ↦ star (v k f))]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _))

/-- When each beamforming vector $\mathbf{v}_k(f)$ has unit Euclidean norm
($\mathbf{v}_k^{\mathsf{H}}(f)\mathbf{v}_k(f) = 1$), the trace of $\mathbf{G}(f)$ equals the sum of
the beam scalar PSDs $\sum_{k=1}^K g_k(f)$. -/
theorem trace_multiBeamPsd {M₁ K : ℕ}
    (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (f : ℝ)
    (hv : ∀ k : Fin K, star (v k f) ⬝ᵥ v k f = 1) :
    (multiBeamPsd g v f).trace = ∑ k : Fin K, (g k f : ℂ) ∧
      (multiBeamPsd g v f).trace.re = ∑ k : Fin K, g k f := by
  have hTrace : (multiBeamPsd g v f).trace = ∑ k : Fin K, (g k f : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, multiBeamPsd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    have hComm : (∑ i : Fin M₁, v k f i * star (v k f i)) = star (v k f) ⬝ᵥ v k f := by
      simp [dotProduct, mul_comm]
    rw [hComm, hv k, mul_one]
  exact ⟨hTrace, by rw [hTrace]; simp⟩

/-- When all beamforming vectors $\mathbf{v}_k(f)$ have unit norm across $f \in \mathcal{B}$ and
the beam scalar PSDs $g_k$ are integrable on $\mathcal{B}$, the total transmit power decomposes as
$P^{\mathrm{tx}} = \sum_{k=1}^K \int_{\mathcal{B}} g_k(f)\,\mathrm{d}f$. -/
theorem transmitPower_multiBeamPsd {M₁ K : ℕ}
    (B : Set ℝ) (g : Fin K → ℝ → ℝ) (v : Fin K → ℝ → Fin M₁ → ℂ) (hMeas : MeasurableSet B)
    (hv : ∀ k : Fin K, ∀ f ∈ B, star (v k f) ⬝ᵥ v k f = 1)
    (hg : ∀ k : Fin K, IntegrableOn (g k) B) :
    transmitPower B (multiBeamPsd g v) = ∑ k : Fin K, ∫ f in B, g k f := by
  rw [transmitPower_def]
  have hCongr : ∀ f ∈ B, (multiBeamPsd g v f).trace.re = ∑ k : Fin K, g k f :=
    fun f hf ↦ (trace_multiBeamPsd g v f (fun k ↦ hv k f hf)).2
  rw [setIntegral_congr_fun hMeas hCongr, integral_finsetSum Finset.univ (fun k _ ↦ hg k)]

/-- Rectangular frequency pulse $\Pi_{\bar{B}}(f) = \mathbf{1}\{|f| \le \bar{B}/2\}$ of sub-band
bandwidth $\bar{B}$. -/
@[expose] noncomputable def rectPulse (BBar f : ℝ) : ℝ :=
  if |f| ≤ BBar / 2 then 1 else 0

theorem rectPulse_def (BBar f : ℝ) :
    rectPulse BBar f = if |f| ≤ BBar / 2 then 1 else 0 := rfl

theorem rectPulse_nonneg (BBar f : ℝ) : 0 ≤ rectPulse BBar f := by
  rw [rectPulse_def]; split_ifs <;> norm_num

theorem rectPulse_le_one (BBar f : ℝ) : rectPulse BBar f ≤ 1 := by
  rw [rectPulse_def]; split_ifs <;> norm_num

@[simp]
theorem rectPulse_neg (BBar f : ℝ) : rectPulse BBar (-f) = rectPulse BBar f := by
  simp [rectPulse_def]

/-- Center frequency $f_s = f_c + \bar{B}\left(s - \frac{S+1}{2}\right)$ of the $s$-th sub-band
(for $1$-indexed sub-band index $s = \text{val} + 1 \in \{1, \dots, S\}$) around central frequency
$f_c$ with sub-band width $\bar{B}$. -/
@[expose] noncomputable def subbandCenterFreq (fc BBar : ℝ) (S : ℕ) (s : Fin S) : ℝ :=
  fc + BBar * ((s.val + 1 : ℝ) - ((S : ℝ) + 1) / 2)

theorem subbandCenterFreq_def (fc BBar : ℝ) (S : ℕ) (s : Fin S) :
    subbandCenterFreq fc BBar S s = fc + BBar * ((s.val + 1 : ℝ) - ((S : ℝ) + 1) / 2) := rfl

/-- Multi-sub-band scalar power spectral density
$g_k(f) = \sum_{s=1}^S \frac{P^{\mathrm{tx}}_{k,s}}{\bar{B}} \Pi_{\bar{B}}(f - f_s)$ of beam $k$
across $S$ sub-bands of width $\bar{B}$. -/
@[expose] noncomputable def subbandPsd {K S : ℕ}
    (fc BBar : ℝ) (Ptx : Fin K → Fin S → ℝ) (k : Fin K) (f : ℝ) : ℝ :=
  ∑ s : Fin S, (Ptx k s / BBar) * rectPulse BBar (f - subbandCenterFreq fc BBar S s)

theorem subbandPsd_def {K S : ℕ}
    (fc BBar : ℝ) (Ptx : Fin K → Fin S → ℝ) (k : Fin K) (f : ℝ) :
    subbandPsd fc BBar Ptx k f =
      ∑ s : Fin S, (Ptx k s / BBar) * rectPulse BBar (f - subbandCenterFreq fc BBar S s) := rfl

theorem subbandPsd_nonneg {K S : ℕ}
    (fc BBar : ℝ) (Ptx : Fin K → Fin S → ℝ) (k : Fin K) (f : ℝ)
    (hB : 0 ≤ BBar) (hP : ∀ s : Fin S, 0 ≤ Ptx k s) : 0 ≤ subbandPsd fc BBar Ptx k f :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (div_nonneg (hP s) hB) (rectPulse_nonneg BBar _)

private theorem rectPulse_sub_eq_indicator (BBar f₀ : ℝ) :
    (fun f : ℝ ↦ rectPulse BBar (f - f₀)) =
      Set.indicator (Set.Icc (f₀ - BBar / 2) (f₀ + BBar / 2)) (fun _ ↦ (1 : ℝ)) := by
  ext f
  rw [rectPulse_def]
  simp only [Set.indicator_apply, Set.mem_Icc, abs_le]
  have hIff : (-(BBar / 2) ≤ f - f₀ ∧ f - f₀ ≤ BBar / 2) ↔
      (f₀ - BBar / 2 ≤ f ∧ f ≤ f₀ + BBar / 2) := by
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [hIff]

/-- The rectangular pulse $\Pi_{\bar{B}}(f - f_0)$ is integrable on $\mathbb{R}$ for every
$\bar{B} \in \mathbb{R}$. -/
theorem integrable_rectPulse_sub (BBar f₀ : ℝ) :
    Integrable (fun f : ℝ ↦ rectPulse BBar (f - f₀)) := by
  rw [rectPulse_sub_eq_indicator, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

/-- For $\bar{B} > 0$, the integral of the shifted rectangular pulse $\Pi_{\bar{B}}(f - f_0)$ over
$\mathbb{R}$ equals the sub-band width $\bar{B}$. -/
theorem integral_rectPulse {BBar f₀ : ℝ} (hB : 0 < BBar) :
    (∫ f : ℝ, rectPulse BBar (f - f₀)) = BBar := by
  rw [rectPulse_sub_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul, mul_one, max_eq_left_iff.mpr] <;> linarith

/-- Integrating the sub-band scalar PSD $g_k(f)$ over $\mathbb{R}$ recovers the total beam power
$P^{\mathrm{tx}}_k = \sum_{s=1}^S P^{\mathrm{tx}}_{k,s}$ for $\bar{B} > 0$. -/
theorem integral_subbandPsd {K S : ℕ} {fc BBar : ℝ} (hB : 0 < BBar)
    (Ptx : Fin K → Fin S → ℝ) (k : Fin K) :
    (∫ f : ℝ, subbandPsd fc BBar Ptx k f) = ∑ s : Fin S, Ptx k s := by
  unfold subbandPsd
  rw [integral_finsetSum Finset.univ
    (fun s _ ↦ (integrable_rectPulse_sub BBar (subbandCenterFreq fc BBar S s)).const_mul _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, integral_rectPulse hB, div_mul_cancel₀ _ hB.ne']

/-- Equal power loading $P^{\mathrm{tx}}_{k,s} = P^{\mathrm{tx}}_k / |\mathcal{S}_k|$ for allocated
sub-bands $s \in \mathcal{S}_k$ and $0$ for unallocated sub-bands $s \notin \mathcal{S}_k$. -/
@[expose]
noncomputable def equalPowerLoading {S : ℕ} (Sk : Finset (Fin S)) (Pk : ℝ) (s : Fin S) : ℝ :=
  if s ∈ Sk then Pk / (Sk.card : ℝ) else 0

theorem equalPowerLoading_def {S : ℕ} (Sk : Finset (Fin S)) (Pk : ℝ) (s : Fin S) :
    equalPowerLoading Sk Pk s = if s ∈ Sk then Pk / (Sk.card : ℝ) else 0 := rfl

theorem equalPowerLoading_nonneg {S : ℕ} (Sk : Finset (Fin S)) {Pk : ℝ} (hPk : 0 ≤ Pk)
    (s : Fin S) : 0 ≤ equalPowerLoading Sk Pk s := by
  rw [equalPowerLoading_def]
  split_ifs
  · exact div_nonneg hPk (Nat.cast_nonneg _)
  · exact le_rfl

/-- Summing the equal power loading allocation over all $S$ sub-bands recovers the total beam power
$P^{\mathrm{tx}}_k$ whenever the allocated sub-band set $\mathcal{S}_k$ is nonempty. -/
theorem sum_equalPowerLoading {S : ℕ} {Sk : Finset (Fin S)} (hSk : Sk.Nonempty) (Pk : ℝ) :
    ∑ s : Fin S, equalPowerLoading Sk Pk s = Pk := by
  simp only [equalPowerLoading_def]
  rw [← Finset.sum_filter]
  have hFilter : Finset.filter (fun s ↦ s ∈ Sk) Finset.univ = Sk := by ext s; simp
  rw [hFilter, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ Pk (Nat.cast_ne_zero.mpr hSk.card_ne_zero)

/-- Uniform linear array (ULA) transmit beamforming steering vector
$[\mathbf{v}_k]_m = \frac{1}{\sqrt{M_1}} e^{j 2\pi m (\Delta / c) f_0 \sin(\beta)}$ tuned to
reference frequency $f_0$ ($f_0 = f_c$ for central beamforming, or $f_0 = f_s$ for sub-band adapted
beamforming) and steering angle $\beta$ across $m \in \{0, \dots, M_1 - 1\}$. -/
@[expose] noncomputable def ulaSteeringVector (M₁ : ℕ) (Δ c f0 β : ℝ) : Fin M₁ → ℂ :=
  fun m ↦
    ((1 / Real.sqrt (M₁ : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * (m.val : ℝ) * (Δ / c) * f0 * Real.sin β))

theorem ulaSteeringVector_def (M₁ : ℕ) (Δ c f0 β : ℝ) :
    ulaSteeringVector M₁ Δ c f0 β =
      fun m ↦
        ((1 / Real.sqrt (M₁ : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * (m.val : ℝ) * (Δ / c) * f0 * Real.sin β)) := rfl

@[simp, grind =]
theorem ulaSteeringVector_apply (M₁ : ℕ) (Δ c f0 β : ℝ) (m : Fin M₁) :
    ulaSteeringVector M₁ Δ c f0 β m =
      ((1 / Real.sqrt (M₁ : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * (m.val : ℝ) * (Δ / c) * f0 * Real.sin β)) := rfl

/-- Each entry of `ulaSteeringVector M₁ Δ c f0 β` has magnitude $1 / \sqrt{M_1}$. -/
theorem norm_ulaSteeringVector_apply (M₁ : ℕ) (Δ c f0 β : ℝ) (m : Fin M₁) :
    ‖ulaSteeringVector M₁ Δ c f0 β m‖ = 1 / Real.sqrt (M₁ : ℝ) := by
  rw [ulaSteeringVector_apply, norm_mul]
  have hPhase :
      ‖Complex.exp (Complex.I * (2 * ↑Real.pi * ↑(m.val : ℝ) * (↑Δ / ↑c) * ↑f0 *
        ↑(Real.sin β)))‖ = 1 := by
    have : Complex.I * (2 * ↑Real.pi * ↑(m.val : ℝ) * (↑Δ / ↑c) * ↑f0 * ↑(Real.sin β)) =
        ((2 * Real.pi * (m.val : ℝ) * (Δ / c) * f0 * Real.sin β : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hPhase, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- For any nonempty antenna array ($M_1 \ge 1$), the ULA steering vector has unit squared
Euclidean norm $\sum_{m=0}^{M_1-1} |[\mathbf{v}]_m|^2 = 1$. -/
theorem norm_sq_ulaSteeringVector (M₁ : ℕ) [NeZero M₁] (Δ c f0 β : ℝ) :
    ∑ m : Fin M₁, ‖ulaSteeringVector M₁ Δ c f0 β m‖ ^ 2 = 1 := by
  have hM : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  simp_rw [norm_ulaSteeringVector_apply, div_pow, one_pow, Real.sq_sqrt hM.le]
  simp [hM.ne']

/-- For any nonempty antenna array ($M_1 \ge 1$), the ULA steering vector has unit Hermitian inner
product $\mathbf{v}^{\mathsf{H}}\mathbf{v} = 1$. -/
@[simp]
theorem star_dotProduct_ulaSteeringVector_self (M₁ : ℕ) [NeZero M₁] (Δ c f0 β : ℝ) :
    star (ulaSteeringVector M₁ Δ c f0 β) ⬝ᵥ ulaSteeringVector M₁ Δ c f0 β = 1 := by
  have hSum :
      star (ulaSteeringVector M₁ Δ c f0 β) ⬝ᵥ ulaSteeringVector M₁ Δ c f0 β =
        ((∑ m : Fin M₁, ‖ulaSteeringVector M₁ Δ c f0 β m‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hSum, norm_sq_ulaSteeringVector, Complex.ofReal_one]

end Papers.arxiv_2401_05164
