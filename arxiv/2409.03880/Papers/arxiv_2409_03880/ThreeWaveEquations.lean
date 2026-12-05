module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis R. Menyuk, Pradyoth Shandilya, Logan
   Courtright, Grégory Moille, Kartik Srinivasan, "Multi-color solitons and frequency combs in
   microresonators", arXiv:2409.03880 (v1), https://arxiv.org/abs/2409.03880v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03880.MultiPumpedLLE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Wave Equations, Interleaved Frequency Combs, and Modal Energy Additivity

Formalization of Section 2 (Eqs. (7)–(8c)) and Section 3 (interleaved carrier-envelope offset
frequency relation and time-averaged modal energy additivity) of Menyuk et al.

## Main declarations

- `threeWaveField`: three-wave ansatz Eq. (7),
  `a(φ, t) = b_-(φ, t) exp(i δ_ω t + i μ_- φ) + b_0(φ, t) + b_+(φ, t) exp(-i δ_ω t - i μ_- φ)`.
- `threeWaveCoeff_eq`: modal decomposition
  `A(μ, t) = B_0(μ, t) + B_-(μ - μ_-, t) exp(i δ_ω t) + B_+(μ + μ_-, t) exp(-i δ_ω t)`.
- `kerrCubic_threeWave_decomp`: exact 7-harmonic expansion of `|b_- z + b_0 + b_+ z⁻¹|² (...)`
  for `‖z‖ = 1`, separating phase-matched terms (`z^0, z^±1`) from cascade harmonics (`z^±2, z^±3`).
- `SatisfiesThreeWaveSystem`: coupled three-wave PDE system Eqs. (8a)–(8c).
- `threeWaveSystem_implies_mlle_upTo_cascade`: shows that any solution `(b_0, b_-, b_+)` of
  Eqs. (8a)–(8c) satisfies the co-moving MLLE Eq. (6) up to the explicit four-wave-mixing cascade
  harmonics `z^±2, z^±3`.
- `combToothFreq`, `interleavedComb_ceo_relation`, `comovingComb_lab_frequencies`: proves
  equal-and-opposite comb offsets `±δ_ω`, the CEO frequency relation
  `f_{ceo+} = 2 f_{ceo0} - f_{ceo-}`, and the laboratory-frame comb tooth frequencies.
- `timeAverage_modalEnergy_eq_sum`: proves that over one beat period `T_beat = 2π / |δ_ω|`, the
  time-averaged modal energy `T_beat⁻¹ ∫_0^{T_beat} ‖A(μ, t)‖² dt` equals the sum of the
  stationary component energies `‖B_0(μ)‖² + ‖B_-(μ - μ_-)‖² + ‖B_+(μ + μ_-)‖²`.

## Source correspondence

- `menyuk_multi-color-solitons.tex` (`arXiv:2409.03880v1`), Section 1 (line 59), Section 2: Eq. (7)
  (`eq:Eq07-Decomp`) and Eqs. (8a)–(8c) (`eq:8A-B0`, `eq:8B-B-`, `eq:8C-B+`), and Section 3
  (lines 181–193, Figs. 3–4).

## Formalization Notes

- In `arXiv:2409.03880v1` line 170 (Eq. (8c)), the dispersive sum coefficient is printed as
  `B_-(\mu'', t)` instead of `B_+(\mu'', t)`, and line 181 prints `B_-(\mu+\mu_, t)` and
  `|B_+(\mu-\mu_-, t)|^2` with swapped mode-shift signs relative to Eq. (7) (`B_-(\mu - \mu_-)`
  and `B_+(\mu + \mu_-)`).
-/

public section

namespace Papers.arxiv_2409_03880

open scoped ComplexConjugate Interval Papers.arxiv_2409_03880
open Complex MeasureTheory AddCircle intervalIntegral Set

/-- Three-wave decomposition ansatz Eq. (7) (`eq:Eq07-Decomp`) in the co-moving frame:
`a(φ, t) = b_-(φ, t) exp(i δ_ω t + i μ_- φ) + b_0(φ, t) + b_+(φ, t) exp(-i δ_ω t - i μ_- φ)`. -/
noncomputable def threeWaveField (P : MicroresonatorParams) (ω_rep : ℝ)
    (bMinus b0 bPlus : CavityAngle → ℝ → ℂ) (φ : CavityAngle) (t : ℝ) : ℂ :=
  bMinus φ t * phaseFactor (P.combFreqOffset ω_rep * t) * azimuthalMode P.modeOffset φ +
  b0 φ t +
  bPlus φ t * star (phaseFactor (P.combFreqOffset ω_rep * t)) * azimuthalMode (-P.modeOffset) φ

private theorem fourierCoeff_mul_const' (g : CavityAngle → ℂ) (c : ℂ) (μ : ℤ) :
    fourierCoeff (fun φ ↦ g φ * c) μ = fourierCoeff g μ * c := by
  simp only [fourierCoeff, smul_eq_mul]
  simpa [mul_assoc] using
    MeasureTheory.integral_mul_const c (fun φ : CavityAngle ↦ fourier (-μ) φ * g φ)

private theorem fourierCoeff_add_cont (f g : C(CavityAngle, ℂ)) (μ : ℤ) :
    fourierCoeff (fun φ ↦ f φ + g φ) μ = fourierCoeff f μ + fourierCoeff g μ := by
  simp only [fourierCoeff, smul_eq_mul, mul_add]
  have hf : Integrable (fun φ : CavityAngle ↦ fourier (-μ) φ * f φ) haarAddCircle :=
    ((fourier (-μ)).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun φ : CavityAngle ↦ fourier (-μ) φ * g φ) haarAddCircle :=
    ((fourier (-μ)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_add hf hg

/-- Modal Fourier decomposition of `threeWaveField`:
`A(μ, t) = B_0(μ, t) + B_-(μ - μ_-, t) exp(i δ_ω t) + B_+(μ + μ_-, t) exp(-i δ_ω t)`. -/
theorem threeWaveCoeff_eq (P : MicroresonatorParams) (ω_rep : ℝ)
    (bMinus b0 bPlus : C(CavityAngle, ℂ)) (μ : ℤ) (t : ℝ) :
    fourierCoeff (fun φ ↦ threeWaveField P ω_rep
        (fun ψ _ ↦ bMinus ψ) (fun ψ _ ↦ b0 ψ) (fun ψ _ ↦ bPlus ψ) φ t) μ =
      fourierCoeff b0 μ +
      fourierCoeff bMinus (μ - P.modeOffset) * phaseFactor (P.combFreqOffset ω_rep * t) +
      fourierCoeff bPlus (μ + P.modeOffset) * star (phaseFactor (P.combFreqOffset ω_rep * t)) := by
  let gm : C(CavityAngle, ℂ) :=
    ⟨fun φ ↦ (bMinus φ * phaseFactor (P.combFreqOffset ω_rep * t)) *
      azimuthalMode P.modeOffset φ,
      ((bMinus.continuous.mul continuous_const).mul
        (continuous_azimuthalMode P.modeOffset))⟩
  let gp : C(CavityAngle, ℂ) :=
    ⟨fun φ ↦ (bPlus φ * star (phaseFactor (P.combFreqOffset ω_rep * t))) *
      azimuthalMode (-P.modeOffset) φ,
      ((bPlus.continuous.mul continuous_const).mul
        (continuous_azimuthalMode (-P.modeOffset)))⟩
  let g01 : C(CavityAngle, ℂ) := ⟨fun φ ↦ gm φ + b0 φ, gm.continuous.add b0.continuous⟩
  have hfn :
      (fun φ ↦ threeWaveField P ω_rep
        (fun ψ _ ↦ bMinus ψ) (fun ψ _ ↦ b0 ψ) (fun ψ _ ↦ bPlus ψ) φ t) =
      (fun φ ↦ g01 φ + gp φ) := by
    ext φ
    simp only [threeWaveField, g01, gm, gp, ContinuousMap.coe_mk, mul_assoc]
  rw [hfn, fourierCoeff_add_cont g01 gp μ]
  have h01 : fourierCoeff g01 μ = fourierCoeff gm μ + fourierCoeff b0 μ :=
    fourierCoeff_add_cont gm b0 μ
  have hgm : fourierCoeff gm μ =
      fourierCoeff bMinus (μ - P.modeOffset) * phaseFactor (P.combFreqOffset ω_rep * t) := by
    change fourierCoeff (fun φ ↦ (bMinus φ * phaseFactor (P.combFreqOffset ω_rep * t)) *
      azimuthalMode P.modeOffset φ) μ = _
    rw [fourierCoeff_mul_azimuthalMode, fourierCoeff_mul_const']
  have hgp : fourierCoeff gp μ =
      fourierCoeff bPlus (μ + P.modeOffset) * star (phaseFactor (P.combFreqOffset ω_rep * t)) := by
    change fourierCoeff (fun φ ↦ (bPlus φ * star (phaseFactor (P.combFreqOffset ω_rep * t))) *
      azimuthalMode (-P.modeOffset) φ) μ = _
    rw [fourierCoeff_mul_azimuthalMode, fourierCoeff_mul_const', sub_neg_eq_add]
  rw [h01, hgm, hgp]
  ring

/-- Exact 7-harmonic decomposition of the cubic Kerr nonlinearity
`|b_- z + b_0 + b_+ z⁻¹|² (b_- z + b_0 + b_+ z⁻¹)` for a unit-modulus carrier `‖z‖ = 1`
(`z⁻¹ = star z`). The `z^0, z^±1` harmonics are phase-matched to `b_0, b_-, b_+` in Eqs. (8a)–(8c),
while `z^±2, z^±3` give the un-phase-matched four-wave-mixing cascade terms. -/
theorem kerrCubic_threeWave_decomp (bMinus b0 bPlus z : ℂ) (hz : ‖z‖ = 1) :
    kerrCubicVal (bMinus * z + b0 + bPlus * star z) =
      (bMinus ^ 2 * star bPlus) * z ^ 3 +
      (bMinus ^ 2 * star b0 + 2 * bMinus * b0 * star bPlus) * z ^ 2 +
      (((2 * ‖b0‖ ^ 2 + ‖bMinus‖ ^ 2 + 2 * ‖bPlus‖ ^ 2 : ℝ) : ℂ) * bMinus +
        b0 ^ 2 * star bPlus) * z +
      (((‖b0‖ ^ 2 + 2 * ‖bMinus‖ ^ 2 + 2 * ‖bPlus‖ ^ 2 : ℝ) : ℂ) * b0 +
        2 * bMinus * bPlus * star b0) +
      (((2 * ‖b0‖ ^ 2 + 2 * ‖bMinus‖ ^ 2 + ‖bPlus‖ ^ 2 : ℝ) : ℂ) * bPlus +
        b0 ^ 2 * star bMinus) * star z +
      (bPlus ^ 2 * star b0 + 2 * bPlus * b0 * star bMinus) * star z ^ 2 +
      (bPlus ^ 2 * star bMinus) * star z ^ 3 := by
  have hz_mul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hb0 : b0 * star b0 = ((‖b0‖ : ℂ) ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hbm : bMinus * star bMinus = ((‖bMinus‖ : ℂ) ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hbp : bPlus * star bPlus = ((‖bPlus‖ : ℂ) ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsq :
      (bMinus * z + b0 + bPlus * star z) * (star z * star bMinus + star b0 + z * star bPlus) =
      (bMinus * star bPlus) * z ^ 2 +
      (bMinus * star b0 + b0 * star bPlus) * z +
      (bMinus * star bMinus + b0 * star b0 + bPlus * star bPlus) +
      (b0 * star bMinus + bPlus * star b0) * star z +
      (bPlus * star bMinus) * star z ^ 2 := by
    linear_combination (bMinus * star bMinus + bPlus * star bPlus) * hz_mul
  rw [kerrCubicVal_eq_mul_star_mul, star_add, star_add, star_mul, star_mul, star_star, hsq]
  push_cast
  linear_combination
    (bMinus * bPlus * star bPlus * z +
      ((bMinus * star b0 + b0 * star bPlus) * bPlus +
        (b0 * star bMinus + bPlus * star b0) * bMinus) +
      bMinus * bPlus * star bMinus * star z) * hz_mul +
    (2 * bMinus * z + b0 + 2 * bPlus * star z) * hb0 +
    (bMinus * z + 2 * b0 + 2 * bPlus * star z) * hbm +
    (2 * bMinus * z + 2 * b0 + bPlus * star z) * hbp

/-- Un-phase-matched four-wave-mixing cascade Kerr terms (`z^±2, z^±3` harmonics) neglected when
passing from Eq. (6) to Eqs. (8a)–(8c). -/
noncomputable def threeWaveCascadeKerr (P : MicroresonatorParams) (ω_rep : ℝ)
    (bMinus b0 bPlus : CavityAngle → ℝ → ℂ) (φ : CavityAngle) (t : ℝ) : ℂ :=
  let z := phaseFactor (P.combFreqOffset ω_rep * t) * azimuthalMode P.modeOffset φ
  (bMinus φ t ^ 2 * star (bPlus φ t)) * z ^ 3 +
  (bMinus φ t ^ 2 * star (b0 φ t) + 2 * bMinus φ t * b0 φ t * star (bPlus φ t)) * z ^ 2 +
  (bPlus φ t ^ 2 * star (b0 φ t) + 2 * bPlus φ t * b0 φ t * star (bMinus φ t)) * star z ^ 2 +
  (bPlus φ t ^ 2 * star (bMinus φ t)) * star z ^ 3

/-- Coupled three-wave PDE system Eqs. (8a)–(8c) (`eq:8A-B0`, `eq:8B-B-`, `eq:8C-B+`) for the
primary (`b_0`), signal (`b_-`), and idler (`b_+`) soliton envelopes in the co-moving frame. -/
def SatisfiesThreeWaveSystem (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (bMinus b0 bPlus : CavityAngle → ℝ → ℂ)
    (BMinus B0 BPlus : ℤ → ℝ → ℂ) : Prop :=
  (∀ (φ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s ↦ b0 φ s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (P.linearDetuning d0 : ℂ)) * b0 φ t +
        Complex.I * azimuthalSynth
          (fun μ : ℤ ↦ ((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ : ℝ) +
            P.integratedDispersion d0 d1 μ : ℝ) : ℂ) * B0 μ t) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          (((‖b0 φ t‖ ^ 2 + 2 * ‖bMinus φ t‖ ^ 2 + 2 * ‖bPlus φ t‖ ^ 2 : ℝ) : ℂ) * b0 φ t +
            2 * bMinus φ t * bPlus φ t * star (b0 φ t)) +
        P.effectivePump0) t) ∧
  (∀ (φ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s ↦ bMinus φ s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I *
          ((P.linearDetuning d0 - P.combFreqOffset ω_rep +
            MicroresonatorParams.groupVelocityMismatch d1 ω_rep *
              (P.modeOffset : ℝ) : ℝ) : ℂ)) * bMinus φ t +
        Complex.I * azimuthalSynth
          (fun μ' : ℤ ↦ ((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ' : ℝ) +
            P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          (((2 * ‖b0 φ t‖ ^ 2 + ‖bMinus φ t‖ ^ 2 + 2 * ‖bPlus φ t‖ ^ 2 : ℝ) : ℂ) * bMinus φ t +
            b0 φ t ^ 2 * star (bPlus φ t)) +
        P.effectivePumpMinus) t) ∧
  (∀ (φ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s ↦ bPlus φ s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I *
          ((P.linearDetuning d0 + P.combFreqOffset ω_rep -
            MicroresonatorParams.groupVelocityMismatch d1 ω_rep *
              (P.modeOffset : ℝ) : ℝ) : ℂ)) * bPlus φ t +
        Complex.I * azimuthalSynth
          (fun μ'' : ℤ ↦ ((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ'' : ℝ) +
            P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          (((2 * ‖b0 φ t‖ ^ 2 + 2 * ‖bMinus φ t‖ ^ 2 + ‖bPlus φ t‖ ^ 2 : ℝ) : ℂ) * bPlus φ t +
            b0 φ t ^ 2 * star (bMinus φ t))) t)

private theorem hasDerivAt_threeWave_z (P : MicroresonatorParams) (ω_rep : ℝ)
    (φ : CavityAngle) (t : ℝ) :
    HasDerivAt (fun s ↦ phaseFactor (P.combFreqOffset ω_rep * s) * azimuthalMode P.modeOffset φ)
      (Complex.I * (P.combFreqOffset ω_rep : ℂ) *
        (phaseFactor (P.combFreqOffset ω_rep * t) * azimuthalMode P.modeOffset φ)) t := by
  simpa [mul_assoc] using
    (hasDerivAt_phaseFactor (P.combFreqOffset ω_rep) t).mul_const (azimuthalMode P.modeOffset φ)

private theorem hasDerivAt_threeWave_star_z (P : MicroresonatorParams) (ω_rep : ℝ)
    (φ : CavityAngle) (t : ℝ) :
    HasDerivAt
      (fun s ↦ star (phaseFactor (P.combFreqOffset ω_rep * s)) * azimuthalMode (-P.modeOffset) φ)
      (-Complex.I * (P.combFreqOffset ω_rep : ℂ) *
        (star (phaseFactor (P.combFreqOffset ω_rep * t)) * azimuthalMode (-P.modeOffset) φ)) t := by
  have h1 : HasDerivAt (fun s ↦ phaseFactor (-(P.combFreqOffset ω_rep) * s))
      (Complex.I * (-(P.combFreqOffset ω_rep) : ℂ) *
        phaseFactor (-(P.combFreqOffset ω_rep) * t)) t := by
    simpa using hasDerivAt_phaseFactor (-(P.combFreqOffset ω_rep)) t
  have heq : (fun s ↦ phaseFactor (-(P.combFreqOffset ω_rep) * s) *
      azimuthalMode (-P.modeOffset) φ) =
      (fun s ↦ star (phaseFactor (P.combFreqOffset ω_rep * s)) *
        azimuthalMode (-P.modeOffset) φ) := by
    ext s
    rw [neg_mul, phaseFactor_neg]
  have hd := h1.mul_const (azimuthalMode (-P.modeOffset) φ)
  rw [heq] at hd
  have hval : Complex.I * (-(P.combFreqOffset ω_rep) : ℂ) *
      phaseFactor (-(P.combFreqOffset ω_rep) * t) * azimuthalMode (-P.modeOffset) φ =
      -Complex.I * (P.combFreqOffset ω_rep : ℂ) *
        (star (phaseFactor (P.combFreqOffset ω_rep * t)) * azimuthalMode (-P.modeOffset) φ) := by
    rw [neg_mul, phaseFactor_neg]
    ring
  exact hval ▸ hd

private theorem norm_threeWave_z (P : MicroresonatorParams) (ω_rep : ℝ)
    (φ : CavityAngle) (t : ℝ) :
    ‖phaseFactor (P.combFreqOffset ω_rep * t) * azimuthalMode P.modeOffset φ‖ = 1 := by
  rw [norm_mul, norm_phaseFactor, norm_azimuthalMode, mul_one]

/-- **Derivation of the three-wave equations from the co-moving MLLE (Section 2, Eqs. (6)–(8c))**:
if `(b_0, b_-, b_+)` satisfies the three-wave system Eqs. (8a)–(8c) and `a` is given by the
ansatz Eq. (7) with modal coefficients `A(μ, t) = B_0(μ, t) + B_-(μ - μ_-, t) exp(i δ_ω t) +
B_+(μ + μ_-, t) exp(-i δ_ω t)`, then `a` satisfies the co-moving MLLE Eq. (6) up to the exact
un-phase-matched cascade Kerr residual `-i γ · threeWaveCascadeKerr`. -/
theorem threeWaveSystem_implies_mlle_upTo_cascade (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (bMinus b0 bPlus : CavityAngle → ℝ → ℂ)
    (BMinus B0 BPlus : ℤ → ℝ → ℂ)
    (hsys : SatisfiesThreeWaveSystem P d0 d1 ω_rep bMinus b0 bPlus BMinus B0 BPlus)
    (hsum0 : ∀ t : ℝ, Summable fun μ : ℤ ↦
      ‖((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ : ℝ) +
        P.integratedDispersion d0 d1 μ : ℝ) : ℂ) * B0 μ t‖)
    (hsumm : ∀ t : ℝ, Summable fun μ' : ℤ ↦
      ‖((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ' : ℝ) +
        P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t‖)
    (hsump : ∀ t : ℝ, Summable fun μ'' : ℤ ↦
      ‖((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ'' : ℝ) +
        P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t‖)
    (hsum_Bm : ∀ t : ℝ, Summable fun μ' : ℤ ↦ ‖BMinus μ' t‖)
    (hsum_Bp : ∀ t : ℝ, Summable fun μ'' : ℤ ↦ ‖BPlus μ'' t‖)
    (hrecon_m : ∀ (φ : CavityAngle) (t : ℝ), bMinus φ t = azimuthalSynth (fun μ' ↦ BMinus μ' t) φ)
    (hrecon_p : ∀ (φ : CavityAngle) (t : ℝ), bPlus φ t = azimuthalSynth (fun μ'' ↦ BPlus μ'' t) φ)
    (φ : CavityAngle) (t : ℝ) :
    HasDerivAt (fun s ↦ threeWaveField P ω_rep bMinus b0 bPlus φ s)
      ((Complex.I * (P.linearDetuning d0 : ℂ) - ((P.loss / 2 : ℝ) : ℂ)) *
          threeWaveField P ω_rep bMinus b0 bPlus φ t +
        Complex.I * azimuthalSynth
          (fun μ : ℤ ↦ ((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ : ℝ) +
            P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
            (B0 μ t +
              BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t) +
              BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          kerrCubicVal (threeWaveField P ω_rep bMinus b0 bPlus φ t) +
        P.effectivePump0 +
        P.effectivePumpMinus * phaseFactor (P.combFreqOffset ω_rep * t) *
          azimuthalMode P.modeOffset φ +
        Complex.I * (P.kerrCoeff : ℂ) *
          threeWaveCascadeKerr P ω_rep bMinus b0 bPlus φ t) t := by
  rcases hsys with ⟨heq0, heqm, heqp⟩
  simp_rw [MicroresonatorParams.groupVelocityMismatch_def] at heq0 heqm heqp hsum0 hsumm hsump ⊢
  set z : ℂ := phaseFactor (P.combFreqOffset ω_rep * t) * azimuthalMode P.modeOffset φ
  have hstar_z : star z = star (phaseFactor (P.combFreqOffset ω_rep * t)) *
      azimuthalMode (-P.modeOffset) φ := by
    dsimp only [z]
    rw [star_mul, ← azimuthalMode_neg]
    ring
  have hfield_fn : (fun s ↦ threeWaveField P ω_rep bMinus b0 bPlus φ s) =
      (((fun s ↦ bMinus φ s * phaseFactor (P.combFreqOffset ω_rep * s) *
          azimuthalMode P.modeOffset φ) + fun s ↦ b0 φ s) +
        fun s ↦ bPlus φ s * star (phaseFactor (P.combFreqOffset ω_rep * s)) *
          azimuthalMode (-P.modeOffset) φ) := by
    ext s
    simp [threeWaveField]
  have hzm_eq : (fun s ↦ bMinus φ s * phaseFactor (P.combFreqOffset ω_rep * s) *
      azimuthalMode P.modeOffset φ) =
      (fun s ↦ bMinus φ s) *
        (fun s ↦ phaseFactor (P.combFreqOffset ω_rep * s) * azimuthalMode P.modeOffset φ) := by
    ext s
    simp [mul_assoc]
  have hzp_eq : (fun s ↦ bPlus φ s * star (phaseFactor (P.combFreqOffset ω_rep * s)) *
      azimuthalMode (-P.modeOffset) φ) =
      (fun s ↦ bPlus φ s) *
        (fun s ↦ star (phaseFactor (P.combFreqOffset ω_rep * s)) *
          azimuthalMode (-P.modeOffset) φ) := by
    ext s
    simp [mul_assoc]
  have hdm := (heqm φ t).mul (hasDerivAt_threeWave_z P ω_rep φ t)
  rw [← hzm_eq] at hdm
  have hdp := (heqp φ t).mul (hasDerivAt_threeWave_star_z P ω_rep φ t)
  rw [← hzp_eq] at hdp
  have htot := (hdm.add (heq0 φ t)).add hdp
  have hdisp_split :
      azimuthalSynth
        (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          (B0 μ t +
            BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t) +
            BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) φ =
      azimuthalSynth
        (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          B0 μ t) φ +
      azimuthalSynth
        (fun μ' : ℤ ↦ (((d1 - ω_rep) * ((μ' + P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ * z +
      azimuthalSynth
        (fun μ'' : ℤ ↦ (((d1 - ω_rep) * ((μ'' - P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) φ *
        star z := by
    have hs1 : Summable fun μ : ℤ ↦ ‖(((d1 - ω_rep) * (μ : ℝ) +
        P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
        (BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t))‖ := by
      have hsub1 : Summable fun μ : ℤ ↦
          ‖(((d1 - ω_rep) * ((μ - P.modeOffset : ℤ) : ℝ) +
            P.integratedDispersion d0 d1 (μ - P.modeOffset + P.modeOffset) : ℝ) : ℂ) *
            BMinus (μ - P.modeOffset) t‖ :=
        ((Equiv.summable_iff (Equiv.subRight P.modeOffset)).mpr (hsumm t)).congr fun μ ↦ by
          change ‖(((d1 - ω_rep) * ((μ - P.modeOffset : ℤ) : ℝ) +
            P.integratedDispersion d0 d1 (μ - P.modeOffset + P.modeOffset) : ℝ) : ℂ) *
            BMinus (μ - P.modeOffset) t‖ = _
          rfl
      have hsub2 : Summable fun μ : ℤ ↦
          ‖(((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * BMinus (μ - P.modeOffset) t‖ := by
        have hb := (Equiv.summable_iff (Equiv.subRight P.modeOffset)).mpr (hsum_Bm t)
        simpa [Function.comp_def, norm_mul] using hb.mul_left
          ‖(((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ)‖
      refine (hsub1.add hsub2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_)
      have hsplit : (((d1 - ω_rep) * (μ : ℝ) +
          P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          (BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t)) =
          ((((d1 - ω_rep) * ((μ - P.modeOffset : ℤ) : ℝ) +
            P.integratedDispersion d0 d1 (μ - P.modeOffset + P.modeOffset) : ℝ) : ℂ) *
            BMinus (μ - P.modeOffset) t +
          (((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * BMinus (μ - P.modeOffset) t) *
          phaseFactor (P.combFreqOffset ω_rep * t) := by
        rw [sub_add_cancel]
        push_cast
        ring
      rw [hsplit, norm_mul, norm_phaseFactor, mul_one]
      exact norm_add_le _ _
    have hs2 : Summable fun μ : ℤ ↦ ‖(((d1 - ω_rep) * (μ : ℝ) +
        P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
        (BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))‖ := by
      have hadd1 : Summable fun μ : ℤ ↦
          ‖(((d1 - ω_rep) * ((μ + P.modeOffset : ℤ) : ℝ) +
            P.integratedDispersion d0 d1 (μ + P.modeOffset - P.modeOffset) : ℝ) : ℂ) *
            BPlus (μ + P.modeOffset) t‖ :=
        ((Equiv.summable_iff (Equiv.addRight P.modeOffset)).mpr (hsump t)).congr fun μ ↦ by
          change ‖(((d1 - ω_rep) * ((μ + P.modeOffset : ℤ) : ℝ) +
            P.integratedDispersion d0 d1 (μ + P.modeOffset - P.modeOffset) : ℝ) : ℂ) *
            BPlus (μ + P.modeOffset) t‖ = _
          rfl
      have hadd2 : Summable fun μ : ℤ ↦
          ‖(((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * BPlus (μ + P.modeOffset) t‖ := by
        have hb := (Equiv.summable_iff (Equiv.addRight P.modeOffset)).mpr (hsum_Bp t)
        simpa [Function.comp_def, norm_mul] using hb.mul_left
          ‖(((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ)‖
      refine (hadd1.add hadd2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_)
      have hsplit : (((d1 - ω_rep) * (μ : ℝ) +
          P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          (BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t))) =
          ((((d1 - ω_rep) * ((μ + P.modeOffset : ℤ) : ℝ) +
            P.integratedDispersion d0 d1 (μ + P.modeOffset - P.modeOffset) : ℝ) : ℂ) *
            BPlus (μ + P.modeOffset) t -
          (((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * BPlus (μ + P.modeOffset) t) *
          star (phaseFactor (P.combFreqOffset ω_rep * t)) := by
        rw [add_sub_cancel_right]
        push_cast
        ring
      rw [hsplit, norm_mul, norm_star, norm_phaseFactor, mul_one]
      exact norm_sub_le _ _
    have hsum_01 : Summable fun μ : ℤ ↦
        ‖(((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) * B0 μ t +
          (((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
            (BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t))‖ :=
      ((hsum0 t).add hs1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)
    have hlin :
        (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          (B0 μ t +
            BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t) +
            BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) =
        (fun μ : ℤ ↦
          ((((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) * B0 μ t +
            (((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
              (BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t))) +
          (((d1 - ω_rep) * (μ : ℝ) + P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
            (BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) := by
      ext μ
      ring
    rw [hlin, azimuthalSynth_add hsum_01 hs2, azimuthalSynth_add (hsum0 t) hs1]
    have hshift_m :
        azimuthalSynth (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) +
          P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          (BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t))) φ =
        azimuthalSynth (fun μ' : ℤ ↦ (((d1 - ω_rep) * ((μ' + P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ * z := by
      let fn : ℤ → ℂ := fun μ' ↦
        (((d1 - ω_rep) * ((μ' + P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) *
          (BMinus μ' t * phaseFactor (P.combFreqOffset ω_rep * t))
      have hreidx :
          (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) +
            P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
            (BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t))) =
          (fun μ : ℤ ↦ fn (μ - P.modeOffset)) := by
        ext μ
        dsimp only [fn]
        rw [sub_add_cancel]
      rw [hreidx, azimuthalSynth_shift_index fn P.modeOffset φ]
      have hfac :
          fn =
          (fun μ' : ℤ ↦ phaseFactor (P.combFreqOffset ω_rep * t) *
            ((((d1 - ω_rep) * ((μ' + P.modeOffset : ℤ) : ℝ) +
              P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t)) := by
        ext μ'
        dsimp only [fn]
        ring
      rw [hfac, azimuthalSynth_const_mul]
      dsimp only [z]
      ring
    have hshift_p :
        azimuthalSynth (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) +
          P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
          (BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) φ =
        azimuthalSynth (fun μ'' : ℤ ↦ (((d1 - ω_rep) * ((μ'' - P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) φ *
          star z := by
      let fn : ℤ → ℂ := fun μ'' ↦
        (((d1 - ω_rep) * ((μ'' - P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) *
          (BPlus μ'' t * star (phaseFactor (P.combFreqOffset ω_rep * t)))
      have hreidx :
          (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) +
            P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
            (BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) =
          (fun μ : ℤ ↦ fn (μ - -P.modeOffset)) := by
        ext μ
        dsimp only [fn]
        rw [sub_neg_eq_add, add_sub_cancel_right]
      rw [hreidx, azimuthalSynth_shift_index fn (-P.modeOffset) φ]
      have hfac :
          fn =
          (fun μ'' : ℤ ↦ star (phaseFactor (P.combFreqOffset ω_rep * t)) *
            ((((d1 - ω_rep) * ((μ'' - P.modeOffset : ℤ) : ℝ) +
              P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t)) := by
        ext μ''
        dsimp only [fn]
        ring
      rw [hfac, azimuthalSynth_const_mul, hstar_z]
      ring
    rw [hshift_m, hshift_p]
  have hdisp_m_split :
      azimuthalSynth (fun μ' : ℤ ↦ (((d1 - ω_rep) * ((μ' + P.modeOffset : ℤ) : ℝ) +
        P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ =
      azimuthalSynth (fun μ' : ℤ ↦ (((d1 - ω_rep) * (μ' : ℝ) +
        P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ +
      (((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * bMinus φ t := by
    have hsum_off : Summable fun μ' : ℤ ↦
        ‖(((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * BMinus μ' t‖ := by
      simpa [norm_mul] using (hsum_Bm t).mul_left
        ‖(((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ)‖
    have hsplit_fn :
        (fun μ' : ℤ ↦ (((d1 - ω_rep) * ((μ' + P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) =
        (fun μ' : ℤ ↦ (((d1 - ω_rep) * (μ' : ℝ) +
          P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t +
          (((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * BMinus μ' t) := by
      ext μ'
      push_cast
      ring
    rw [hsplit_fn, azimuthalSynth_add (hsumm t) hsum_off, azimuthalSynth_const_mul, hrecon_m]
  have hdisp_p_split :
      azimuthalSynth (fun μ'' : ℤ ↦ (((d1 - ω_rep) * ((μ'' - P.modeOffset : ℤ) : ℝ) +
        P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) φ =
      azimuthalSynth (fun μ'' : ℤ ↦ (((d1 - ω_rep) * (μ'' : ℝ) +
        P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) φ -
      (((d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ) * bPlus φ t := by
    have hsum_off : Summable fun μ'' : ℤ ↦
        ‖((-((d1 - ω_rep) * (P.modeOffset : ℝ)) : ℝ) : ℂ) * BPlus μ'' t‖ := by
      simpa [norm_mul] using (hsum_Bp t).mul_left
        ‖((-((d1 - ω_rep) * (P.modeOffset : ℝ)) : ℝ) : ℂ)‖
    have hsplit_fn :
        (fun μ'' : ℤ ↦ (((d1 - ω_rep) * ((μ'' - P.modeOffset : ℤ) : ℝ) +
          P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) =
        (fun μ'' : ℤ ↦ (((d1 - ω_rep) * (μ'' : ℝ) +
          P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t +
          ((-((d1 - ω_rep) * (P.modeOffset : ℝ)) : ℝ) : ℂ) * BPlus μ'' t) := by
      ext μ''
      push_cast
      ring
    rw [hsplit_fn, azimuthalSynth_add (hsump t) hsum_off, azimuthalSynth_const_mul, hrecon_p]
    push_cast
    ring
  have hfield_z : threeWaveField P ω_rep bMinus b0 bPlus φ t =
      bMinus φ t * z + b0 φ t + bPlus φ t * star z := by
    simp only [threeWaveField, z, hstar_z, mul_assoc]
  have hkerr := kerrCubic_threeWave_decomp (bMinus φ t) (b0 φ t) (bPlus φ t) z
    (norm_threeWave_z P ω_rep φ t)
  have hrhs :
      (((((-P.loss / 2 : ℝ) : ℂ) + Complex.I *
          ((P.linearDetuning d0 - P.combFreqOffset ω_rep +
            (d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ)) * bMinus φ t +
        Complex.I * azimuthalSynth
          (fun μ' : ℤ ↦ (((d1 - ω_rep) * (μ' : ℝ) +
            P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          (((2 * ‖b0 φ t‖ ^ 2 + ‖bMinus φ t‖ ^ 2 + 2 * ‖bPlus φ t‖ ^ 2 : ℝ) : ℂ) * bMinus φ t +
            b0 φ t ^ 2 * star (bPlus φ t)) +
        P.effectivePumpMinus) * z +
      bMinus φ t * (Complex.I * (P.combFreqOffset ω_rep : ℂ) * z) +
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (P.linearDetuning d0 : ℂ)) * b0 φ t +
        Complex.I * azimuthalSynth
          (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) +
            P.integratedDispersion d0 d1 μ : ℝ) : ℂ) * B0 μ t) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          (((‖b0 φ t‖ ^ 2 + 2 * ‖bMinus φ t‖ ^ 2 + 2 * ‖bPlus φ t‖ ^ 2 : ℝ) : ℂ) * b0 φ t +
            2 * bMinus φ t * bPlus φ t * star (b0 φ t)) +
        P.effectivePump0)) +
      (((((-P.loss / 2 : ℝ) : ℂ) + Complex.I *
          ((P.linearDetuning d0 + P.combFreqOffset ω_rep -
            (d1 - ω_rep) * (P.modeOffset : ℝ) : ℝ) : ℂ)) * bPlus φ t +
        Complex.I * azimuthalSynth
          (fun μ'' : ℤ ↦ (((d1 - ω_rep) * (μ'' : ℝ) +
            P.integratedDispersion d0 d1 (μ'' - P.modeOffset) : ℝ) : ℂ) * BPlus μ'' t) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          (((2 * ‖b0 φ t‖ ^ 2 + 2 * ‖bMinus φ t‖ ^ 2 + ‖bPlus φ t‖ ^ 2 : ℝ) : ℂ) * bPlus φ t +
            b0 φ t ^ 2 * star (bMinus φ t))) * star z +
      bPlus φ t * (-Complex.I * (P.combFreqOffset ω_rep : ℂ) * star z)) =
      ((Complex.I * (P.linearDetuning d0 : ℂ) - ((P.loss / 2 : ℝ) : ℂ)) *
          (bMinus φ t * z + b0 φ t + bPlus φ t * star z) +
        Complex.I * azimuthalSynth
          (fun μ : ℤ ↦ (((d1 - ω_rep) * (μ : ℝ) +
            P.integratedDispersion d0 d1 μ : ℝ) : ℂ) *
            (B0 μ t +
              BMinus (μ - P.modeOffset) t * phaseFactor (P.combFreqOffset ω_rep * t) +
              BPlus (μ + P.modeOffset) t * star (phaseFactor (P.combFreqOffset ω_rep * t)))) φ -
        Complex.I * (P.kerrCoeff : ℂ) *
          kerrCubicVal (bMinus φ t * z + b0 φ t + bPlus φ t * star z) +
        P.effectivePump0 +
        P.effectivePumpMinus * z +
        Complex.I * (P.kerrCoeff : ℂ) *
          ((bMinus φ t ^ 2 * star (bPlus φ t)) * z ^ 3 +
          (bMinus φ t ^ 2 * star (b0 φ t) + 2 * bMinus φ t * b0 φ t * star (bPlus φ t)) * z ^ 2 +
          (bPlus φ t ^ 2 * star (b0 φ t) + 2 * bPlus φ t * b0 φ t * star (bMinus φ t)) *
            star z ^ 2 +
          (bPlus φ t ^ 2 * star (bMinus φ t)) * star z ^ 3)) := by
    rw [hdisp_split, hdisp_m_split, hdisp_p_split, hkerr]
    push_cast
    ring
  rw [hfield_fn]
  have hcas_z :
      threeWaveCascadeKerr P ω_rep bMinus b0 bPlus φ t =
      (bMinus φ t ^ 2 * star (bPlus φ t)) * z ^ 3 +
      (bMinus φ t ^ 2 * star (b0 φ t) + 2 * bMinus φ t * b0 φ t * star (bPlus φ t)) * z ^ 2 +
      (bPlus φ t ^ 2 * star (b0 φ t) + 2 * bPlus φ t * b0 φ t * star (bMinus φ t)) * star z ^ 2 +
      (bPlus φ t ^ 2 * star (bMinus φ t)) * star z ^ 3 := rfl
  have hpump_z :
      P.effectivePumpMinus * phaseFactor (P.combFreqOffset ω_rep * t) *
        azimuthalMode P.modeOffset φ = P.effectivePumpMinus * z := by
    dsimp only [z]
    ring
  rw [hfield_z, hcas_z, hpump_z, ← hrhs]
  simpa only [z, hstar_z, mul_assoc] using htot

/-! ### Interleaved Frequency Comb Carrier-Envelope Offset Relation (Sections 1 & 3) -/

/-- Frequency of the `n`-th comb tooth of a frequency comb with carrier-envelope offset frequency
`f_ceo` and free spectral range `f_rep`: `ν(n) = f_ceo + n * f_rep`. -/
def combToothFreq (fceo frep : ℝ) (n : ℤ) : ℝ :=
  fceo + (n : ℝ) * frep

/-- **Interleaved frequency comb CEO relation (Section 1, line 59 & Section 3, Fig. 4)**:
when the primary (`0`), signal (`-`), and idler (`+`) combs share a common free spectral range
`f_rep = ω_rep / (2π)` and have equal-and-opposite frequency offsets `±δ_ω / (2π)` from the primary
comb (`f_{ceo-} = f_{ceo0} + δ_ω / (2π)` and `f_{ceo+} = f_{ceo0} - δ_ω / (2π)`), the idler
carrier-envelope offset frequency satisfies `f_{ceo+} = 2 f_{ceo0} - f_{ceo-}` and every comb
tooth `n` satisfies `ν_+(n) - ν_0(n) = -(ν_-(n) - ν_0(n)) = -δ_ω / (2π)`. -/
theorem interleavedComb_ceo_relation (fceo0 frep deltaOmega : ℝ) :
    let deltaF := deltaOmega / (2 * Real.pi)
    let fceoMinus := fceo0 + deltaF
    let fceoPlus := fceo0 - deltaF
    (fceoPlus - fceo0 = -(fceoMinus - fceo0)) ∧
    (fceoPlus = 2 * fceo0 - fceoMinus) ∧
    (∀ n : ℤ, combToothFreq fceoPlus frep n - combToothFreq fceo0 frep n =
      -(combToothFreq fceoMinus frep n - combToothFreq fceo0 frep n)) := by
  dsimp only [combToothFreq]
  refine ⟨by ring, by ring, fun n ↦ by ring⟩

/-- Laboratory-frame angular frequencies of the three color components at cavity mode `m = m_0 + μ`:
primary `ω_0 + (m - m_0) ω_rep`, signal `ω_- + (m - m_-) ω_rep = ω_{0,line}(m) + δ_ω`, and
idler `(2 ω_0 - ω_-) + (m - (2 m_0 - m_-)) ω_rep = ω_{0,line}(m) - δ_ω`. -/
theorem comovingComb_lab_frequencies (P : MicroresonatorParams) (ω_rep : ℝ) (m : ℤ) :
    let ω0Line := P.pumpFreq0 + ((m - P.pumpMode0 : ℤ) : ℝ) * ω_rep
    let ωMinusLine := P.pumpFreqMinus + ((m - P.pumpModeMinus : ℤ) : ℝ) * ω_rep
    let ωPlusLine := (2 * P.pumpFreq0 - P.pumpFreqMinus) +
      ((m - (2 * P.pumpMode0 - P.pumpModeMinus) : ℤ) : ℝ) * ω_rep
    (ωMinusLine = ω0Line + P.combFreqOffset ω_rep) ∧
    (ωPlusLine = ω0Line - P.combFreqOffset ω_rep) ∧
    (ωPlusLine = 2 * ω0Line - ωMinusLine) := by
  dsimp only
  rw [MicroresonatorParams.combFreqOffset_def, MicroresonatorParams.pumpFreqDiff_def,
    MicroresonatorParams.modeOffset_def]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

/-! ### Time-Averaged Modal Energy Additivity (Section 3, Fig. 3) -/

private theorem integral_phaseFactor_mul_zero {c T : ℝ} (hc : c ≠ 0)
    (hper : phaseFactor (c * T) = 1) :
    (∫ t in (0 : ℝ)..T, phaseFactor (c * t)) = 0 := by
  have hne : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ (Complex.I * (c : ℂ))⁻¹ * phaseFactor (c * s))
        (phaseFactor (c * t)) t := by
    intro t _
    have hd := (hasDerivAt_phaseFactor c t).const_mul (Complex.I * (c : ℂ))⁻¹
    have hval : (Complex.I * (c : ℂ))⁻¹ * (Complex.I * (c : ℂ) * phaseFactor (c * t)) =
        phaseFactor (c * t) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact hval ▸ hd
  have hcont : Continuous (fun t : ℝ ↦ phaseFactor (c * t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phaseFactor c t).continuousAt
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  simp [hper]

private theorem integral_star_phaseFactor_mul_zero {c T : ℝ} (hc : c ≠ 0)
    (hper : phaseFactor (c * T) = 1) :
    (∫ t in (0 : ℝ)..T, star (phaseFactor (c * t))) = 0 := by
  have heq : (fun t : ℝ ↦ star (phaseFactor (c * t))) = (fun t : ℝ ↦ phaseFactor ((-c) * t)) := by
    ext t
    rw [neg_mul, phaseFactor_neg]
  have hper' : phaseFactor ((-c) * T) = 1 := by
    rw [neg_mul, phaseFactor_neg, hper, star_one]
  rw [heq]
  exact integral_phaseFactor_mul_zero (neg_ne_zero.mpr hc) hper'

private theorem phaseFactor_beatPeriod_one {δ : ℝ} (hδ : δ ≠ 0) (k : ℤ) :
    phaseFactor ((k : ℝ) * δ * (2 * Real.pi / |δ|)) = 1 := by
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [abs_of_neg hneg]
    have harg : (k : ℝ) * δ * (2 * Real.pi / -δ) = ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp [hδ]
    rw [harg]
    exact phaseFactor_int_mul_two_pi (-k)
  · rw [abs_of_pos hpos]
    have harg : (k : ℝ) * δ * (2 * Real.pi / δ) = (k : ℝ) * (2 * Real.pi) := by
      field_simp [hδ]
    rw [harg]
    exact phaseFactor_int_mul_two_pi k

/-- **Time-averaged modal energy additivity (Section 3, line 181 & Fig. 3 caption)**:
for a stationary three-wave state `(B_0, B_-, B_+)` with nonzero beat frequency `δ_ω ≠ 0`, the
time average of `‖A(μ, t)‖²` over one beat period `T_beat = 2π / |δ_ω|` equals the sum of the
modal energies of the three individual colors:
`T_beat⁻¹ ∫_0^{T_beat} ‖B_0(μ) + B_-(μ - μ_-) e^{i δ_ω t} + B_+(μ + μ_-) e^{-i δ_ω t}‖² dt`
`= ‖B_0(μ)‖² + ‖B_-(μ - μ_-)‖² + ‖B_+(μ + μ_-)‖²`. -/
theorem timeAverage_modalEnergy_eq_sum (P : MicroresonatorParams) (ω_rep : ℝ)
    (BMinus B0 BPlus : ℤ → ℂ) (hδ : P.combFreqOffset ω_rep ≠ 0) (μ : ℤ) :
    let Tbeat := 2 * Real.pi / |P.combFreqOffset ω_rep|
    Tbeat⁻¹ * ∫ t in (0 : ℝ)..Tbeat,
      ‖B0 μ + BMinus (μ - P.modeOffset) * phaseFactor (P.combFreqOffset ω_rep * t) +
        BPlus (μ + P.modeOffset) * star (phaseFactor (P.combFreqOffset ω_rep * t))‖ ^ 2 =
      ‖B0 μ‖ ^ 2 + ‖BMinus (μ - P.modeOffset)‖ ^ 2 + ‖BPlus (μ + P.modeOffset)‖ ^ 2 := by
  intro Tbeat
  set δ : ℝ := P.combFreqOffset ω_rep
  set c0 : ℂ := B0 μ
  set cm : ℂ := BMinus (μ - P.modeOffset)
  set cp : ℂ := BPlus (μ + P.modeOffset)
  have hTpos : 0 < Tbeat := div_pos Real.two_pi_pos (abs_pos.mpr hδ)
  have hTne : Tbeat ≠ 0 := hTpos.ne'
  have hexpand : ∀ t : ℝ,
      (((‖c0 + cm * phaseFactor (δ * t) + cp * star (phaseFactor (δ * t))‖ ^ 2 : ℝ) : ℂ)) =
      (((‖c0‖ ^ 2 + ‖cm‖ ^ 2 + ‖cp‖ ^ 2 : ℝ) : ℂ)) +
      (cm * star c0 + c0 * star cp) * phaseFactor (δ * t) +
      (c0 * star cm + cp * star c0) * star (phaseFactor (δ * t)) +
      (cm * star cp) * phaseFactor ((2 * δ) * t) +
      (cp * star cm) * star (phaseFactor ((2 * δ) * t)) := by
    intro t
    set e : ℂ := phaseFactor (δ * t)
    have he1 : e * star e = 1 := phaseFactor_mul_star_self (δ * t)
    have he2 : e * e = phaseFactor ((2 * δ) * t) := by
      rw [← phaseFactor_add]
      congr 1
      ring
    have he2' : star e * star e = star (phaseFactor ((2 * δ) * t)) := by
      rw [← star_mul, he2]
    have hnorm : ∀ w : ℂ, w * star w = ((‖w‖ : ℂ) ^ 2) := fun w ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hstar : star (c0 + cm * e + cp * star e) = star c0 + star e * star cm + e * star cp := by
      rw [star_add, star_add, star_mul, star_mul, star_star]
    push_cast
    rw [← hnorm, hstar, ← he2', ← he2, ← hnorm c0, ← hnorm cm, ← hnorm cp]
    linear_combination (cm * star cm + cp * star cp) * he1
  have hcont_pf : ∀ r : ℝ, IntervalIntegrable (fun t : ℝ ↦ phaseFactor (r * t)) volume 0 Tbeat :=
    fun r ↦ (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_phaseFactor r t).continuousAt).intervalIntegrable 0 Tbeat
  have hcont_spf : ∀ r : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ star (phaseFactor (r * t))) volume 0 Tbeat := by
    intro r
    have heq : (fun t : ℝ ↦ star (phaseFactor (r * t))) = (fun t : ℝ ↦ phaseFactor ((-r) * t)) := by
      ext t
      rw [neg_mul, phaseFactor_neg]
    rw [heq]
    exact hcont_pf (-r)
  have h1 : (∫ t in (0 : ℝ)..Tbeat, phaseFactor (δ * t)) = 0 := by
    have hp := phaseFactor_beatPeriod_one hδ 1
    simp only [Int.cast_one, one_mul] at hp
    exact integral_phaseFactor_mul_zero hδ hp
  have h2 : (∫ t in (0 : ℝ)..Tbeat, star (phaseFactor (δ * t))) = 0 := by
    have hp := phaseFactor_beatPeriod_one hδ 1
    simp only [Int.cast_one, one_mul] at hp
    exact integral_star_phaseFactor_mul_zero hδ hp
  have h3 : (∫ t in (0 : ℝ)..Tbeat, phaseFactor ((2 * δ) * t)) = 0 := by
    have hp := phaseFactor_beatPeriod_one hδ 2
    simp only [Int.cast_ofNat] at hp
    exact integral_phaseFactor_mul_zero (mul_ne_zero two_ne_zero hδ) hp
  have h4 : (∫ t in (0 : ℝ)..Tbeat, star (phaseFactor ((2 * δ) * t))) = 0 := by
    have hp := phaseFactor_beatPeriod_one hδ 2
    simp only [Int.cast_ofNat] at hp
    exact integral_star_phaseFactor_mul_zero (mul_ne_zero two_ne_zero hδ) hp
  have hint_c :
      (∫ t in (0 : ℝ)..Tbeat,
        (((‖c0 + cm * phaseFactor (δ * t) + cp * star (phaseFactor (δ * t))‖ ^ 2 : ℝ) : ℂ))) =
      ((Tbeat : ℂ) * (((‖c0‖ ^ 2 + ‖cm‖ ^ 2 + ‖cp‖ ^ 2 : ℝ) : ℂ))) := by
    simp_rw [hexpand]
    have i0 : IntervalIntegrable
        (fun _ : ℝ ↦ (((‖c0‖ ^ 2 + ‖cm‖ ^ 2 + ‖cp‖ ^ 2 : ℝ) : ℂ))) volume 0 Tbeat :=
      intervalIntegrable_const
    have i1 := (hcont_pf δ).const_mul (cm * star c0 + c0 * star cp)
    have i2 := (hcont_spf δ).const_mul (c0 * star cm + cp * star c0)
    have i3 := (hcont_pf (2 * δ)).const_mul (cm * star cp)
    have i4 := (hcont_spf (2 * δ)).const_mul (cp * star cm)
    rw [integral_add (((i0.add i1).add i2).add i3) i4,
      integral_add ((i0.add i1).add i2) i3,
      integral_add (i0.add i1) i2,
      integral_add i0 i1,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h1, h2, h3, h4]
    simp only [sub_zero, Complex.real_smul, mul_zero, add_zero]
  have hint_r :
      (∫ t in (0 : ℝ)..Tbeat,
        ‖c0 + cm * phaseFactor (δ * t) + cp * star (phaseFactor (δ * t))‖ ^ 2) =
      Tbeat * (‖c0‖ ^ 2 + ‖cm‖ ^ 2 + ‖cp‖ ^ 2) := by
    rw [intervalIntegral.integral_ofReal] at hint_c
    exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_mul] using hint_c)
  rw [hint_r, inv_mul_cancel_left₀ hTne]

end Papers.arxiv_2409_03880
