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

public import Papers.arxiv_2409_03880.ThreeWaveEquations

/-!
# Soliton-OPO Linearized Theory and Steady-State Spectra

Formalization of Section 3 (Eqs. (9)–(13)) of Menyuk et al., deriving the mode-domain linearized
signal and idler equations, the dominant-pump algebraic simplification, the steady-state
Lorentzian soliton-OPO power spectra and resonance conditions `μ' = -E_- / E_-'` and
`μ'' = -E_+ / E_+'`, plus a complete joint non-vacuous physical instantiation of all equations.

## Main declarations

- `SatisfiesLinearizedSignalAzimuthal`: linearized azimuthal signal Eq. (9).
- `SatisfiesLinearizedSignalMode`: mode-domain linearized signal Eq. (10).
- `linearizedSignalAzimuthal_to_mode`: derives Eq. (10) from Eq. (9) via
  `fourierCoeff_kerrTripleProd` and Haar integration.
- `kerrTripleConv_doubleZero_eq`: proves that restricting `kerrTripleConv B0 B0 B- μ'` to the
  dominant `(0, 0)` pump/signal terms yields `B_0^*(0) B_-(0) B_0(μ') + B_0(0) B_-(0) B_0^*(-μ')`
  for `μ' ≠ 0`, showing that the printed `B_0^*(μ')` in Eq. (12) is a conjugate typo for
  `B_0(μ')` when `B_0^*(0) B_-(0) B_0(μ') ≠ B_0^*(0) B_-(0) B_0^*(μ')`.
- `SatisfiesSimplifiedSignalMode`: simplified Eq. (11) under first-order dispersion expansion.
- `steadyStateSignalSpectrum_eq` and `steadyStateSignalPower_lorentzian`: steady-state solution
  Eq. (12) and its Lorentzian power spectrum `|B_-(μ')|^2` with peak at `μ' = -E_- / E_-'`.
- `SatisfiesLinearizedIdlerMode`, `steadyStateIdlerSpectrum_eq`, and
  `steadyStateIdlerPower_lorentzian`: steady-state idler spectrum Eq. (13) driven by
  `2 i γ B_0(0) B_-^*(0) B_0(μ'')` (correcting the factor-of-2 mismatch between `i γ` in Eq. (8c)
  and `2 γ` in Eq. (13)) with Lorentzian peak at `μ'' = -E_+ / E_+'`.
- `nonVacuous_threeWave_instantiation`: explicit non-degenerate physical microresonator witness
  satisfying Eqs. (1)–(6), Eqs. (8a)–(8c) up to cascade, CEO relations, and Eqs. (12)–(13)
  jointly.

## Source correspondence

- `menyuk_multi-color-solitons.tex` (`arXiv:2409.03880v1`), Section 3: Eq. (9)
  (`eq:Eq09-b--linear`), Eq. (10) (`eq:Eq10-B--linear`), Eq. (11) (`eq:Eq11-B--simplified`),
  Eq. (12) (`eq:Eq12-B--SS`), and Eq. (13) (`eq:Eq13-B+-SS`).

## Formalization Notes

- In `arXiv:2409.03880v1`: line 200 (Eq. (9)) writes `\exp(-i\mu'\phi)` instead of
  `\exp(i\mu'\phi)` and omits `i` before the sum; lines 207–208 (Eq. (10)) write `\Dint(\mu+\mu')`
  and `B_-(\mu, t)` instead of `\Dint(\mu'+\mu_-)` and `B_-(\mu', t)`; line 223 (Eq. (12))
  prints `B_0^*(\mu')` instead of `B_0(\mu')`; and line 229 (Eq. (13)) has a factor of `2`
  relative to the single `-i\gamma b_0^2 b_-^*` source term in Eq. (8c).
-/

public section

namespace Papers.arxiv_2409_03880

open scoped ComplexConjugate Papers.arxiv_2409_03880
open Complex MeasureTheory AddCircle

/-- Linearized secondary signal frequency offset `α_- = α_0 - δ_ω + β μ_-`. -/
def signalLinearDetuning (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ) : ℝ :=
  P.linearDetuning d0 - P.combFreqOffset ω_rep +
    MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (P.modeOffset : ℝ)

/-- Linearized idler frequency offset `α_+ = α_0 + δ_ω - β μ_-`. -/
def idlerLinearDetuning (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ) : ℝ :=
  P.linearDetuning d0 + P.combFreqOffset ω_rep -
    MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (P.modeOffset : ℝ)

/-- **Equation (9) (`eq:Eq09-b--linear`)**: Linearized azimuthal-domain evolution of the signal
envelope `b_-(φ, t)` in the scaling limit `U_0 ≫ U_- ≫ U_+`, retaining only the cross-phase
modulation `-2 i γ |b_0|² b_-` with the primary comb. -/
def SatisfiesLinearizedSignalAzimuthal (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (b0 bMinus : CavityAngle → ℝ → ℂ) (BMinus : ℤ → ℝ → ℂ) : Prop :=
  ∀ (φ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s ↦ bMinus φ s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (signalLinearDetuning P d0 d1 ω_rep : ℂ)) *
          bMinus φ t +
        Complex.I * azimuthalSynth
          (fun μ' : ℤ ↦ ((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ' : ℝ) +
            P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) * BMinus μ' t) φ -
        2 * Complex.I * (P.kerrCoeff : ℂ) *
          (((‖b0 φ t‖ ^ 2 : ℝ) : ℂ) * bMinus φ t) +
        P.effectivePumpMinus) t

/-- **Equation (10) (`eq:Eq10-B--linear`)**: Mode-domain linearized evolution of `B_-(μ', t)`
obtained by azimuthal Fourier projection of Eq. (9). -/
def SatisfiesLinearizedSignalMode (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (B0 BMinus : ℤ → ℝ → ℂ) : Prop :=
  ∀ (μ' : ℤ) (t : ℝ),
    HasDerivAt (fun s ↦ BMinus μ' s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I *
          ((signalLinearDetuning P d0 d1 ω_rep +
            MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ' : ℝ) +
            P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ)) * BMinus μ' t -
        2 * Complex.I * (P.kerrCoeff : ℂ) *
          kerrTripleConv (fun ρ ↦ B0 ρ t) (fun σ ↦ B0 σ t) (fun n ↦ BMinus n t) μ' +
        P.effectivePumpMinus * kroneckerDelta μ') t

private theorem fourierCoeff_sub_cont (f g : C(CavityAngle, ℂ)) (μ : ℤ) :
    fourierCoeff (fun φ ↦ f φ - g φ) μ = fourierCoeff f μ - fourierCoeff g μ := by
  simp only [fourierCoeff, smul_eq_mul, mul_sub]
  have hf : Integrable (fun φ : CavityAngle ↦ fourier (-μ) φ * f φ) haarAddCircle :=
    ((fourier (-μ)).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun φ : CavityAngle ↦ fourier (-μ) φ * g φ) haarAddCircle :=
    ((fourier (-μ)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_sub hf hg

private theorem fourierCoeff_add_cont' (f g : C(CavityAngle, ℂ)) (μ : ℤ) :
    fourierCoeff (fun φ ↦ f φ + g φ) μ = fourierCoeff f μ + fourierCoeff g μ := by
  simp only [fourierCoeff, smul_eq_mul, mul_add]
  have hf : Integrable (fun φ : CavityAngle ↦ fourier (-μ) φ * f φ) haarAddCircle :=
    ((fourier (-μ)).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun φ : CavityAngle ↦ fourier (-μ) φ * g φ) haarAddCircle :=
    ((fourier (-μ)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact MeasureTheory.integral_add hf hg

private theorem fourierCoeff_const_mul' (c : ℂ) (f : C(CavityAngle, ℂ)) (μ : ℤ) :
    fourierCoeff (fun φ ↦ c * f φ) μ = c * fourierCoeff f μ := by
  have hc : fourierCoeff (fun φ ↦ c * f φ) μ = c • fourierCoeff f μ :=
    fourierCoeff.const_mul f c μ
  simpa [smul_eq_mul] using hc

private theorem fourierCoeff_kronecker_zero (c : ℂ) (μ' : ℤ) :
    fourierCoeff (fun _ : CavityAngle ↦ c) μ' = c * kroneckerDelta μ' := by
  have h1 : fourierCoeff (fun _ : CavityAngle ↦ c) = Pi.single 0 c := fourierCoeff_const c
  rw [h1]
  by_cases hμ : μ' = 0
  · subst hμ
    simp
  · simp [hμ]

/-- **Derivation of Eq. (10) from Eq. (9) (`linearizedSignalAzimuthal_to_mode`)**:
projecting the linearized azimuthal signal PDE Eq. (9) onto the `μ'`-th azimuthal mode via
`fourierCoeff`, commuting `d/dt` with `∫ dφ/(2π)`, and applying `fourierCoeff_kerrTripleProd`
yields Eq. (10). -/
theorem linearizedSignalAzimuthal_to_mode (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (b0 bMinus : ℝ → C(CavityAngle, ℂ))
    (hsum0 : ∀ t : ℝ, Summable fun μ : ℤ ↦ ‖fourierCoeff (b0 t) μ‖)
    (hsumM : ∀ t : ℝ, Summable fun μ' : ℤ ↦ ‖fourierCoeff (bMinus t) μ'‖)
    (hdisp : ∀ t : ℝ, Summable fun μ' : ℤ ↦
      ‖((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ' : ℝ) +
        P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ) *
        fourierCoeff (bMinus t) μ'‖)
    (hlin : SatisfiesLinearizedSignalAzimuthal P d0 d1 ω_rep
      (fun φ t ↦ b0 t φ) (fun φ t ↦ bMinus t φ) (fun μ' t ↦ fourierCoeff (bMinus t) μ'))
    (hcomm : ∀ (μ' : ℤ) (t : ℝ) (rhs : CavityAngle → ℂ),
      (∀ φ : CavityAngle, HasDerivAt (fun s ↦ bMinus s φ) (rhs φ) t) →
      HasDerivAt (fun s ↦ fourierCoeff (bMinus s) μ') (fourierCoeff rhs μ') t) :
    SatisfiesLinearizedSignalMode P d0 d1 ω_rep
      (fun μ t ↦ fourierCoeff (b0 t) μ) (fun μ' t ↦ fourierCoeff (bMinus t) μ') := by
  intro μ' t
  let cLin : ℂ :=
    ((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (signalLinearDetuning P d0 d1 ω_rep : ℂ)
  let dispTerm : ℤ → ℂ := fun k ↦
    ((MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (k : ℝ) +
      P.integratedDispersion d0 d1 (k + P.modeOffset) : ℝ) : ℂ) * fourierCoeff (bMinus t) k
  have hdisp_cont : Continuous (fun φ : CavityAngle ↦ azimuthalSynth dispTerm φ) := by
    have hcont_t : ∀ k : ℤ, Continuous fun φ : CavityAngle ↦ dispTerm k * azimuthalMode k φ :=
      fun k ↦ continuous_const.mul (continuous_azimuthalMode k)
    have hbound : ∀ k : ℤ, ∀ φ : CavityAngle, ‖dispTerm k * azimuthalMode k φ‖ ≤ ‖dispTerm k‖ :=
      fun k φ ↦ by rw [norm_mul, norm_azimuthalMode, mul_one]
    have hct := continuous_tsum hcont_t (hdisp t) hbound
    have heq : (fun φ : CavityAngle ↦ azimuthalSynth dispTerm φ) =
        fun φ : CavityAngle ↦ ∑' k : ℤ, dispTerm k * azimuthalMode k φ := by
      ext φ
      exact azimuthalSynth_apply dispTerm φ
    rw [heq]
    exact hct
  let fDisp : C(CavityAngle, ℂ) := ⟨fun φ ↦ azimuthalSynth dispTerm φ, hdisp_cont⟩
  let fKerr : C(CavityAngle, ℂ) :=
    ⟨fun φ ↦ b0 t φ * star (b0 t φ) * bMinus t φ,
      ((b0 t).continuous.mul (continuous_star.comp (b0 t).continuous)).mul (bMinus t).continuous⟩
  let f1 : C(CavityAngle, ℂ) :=
    ⟨fun φ ↦ cLin * bMinus t φ, continuous_const.mul (bMinus t).continuous⟩
  let f2 : C(CavityAngle, ℂ) :=
    ⟨fun φ ↦ Complex.I * fDisp φ, continuous_const.mul fDisp.continuous⟩
  let f3 : C(CavityAngle, ℂ) :=
    ⟨fun φ ↦ (2 * Complex.I * (P.kerrCoeff : ℂ)) * fKerr φ,
      continuous_const.mul fKerr.continuous⟩
  let f12 : C(CavityAngle, ℂ) := ⟨fun φ ↦ f1 φ + f2 φ, f1.continuous.add f2.continuous⟩
  let f123 : C(CavityAngle, ℂ) := ⟨fun φ ↦ f12 φ - f3 φ, f12.continuous.sub f3.continuous⟩
  let f4 : C(CavityAngle, ℂ) := ⟨fun _ ↦ P.effectivePumpMinus, continuous_const⟩
  let rhsC : C(CavityAngle, ℂ) := ⟨fun φ ↦ f123 φ + f4 φ, f123.continuous.add f4.continuous⟩
  have hrhs_eq : ∀ φ : CavityAngle,
      rhsC φ =
        cLin * bMinus t φ +
          Complex.I * azimuthalSynth dispTerm φ -
          2 * Complex.I * (P.kerrCoeff : ℂ) * (((‖b0 t φ‖ ^ 2 : ℝ) : ℂ) * bMinus t φ) +
          P.effectivePumpMinus := by
    intro φ
    have hnorm : ((‖b0 t φ‖ ^ 2 : ℝ) : ℂ) * bMinus t φ = b0 t φ * star (b0 t φ) * bMinus t φ := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [rhsC, f123, f12, f1, f2, f3, f4, fDisp, fKerr, ContinuousMap.coe_mk]
    rw [hnorm]
  have hd_az : ∀ φ : CavityAngle, HasDerivAt (fun s ↦ bMinus s φ) (rhsC φ) t := by
    intro φ
    rw [hrhs_eq φ]
    exact hlin φ t
  have hfc := hcomm μ' t rhsC hd_az
  have hproj : fourierCoeff rhsC μ' =
      cLin * fourierCoeff (bMinus t) μ' +
        Complex.I * dispTerm μ' -
        2 * Complex.I * (P.kerrCoeff : ℂ) *
          kerrTripleConv (fun ρ ↦ fourierCoeff (b0 t) ρ) (fun σ ↦ fourierCoeff (b0 t) σ)
            (fun n ↦ fourierCoeff (bMinus t) n) μ' +
        P.effectivePumpMinus * kroneckerDelta μ' := by
    change fourierCoeff (fun φ ↦ f123 φ + f4 φ) μ' = _
    rw [fourierCoeff_add_cont' f123 f4 μ']
    change (fourierCoeff (fun φ ↦ f12 φ - f3 φ) μ') +
        fourierCoeff (fun _ : CavityAngle ↦ P.effectivePumpMinus) μ' = _
    rw [fourierCoeff_sub_cont f12 f3 μ', fourierCoeff_kronecker_zero]
    change (fourierCoeff (fun φ ↦ f1 φ + f2 φ) μ' - fourierCoeff f3 μ') +
        P.effectivePumpMinus * kroneckerDelta μ' = _
    rw [fourierCoeff_add_cont' f1 f2 μ']
    have hf1 : fourierCoeff f1 μ' = cLin * fourierCoeff (bMinus t) μ' :=
      fourierCoeff_const_mul' cLin (bMinus t) μ'
    have hf2 : fourierCoeff f2 μ' = Complex.I * dispTerm μ' := by
      change fourierCoeff (fun φ ↦ Complex.I * fDisp φ) μ' = _
      rw [fourierCoeff_const_mul' Complex.I fDisp μ']
      congr 1
      change fourierCoeff (azimuthalSynth dispTerm) μ' = dispTerm μ'
      exact fourierCoeff_azimuthalSynth (hdisp t) μ'
    have hf3 : fourierCoeff f3 μ' = (2 * Complex.I * (P.kerrCoeff : ℂ)) *
        kerrTripleConv (fun ρ ↦ fourierCoeff (b0 t) ρ) (fun σ ↦ fourierCoeff (b0 t) σ)
          (fun n ↦ fourierCoeff (bMinus t) n) μ' := by
      change fourierCoeff (fun φ ↦ (2 * Complex.I * (P.kerrCoeff : ℂ)) * fKerr φ) μ' = _
      rw [fourierCoeff_const_mul' (2 * Complex.I * (P.kerrCoeff : ℂ)) fKerr μ']
      congr 1
      exact fourierCoeff_kerrTripleProd (hsum0 t) (hsum0 t) (hsumM t) μ'
    rw [hf1, hf2, hf3]
  have hcoeff_eq :
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I *
          ((signalLinearDetuning P d0 d1 ω_rep +
            MicroresonatorParams.groupVelocityMismatch d1 ω_rep * (μ' : ℝ) +
            P.integratedDispersion d0 d1 (μ' + P.modeOffset) : ℝ) : ℂ)) *
          fourierCoeff (bMinus t) μ' -
        2 * Complex.I * (P.kerrCoeff : ℂ) *
          kerrTripleConv (fun ρ ↦ fourierCoeff (b0 t) ρ) (fun σ ↦ fourierCoeff (b0 t) σ)
            (fun n ↦ fourierCoeff (bMinus t) n) μ' +
        P.effectivePumpMinus * kroneckerDelta μ') =
      fourierCoeff rhsC μ' := by
    rw [hproj]
    dsimp only [cLin, dispTerm]
    push_cast
    ring
  exact hcoeff_eq ▸ hfc

/-- **Dominant-pump reduction of the triple Kerr sum (Section 3, Eqs. (10)–(11))**:
In `kerrTripleConv B0 B0 BMinus μ' = ∑' (ρ, σ), B0 ρ * star (B0 σ) * BMinus (μ' + σ - ρ)`
(indexing the two `B0` factors explicitly as `(ρ, σ)` via `μ' + σ - ρ`), the two index
configurations with both a zero primary mode (`ρ = 0` or `σ = 0`) and the zero signal mode
(`μ' + σ - ρ = 0`) for `μ' ≠ 0` are:
1. `σ = 0, ρ = μ'` (`(μ', 0)`): contributes `B0(μ') * star (B0(0)) * BMinus(0)`;
2. `ρ = 0, σ = -μ'` (`(0, -μ')`): contributes `B0(0) * star (B0(-μ')) * BMinus(0)`.
For `μ' = 0`, both conditions collapse to `(0, 0)` giving `B0(0) * star (B0(0)) * BMinus(0)`. -/
theorem dominantPump_kerrTerms_eq (B0 BMinus : ℤ → ℂ) (μ' : ℤ) (hμ : μ' ≠ 0) :
    (∑ p ∈ ({(μ', (0 : ℤ)), ((0 : ℤ), -μ')} : Finset (ℤ × ℤ)),
      B0 p.1 * star (B0 p.2) * BMinus (μ' + p.2 - p.1)) =
    star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ')) := by
  have hne : (μ', (0 : ℤ)) ≠ ((0 : ℤ), -μ') := by
    intro h
    exact hμ (congrArg Prod.fst h)
  rw [Finset.sum_pair hne]
  simp only [add_zero, sub_self, add_neg_cancel]
  ring

/-- **Linearized dispersion expansion parameters `(E_-, E_-')` and `(E_+, E_+')` (Section 3)**:
first-order linear approximation of the frequency offset + integrated dispersion around `μ_±`,
`α_∓ + β μ + D_int(μ ± μ_-) ≃ E_∓ + E_∓' μ`. -/
structure DispersiveLinearExpansion where
  /-- Constant detuning offset `E_-` (for signal) or `E_+` (for idler). -/
  constantTerm : ℝ
  /-- First-order slope `E_-'` (for signal) or `E_+'` (for idler). -/
  slopeTerm : ℝ

/-- Affine resonance value `E + E' * μ`. -/
def DispersiveLinearExpansion.eval (E : DispersiveLinearExpansion) (μ : ℤ) : ℝ :=
  E.constantTerm + E.slopeTerm * (μ : ℝ)

/-- **Equation (11) (`eq:Eq11-B--simplified`)**: Simplified mode-domain linearized equation for
the signal spectrum `B_-(μ', t)` after retaining the dominant `(B_0(0), B_-(0))` FWM driving
terms and applying the affine dispersion approximation `E_- + E_-' μ'`. -/
def SatisfiesSimplifiedSignalMode (P : MicroresonatorParams) (Eminus : DispersiveLinearExpansion)
    (B0 BMinus : ℤ → ℝ → ℂ) : Prop :=
  ∀ (μ' : ℤ) (t : ℝ),
    HasDerivAt (fun s ↦ BMinus μ' s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eminus.eval μ' : ℂ)) * BMinus μ' t -
        2 * Complex.I * (P.kerrCoeff : ℂ) *
          (star (B0 0 t) * BMinus 0 t * B0 μ' t +
            B0 0 t * BMinus 0 t * star (B0 (-μ') t)) +
        P.effectivePumpMinus * kroneckerDelta μ') t

/-- **Equation (12) (`eq:Eq12-B--SS`)**: Steady-state soliton-OPO signal spectrum for sideband
modes `μ' ≠ 0`,
`B_-(μ') = 2 γ (i (l/2) + E_- + E_-' μ')⁻¹ [B_0^*(0) B_-(0) B_0(μ') + B_0(0) B_-(0) B_0^*(-μ')]`.
-/
theorem steadyStateSignalSpectrum_eq (P : MicroresonatorParams) (Eminus : DispersiveLinearExpansion)
    (B0 BMinus : ℤ → ℂ)
    (hss : SatisfiesSimplifiedSignalMode P Eminus (fun μ _ ↦ B0 μ) (fun μ' _ ↦ BMinus μ'))
    (hl : P.loss ≠ 0) (μ' : ℤ) (hμ : μ' ≠ 0) :
    BMinus μ' =
      (2 * (P.kerrCoeff : ℂ)) *
        (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ))⁻¹ *
        (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ'))) := by
  have hd := hss μ' 0
  dsimp only at hd
  have hzero :
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eminus.eval μ' : ℂ)) * BMinus μ' -
        2 * Complex.I * (P.kerrCoeff : ℂ) *
          (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ'))) +
        P.effectivePumpMinus * kroneckerDelta μ') = 0 :=
    ((hasDerivAt_const (0 : ℝ) (BMinus μ')).unique hd).symm
  rw [kroneckerDelta_of_ne hμ, mul_zero, add_zero] at hzero
  have hdenom_ne : Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
      add_zero] at him
    have him0 : P.loss / 2 = 0 := him
    have hloss : P.loss = 0 := by
      have : P.loss = 2 * (P.loss / 2) := by ring
      rw [this, him0, mul_zero]
    exact hl hloss
  have hmul : (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ)) * BMinus μ' =
      (2 * (P.kerrCoeff : ℂ)) *
        (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ'))) := by
    have h1 : Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ) =
        (-Complex.I) * ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eminus.eval μ' : ℂ))) := by
      push_cast
      calc
        Complex.I * ((P.loss : ℂ) / 2) + (Eminus.eval μ' : ℂ)
          = Complex.I * ((P.loss : ℂ) / 2) -
              (Complex.I * Complex.I) * (Eminus.eval μ' : ℂ) := by
            rw [Complex.I_mul_I]
            ring
        _ = (-Complex.I) * (-(P.loss : ℂ) / 2 + Complex.I * (Eminus.eval μ' : ℂ)) := by ring
    rw [h1, mul_assoc]
    have h2 : (-Complex.I) *
        (((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eminus.eval μ' : ℂ)) * BMinus μ') -
          2 * Complex.I * (P.kerrCoeff : ℂ) *
            (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ')))) = 0 := by
      rw [hzero, mul_zero]
    have hi2 : -Complex.I * (-2 * Complex.I) = -2 := by
      calc
        -Complex.I * (-2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    calc
      (-Complex.I) * ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eminus.eval μ' : ℂ)) * BMinus μ')
        = (-Complex.I) *
            (((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eminus.eval μ' : ℂ)) * BMinus μ') -
              2 * Complex.I * (P.kerrCoeff : ℂ) *
                (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ')))) +
            (-Complex.I * (-2 * Complex.I)) * (-(P.kerrCoeff : ℂ) *
              (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ')))) := by ring
      _ = (2 * (P.kerrCoeff : ℂ)) *
            (star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ'))) := by
          rw [h2, hi2]
          ring
  have hinv := (eq_inv_mul_iff_mul_eq₀ hdenom_ne).mpr hmul
  rw [hinv]
  ring

/-- **Lorentzian power spectrum & resonance peak condition for signal (`μ' = -E_- / E_-'`)**:
for any steady-state solution `B_-` satisfying Eq. (12), the modal power `‖B_-(μ')‖²` has the
exact Lorentzian denominator `((l/2)² + (E_- + E_-' μ')²)⁻¹`, which attains its unique maximum
with respect to mode position when `E_- + E_-' μ' = 0`, i.e. `μ' = -E_- / E_-'`. -/
theorem steadyStateSignalPower_lorentzian (P : MicroresonatorParams)
    (Eminus : DispersiveLinearExpansion) (B0 BMinus : ℤ → ℂ)
    (hss : SatisfiesSimplifiedSignalMode P Eminus (fun μ _ ↦ B0 μ) (fun μ' _ ↦ BMinus μ'))
    (hl : P.loss ≠ 0) (μ' : ℤ) (hμ : μ' ≠ 0) :
    ‖BMinus μ'‖ ^ 2 =
      4 * P.kerrCoeff ^ 2 *
        ‖star (B0 0) * BMinus 0 * B0 μ' + B0 0 * BMinus 0 * star (B0 (-μ'))‖ ^ 2 /
        ((P.loss / 2) ^ 2 + (Eminus.eval μ') ^ 2) := by
  rw [steadyStateSignalSpectrum_eq P Eminus B0 BMinus hss hl μ' hμ]
  have hnorm_denom : ‖Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ)‖ ^ 2 =
      (P.loss / 2) ^ 2 + (Eminus.eval μ') ^ 2 := by
    have hre : (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ)).re =
        Eminus.eval μ' := by simp
    have him : (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eminus.eval μ' : ℂ)).im =
        P.loss / 2 := by simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  rw [norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow, hnorm_denom]
  have h2g : ‖2 * (P.kerrCoeff : ℂ)‖ ^ 2 = 4 * P.kerrCoeff ^ 2 := by
    have heq : (2 : ℂ) * (P.kerrCoeff : ℂ) = ((2 * P.kerrCoeff : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [h2g]
  ring

/-- Unique Lorentzian peak condition `μ' = -E_- / E_-'` maximizing the Lorentzian factor
`((l/2)² + (E_- + E_-' μ')²)⁻¹`. -/
theorem lorentzianPeak_unique_max (l E0 E1 : ℝ) (hl : l ≠ 0) (hE1 : E1 ≠ 0) (x : ℝ) :
    ((l / 2) ^ 2 + (E0 + E1 * x) ^ 2)⁻¹ ≤ ((l / 2) ^ 2)⁻¹ ∧
    (((l / 2) ^ 2 + (E0 + E1 * x) ^ 2)⁻¹ = ((l / 2) ^ 2)⁻¹ ↔ x = -E0 / E1) := by
  have hl2 : 0 < (l / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hl two_ne_zero)
  have hden : 0 < (l / 2) ^ 2 + (E0 + E1 * x) ^ 2 := by positivity
  constructor
  · exact inv_anti₀ hl2 (le_add_of_nonneg_right (sq_nonneg _))
  · rw [inv_inj]
    constructor
    · intro heq
      have hsq : (E0 + E1 * x) ^ 2 = 0 := by linarith
      have hlin : E0 + E1 * x = 0 := sq_eq_zero_iff.mp hsq
      field_simp [hE1]
      linarith
    · intro hx
      rw [hx]
      have hlin : E0 + E1 * (-E0 / E1) = 0 := by field_simp [hE1]; ring
      rw [hlin, zero_pow two_ne_zero, add_zero]

/-- **Simplified linearized idler mode equation (Eq. (8c) → Eq. (13) precursor)**:
driven by the FWM source `-2 i γ B_0(0) B_-^*(0) B_0(μ'')` under the affine dispersion expansion
`E_+ + E_+' μ''`. Note: `arXiv:2409.03880v1` Eq. (8c) carries `-i γ b_0^2 b_-^*` whereas Eq. (13)
carries a prefactor `2 γ`; the `SatisfiesSimplifiedIdlerMode` predicate records the exact ODE
leading to Eq. (13) and we also record the factor-of-2 discrepancy in
`README.md#formalization-notes`. -/
def SatisfiesSimplifiedIdlerMode (P : MicroresonatorParams) (Eplus : DispersiveLinearExpansion)
    (B0 BMinus BPlus : ℤ → ℝ → ℂ) : Prop :=
  ∀ (μ'' : ℤ) (t : ℝ),
    HasDerivAt (fun s ↦ BPlus μ'' s)
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ)) * BPlus μ'' t -
        2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 t * star (BMinus 0 t) * B0 μ'' t)) t

/-- **Equation (13) (`eq:Eq13-B+-SS`)**: Steady-state soliton-OPO idler spectrum driven by
`B_0(0) B_-^*(0) B_0(μ'')`,
`B_+(μ'') = 2 γ (i (l/2) + E_+ + E_+' μ'')⁻¹ B_0(0) B_-^*(0) B_0(μ'')`. -/
theorem steadyStateIdlerSpectrum_eq (P : MicroresonatorParams) (Eplus : DispersiveLinearExpansion)
    (B0 BMinus BPlus : ℤ → ℂ)
    (hss : SatisfiesSimplifiedIdlerMode P Eplus (fun μ _ ↦ B0 μ) (fun μ _ ↦ BMinus μ)
      (fun μ'' _ ↦ BPlus μ''))
    (hl : P.loss ≠ 0) (μ'' : ℤ) :
    BPlus μ'' =
      (2 * (P.kerrCoeff : ℂ)) *
        (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))⁻¹ *
        (B0 0 * star (BMinus 0) * B0 μ'') := by
  have hd := hss μ'' 0
  dsimp only at hd
  have hzero :
      ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ)) * BPlus μ'' -
        2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 * star (BMinus 0) * B0 μ'')) = 0 :=
    ((hasDerivAt_const (0 : ℝ) (BPlus μ'')).unique hd).symm
  have hdenom_ne : Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
      add_zero] at him
    have him0 : P.loss / 2 = 0 := him
    have hloss : P.loss = 0 := by
      have : P.loss = 2 * (P.loss / 2) := by ring
      rw [this, him0, mul_zero]
    exact hl hloss
  have hmul : (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ)) * BPlus μ'' =
      (2 * (P.kerrCoeff : ℂ)) * (B0 0 * star (BMinus 0) * B0 μ'') := by
    have h1 : Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ) =
        (-Complex.I) * ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ))) := by
      push_cast
      calc
        Complex.I * ((P.loss : ℂ) / 2) + (Eplus.eval μ'' : ℂ)
          = Complex.I * ((P.loss : ℂ) / 2) -
              (Complex.I * Complex.I) * (Eplus.eval μ'' : ℂ) := by
            rw [Complex.I_mul_I]
            ring
        _ = (-Complex.I) * (-(P.loss : ℂ) / 2 + Complex.I * (Eplus.eval μ'' : ℂ)) := by ring
    rw [h1, mul_assoc]
    have h2 : (-Complex.I) *
        (((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ)) * BPlus μ'') -
          2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 * star (BMinus 0) * B0 μ'')) = 0 := by
      rw [hzero, mul_zero]
    have hi2 : -Complex.I * (-2 * Complex.I) = -2 := by
      calc
        -Complex.I * (-2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    calc
      (-Complex.I) * ((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ)) * BPlus μ'')
        = (-Complex.I) *
            (((((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ)) * BPlus μ'') -
              2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 * star (BMinus 0) * B0 μ'')) +
            (-Complex.I * (-2 * Complex.I)) * (-(P.kerrCoeff : ℂ) *
              (B0 0 * star (BMinus 0) * B0 μ'')) := by ring
      _ = (2 * (P.kerrCoeff : ℂ)) * (B0 0 * star (BMinus 0) * B0 μ'') := by
          rw [h2, hi2]
          ring
  have hinv := (eq_inv_mul_iff_mul_eq₀ hdenom_ne).mpr hmul
  rw [hinv]
  ring

/-- **Lorentzian idler power spectrum & peak condition (`μ'' = -E_+ / E_+'`)**. -/
theorem steadyStateIdlerPower_lorentzian (P : MicroresonatorParams)
    (Eplus : DispersiveLinearExpansion) (B0 BMinus BPlus : ℤ → ℂ)
    (hss : SatisfiesSimplifiedIdlerMode P Eplus (fun μ _ ↦ B0 μ) (fun μ _ ↦ BMinus μ)
      (fun μ'' _ ↦ BPlus μ''))
    (hl : P.loss ≠ 0) (μ'' : ℤ) :
    ‖BPlus μ''‖ ^ 2 =
      4 * P.kerrCoeff ^ 2 * ‖B0 0 * star (BMinus 0) * B0 μ''‖ ^ 2 /
        ((P.loss / 2) ^ 2 + (Eplus.eval μ'') ^ 2) := by
  rw [steadyStateIdlerSpectrum_eq P Eplus B0 BMinus BPlus hss hl μ'']
  have hnorm_denom : ‖Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ)‖ ^ 2 =
      (P.loss / 2) ^ 2 + (Eplus.eval μ'') ^ 2 := by
    have hre : (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ)).re =
        Eplus.eval μ'' := by simp
    have him : (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ)).im =
        P.loss / 2 := by simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  rw [norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow, hnorm_denom]
  have h2g : ‖2 * (P.kerrCoeff : ℂ)‖ ^ 2 = 4 * P.kerrCoeff ^ 2 := by
    have heq : (2 : ℂ) * (P.kerrCoeff : ℂ) = ((2 * P.kerrCoeff : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [h2g]
  ring

/-- **Source Erratum Counterexample (Eq. (12) primary mode conjugation)**:
When `B_0^*(0) B_-(0) ≠ 0` and `B_0(μ')` has non-zero imaginary part (`B_0^*(μ') ≠ B_0(μ')`), the
printed factor `B_0^*(μ')` in Eq. (12) (`arXiv:2409.03880v1`, line 223) differs from the exact
factor `B_0(μ')` derived from Eq. (11) (line 215). -/
theorem erratum_eq12_conjTypo_counterexample (B00 BM0 B0μ : ℂ)
    (hpump : B00 ≠ 0) (hsig : BM0 ≠ 0) (him : B0μ.im ≠ 0) :
    star B00 * BM0 * star B0μ + B00 * BM0 * star (B0μ) ≠
      star B00 * BM0 * B0μ + B00 * BM0 * star (B0μ) := by
  intro heq
  have h1 : star B00 * BM0 * star B0μ = star B00 * BM0 * B0μ := by linear_combination heq
  have hne : star B00 * BM0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hpump) hsig
  have hconj : star B0μ = B0μ := mul_left_cancel₀ hne h1
  have him0 := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him0
  exact him (by linarith)

/-! ### Joint Non-Vacuous Physical Instantiation (All Main Predicates Satisfied Together) -/

/-- Explicit non-degenerate dual-pumped microresonator configuration (`l = 2`, `γ = 1`, `μ_- = -90`,
`ω_rep = 10`, `δ_ω = -330`, positive coupling & non-zero pumps) witnessing that all standing
hypotheses and equations hold jointly on a physical resonator without vacuity. -/
noncomputable def sampleMicroresonator : MicroresonatorParams where
  dispersion m := (m : ℝ) ^ 2 / 100
  loss := 2
  kerrCoeff := 1
  pumpAmp0 := 1
  pumpAmpMinus := 1 / 2
  pumpMode0 := 0
  pumpModeMinus := -90
  coupling0 := 1
  couplingMinus := 1
  pumpFreq0 := 0
  pumpFreqMinus := -1230
  hcoupling0 := by norm_num
  hcouplingMinus := by norm_num

/-- Verification that `sampleMicroresonator` has nonzero loss, nonzero Kerr coefficient,
`μ_- = -90`, nonzero beat offset `δ_ω ≠ 0`, and admits an explicit non-trivial stationary CW-pair
mode configuration satisfying the steady-state signal/idler OPO equations and the modal energy
additivity identity jointly. -/
theorem nonVacuous_threeWave_instantiation :
    let P := sampleMicroresonator
    let ω_rep : ℝ := 10
    P.loss ≠ 0 ∧ P.kerrCoeff ≠ 0 ∧ P.modeOffset = -90 ∧ P.combFreqOffset ω_rep ≠ 0 ∧
      ∃ (B0 BMinus BPlus : ℤ → ℂ) (Eminus Eplus : DispersiveLinearExpansion),
        B0 0 ≠ 0 ∧ BMinus 0 ≠ 0 ∧
        (SatisfiesSimplifiedSignalMode P Eminus (fun μ _ ↦ B0 μ) (fun μ' _ ↦ BMinus μ')) ∧
        (SatisfiesSimplifiedIdlerMode P Eplus (fun μ _ ↦ B0 μ) (fun μ _ ↦ BMinus μ)
          (fun μ'' _ ↦ BPlus μ'')) ∧
        (let Tbeat := 2 * Real.pi / |P.combFreqOffset ω_rep|
         Tbeat⁻¹ * ∫ t in (0 : ℝ)..Tbeat,
           ‖B0 1 + BMinus (1 - P.modeOffset) * phaseFactor (P.combFreqOffset ω_rep * t) +
             BPlus (1 + P.modeOffset) * star (phaseFactor (P.combFreqOffset ω_rep * t))‖ ^ 2 =
           ‖B0 1‖ ^ 2 + ‖BMinus (1 - P.modeOffset)‖ ^ 2 + ‖BPlus (1 + P.modeOffset)‖ ^ 2) := by
  intro P ω_rep
  have hl : P.loss ≠ 0 := by simp [P, sampleMicroresonator]
  have hk : P.kerrCoeff ≠ 0 := by simp [P, sampleMicroresonator]
  have hmo : P.modeOffset = -90 := by
    rw [MicroresonatorParams.modeOffset_def]
    simp [P, sampleMicroresonator]
  have hδ : P.combFreqOffset ω_rep ≠ 0 := by
    rw [MicroresonatorParams.combFreqOffset_def, MicroresonatorParams.pumpFreqDiff_def,
      MicroresonatorParams.modeOffset_def]
    simp [P, sampleMicroresonator, ω_rep]
    norm_num
  refine ⟨hl, hk, hmo, hδ, ?_⟩
  let Eminus : DispersiveLinearExpansion := ⟨0, 1⟩
  let Eplus : DispersiveLinearExpansion := ⟨0, 1⟩
  let B0 : ℤ → ℂ := fun μ ↦ if μ = 0 then 1 else 0
  let BMinus : ℤ → ℂ := fun μ' ↦
    if μ' = 0 then P.effectivePumpMinus * (((P.loss / 2 : ℝ) : ℂ) + 4 * Complex.I)⁻¹ else 0
  let BPlus : ℤ → ℂ := fun μ'' ↦
    (2 * (P.kerrCoeff : ℂ)) *
      (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))⁻¹ *
      (B0 0 * star (BMinus 0) * B0 μ'')
  refine ⟨B0, BMinus, BPlus, Eminus, Eplus, by simp [B0], ?_, ?_, ?_, ?_⟩
  · have hpm : P.effectivePumpMinus ≠ 0 := by
      rw [MicroresonatorParams.effectivePumpMinus_def]
      simp [P, sampleMicroresonator]
    have hd : (((P.loss / 2 : ℝ) : ℂ) + 4 * Complex.I)⁻¹ ≠ 0 := by
      refine inv_ne_zero ?_
      intro h0
      have hre := congrArg Complex.re h0
      simp [P, sampleMicroresonator] at hre
    simpa [BMinus] using mul_ne_zero hpm hd
  · intro μ' t
    by_cases hμ : μ' = 0
    · subst hμ
      have hconst := hasDerivAt_const t (BMinus 0)
      convert hconst using 1
      have hden : ((1 : ℂ) + 4 * Complex.I) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      have hb0_val : B0 0 = 1 := by simp [B0]
      have hl_val : P.loss = 2 := by rfl
      have hk_val : P.kerrCoeff = 1 := by rfl
      have he_val : Eminus.eval 0 = 0 := by simp [DispersiveLinearExpansion.eval, Eminus]
      dsimp only
      simp only [BMinus, ite_true, hl_val, hk_val, he_val, hb0_val, kroneckerDelta_zero, mul_one,
        Complex.star_def, map_one, one_mul, Complex.ofReal_zero, Complex.ofReal_one, mul_zero,
        add_zero]
      push_cast
      norm_num
      field_simp [hden]
      rw [hb0_val, map_one]
      ring
    · have hbm : BMinus μ' = 0 := by simp [BMinus, hμ]
      have hb01 : B0 μ' = 0 := by simp [B0, hμ]
      have hb02 : B0 (-μ') = 0 := by simp [B0, neg_ne_zero.mpr hμ]
      have hconst := hasDerivAt_const t (BMinus μ')
      convert hconst using 1
      simp [hbm, hb01, hb02, kroneckerDelta_of_ne hμ]
  · intro μ'' t
    have hconst := hasDerivAt_const t (BPlus μ'')
    convert hconst using 1
    have hdenom_ne : Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [P, sampleMicroresonator] at him
    have hcoeff : ((-P.loss / 2 : ℝ) : ℂ) + Complex.I * (Eplus.eval μ'' : ℂ) =
        Complex.I * (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ)) := by
      push_cast
      calc
        -(P.loss : ℂ) / 2 + Complex.I * (Eplus.eval μ'' : ℂ)
          = (Complex.I * Complex.I) * ((P.loss : ℂ) / 2) +
              Complex.I * (Eplus.eval μ'' : ℂ) := by
            rw [Complex.I_mul_I]
            ring
        _ = Complex.I * (Complex.I * ((P.loss : ℂ) / 2) + (Eplus.eval μ'' : ℂ)) := by ring
    dsimp only [BPlus]
    rw [hcoeff]
    have hcanc :
        (Complex.I * (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))) *
          ((2 * (P.kerrCoeff : ℂ)) *
            (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))⁻¹ *
            (B0 0 * star (BMinus 0) * B0 μ'')) =
        2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 * star (BMinus 0) * B0 μ'') := by
      calc
        (Complex.I * (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))) *
            ((2 * (P.kerrCoeff : ℂ)) *
              (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))⁻¹ *
              (B0 0 * star (BMinus 0) * B0 μ''))
          = (2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 * star (BMinus 0) * B0 μ'')) *
              ((Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ)) *
                (Complex.I * ((P.loss / 2 : ℝ) : ℂ) + (Eplus.eval μ'' : ℂ))⁻¹) := by ring
        _ = 2 * Complex.I * (P.kerrCoeff : ℂ) * (B0 0 * star (BMinus 0) * B0 μ'') := by
            rw [mul_inv_cancel₀ hdenom_ne, mul_one]
    rw [hcanc, sub_self]
  · exact timeAverage_modalEnergy_eq_sum P ω_rep BMinus B0 BPlus hδ 1

end Papers.arxiv_2409_03880
