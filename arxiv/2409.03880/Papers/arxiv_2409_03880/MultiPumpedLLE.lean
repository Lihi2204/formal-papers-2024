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

public import Papers.arxiv_2409_03880.FourierKerr
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Derivation of the Multi-Pumped Lugiato–Lefever Equation (MLLE)

Formalization of Section 2 (Eqs. (1)–(6)) of Menyuk et al., deriving the co-moving multi-pumped
Lugiato–Lefever equation (MLLE) from the mode-domain dual-pumped LLE through the azimuthal
Fourier transform, carrier-phase rotation, dispersion difference expansion, and group-velocity
frame transformation.

## Main declarations

- `MicroresonatorParams`: physical cavity dispersion, loss, Kerr nonlinearity, and dual-pump
  parameters (`D`, `l`, `γ`, `E_0`, `E_-`, `m_0`, `m_-`, `κ_0`, `κ_-`, `ω_0`, `ω_-`).
- `SatisfiesModeLLE`, `SatisfiesAzimuthalLLE`, `SatisfiesRotatingLLE`,
  `SatisfiesDispersionExpandedLLE`, `SatisfiesMLLE`: exact differential predicates for Eqs. (1),
  (2), (4), (5), and (6).
- `modeLLE_implies_azimuthalLLE`: derives Eq. (2) from Eq. (1) via Fourier synthesis and the
  triple Kerr convolution identity.
- `azimuthalLLE_iff_rotatingLLE`: equivalence between Eq. (2) and Eq. (4) in the primary-pump
  rotating frame.
- `rotatingLLE_iff_dispersionExpandedLLE`: equivalence between Eq. (4) and Eq. (5) under the
  first-order dispersion difference expansion `D(m_0 + μ) = D^{(0)} + D^{(1)} μ + D_int(μ)`.
- `dispersionExpandedLLE_iff_mlle`: equivalence between Eq. (5) and the co-moving MLLE Eq. (6)
  under `φ = θ + ω_rep t`, establishing `A(μ, t) = \bar{A}(μ, t) exp(-i μ ω_rep t)` and
  `δ_ω = Δω_- - μ_- ω_rep`.
- `erratum_eq2_pumpFreqTypo_counterexample`: explicit counterexample verifying the typographical
  frequency slip `\exp(i \omega_0 t + i m_- \theta)` in Eq. (2) of `arXiv:2409.03880v1`.

## Source correspondence

- `menyuk_multi-color-solitons.tex` (`arXiv:2409.03880v1`), Section 2: Eq. (1)
  (`eq:Eq01-LLE-mnd`), Eq. (2) (`eq:Eq02-LLE-thd`), Eq. (4) (`eq:Eq04-LLE-rpv`), Eq. (5)
  (`eq:Eq05-LLE-D-exp`), and Eq. (6) (`eq:Eq06-LLE-final`).

## Formalization Notes

- In `arXiv:2409.03880v1` line 108 (Eq. (2)), the secondary pump phase is printed as
  `\exp(i\omega_0 t + i m_- \theta)` instead of `\exp(i\omega_- t + i m_- \theta)`; line 126
  writes `F_- = \sqrt{\kappa_1} E_1` for `F_1 = \sqrt{\kappa_-} E_-`; and line 144 prints
  `A(\mu, t) = \bar{A}(\mu, t)\exp(-i\omega_{\rm rep} t)` omitting the mode index `\mu` in the
  exponent (`\exp(-i\mu\omega_{\rm rep} t)`).
-/

public section

namespace Papers.arxiv_2409_03880

open scoped ComplexConjugate Papers.arxiv_2409_03880
open Complex MeasureTheory AddCircle Filter

/-- Kronecker delta `δ(k)` in `ℂ`: `1` if `k = 0` and `0` otherwise. -/
def kroneckerDelta (k : ℤ) : ℂ :=
  if k = 0 then 1 else 0

@[simp]
theorem kroneckerDelta_zero : kroneckerDelta 0 = 1 := by
  simp [kroneckerDelta]

@[simp]
theorem kroneckerDelta_of_ne {k : ℤ} (hk : k ≠ 0) : kroneckerDelta k = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- Unit-modulus complex phase factor `exp (i r)` for `r : ℝ`. -/
noncomputable def phaseFactor (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ))

@[simp]
theorem phaseFactor_zero : phaseFactor 0 = 1 := by
  simp [phaseFactor]

theorem phaseFactor_int_mul_two_pi (n : ℤ) : phaseFactor ((n : ℝ) * (2 * Real.pi)) = 1 := by
  rw [phaseFactor]
  have h : Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem phaseFactor_add (r s : ℝ) :
    phaseFactor (r + s) = phaseFactor r * phaseFactor s := by
  simp only [phaseFactor, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phaseFactor_neg (r : ℝ) :
    phaseFactor (-r) = star (phaseFactor r) := by
  rw [phaseFactor, phaseFactor, Complex.star_def, ← Complex.exp_conj]
  simp

theorem phaseFactor_sub (r s : ℝ) :
    phaseFactor (r - s) = phaseFactor r * star (phaseFactor s) := by
  rw [sub_eq_add_neg, phaseFactor_add, phaseFactor_neg]

@[simp]
theorem norm_phaseFactor (r : ℝ) : ‖phaseFactor r‖ = 1 := by
  rw [phaseFactor, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem phaseFactor_mul_star_self (r : ℝ) :
    phaseFactor r * star (phaseFactor r) = 1 := by
  rw [← phaseFactor_sub, sub_self, phaseFactor_zero]

theorem star_phaseFactor_mul_self (r : ℝ) :
    star (phaseFactor r) * phaseFactor r = 1 := by
  rw [mul_comm, phaseFactor_mul_star_self]

@[simp]
theorem phaseFactor_mul_conj_self (r : ℝ) :
    phaseFactor r * (starRingEnd ℂ) (phaseFactor r) = 1 :=
  phaseFactor_mul_star_self r

@[simp]
theorem conj_phaseFactor_mul_self (r : ℝ) :
    (starRingEnd ℂ) (phaseFactor r) * phaseFactor r = 1 :=
  star_phaseFactor_mul_self r

theorem azimuthalMode_coe_eq_phaseFactor (m : ℤ) (x : ℝ) :
    azimuthalMode m (x : CavityAngle) = phaseFactor ((m : ℝ) * x) := by
  rw [azimuthalMode_coe, phaseFactor]
  congr 1
  push_cast
  ring

theorem hasDerivAt_phaseFactor (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ phaseFactor (c * s))
      (Complex.I * (c : ℂ) * phaseFactor (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((c * s : ℝ) : ℂ)) (Complex.I * (c : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [Complex.ofReal_mul, mul_assoc] using h1.const_mul (Complex.I * (c : ℂ))
  simpa [phaseFactor, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

/-- Cubic Kerr nonlinearity `|z|² z` for `z : ℂ`. -/
noncomputable def kerrCubicVal (z : ℂ) : ℂ :=
  ((‖z‖ ^ 2 : ℝ) : ℂ) * z

theorem kerrCubicVal_eq_mul_star_mul (z : ℂ) :
    kerrCubicVal z = z * star z * z := by
  rw [kerrCubicVal, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp]
theorem kerrCubicVal_mul_unit (z u : ℂ) (hu : ‖u‖ = 1) :
    kerrCubicVal (z * u) = kerrCubicVal z * u := by
  rw [kerrCubicVal, kerrCubicVal, norm_mul, hu, mul_one]
  ring

/-- Physical parameters of a dual-pumped microresonator cavity (Section 2). -/
@[ext]
structure MicroresonatorParams where
  /-- Linear modal dispersion `D(m)` as a function of azimuthal mode number `m ∈ ℤ`. -/
  dispersion : ℤ → ℝ
  /-- Cavity energy decay rate `l`. -/
  loss : ℝ
  /-- Kerr nonlinear coefficient `γ`. -/
  kerrCoeff : ℝ
  /-- Primary pump complex amplitude `E_0`. -/
  pumpAmp0 : ℂ
  /-- Secondary pump complex amplitude `E_-`. -/
  pumpAmpMinus : ℂ
  /-- Primary pump resonant mode number `m_0`. -/
  pumpMode0 : ℤ
  /-- Secondary pump resonant mode number `m_-`. -/
  pumpModeMinus : ℤ
  /-- Primary pump coupling coefficient `κ_0 ≥ 0`. -/
  coupling0 : ℝ
  /-- Secondary pump coupling coefficient `κ_- ≥ 0`. -/
  couplingMinus : ℝ
  /-- Primary pump angular frequency `ω_0`. -/
  pumpFreq0 : ℝ
  /-- Secondary pump angular frequency `ω_-`. -/
  pumpFreqMinus : ℝ
  /-- Non-negativity of `κ_0`. -/
  hcoupling0 : 0 ≤ coupling0
  /-- Non-negativity of `κ_-`. -/
  hcouplingMinus : 0 ≤ couplingMinus

namespace MicroresonatorParams

/-- Relative mode offset `μ_- = m_- - m_0` of the secondary pump. -/
def modeOffset (P : MicroresonatorParams) : ℤ :=
  P.pumpModeMinus - P.pumpMode0

/-- Pump angular frequency difference `Δω_- = ω_- - ω_0`. -/
def pumpFreqDiff (P : MicroresonatorParams) : ℝ :=
  P.pumpFreqMinus - P.pumpFreq0

/-- Effective primary pump driving amplitude `F_0 = \sqrt{\kappa_0} E_0`. -/
noncomputable def effectivePump0 (P : MicroresonatorParams) : ℂ :=
  (Real.sqrt P.coupling0 : ℂ) * P.pumpAmp0

/-- Effective secondary pump driving amplitude `F_- = \sqrt{\kappa_-} E_-`. -/
noncomputable def effectivePumpMinus (P : MicroresonatorParams) : ℂ :=
  (Real.sqrt P.couplingMinus : ℂ) * P.pumpAmpMinus

/-- Primary linear detuning `α_0 = D^{(0)} - ω_0`. -/
def linearDetuning (P : MicroresonatorParams) (d0 : ℝ) : ℝ :=
  d0 - P.pumpFreq0

/-- Group-velocity mismatch `β = D^{(1)} - ω_rep` in the co-moving soliton frame. -/
def groupVelocityMismatch (d1 ω_rep : ℝ) : ℝ :=
  d1 - ω_rep

/-- Comb carrier-envelope offset parameter `δ_ω = Δω_- - μ_- ω_rep` in the co-moving frame. -/
def combFreqOffset (P : MicroresonatorParams) (ω_rep : ℝ) : ℝ :=
  P.pumpFreqDiff - (P.modeOffset : ℝ) * ω_rep

/-- Integrated dispersion `D_int(μ) = D(m_0 + μ) - D^{(0)} - D^{(1)} μ`. -/
def integratedDispersion (P : MicroresonatorParams) (d0 d1 : ℝ) (μ : ℤ) : ℝ :=
  P.dispersion (P.pumpMode0 + μ) - d0 - d1 * (μ : ℝ)

/-- Zeroth-order difference coefficient `D^{(0)} = D(m_0)`. -/
def dispersionZeroOrder (P : MicroresonatorParams) : ℝ :=
  P.dispersion P.pumpMode0

/-- First-order forward difference coefficient `D^{(1)} = D(m_0 + 1) - D(m_0)`. -/
def dispersionFirstOrder (P : MicroresonatorParams) : ℝ :=
  P.dispersion (P.pumpMode0 + 1) - P.dispersion P.pumpMode0

@[simp]
theorem integratedDispersion_zero (P : MicroresonatorParams) :
    P.integratedDispersion P.dispersionZeroOrder P.dispersionFirstOrder 0 = 0 := by
  simp [integratedDispersion, dispersionZeroOrder]

@[simp]
theorem integratedDispersion_one (P : MicroresonatorParams) :
    P.integratedDispersion P.dispersionZeroOrder P.dispersionFirstOrder 1 = 0 := by
  simp [integratedDispersion, dispersionZeroOrder, dispersionFirstOrder]

theorem dispersion_rel_eq (P : MicroresonatorParams) (d0 d1 : ℝ) (μ : ℤ) :
    P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 =
      P.linearDetuning d0 + d1 * (μ : ℝ) + P.integratedDispersion d0 d1 μ := by
  simp only [linearDetuning, integratedDispersion]
  ring

theorem modeOffset_def (P : MicroresonatorParams) :
    P.modeOffset = P.pumpModeMinus - P.pumpMode0 := by rfl

theorem pumpFreqDiff_def (P : MicroresonatorParams) :
    P.pumpFreqDiff = P.pumpFreqMinus - P.pumpFreq0 := by rfl

theorem effectivePump0_def (P : MicroresonatorParams) :
    P.effectivePump0 = (Real.sqrt P.coupling0 : ℂ) * P.pumpAmp0 := by rfl

theorem effectivePumpMinus_def (P : MicroresonatorParams) :
    P.effectivePumpMinus = (Real.sqrt P.couplingMinus : ℂ) * P.pumpAmpMinus := by rfl

theorem linearDetuning_def (P : MicroresonatorParams) (d0 : ℝ) :
    P.linearDetuning d0 = d0 - P.pumpFreq0 := by rfl

theorem groupVelocityMismatch_def (d1 ω_rep : ℝ) :
    groupVelocityMismatch d1 ω_rep = d1 - ω_rep := by rfl

theorem combFreqOffset_def (P : MicroresonatorParams) (ω_rep : ℝ) :
    P.combFreqOffset ω_rep = P.pumpFreqDiff - (P.modeOffset : ℝ) * ω_rep := by rfl

theorem integratedDispersion_def (P : MicroresonatorParams) (d0 d1 : ℝ) (μ : ℤ) :
    P.integratedDispersion d0 d1 μ = P.dispersion (P.pumpMode0 + μ) - d0 - d1 * (μ : ℝ) := by rfl

end MicroresonatorParams

/-- **Equation (1) (`eq:Eq01-LLE-mnd`)**: Dual-pumped Lugiato–Lefever equation in the azimuthal
mode-number domain `m ∈ ℤ`. -/
def SatisfiesModeLLE (P : MicroresonatorParams) (A_hat : ℤ → ℝ → ℂ) : Prop :=
  ∀ (m : ℤ) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ A_hat m s)
      (Complex.I * (P.dispersion m : ℂ) * A_hat m t
        - ((P.loss / 2 : ℝ) : ℂ) * A_hat m t
        - Complex.I * (P.kerrCoeff : ℂ) * kerrModeConv (fun k ↦ A_hat k t) m
        + P.effectivePump0 * kroneckerDelta (m - P.pumpMode0) * phaseFactor (P.pumpFreq0 * t)
        + P.effectivePumpMinus * kroneckerDelta (m - P.pumpModeMinus) *
            phaseFactor (P.pumpFreqMinus * t)) t

/-- **Equation (2) (`eq:Eq02-LLE-thd`)**: Dual-pumped Lugiato–Lefever equation in the azimuthal
domain `θ ∈ AddCircle (2 * π)`. -/
def SatisfiesAzimuthalLLE (P : MicroresonatorParams)
    (a_hat : CavityAngle → ℝ → ℂ) (A_hat : ℤ → ℝ → ℂ) : Prop :=
  ∀ (θ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ a_hat θ s)
      (Complex.I * azimuthalSynth (fun m ↦ (P.dispersion m : ℂ) * A_hat m t) θ
        - ((P.loss / 2 : ℝ) : ℂ) * a_hat θ t
        - Complex.I * (P.kerrCoeff : ℂ) * kerrCubicVal (a_hat θ t)
        + P.effectivePump0 * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ
        + P.effectivePumpMinus * phaseFactor (P.pumpFreqMinus * t) *
            azimuthalMode P.pumpModeMinus θ) t

/-- **Equation (4) (`eq:Eq04-LLE-rpv`)**: Dual-pumped LLE in the primary-pump rotating frame
`\hat{a}(θ, t) = \bar{a}(θ, t) \exp(i ω_0 t + i m_0 θ)`. -/
def SatisfiesRotatingLLE (P : MicroresonatorParams)
    (a_bar : CavityAngle → ℝ → ℂ) (A_bar : ℤ → ℝ → ℂ) : Prop :=
  ∀ (θ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ a_bar θ s)
      (Complex.I * azimuthalSynth
          (fun μ ↦ ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t) θ
        - ((P.loss / 2 : ℝ) : ℂ) * a_bar θ t
        - Complex.I * (P.kerrCoeff : ℂ) * kerrCubicVal (a_bar θ t)
        + P.effectivePump0
        + P.effectivePumpMinus * phaseFactor (P.pumpFreqDiff * t) *
            azimuthalMode P.modeOffset θ) t

/-- **Equation (5) (`eq:Eq05-LLE-D-exp`)**: Rotating-frame dual-pumped LLE after expanding
`D(m_0 + μ) = D^{(0)} + D^{(1)} μ + D_int(μ)`. -/
def SatisfiesDispersionExpandedLLE (P : MicroresonatorParams) (d0 d1 : ℝ)
    (a_bar da_bar_dθ : CavityAngle → ℝ → ℂ) (A_bar : ℤ → ℝ → ℂ) : Prop :=
  ∀ (θ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ a_bar θ s)
      ((Complex.I * (P.linearDetuning d0 : ℂ) - ((P.loss / 2 : ℝ) : ℂ)) * a_bar θ t
        + (d1 : ℂ) * da_bar_dθ θ t
        + Complex.I * azimuthalSynth
            (fun μ ↦ (P.integratedDispersion d0 d1 μ : ℂ) * A_bar μ t) θ
        - Complex.I * (P.kerrCoeff : ℂ) * kerrCubicVal (a_bar θ t)
        + P.effectivePump0
        + P.effectivePumpMinus * phaseFactor (P.pumpFreqDiff * t) *
            azimuthalMode P.modeOffset θ) t

/-- **Equation (6) (`eq:Eq06-LLE-final`)**: Multi-pumped Lugiato–Lefever equation (MLLE) in the
co-moving soliton group-velocity frame `φ = θ + ω_rep t`. -/
def SatisfiesMLLE (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (a da_dφ : CavityAngle → ℝ → ℂ) (A : ℤ → ℝ → ℂ) : Prop :=
  ∀ (φ : CavityAngle) (t : ℝ),
    HasDerivAt (fun s : ℝ ↦ a φ s)
      ((Complex.I * (P.linearDetuning d0 : ℂ) - ((P.loss / 2 : ℝ) : ℂ)) * a φ t
        + (MicroresonatorParams.groupVelocityMismatch d1 ω_rep : ℂ) * da_dφ φ t
        + Complex.I * azimuthalSynth
            (fun μ ↦ (P.integratedDispersion d0 d1 μ : ℂ) * A μ t) φ
        - Complex.I * (P.kerrCoeff : ℂ) * kerrCubicVal (a φ t)
        + P.effectivePump0
        + P.effectivePumpMinus * phaseFactor (P.combFreqOffset ω_rep * t) *
            azimuthalMode P.modeOffset φ) t

private theorem summable_norm_single (m0 : ℤ) (c : ℂ) :
    Summable (fun m : ℤ ↦ ‖c * kroneckerDelta (m - m0)‖) := by
  refine summable_of_ne_finset_zero (s := {m0}) fun m hm ↦ ?_
  have hne : m ≠ m0 := Finset.mem_singleton.not.mp hm
  simp [sub_ne_zero.mpr hne]

private theorem azimuthalSynth_kronecker (c : ℂ) (m0 : ℤ) (θ : CavityAngle) :
    azimuthalSynth (fun m : ℤ ↦ c * kroneckerDelta (m - m0)) θ = c * azimuthalMode m0 θ := by
  have hsum : Summable (fun m : ℤ ↦ ‖c * kroneckerDelta (m - m0)‖) :=
    summable_norm_single m0 c
  have hf : azimuthalSynth (fun m ↦ c * kroneckerDelta (m - m0)) =
      fun φ : CavityAngle ↦ c * azimuthalMode m0 φ := by
    have hcoeff : ∀ m : ℤ, fourierCoeff (fun φ : CavityAngle ↦ c * azimuthalMode m0 φ) m =
        c * kroneckerDelta (m - m0) := by
      intro m
      rw [fourierCoeff_mul_azimuthalMode (fun _ : CavityAngle ↦ c) m0 m, fourierCoeff_const]
      by_cases hm : m = m0
      · subst hm; simp
      · have hsub : m - m0 ≠ 0 := sub_ne_zero.mpr hm
        simp [hsub]
    have hfun_eq : (fun m : ℤ ↦ c * kroneckerDelta (m - m0)) =
        fourierCoeff (fun φ : CavityAngle ↦ c * azimuthalMode m0 φ) :=
      funext fun m ↦ (hcoeff m).symm
    have hcont_mode : Continuous (azimuthalMode m0) :=
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (by
        have hce : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (m0 : ℂ) * (x : ℂ))) := by
          fun_prop
        simpa only [Function.comp_def, azimuthalMode_coe] using hce)
    let fc : C(CavityAngle, ℂ) := ⟨fun φ ↦ c * azimuthalMode m0 φ, continuous_const.mul hcont_mode⟩
    have hfc_sum : Summable (fourierCoeff fc) := by
      have : fourierCoeff fc = fun m ↦ c * kroneckerDelta (m - m0) := funext hcoeff
      rw [this]
      exact Summable.of_norm hsum
    ext φ
    rw [hfun_eq]
    exact azimuthalSynth_fourierCoeff hfc_sum φ
  exact congrFun hf θ

/-- **Derivation Eq. (1) → Eq. (2)**: Under `ℓ¹` modal summability and term-by-term time
differentiability of the Fourier synthesis `a_hat θ t = azimuthalSynth (fun m ↦ A_hat m t) θ`,
a solution `A_hat` of the mode-domain dual-pumped LLE (Eq. 1) yields a solution `a_hat` of the
azimuthal-domain dual-pumped LLE (Eq. 2). -/
theorem modeLLE_implies_azimuthalLLE (P : MicroresonatorParams)
    (A_hat A_hat' : ℤ → ℝ → ℂ)
    (hmode : SatisfiesModeLLE P A_hat)
    (hderiv_coeff : ∀ (m : ℤ) (t : ℝ), HasDerivAt (fun s ↦ A_hat m s) (A_hat' m t) t)
    (hsum_coeff : ∀ t : ℝ, Summable (fun m : ℤ ↦ ‖A_hat m t‖))
    (hsum_disp : ∀ t : ℝ, Summable (fun m : ℤ ↦ ‖(P.dispersion m : ℂ) * A_hat m t‖))
    (hsum_deriv : ∀ (θ : CavityAngle) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ azimuthalSynth (fun m ↦ A_hat m s) θ)
        (azimuthalSynth (fun m ↦ A_hat' m t) θ) t) :
    SatisfiesAzimuthalLLE P
      (fun θ t ↦ azimuthalSynth (fun m ↦ A_hat m t) θ) A_hat := by
  intro θ t
  let X1 : ℤ → ℂ := fun m ↦ Complex.I * ((P.dispersion m : ℂ) * A_hat m t)
  let X2 : ℤ → ℂ := fun m ↦ -((P.loss / 2 : ℝ) : ℂ) * A_hat m t
  let X3 : ℤ → ℂ := fun m ↦ -Complex.I * (P.kerrCoeff : ℂ) * kerrModeConv (fun k ↦ A_hat k t) m
  let X4 : ℤ → ℂ := fun m ↦
    (P.effectivePump0 * phaseFactor (P.pumpFreq0 * t)) * kroneckerDelta (m - P.pumpMode0)
  let X5 : ℤ → ℂ := fun m ↦
    (P.effectivePumpMinus * phaseFactor (P.pumpFreqMinus * t)) *
      kroneckerDelta (m - P.pumpModeMinus)
  have hX1 : Summable (fun m ↦ ‖X1 m‖) := by
    refine (hsum_disp t).congr fun m ↦ ?_
    simp [X1]
  have hX2 : Summable (fun m ↦ ‖X2 m‖) := by
    refine ((hsum_coeff t).mul_left ‖-((P.loss / 2 : ℝ) : ℂ)‖).congr fun m ↦ ?_
    simp [X2]
  have hX3 : Summable (fun m ↦ ‖X3 m‖) := by
    refine ((summable_norm_kerrModeConv (hsum_coeff t)).mul_left
      ‖-Complex.I * (P.kerrCoeff : ℂ)‖).congr fun m ↦ ?_
    simp [X3]
  have hX4 : Summable (fun m ↦ ‖X4 m‖) := summable_norm_single P.pumpMode0 _
  have hX5 : Summable (fun m ↦ ‖X5 m‖) := summable_norm_single P.pumpModeMinus _
  have hcoeff_eq : (fun m : ℤ ↦ A_hat' m t) = fun m ↦ (((X1 m + X2 m) + X3 m) + X4 m) + X5 m := by
    ext m
    rw [(hderiv_coeff m t).unique (hmode m t)]
    dsimp [X1, X2, X3, X4, X5]
    ring
  have hd := hsum_deriv θ t
  have hX12 : Summable (fun m ↦ ‖X1 m + X2 m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_add_le _ _) (hX1.add hX2)
  have hX123 : Summable (fun m ↦ ‖(X1 m + X2 m) + X3 m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_add_le _ _) (hX12.add hX3)
  have hX1234 : Summable (fun m ↦ ‖((X1 m + X2 m) + X3 m) + X4 m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ norm_add_le _ _) (hX123.add hX4)
  rw [hcoeff_eq, azimuthalSynth_add hX1234 hX5,
    azimuthalSynth_add hX123 hX4,
    azimuthalSynth_add hX12 hX3, azimuthalSynth_add hX1 hX2] at hd
  have h1 : azimuthalSynth X1 θ =
      Complex.I * azimuthalSynth (fun m ↦ (P.dispersion m : ℂ) * A_hat m t) θ :=
    azimuthalSynth_const_mul _ _ θ
  have h2 : azimuthalSynth X2 θ =
      -((P.loss / 2 : ℝ) : ℂ) * azimuthalSynth (fun m ↦ A_hat m t) θ :=
    azimuthalSynth_const_mul _ _ θ
  have h3 : azimuthalSynth X3 θ =
      -Complex.I * (P.kerrCoeff : ℂ) * kerrCubicVal (azimuthalSynth (fun m ↦ A_hat m t) θ) := by
    rw [azimuthalSynth_const_mul, kerrCubicVal_eq_mul_star_mul,
      azimuthalSynth_kerrModeConv (hsum_coeff t) θ]
  have h4 : azimuthalSynth X4 θ =
      P.effectivePump0 * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ :=
    azimuthalSynth_kronecker _ P.pumpMode0 θ
  have h5 : azimuthalSynth X5 θ =
      P.effectivePumpMinus * phaseFactor (P.pumpFreqMinus * t) * azimuthalMode P.pumpModeMinus θ :=
    azimuthalSynth_kronecker _ P.pumpModeMinus θ
  rw [h1, h2, h3, h4, h5] at hd
  convert hd using 2
  ring

/-- Fourier coefficient relation under the primary-pump carrier rotation
`a_hat θ t = a_bar θ t * exp (i ω_0 t + i m_0 θ)`:
`\hat{A}(m_0 + μ, t) = \bar{A}(μ, t) \exp(i ω_0 t)`. -/
theorem rotatingFrame_fourierCoeff_eq (P : MicroresonatorParams)
    (a_bar : CavityAngle → ℝ → ℂ) (μ : ℤ) (t : ℝ) :
    fourierCoeff (fun θ : CavityAngle ↦
      a_bar θ t * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ)
      (P.pumpMode0 + μ) =
      fourierCoeff (fun θ : CavityAngle ↦ a_bar θ t) μ * phaseFactor (P.pumpFreq0 * t) := by
  rw [fourierCoeff_mul_azimuthalMode, add_sub_cancel_left]
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ by ring)

private noncomputable def carrierWave (P : MicroresonatorParams)
    (θ : CavityAngle) (t : ℝ) : ℂ :=
  phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ

private theorem norm_carrierWave (P : MicroresonatorParams) (θ : CavityAngle) (t : ℝ) :
    ‖carrierWave P θ t‖ = 1 := by
  simp [carrierWave]

private theorem hasDerivAt_carrierWave (P : MicroresonatorParams) (θ : CavityAngle) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ carrierWave P θ s)
      (Complex.I * (P.pumpFreq0 : ℂ) * carrierWave P θ t) t := by
  simpa [carrierWave, mul_assoc] using
    (hasDerivAt_phaseFactor P.pumpFreq0 t).mul_const (azimuthalMode P.pumpMode0 θ)

private theorem hasDerivAt_star_carrierWave (P : MicroresonatorParams)
    (θ : CavityAngle) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ star (carrierWave P θ s))
      (-Complex.I * (P.pumpFreq0 : ℂ) * star (carrierWave P θ t)) t := by
  have hrew : (fun s : ℝ ↦ star (carrierWave P θ s)) =
      fun s : ℝ ↦ phaseFactor (-P.pumpFreq0 * s) * star (azimuthalMode P.pumpMode0 θ) := by
    ext s
    simp [carrierWave, star_mul, phaseFactor_neg, mul_comm]
  rw [hrew]
  have hd := (hasDerivAt_phaseFactor (-P.pumpFreq0) t).mul_const
    (star (azimuthalMode P.pumpMode0 θ))
  convert hd using 1
  simp [carrierWave, star_mul, phaseFactor_neg]
  ring

/-- **Derivation Eq. (2) ↔ Eq. (4)**: Under the rotating carrier substitution
`a_hat θ t = a_bar θ t * exp (i ω_0 t + i m_0 θ)` and
`\hat{A}(m_0 + μ, t) = \bar{A}(μ, t) exp(i ω_0 t)`, `a_hat` satisfies Eq. (2) if and only if
`a_bar` satisfies Eq. (4). -/
theorem azimuthalLLE_iff_rotatingLLE (P : MicroresonatorParams)
    (a_bar : CavityAngle → ℝ → ℂ) (A_bar : ℤ → ℝ → ℂ)
    (hsum_disp : ∀ t : ℝ, Summable (fun μ : ℤ ↦
      ‖((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t‖))
    (hsum_A : ∀ t : ℝ, Summable (fun μ : ℤ ↦ ‖A_bar μ t‖))
    (hrecon : ∀ (θ : CavityAngle) (t : ℝ), a_bar θ t = azimuthalSynth (fun μ ↦ A_bar μ t) θ) :
    SatisfiesAzimuthalLLE P
      (fun θ t ↦ a_bar θ t * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ)
      (fun m t ↦ A_bar (m - P.pumpMode0) t * phaseFactor (P.pumpFreq0 * t)) ↔
    SatisfiesRotatingLLE P a_bar A_bar := by
  have hdisp_sum : ∀ (θ : CavityAngle) (t : ℝ),
      azimuthalSynth (fun m : ℤ ↦ (P.dispersion m : ℂ) *
        (A_bar (m - P.pumpMode0) t * phaseFactor (P.pumpFreq0 * t))) θ =
      (azimuthalSynth
          (fun μ : ℤ ↦ ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t) θ
        + (P.pumpFreq0 : ℂ) * a_bar θ t) * carrierWave P θ t := by
    intro θ t
    have hcoeff_shift : ∀ (Y : ℤ → ℂ),
        azimuthalSynth (fun m : ℤ ↦ Y (m - P.pumpMode0) * phaseFactor (P.pumpFreq0 * t)) θ =
          azimuthalSynth Y θ * carrierWave P θ t := by
      intro Y
      have hcomm : (fun m : ℤ ↦ Y (m - P.pumpMode0) * phaseFactor (P.pumpFreq0 * t)) =
          fun m : ℤ ↦ phaseFactor (P.pumpFreq0 * t) * Y (m - P.pumpMode0) := by
        ext m; ring
      rw [hcomm, azimuthalSynth_const_mul, azimuthalSynth_shift_index]
      dsimp [carrierWave]
      ring
    have hsplit : (fun μ : ℤ ↦ (P.dispersion (P.pumpMode0 + μ) : ℂ) * A_bar μ t) =
        (fun μ : ℤ ↦ ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t +
          (P.pumpFreq0 : ℂ) * A_bar μ t) := by
      ext μ
      push_cast
      ring
    have hs2 : Summable (fun μ : ℤ ↦ ‖(P.pumpFreq0 : ℂ) * A_bar μ t‖) := by
      refine ((hsum_A t).mul_left ‖(P.pumpFreq0 : ℂ)‖).congr fun μ ↦ ?_
      simp
    have hrew : (fun m : ℤ ↦ (P.dispersion m : ℂ) *
        (A_bar (m - P.pumpMode0) t * phaseFactor (P.pumpFreq0 * t))) =
        (fun m : ℤ ↦ ((P.dispersion (P.pumpMode0 + (m - P.pumpMode0)) : ℂ) *
          A_bar (m - P.pumpMode0) t) * phaseFactor (P.pumpFreq0 * t)) := by
      ext m
      rw [add_sub_cancel, mul_assoc]
    rw [hrew, hcoeff_shift (fun μ : ℤ ↦ (P.dispersion (P.pumpMode0 + μ) : ℂ) * A_bar μ t),
      hsplit, azimuthalSynth_add (hsum_disp t) hs2,
      azimuthalSynth_const_mul, ← hrecon θ t]
  have hpump_rel : ∀ (θ : CavityAngle) (t : ℝ),
      P.effectivePumpMinus * phaseFactor (P.pumpFreqMinus * t) * azimuthalMode P.pumpModeMinus θ =
        (P.effectivePumpMinus * phaseFactor (P.pumpFreqDiff * t) *
          azimuthalMode P.modeOffset θ) * carrierWave P θ t := by
    intro θ t
    have hfreq : P.pumpFreqMinus * t = P.pumpFreqDiff * t + P.pumpFreq0 * t := by
      simp only [MicroresonatorParams.pumpFreqDiff]
      ring
    have hmode : P.pumpModeMinus = P.modeOffset + P.pumpMode0 := by
      simp only [MicroresonatorParams.modeOffset]
      ring
    rw [hfreq, hmode, phaseFactor_add, azimuthalMode_add]
    dsimp [carrierWave]
    ring
  have hcarrier_eq : (fun θ t ↦
      a_bar θ t * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ) =
      (fun θ t ↦ a_bar θ t * carrierWave P θ t) := by
    ext θ t
    simp [carrierWave, mul_assoc]
  rw [hcarrier_eq]
  constructor
  · intro haz θ t
    have hcu : carrierWave P θ t * star (carrierWave P θ t) = 1 := by
      dsimp [carrierWave]
      rw [map_mul]
      calc
        phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ *
            ((starRingEnd ℂ) (phaseFactor (P.pumpFreq0 * t)) *
              (starRingEnd ℂ) (azimuthalMode P.pumpMode0 θ)) =
          (phaseFactor (P.pumpFreq0 * t) * star (phaseFactor (P.pumpFreq0 * t))) *
            (azimuthalMode P.pumpMode0 θ * star (azimuthalMode P.pumpMode0 θ)) := by
              simp only [Complex.star_def]; ring
        _ = 1 := by
              rw [phaseFactor_mul_star_self]
              simp [← azimuthalMode_neg, ← azimuthalMode_add]
    have h1 := haz θ t
    have h2 := h1.mul (hasDerivAt_star_carrierWave P θ t)
    have hcancel : ∀ s : ℝ, a_bar θ s =
        ((fun s ↦ (fun θ t ↦ a_bar θ t * carrierWave P θ t) θ s) *
          fun s ↦ star (carrierWave P θ s)) s := by
      intro s
      rw [Pi.mul_apply]
      dsimp only [carrierWave]
      rw [Complex.star_def, map_mul]
      calc
        a_bar θ s = a_bar θ s *
            (phaseFactor (P.pumpFreq0 * s) * star (phaseFactor (P.pumpFreq0 * s))) *
            (azimuthalMode P.pumpMode0 θ * star (azimuthalMode P.pumpMode0 θ)) := by
              rw [phaseFactor_mul_star_self]
              simp [← azimuthalMode_neg, ← azimuthalMode_add]
        _ = a_bar θ s * (phaseFactor (P.pumpFreq0 * s) * azimuthalMode P.pumpMode0 θ) *
              ((starRingEnd ℂ) (phaseFactor (P.pumpFreq0 * s)) *
                (starRingEnd ℂ) (azimuthalMode P.pumpMode0 θ)) := by
              simp only [Complex.star_def]; ring
    have h2' := h2.congr_of_eventuallyEq (Eventually.of_forall hcancel)
    convert h2' using 1
    dsimp only
    rw [hdisp_sum θ t, hpump_rel θ t, kerrCubicVal_mul_unit _ _ (norm_carrierWave P θ t)]
    have h1' :
        (Complex.I * ((azimuthalSynth
              (fun μ : ℤ ↦ ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t) θ
            + (P.pumpFreq0 : ℂ) * a_bar θ t) * carrierWave P θ t)
          - ((P.loss / 2 : ℝ) : ℂ) * (a_bar θ t * carrierWave P θ t)
          - Complex.I * (P.kerrCoeff : ℂ) * (kerrCubicVal (a_bar θ t) * carrierWave P θ t)
          + P.effectivePump0 * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpMode0 θ
          + (P.effectivePumpMinus * phaseFactor (P.pumpFreqDiff * t) *
              azimuthalMode P.modeOffset θ) * carrierWave P θ t) *
          star (carrierWave P θ t) +
          (a_bar θ t * carrierWave P θ t) *
            (-Complex.I * (P.pumpFreq0 : ℂ) * star (carrierWave P θ t)) =
        (Complex.I * azimuthalSynth
              (fun μ : ℤ ↦ ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t) θ
          - ((P.loss / 2 : ℝ) : ℂ) * a_bar θ t
          - Complex.I * (P.kerrCoeff : ℂ) * kerrCubicVal (a_bar θ t)
          + P.effectivePump0
          + P.effectivePumpMinus * phaseFactor (P.pumpFreqDiff * t) *
              azimuthalMode P.modeOffset θ) *
          (carrierWave P θ t * star (carrierWave P θ t)) := by
      dsimp [carrierWave]
      ring
    rw [h1', hcu, mul_one]
  · intro hrot θ t
    have h1 := (hrot θ t).mul (hasDerivAt_carrierWave P θ t)
    convert h1 using 1
    dsimp only
    rw [hdisp_sum θ t, hpump_rel θ t, kerrCubicVal_mul_unit _ _ (norm_carrierWave P θ t)]
    dsimp [carrierWave]
    ring

/-- **Derivation Eq. (4) ↔ Eq. (5)**: Expanding `D(m_0 + μ) - ω_0 = α_0 + D^{(1)} μ + D_int(μ)`
and using `da_bar_dθ θ t = azimuthalSynth (fun μ ↦ i μ \bar{A}(μ, t)) θ` equates Eq. (4) and
Eq. (5). -/
theorem rotatingLLE_iff_dispersionExpandedLLE (P : MicroresonatorParams) (d0 d1 : ℝ)
    (a_bar da_bar_dθ : CavityAngle → ℝ → ℂ) (A_bar : ℤ → ℝ → ℂ)
    (hsum_A : ∀ t : ℝ, Summable (fun μ : ℤ ↦ ‖A_bar μ t‖))
    (hsum_muA : ∀ t : ℝ, Summable (fun μ : ℤ ↦ ‖(μ : ℂ) * A_bar μ t‖))
    (hsum_Dint : ∀ t : ℝ, Summable (fun μ : ℤ ↦
      ‖(P.integratedDispersion d0 d1 μ : ℂ) * A_bar μ t‖))
    (hrecon : ∀ (θ : CavityAngle) (t : ℝ), a_bar θ t = azimuthalSynth (fun μ ↦ A_bar μ t) θ)
    (hderiv_θ : ∀ (θ : CavityAngle) (t : ℝ),
      da_bar_dθ θ t = azimuthalSynth (fun μ : ℤ ↦ Complex.I * (μ : ℂ) * A_bar μ t) θ) :
    SatisfiesRotatingLLE P a_bar A_bar ↔
      SatisfiesDispersionExpandedLLE P d0 d1 a_bar da_bar_dθ A_bar := by
  have hrhs : ∀ (θ : CavityAngle) (t : ℝ),
      Complex.I * azimuthalSynth
        (fun μ : ℤ ↦ ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t) θ =
      Complex.I * (P.linearDetuning d0 : ℂ) * a_bar θ t
        + (d1 : ℂ) * da_bar_dθ θ t
        + Complex.I * azimuthalSynth
            (fun μ : ℤ ↦ (P.integratedDispersion d0 d1 μ : ℂ) * A_bar μ t) θ := by
    intro θ t
    have hsplit : (fun μ : ℤ ↦
        ((P.dispersion (P.pumpMode0 + μ) - P.pumpFreq0 : ℝ) : ℂ) * A_bar μ t) =
      (fun μ : ℤ ↦
        ((P.linearDetuning d0 : ℂ) * A_bar μ t + (d1 : ℂ) * ((μ : ℂ) * A_bar μ t)) +
          (P.integratedDispersion d0 d1 μ : ℂ) * A_bar μ t) := by
      ext μ
      rw [P.dispersion_rel_eq d0 d1 μ]
      push_cast
      ring
    have hs1 : Summable (fun μ : ℤ ↦ ‖(P.linearDetuning d0 : ℂ) * A_bar μ t‖) := by
      refine ((hsum_A t).mul_left ‖(P.linearDetuning d0 : ℂ)‖).congr fun μ ↦ by simp
    have hs2 : Summable (fun μ : ℤ ↦ ‖(d1 : ℂ) * ((μ : ℂ) * A_bar μ t)‖) := by
      refine ((hsum_muA t).mul_left ‖(d1 : ℂ)‖).congr fun μ ↦ by simp
    have hs12 : Summable (fun μ : ℤ ↦
        ‖(P.linearDetuning d0 : ℂ) * A_bar μ t + (d1 : ℂ) * ((μ : ℂ) * A_bar μ t)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ norm_add_le _ _) (hs1.add hs2)
    rw [hsplit, azimuthalSynth_add hs12 (hsum_Dint t), azimuthalSynth_add hs1 hs2,
      azimuthalSynth_const_mul, azimuthalSynth_const_mul, ← hrecon θ t]
    have hderiv_rewrite : da_bar_dθ θ t =
        Complex.I * azimuthalSynth (fun μ : ℤ ↦ (μ : ℂ) * A_bar μ t) θ := by
      rw [hderiv_θ θ t, ← azimuthalSynth_const_mul]
      congr 1
      ext μ
      ring
    rw [hderiv_rewrite]
    ring
  constructor <;> intro h θ t <;> have h0 := h θ t <;> convert h0 using 1 <;> rw [hrhs θ t] <;> ring

/-- Co-moving Fourier coefficient relation under `φ = θ + ω_rep t`
(`a(φ, t) = \bar{a}(φ - ω_rep t, t)`):
`A(μ, t) = \bar{A}(μ, t) \exp(-i μ ω_rep t)`. -/
theorem comovingFrame_fourierCoeff_eq (a_bar : CavityAngle → ℝ → ℂ)
    (ω_rep : ℝ) (μ : ℤ) (t : ℝ) :
    fourierCoeff (fun φ : CavityAngle ↦ a_bar (φ - (ω_rep * t : CavityAngle)) t) μ =
      fourierCoeff (fun θ : CavityAngle ↦ a_bar θ t) μ *
        phaseFactor (-(μ : ℝ) * ω_rep * t) := by
  have hsub : (fun φ : CavityAngle ↦ a_bar (φ - (ω_rep * t : CavityAngle)) t) =
      (fun φ : CavityAngle ↦ a_bar (φ + ((-ω_rep * t : ℝ) : CavityAngle)) t) := by
    ext φ
    congr 1
    rw [sub_eq_add_neg, ← AddCircle.coe_neg, neg_mul]
  rw [hsub, fourierCoeff_comp_add (fun θ ↦ a_bar θ t) ((-ω_rep * t : ℝ) : CavityAngle) μ,
    azimuthalMode_coe_eq_phaseFactor, mul_comm]
  congr 2
  ring

/-- **Derivation Eq. (5) ↔ Eq. (6) (Multi-Pumped LLE)**: Transforming to the soliton co-moving
frame `φ = θ + ω_rep t` with `a(φ, t) = \bar{a}(φ - ω_rep t, t)`, `β = D^{(1)} - ω_rep`,
`δ_ω = Δω_- - μ_- ω_rep`, and `A(μ, t) = \bar{A}(μ, t) \exp(-i μ ω_rep t)` equates Eq. (5) and
the MLLE Eq. (6). -/
theorem dispersionExpandedLLE_iff_mlle (P : MicroresonatorParams) (d0 d1 ω_rep : ℝ)
    (a_bar da_bar_dθ : CavityAngle → ℝ → ℂ) (A_bar : ℤ → ℝ → ℂ)
    (hdiff_comoving : ∀ (y t : ℝ) (dt_val : ℂ),
      HasDerivAt (fun s : ℝ ↦ a_bar ((y - ω_rep * t : ℝ) : CavityAngle) s) dt_val t →
      HasDerivAt (fun s : ℝ ↦ a_bar ((y - ω_rep * s : ℝ) : CavityAngle) s)
        (-(ω_rep : ℂ) * da_bar_dθ ((y - ω_rep * t : ℝ) : CavityAngle) t + dt_val) t)
    (hdiff_lab : ∀ (x t : ℝ) (dt_a_val : ℂ),
      HasDerivAt (fun s : ℝ ↦
        a_bar (((x + ω_rep * t : ℝ) : CavityAngle) - (ω_rep * s : CavityAngle)) s)
        dt_a_val t →
      HasDerivAt (fun s : ℝ ↦ a_bar (x : CavityAngle) s)
        ((ω_rep : ℂ) * da_bar_dθ (x : CavityAngle) t + dt_a_val) t) :
    SatisfiesDispersionExpandedLLE P d0 d1 a_bar da_bar_dθ A_bar ↔
      SatisfiesMLLE P d0 d1 ω_rep
        (fun φ t ↦ a_bar (φ - (ω_rep * t : CavityAngle)) t)
        (fun φ t ↦ da_bar_dθ (φ - (ω_rep * t : CavityAngle)) t)
        (fun μ t ↦ A_bar μ t * phaseFactor (-(μ : ℝ) * ω_rep * t)) := by
  have hcoord_cancel : ∀ (x t : ℝ),
      (((x + ω_rep * t : ℝ) : CavityAngle) - (ω_rep * t : CavityAngle)) = (x : CavityAngle) := by
    intro x t
    rw [AddCircle.coe_add, add_sub_cancel_right]
  have hdisp_shift : ∀ (x t : ℝ),
      azimuthalSynth (fun μ : ℤ ↦ (P.integratedDispersion d0 d1 μ : ℂ) *
        (A_bar μ t * phaseFactor (-(μ : ℝ) * ω_rep * t)))
        ((x + ω_rep * t : ℝ) : CavityAngle) =
      azimuthalSynth (fun μ : ℤ ↦ (P.integratedDispersion d0 d1 μ : ℂ) * A_bar μ t)
        (x : CavityAngle) := by
    intro x t
    have hcoeff_eq : (fun μ : ℤ ↦ (P.integratedDispersion d0 d1 μ : ℂ) *
        (A_bar μ t * phaseFactor (-(μ : ℝ) * ω_rep * t))) =
      (fun μ : ℤ ↦ ((P.integratedDispersion d0 d1 μ : ℂ) * A_bar μ t) *
        azimuthalMode μ (-((ω_rep * t : ℝ) : CavityAngle))) := by
      ext μ
      rw [← AddCircle.coe_neg, azimuthalMode_coe_eq_phaseFactor]
      have hphase : phaseFactor (-(μ : ℝ) * ω_rep * t) =
          phaseFactor ((μ : ℝ) * -(ω_rep * t)) := by
        congr 1
        ring
      rw [hphase]
      ring
    rw [hcoeff_eq, azimuthalSynth_comp_sub, hcoord_cancel]
  have hpump_shift : ∀ (x t : ℝ),
      P.effectivePumpMinus * phaseFactor (P.combFreqOffset ω_rep * t) *
        azimuthalMode P.modeOffset ((x + ω_rep * t : ℝ) : CavityAngle) =
      P.effectivePumpMinus * phaseFactor (P.pumpFreqDiff * t) *
        azimuthalMode P.modeOffset (x : CavityAngle) := by
    intro x t
    rw [azimuthalMode_coe_eq_phaseFactor, azimuthalMode_coe_eq_phaseFactor,
      mul_assoc P.effectivePumpMinus, mul_assoc P.effectivePumpMinus,
      ← phaseFactor_add, ← phaseFactor_add]
    congr 2
    simp only [MicroresonatorParams.combFreqOffset]
    ring
  constructor
  · intro hexp φ t
    rcases QuotientAddGroup.mk_surjective φ with ⟨y, rfl⟩
    set x : ℝ := y - ω_rep * t
    have hy : (y : CavityAngle) = ((x + ω_rep * t : ℝ) : CavityAngle) := by simp [x]
    have hfun : (fun s : ℝ ↦ a_bar ((y : CavityAngle) - (ω_rep * s : CavityAngle)) s) =
        (fun s : ℝ ↦ a_bar ((y - ω_rep * s : ℝ) : CavityAngle) s) := by
      ext s
      rw [AddCircle.coe_sub]
    rw [hfun]
    have hd := hdiff_comoving y t _ (hexp (x : CavityAngle) t)
    convert hd using 1
    dsimp only
    rw [hy, hcoord_cancel, hdisp_shift, hpump_shift]
    simp only [MicroresonatorParams.groupVelocityMismatch, Complex.ofReal_sub]
    ring
  · intro hmlle θ t
    rcases QuotientAddGroup.mk_surjective θ with ⟨x, rfl⟩
    have hd := hdiff_lab x t _ (hmlle ((x + ω_rep * t : ℝ) : CavityAngle) t)
    convert hd using 1
    dsimp only
    rw [hcoord_cancel, hdisp_shift, hpump_shift]
    simp only [MicroresonatorParams.groupVelocityMismatch, Complex.ofReal_sub]
    ring

/-- **Source Erratum Counterexample (Eq. 2 secondary pump frequency)**:
In `arXiv:2409.03880v1` line 108 (Eq. 2), the secondary pump term is printed as
`\sqrt{\kappa_-} E_- \exp(i\omega_0 t + i m_- \theta)` with `\omega_0` instead of `\omega_-`.
Whenever `\omega_- \ne \omega_0`, `\kappa_- > 0`, and `E_- \ne 0`, evaluating at
`t = \pi / (\omega_- - \omega_0)` produces opposite signs (`+` vs `-`) between the printed
Eq. (2) pump term and the exact Fourier synthesis of Eq. (1). -/
theorem erratum_eq2_pumpFreqTypo_counterexample (P : MicroresonatorParams)
    (hfreq : P.pumpFreqMinus ≠ P.pumpFreq0) (hκ : 0 < P.couplingMinus)
    (hE : P.pumpAmpMinus ≠ 0) (θ : CavityAngle) :
    let t := Real.pi / (P.pumpFreqMinus - P.pumpFreq0)
    P.effectivePumpMinus * phaseFactor (P.pumpFreq0 * t) * azimuthalMode P.pumpModeMinus θ ≠
      P.effectivePumpMinus * phaseFactor (P.pumpFreqMinus * t) *
        azimuthalMode P.pumpModeMinus θ := by
  intro t heq
  have hdiff_ne : P.pumpFreqMinus - P.pumpFreq0 ≠ 0 := sub_ne_zero.mpr hfreq
  have hpump_ne : P.effectivePumpMinus ≠ 0 := by
    simp only [MicroresonatorParams.effectivePumpMinus, ne_eq, mul_eq_zero,
      Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
    exact not_or.mpr ⟨not_le.mpr hκ, hE⟩
  have hmode_ne : azimuthalMode P.pumpModeMinus θ ≠ 0 := by
    intro h0
    have hn := norm_azimuthalMode P.pumpModeMinus θ
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hphase_eq : phaseFactor (P.pumpFreq0 * t) = phaseFactor (P.pumpFreqMinus * t) :=
    mul_left_cancel₀ hpump_ne (mul_right_cancel₀ hmode_ne heq)
  have hpi : phaseFactor ((P.pumpFreqMinus - P.pumpFreq0) * t) = -1 := by
    have ht : (P.pumpFreqMinus - P.pumpFreq0) * t = Real.pi := mul_div_cancel₀ _ hdiff_ne
    rw [ht, phaseFactor, mul_comm, Complex.exp_pi_mul_I]
  have hrel : phaseFactor (P.pumpFreqMinus * t) =
      phaseFactor ((P.pumpFreqMinus - P.pumpFreq0) * t) * phaseFactor (P.pumpFreq0 * t) := by
    rw [← phaseFactor_add]
    congr 1
    ring
  have hneg : phaseFactor (P.pumpFreq0 * t) = -phaseFactor (P.pumpFreq0 * t) := by
    simpa [hrel, hpi] using hphase_eq
  have hzero : phaseFactor (P.pumpFreq0 * t) = 0 := by
    linear_combination hneg / 2
  have hn := norm_phaseFactor (P.pumpFreq0 * t)
  rw [hzero, norm_zero] at hn
  norm_num at hn

end Papers.arxiv_2409_03880
