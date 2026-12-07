module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Smith, Anvaya Shiney-Ajay,
   Emmanuel Fleurantin, Ivo Pasmans, "Investigating Ocean Circulation Dynamics Through Data
   Assimilation: A Mathematical Study Using the Stommel Box Model with Rapid Oscillatory
   Forcings", arXiv:2404.07134v2, https://arxiv.org/abs/2404.07134v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2404_07134.NonAutonomous
public import Papers.arxiv_2404_07134.StommelModel

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Observation Processing, Climate-Change Forcing, and Augmented ETKF

Formalization of Section 3.2, the climate-change forcing laws (Section 4 and Section 5), and
Appendix B of Smith, Shiney-Ajay, Fleurantin, and Pasmans (`arXiv:2404.07134v2`,
`main_resubmit.tex`):

1. **EN4 box geometry (Section 3.2)**: box depth `\Delta z = (V_p + V_e)/(A_p + A_e)`,
   zonal width `\Delta x = A_c/\Delta z`, meridional widths `\Delta y_{p,e} = A_{p,e}/\Delta x`,
   volume conservation, and `\Delta x \, \overline{\Delta y} = A_p A_e / (A_p + A_e)`.
2. **Volume-weighted box averages and observation covariance (Eqs. (13), (14))**: weighted averages,
   convexity bounds, nonnegativity of weighted variance, and positive definiteness of the diagonal
   `4 × 4` observation covariance `\Sigma_d`.
3. **Harmonic surface forcing, nondimensional scales, and climate change (Eq. (15))**:
   seasonal harmonic forcing, amplitude `\sqrt{T_{\cos}^2 + T_{\sin}^2}`, periodicity and
   amplitude bounds, general phase-shifted and `T_{\cos} = 0` nondimensional scale identities
   matching `\eta_1(t)` and `\eta_2(t)`, Greenland melt discharge `m^* = V_{\mathrm{ice}} /
   t_{\mathrm{melt}}`, and strict decrease of `\eta_1(t)` under Arctic amplification
   (`r_p = 2 r_e`).
4. **Parameter initialization objective (Eq. (16))**: weighted least-squares equilibrium misfit,
   nonnegativity, and zero-misfit characterization.
5. **Bayesian filtering density recursion, augmented ETKF, and multivariate log-normal mode
   (Appendix B)**: 7-to-4 observation matrix `H`, inductive Bayesian prediction/update
   density recursion (Eq. (18)), deterministic model-propagation measure update,
   Stommel Gaussian observation likelihood instantiation, ETKF transform `T_{\mathrm{ETKF}}`,
   Kalman gain `K`, analysis ensemble mean, anomaly update, equivalence of posterior sample
   covariance with `kalmanMeasUpdateCov` and Woodbury precision update, and strict global
   maximization at `\exp(\mu - \Sigma \mathbf{1})`.

## Main declarations

* `boxDepth`, `boxZonalWidth`, `boxMeridionalWidth`, `box_volume_conservation`
* `boxWeightedAvg`, `boxWeightedVar`, `boxWeightedAvg_const`, `boxWeightedAvg_bounds`,
  `boxWeightedVar_nonneg`, `obsErrCovDiag`, `obsErrCovDiag_posDef`
* `harmonicForcing`, `seasonalAmplitude`, `harmonicForcing_periodic`, `harmonicForcing_bound`,
  `exists_phase_harmonic_add`, `harmonicForcing_eq_phase_shifted`, `nondimFreqScale`,
  `nondimThermalAmpScale`, `nondimHalineAmpScale`, `nondimFreqScale_mul_nondimTime`,
  `nondimEta1_harmonic_diff`, `nondimEta2_harmonic_diff`, `nondimEta1_harmonic_diff_general`,
  `nondimEta2_harmonic_diff_general`, `iceMeltDischarge`, `warmingSurfaceDiff`,
  `arctic_amplification_eta1_strictAnti`
* `paramInitObjective`, `paramInitObjective_nonneg`, `paramInitObjective_eq_zero_iff`
* `stommelObsMatrix`, `stommelObsMatrix_mulVec`, `bayesPredictDensity`, `bayesNormConst`,
  `bayesUpdateDensity`, `bayesPriorDensity`, `bayesPostDensity`,
  `bayesFilter_inductive_wellposed`, `bayesFilter_eq_bayes_integral`,
  `bayesDeterministicStepMeasure`, `bayesDeterministicStepMeasure_isProbability`,
  `stommel_bayesFilter_wellposed`, `etkfTransformMatrix`, `etkfGain`, `etkfAnalysisEnsemble`,
  `etkfTransformMatrix_isSymm`, `etkfTransformMatrix_mulVec_ones`, `etkfTransformMatrix_posDef`,
  `symmMatrixSqrt`, `symmMatrixSqrt_isSymm`, `symmMatrixSqrt_sq`, `symmMatrixSqrt_mulVec_ones`,
  `etkf_analysis_mean`, `etkf_analysis_anomaly`, `etkf_analysis_covariance_eq_kalman`,
  `etkf_analysis_precision_woodbury`, `etkf_spectral_update`, `stommel_augmented_etkf_example`,
  `logNormalLogDensityUnnorm`, `logNormalMode`, `logNormalMode_pos`,
  `logNormalLogDensityUnnorm_le_mode`, `logNormalLogDensityUnnorm_eq_mode_iff`

## Source correspondence

* `main_resubmit.tex`, Section 3.2, Section 4, Section 5, and Appendix B.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2404_07134

/-! ### 1. EN4 Box Geometry (Section 3.2) -/

/-- Effective depth `\Delta z = (V_p + V_e) / (A_p + A_e)` (Section 3.2). -/
@[expose] noncomputable def boxDepth (Vp Ve Ap Ae : ℝ) : ℝ := (Vp + Ve) / (Ap + Ae)

theorem boxDepth_def (Vp Ve Ap Ae : ℝ) :
    boxDepth Vp Ve Ap Ae = (Vp + Ve) / (Ap + Ae) := rfl

/-- Zonal width `\Delta x = A_c / \Delta z` (Section 3.2). -/
@[expose] noncomputable def boxZonalWidth (Ac dz : ℝ) : ℝ := Ac / dz

theorem boxZonalWidth_def (Ac dz : ℝ) : boxZonalWidth Ac dz = Ac / dz := rfl

/-- Meridional width `\Delta y = A / \Delta x` (Section 3.2). -/
@[expose] noncomputable def boxMeridionalWidth (A dx : ℝ) : ℝ := A / dx

theorem boxMeridionalWidth_def (A dx : ℝ) : boxMeridionalWidth A dx = A / dx := rfl

/-- Harmonic-mean area identity `\Delta x \, \overline{\Delta y} = A_p A_e / (A_p + A_e)`. -/
theorem box_meanMeridionalWidth_eq {Ap Ae Ac dz : ℝ}
    (hA : Ap + Ae ≠ 0) (hAc : Ac ≠ 0) (hdz : dz ≠ 0) :
    let dx := boxZonalWidth Ac dz
    let dyp := boxMeridionalWidth Ap dx
    let dye := boxMeridionalWidth Ae dx
    dx * meanMeridionalWidth dyp dye = Ap * Ae / (Ap + Ae) := by
  dsimp only
  have hdx : boxZonalWidth Ac dz ≠ 0 := div_ne_zero hAc hdz
  have hmean : meanMeridionalWidth (boxMeridionalWidth Ap (boxZonalWidth Ac dz))
      (boxMeridionalWidth Ae (boxZonalWidth Ac dz)) =
      (boxMeridionalWidth Ap (boxZonalWidth Ac dz) *
        boxMeridionalWidth Ae (boxZonalWidth Ac dz)) /
        (boxMeridionalWidth Ap (boxZonalWidth Ac dz) +
          boxMeridionalWidth Ae (boxZonalWidth Ac dz)) := rfl
  rw [hmean, boxMeridionalWidth_def, boxMeridionalWidth_def]
  field_simp [hdx, hA]

/-- Total volume conservation `\Delta x \Delta z \Delta y_p + \Delta x \Delta z \Delta y_e =
V_p + V_e` and harmonic-mean area identity `\Delta x \, \overline{\Delta y} =
A_p A_e / (A_p + A_e)` (Section 3.2). -/
theorem box_volume_conservation {Vp Ve Ap Ae Ac : ℝ}
    (hA : Ap + Ae ≠ 0) (hV : Vp + Ve ≠ 0) (hAc : Ac ≠ 0) :
    let dz := boxDepth Vp Ve Ap Ae
    let dx := boxZonalWidth Ac dz
    let dyp := boxMeridionalWidth Ap dx
    let dye := boxMeridionalWidth Ae dx
    dx * dz * dyp + dx * dz * dye = Vp + Ve ∧
      dx * meanMeridionalWidth dyp dye = Ap * Ae / (Ap + Ae) := by
  dsimp only
  have hdz : boxDepth Vp Ve Ap Ae ≠ 0 := div_ne_zero hV hA
  refine ⟨?_, box_meanMeridionalWidth_eq hA hAc hdz⟩
  rw [boxMeridionalWidth_def, boxMeridionalWidth_def, boxZonalWidth_def, boxDepth_def]
  field_simp [hA, hV, hAc]

/-! ### 2. Volume-Weighted Box Averages, Variances, and Observation Covariance -/

/-- Volume-weighted box average `(\sum_{i \in s} V_i X_i) / (\sum_{i \in s} V_i)`
(Eq. (13)). -/
@[expose] noncomputable def boxWeightedAvg {ι : Type*} (s : Finset ι) (V X : ι → ℝ) : ℝ :=
  (∑ i ∈ s, V i * X i) / (∑ i ∈ s, V i)

theorem boxWeightedAvg_def {ι : Type*} (s : Finset ι) (V X : ι → ℝ) :
    boxWeightedAvg s V X = (∑ i ∈ s, V i * X i) / (∑ i ∈ s, V i) := rfl

/-- Volume-weighted box variance `(\sum_{i \in s} V_i \sigma_i^2) / (\sum_{i \in s} V_i)`
(Eq. (14)). -/
@[expose] noncomputable def boxWeightedVar {ι : Type*} (s : Finset ι) (V σ : ι → ℝ) : ℝ :=
  (∑ i ∈ s, V i * σ i ^ 2) / (∑ i ∈ s, V i)

theorem boxWeightedVar_def {ι : Type*} (s : Finset ι) (V σ : ι → ℝ) :
    boxWeightedVar s V σ = (∑ i ∈ s, V i * σ i ^ 2) / (∑ i ∈ s, V i) := rfl

/-- The volume-weighted average of a constant field equals that constant (`∑ V_i ≠ 0`). -/
theorem boxWeightedAvg_const {ι : Type*} (s : Finset ι) (V : ι → ℝ) (c : ℝ)
    (hV : ∑ i ∈ s, V i ≠ 0) :
    boxWeightedAvg s V (fun _ ↦ c) = c := by
  rw [boxWeightedAvg_def, ← Finset.sum_mul, mul_div_cancel_left₀ c hV]

/-- Convexity bounds `a ≤ boxWeightedAvg s V X ≤ b` for nonnegative weights with positive sum. -/
theorem boxWeightedAvg_bounds {ι : Type*} (s : Finset ι) (V X : ι → ℝ) {a b : ℝ}
    (hV_nonneg : ∀ i ∈ s, 0 ≤ V i) (hV_pos : 0 < ∑ i ∈ s, V i)
    (hX : ∀ i ∈ s, a ≤ X i ∧ X i ≤ b) :
    a ≤ boxWeightedAvg s V X ∧ boxWeightedAvg s V X ≤ b := by
  rw [boxWeightedAvg_def, le_div_iff₀ hV_pos, div_le_iff₀ hV_pos, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i hi ↦ ?_, Finset.sum_le_sum fun i hi ↦ ?_⟩
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hX i hi).1 (hV_nonneg i hi)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hX i hi).2 (hV_nonneg i hi)

/-- Nonnegativity of the volume-weighted box variance (Eq. (14)). -/
theorem boxWeightedVar_nonneg {ι : Type*} (s : Finset ι) (V σ : ι → ℝ)
    (hV_nonneg : ∀ i ∈ s, 0 ≤ V i) :
    0 ≤ boxWeightedVar s V σ := by
  rw [boxWeightedVar_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hV_nonneg i hi) (sq_nonneg _))
    (Finset.sum_nonneg hV_nonneg)

/-- Diagonal `4 × 4` observational error covariance matrix
`\Sigma_d = \mathrm{diag}(\sigma_{T,p}^2, \sigma_{T,e}^2, \sigma_{S,p}^2, \sigma_{S,e}^2)`
(Section 3.2). -/
@[expose] noncomputable def obsErrCovDiag (σTp σTe σSp σSe : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![σTp ^ 2, σTe ^ 2, σSp ^ 2, σSe ^ 2]

theorem obsErrCovDiag_def (σTp σTe σSp σSe : ℝ) :
    obsErrCovDiag σTp σTe σSp σSe = Matrix.diagonal ![σTp ^ 2, σTe ^ 2, σSp ^ 2, σSe ^ 2] := rfl

@[simp, grind =] theorem obsErrCovDiag_apply (σTp σTe σSp σSe : ℝ) (i j : Fin 4) :
    obsErrCovDiag σTp σTe σSp σSe i j =
      Matrix.diagonal ![σTp ^ 2, σTe ^ 2, σSp ^ 2, σSe ^ 2] i j := rfl

/-- Positive definiteness of `obsErrCovDiag` when all four standard deviations are nonzero. -/
theorem obsErrCovDiag_posDef {σTp σTe σSp σSe : ℝ}
    (hTp : σTp ≠ 0) (hTe : σTe ≠ 0) (hSp : σSp ≠ 0) (hSe : σSe ≠ 0) :
    (obsErrCovDiag σTp σTe σSp σSe).PosDef := by
  rw [obsErrCovDiag_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · exact sq_pos_of_ne_zero hTp
  · exact sq_pos_of_ne_zero hTe
  · exact sq_pos_of_ne_zero hSp
  · exact sq_pos_of_ne_zero hSe

/-! ### 3. Harmonic Surface Forcing, Nondimensional Scales, and Climate Change -/

/-- Annual harmonic regression `T_0 + T_{\sin} \sin(2\pi t / \tau) + T_{\cos} \cos(2\pi t / \tau)`
(Eq. (15)). -/
@[expose] noncomputable def harmonicForcing (T₀ Tsin Tcos τ t : ℝ) : ℝ :=
  T₀ + Tsin * Real.sin (2 * Real.pi * t / τ) + Tcos * Real.cos (2 * Real.pi * t / τ)

theorem harmonicForcing_def (T₀ Tsin Tcos τ t : ℝ) :
    harmonicForcing T₀ Tsin Tcos τ t =
      T₀ + Tsin * Real.sin (2 * Real.pi * t / τ) + Tcos * Real.cos (2 * Real.pi * t / τ) := rfl

/-- Seasonal amplitude `\sqrt{T_{\cos}^2 + T_{\sin}^2}` (Table 3). -/
@[expose] noncomputable def seasonalAmplitude (Tcos Tsin : ℝ) : ℝ :=
  Real.sqrt (Tcos ^ 2 + Tsin ^ 2)

theorem seasonalAmplitude_def (Tcos Tsin : ℝ) :
    seasonalAmplitude Tcos Tsin = Real.sqrt (Tcos ^ 2 + Tsin ^ 2) := rfl

/-- Periodicity of `harmonicForcing` with period `\tau ≠ 0`. -/
theorem harmonicForcing_periodic (T₀ Tsin Tcos : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Periodic (harmonicForcing T₀ Tsin Tcos τ) τ := by
  intro t
  have harg : 2 * Real.pi * (t + τ) / τ = 2 * Real.pi * t / τ + 2 * Real.pi := by field_simp [hτ]
  simp only [harmonicForcing_def, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Amplitude bound `|harmonicForcing T₀ Tsin Tcos τ t - T₀| ≤ seasonalAmplitude Tcos Tsin`. -/
theorem harmonicForcing_bound (T₀ Tsin Tcos τ t : ℝ) :
    |harmonicForcing T₀ Tsin Tcos τ t - T₀| ≤ seasonalAmplitude Tcos Tsin := by
  rw [harmonicForcing_def, seasonalAmplitude_def]
  set s := Real.sin (2 * Real.pi * t / τ)
  set c := Real.cos (2 * Real.pi * t / τ)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsq : (Tsin * s + Tcos * c) ^ 2 ≤ (Real.sqrt (Tcos ^ 2 + Tsin ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hnonneg : 0 ≤ (Tcos * s - Tsin * c) ^ 2 := sq_nonneg _
    nlinarith
  have habs : |Tsin * s + Tcos * c| ≤ Real.sqrt (Tcos ^ 2 + Tsin ^ 2) :=
    abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))
  have hdiff : T₀ + Tsin * s + Tcos * c - T₀ = Tsin * s + Tcos * c := by ring
  rwa [hdiff]

/-- Nondimensional forcing frequency `\Omega = \Omega_{\mathrm{dim}} / (k_T / \Delta z)`. -/
@[expose] noncomputable def nondimFreqScale (kT dz Ω_dim : ℝ) : ℝ :=
  Ω_dim / (kT / dz)

theorem nondimFreqScale_def (kT dz Ω_dim : ℝ) :
    nondimFreqScale kT dz Ω_dim = Ω_dim / (kT / dz) := rfl

/-- Nondimensional thermal seasonal forcing amplitude `B` (Table 4). -/
@[expose] noncomputable def nondimThermalAmpScale (kT αT γ dz dyp dye B_dim : ℝ) : ℝ :=
  B_dim / (kT / (αT * γ * dz) * meanMeridionalWidth dyp dye)

theorem nondimThermalAmpScale_def (kT αT γ dz dyp dye B_dim : ℝ) :
    nondimThermalAmpScale kT αT γ dz dyp dye B_dim =
      B_dim / (kT / (αT * γ * dz) * meanMeridionalWidth dyp dye) := rfl

/-- Nondimensional haline seasonal forcing amplitude `\hat{B}` (Table 4). -/
@[expose] noncomputable def nondimHalineAmpScale (kS kT αS γ dz dyp dye B_hat_dim : ℝ) : ℝ :=
  B_hat_dim / ((kT / kS) * (kT / (αS * γ * dz) * meanMeridionalWidth dyp dye))

theorem nondimHalineAmpScale_def (kS kT αS γ dz dyp dye B_hat_dim : ℝ) :
    nondimHalineAmpScale kS kT αS γ dz dyp dye B_hat_dim =
      B_hat_dim / ((kT / kS) * (kT / (αS * γ * dz) * meanMeridionalWidth dyp dye)) := rfl

/-- Phase invariance `\Omega \, t = \Omega_{\mathrm{dim}} \, t_*`. -/
theorem nondimFreqScale_mul_nondimTime {kT dz : ℝ} (hkT : kT ≠ 0) (hdz : dz ≠ 0)
    (Ω_dim t_dim : ℝ) :
    nondimFreqScale kT dz Ω_dim * nondimTime kT dz t_dim = Ω_dim * t_dim := by
  have ht : nondimTime kT dz t_dim = kT / dz * t_dim := rfl
  rw [nondimFreqScale_def, ht]
  field_simp [hkT, hdz]

/-- Evaluating `nondimEta1` on sinusoidal surface temperatures gives `forcingEta1`. -/
theorem nondimEta1_harmonic_diff
    {dz γ αT dyp dye kT Te0 Te_sin Tp0 Tp_sin τ t_dim : ℝ}
    (hdz : dz ≠ 0) (hγ : γ ≠ 0) (hαT : αT ≠ 0) (hdyp : dyp ≠ 0) (hdye : dye ≠ 0)
    (hsum : dyp + dye ≠ 0) (hkT : kT ≠ 0) :
    nondimEta1 dz γ αT dyp dye kT
      (harmonicForcing Te0 Te_sin 0 τ t_dim)
      (harmonicForcing Tp0 Tp_sin 0 τ t_dim) =
      forcingEta1
        (nondimEta1 dz γ αT dyp dye kT Te0 Tp0)
        (nondimThermalAmpScale kT αT γ dz dyp dye (Te_sin - Tp_sin))
        (nondimFreqScale kT dz (2 * Real.pi / τ))
        (nondimTime kT dz t_dim) := by
  have hy : meanMeridionalWidth dyp dye ≠ 0 := by
    have hmean : meanMeridionalWidth dyp dye = dyp * dye / (dyp + dye) := rfl
    rw [hmean]; exact div_ne_zero (mul_ne_zero hdyp hdye) hsum
  have h1 : ∀ a b : ℝ, nondimEta1 dz γ αT dyp dye kT a b =
      dz * γ * αT / (meanMeridionalWidth dyp dye * kT) * (a - b) := fun _ _ ↦ rfl
  have hf1 : ∀ η₁ B Ω t : ℝ, forcingEta1 η₁ B Ω t = η₁ + B * Real.sin (Ω * t) := fun _ _ _ _ ↦ rfl
  rw [hf1, nondimFreqScale_mul_nondimTime hkT hdz, h1, h1,
    harmonicForcing_def, harmonicForcing_def, nondimThermalAmpScale_def]
  have harg : 2 * Real.pi / τ * t_dim = 2 * Real.pi * t_dim / τ := div_mul_eq_mul_div _ _ _
  rw [harg]; field_simp [hdz, hγ, hαT, hy, hkT]; ring

/-- Evaluating `nondimEta2` on sinusoidal surface salinities gives `forcingEta2`. -/
theorem nondimEta2_harmonic_diff
    {kS kT dz γ αS dyp dye Se0 Se_sin Sp0 Sp_sin τ t_dim : ℝ}
    (hkS : kS ≠ 0) (hkT : kT ≠ 0) (hdz : dz ≠ 0) (hγ : γ ≠ 0) (hαS : αS ≠ 0)
    (hdyp : dyp ≠ 0) (hdye : dye ≠ 0) (hsum : dyp + dye ≠ 0) :
    nondimEta2 kS kT dz γ αS dyp dye
      (harmonicForcing Se0 Se_sin 0 τ t_dim)
      (harmonicForcing Sp0 Sp_sin 0 τ t_dim) =
      forcingEta2
        (nondimEta2 kS kT dz γ αS dyp dye Se0 Sp0)
        (nondimHalineAmpScale kS kT αS γ dz dyp dye (Se_sin - Sp_sin))
        (nondimFreqScale kT dz (2 * Real.pi / τ))
        (nondimTime kT dz t_dim) := by
  have hy : meanMeridionalWidth dyp dye ≠ 0 := by
    have hmean : meanMeridionalWidth dyp dye = dyp * dye / (dyp + dye) := rfl
    rw [hmean]; exact div_ne_zero (mul_ne_zero hdyp hdye) hsum
  have h2 : ∀ a b : ℝ, nondimEta2 kS kT dz γ αS dyp dye a b =
      kS / kT * (dz * γ * αS / (meanMeridionalWidth dyp dye * kT) * (a - b)) := fun _ _ ↦ rfl
  have hf2 : ∀ η₂ B_hat Ω t : ℝ, forcingEta2 η₂ B_hat Ω t = η₂ + B_hat * Real.sin (Ω * t) :=
    fun _ _ _ _ ↦ rfl
  rw [hf2, nondimFreqScale_mul_nondimTime hkT hdz, h2, h2,
    harmonicForcing_def, harmonicForcing_def, nondimHalineAmpScale_def]
  have harg : 2 * Real.pi / τ * t_dim = 2 * Real.pi * t_dim / τ := div_mul_eq_mul_div _ _ _
  rw [harg]; field_simp [hkS, hkT, hdz, hγ, hαS, hy]; ring

/-- Harmonic addition identity: `a \sin\theta + b \cos\theta =
\sqrt{b^2 + a^2} \sin(\theta + \varphi)` for a constant phase `\varphi`. -/
theorem exists_phase_harmonic_add (a b : ℝ) :
    ∃ φ : ℝ, ∀ θ : ℝ,
      a * Real.sin θ + b * Real.cos θ = seasonalAmplitude b a * Real.sin (θ + φ) := by
  let z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = seasonalAmplitude b a := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, seasonalAmplitude, sq, add_comm]
  refine ⟨z.arg, fun θ ↦ ?_⟩
  have ha := Complex.norm_mul_cos_arg z
  have hb := Complex.norm_mul_sin_arg z
  rw [← hnorm, Real.sin_add]
  change z.re * Real.sin θ + z.im * Real.cos θ =
    ‖z‖ * (Real.sin θ * Real.cos z.arg + Real.cos θ * Real.sin z.arg)
  rw [← ha, ← hb]
  ring

/-- Phase-shifted representation of general harmonic surface forcing (Eq. (15))
with arbitrary cosine coefficient `T_{\cos}`. -/
theorem harmonicForcing_eq_phase_shifted (T₀ Tsin Tcos τ : ℝ) :
    ∃ φ : ℝ, ∀ t : ℝ,
      harmonicForcing T₀ Tsin Tcos τ t =
        T₀ + seasonalAmplitude Tcos Tsin * Real.sin (2 * Real.pi * t / τ + φ) := by
  obtain ⟨φ, hφ⟩ := exists_phase_harmonic_add Tsin Tcos
  refine ⟨φ, fun t ↦ ?_⟩
  rw [harmonicForcing_def, add_assoc, hφ (2 * Real.pi * t / τ)]

/-- Evaluating `nondimEta1` on general harmonic surface temperatures (`T_{\cos}` arbitrary)
reduces to `forcingEta1` with seasonal amplitude
`\sqrt{(T_{e,\cos} - T_{p,\cos})^2 + (T_{e,\sin} - T_{p,\sin})^2}` and a constant phase shift
`\varphi` (Section 3.2, Eq. (15) and Table 4). -/
theorem nondimEta1_harmonic_diff_general
    {dz γ αT dyp dye kT Te0 Te_sin Te_cos Tp0 Tp_sin Tp_cos τ : ℝ}
    (hdz : dz ≠ 0) (hγ : γ ≠ 0) (hαT : αT ≠ 0) (hdyp : dyp ≠ 0) (hdye : dye ≠ 0)
    (hsum : dyp + dye ≠ 0) (hkT : kT ≠ 0) (hτ : τ ≠ 0) :
    ∃ φ : ℝ, ∀ t_dim : ℝ,
      nondimEta1 dz γ αT dyp dye kT
        (harmonicForcing Te0 Te_sin Te_cos τ t_dim)
        (harmonicForcing Tp0 Tp_sin Tp_cos τ t_dim) =
        forcingEta1
          (nondimEta1 dz γ αT dyp dye kT Te0 Tp0)
          (nondimThermalAmpScale kT αT γ dz dyp dye
            (seasonalAmplitude (Te_cos - Tp_cos) (Te_sin - Tp_sin)))
          (nondimFreqScale kT dz (2 * Real.pi / τ))
          (nondimTime kT dz t_dim + φ / nondimFreqScale kT dz (2 * Real.pi / τ)) := by
  obtain ⟨φ, hφ⟩ := exists_phase_harmonic_add (Te_sin - Tp_sin) (Te_cos - Tp_cos)
  refine ⟨φ, fun t_dim ↦ ?_⟩
  have hy : meanMeridionalWidth dyp dye ≠ 0 := by
    have hmean : meanMeridionalWidth dyp dye = dyp * dye / (dyp + dye) := rfl
    rw [hmean]; exact div_ne_zero (mul_ne_zero hdyp hdye) hsum
  have hΩ : nondimFreqScale kT dz (2 * Real.pi / τ) ≠ 0 := by
    rw [nondimFreqScale_def]
    exact div_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hτ)
      (div_ne_zero hkT hdz)
  have h1 : ∀ a b : ℝ, nondimEta1 dz γ αT dyp dye kT a b =
      dz * γ * αT / (meanMeridionalWidth dyp dye * kT) * (a - b) := fun _ _ ↦ rfl
  have hf1 : ∀ η₁ B Ω t : ℝ, forcingEta1 η₁ B Ω t = η₁ + B * Real.sin (Ω * t) := fun _ _ _ _ ↦ rfl
  have hphase : nondimFreqScale kT dz (2 * Real.pi / τ) *
      (nondimTime kT dz t_dim + φ / nondimFreqScale kT dz (2 * Real.pi / τ)) =
      2 * Real.pi * t_dim / τ + φ := by
    rw [mul_add, mul_div_cancel₀ _ hΩ, nondimFreqScale_mul_nondimTime hkT hdz,
      div_mul_eq_mul_div]
  rw [hf1, hphase, h1, h1, harmonicForcing_def, harmonicForcing_def, nondimThermalAmpScale_def]
  have hdiff : Te0 + Te_sin * Real.sin (2 * Real.pi * t_dim / τ) +
      Te_cos * Real.cos (2 * Real.pi * t_dim / τ) -
      (Tp0 + Tp_sin * Real.sin (2 * Real.pi * t_dim / τ) +
      Tp_cos * Real.cos (2 * Real.pi * t_dim / τ)) =
      (Te0 - Tp0) +
        ((Te_sin - Tp_sin) * Real.sin (2 * Real.pi * t_dim / τ) +
          (Te_cos - Tp_cos) * Real.cos (2 * Real.pi * t_dim / τ)) := by ring
  rw [hdiff, hφ (2 * Real.pi * t_dim / τ)]
  field_simp [hdz, hγ, hαT, hy, hkT]

/-- Evaluating `nondimEta2` on general harmonic surface salinities (`S_{\cos}` arbitrary)
reduces to `forcingEta2` with seasonal amplitude
`\sqrt{(S_{e,\cos} - S_{p,\cos})^2 + (S_{e,\sin} - S_{p,\sin})^2}` and a constant phase shift
`\varphi` (Section 3.2, Eq. (15) and Table 4). -/
theorem nondimEta2_harmonic_diff_general
    {kS kT dz γ αS dyp dye Se0 Se_sin Se_cos Sp0 Sp_sin Sp_cos τ : ℝ}
    (hkS : kS ≠ 0) (hkT : kT ≠ 0) (hdz : dz ≠ 0) (hγ : γ ≠ 0) (hαS : αS ≠ 0)
    (hdyp : dyp ≠ 0) (hdye : dye ≠ 0) (hsum : dyp + dye ≠ 0) (hτ : τ ≠ 0) :
    ∃ φ : ℝ, ∀ t_dim : ℝ,
      nondimEta2 kS kT dz γ αS dyp dye
        (harmonicForcing Se0 Se_sin Se_cos τ t_dim)
        (harmonicForcing Sp0 Sp_sin Sp_cos τ t_dim) =
        forcingEta2
          (nondimEta2 kS kT dz γ αS dyp dye Se0 Sp0)
          (nondimHalineAmpScale kS kT αS γ dz dyp dye
            (seasonalAmplitude (Se_cos - Sp_cos) (Se_sin - Sp_sin)))
          (nondimFreqScale kT dz (2 * Real.pi / τ))
          (nondimTime kT dz t_dim + φ / nondimFreqScale kT dz (2 * Real.pi / τ)) := by
  obtain ⟨φ, hφ⟩ := exists_phase_harmonic_add (Se_sin - Sp_sin) (Se_cos - Sp_cos)
  refine ⟨φ, fun t_dim ↦ ?_⟩
  have hy : meanMeridionalWidth dyp dye ≠ 0 := by
    have hmean : meanMeridionalWidth dyp dye = dyp * dye / (dyp + dye) := rfl
    rw [hmean]; exact div_ne_zero (mul_ne_zero hdyp hdye) hsum
  have hΩ : nondimFreqScale kT dz (2 * Real.pi / τ) ≠ 0 := by
    rw [nondimFreqScale_def]
    exact div_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hτ)
      (div_ne_zero hkT hdz)
  have h2 : ∀ a b : ℝ, nondimEta2 kS kT dz γ αS dyp dye a b =
      kS / kT * (dz * γ * αS / (meanMeridionalWidth dyp dye * kT) * (a - b)) := fun _ _ ↦ rfl
  have hf2 : ∀ η₂ B_hat Ω t : ℝ, forcingEta2 η₂ B_hat Ω t = η₂ + B_hat * Real.sin (Ω * t) :=
    fun _ _ _ _ ↦ rfl
  have hphase : nondimFreqScale kT dz (2 * Real.pi / τ) *
      (nondimTime kT dz t_dim + φ / nondimFreqScale kT dz (2 * Real.pi / τ)) =
      2 * Real.pi * t_dim / τ + φ := by
    rw [mul_add, mul_div_cancel₀ _ hΩ, nondimFreqScale_mul_nondimTime hkT hdz,
      div_mul_eq_mul_div]
  rw [hf2, hphase, h2, h2, harmonicForcing_def, harmonicForcing_def, nondimHalineAmpScale_def]
  have hdiff : Se0 + Se_sin * Real.sin (2 * Real.pi * t_dim / τ) +
      Se_cos * Real.cos (2 * Real.pi * t_dim / τ) -
      (Sp0 + Sp_sin * Real.sin (2 * Real.pi * t_dim / τ) +
      Sp_cos * Real.cos (2 * Real.pi * t_dim / τ)) =
      (Se0 - Sp0) +
        ((Se_sin - Sp_sin) * Real.sin (2 * Real.pi * t_dim / τ) +
          (Se_cos - Sp_cos) * Real.cos (2 * Real.pi * t_dim / τ)) := by ring
  rw [hdiff, hφ (2 * Real.pi * t_dim / τ)]
  field_simp [hkS, hkT, hdz, hγ, hαS, hy]

/-- Greenland ice-sheet freshwater discharge `m^* = V_{\mathrm{ice}} / t_{\mathrm{melt}}`. -/
@[expose] noncomputable def iceMeltDischarge (V_ice t_melt : ℝ) : ℝ := V_ice / t_melt

theorem iceMeltDischarge_def (V_ice t_melt : ℝ) :
    iceMeltDischarge V_ice t_melt = V_ice / t_melt := rfl

/-- Linearly warming equatorial-minus-polar surface temperature difference. -/
@[expose] def warmingSurfaceDiff (Ta_e0 Ta_p0 r_e r_p t : ℝ) : ℝ :=
  (Ta_e0 + r_e * t) - (Ta_p0 + r_p * t)

theorem warmingSurfaceDiff_def (Ta_e0 Ta_p0 r_e r_p t : ℝ) :
    warmingSurfaceDiff Ta_e0 Ta_p0 r_e r_p t = (Ta_e0 + r_e * t) - (Ta_p0 + r_p * t) := rfl

/-- **Arctic amplification decrease of `\eta_1(t)`**: for `r_p = 2 r_e > 0` and positive box
parameters, `\eta_1(t)` is strictly decreasing in `t`. -/
theorem arctic_amplification_eta1_strictAnti
    {dz γ αT dyp dye kT Ta_e0 Ta_p0 r_e r_p : ℝ}
    (hdz : 0 < dz) (hγ : 0 < γ) (hαT : 0 < αT)
    (hdyp : 0 < dyp) (hdye : 0 < dye) (hkT : 0 < kT)
    (hr : r_p = 2 * r_e) (hre : 0 < r_e) :
    StrictAnti (fun t ↦
      nondimEta1 dz γ αT dyp dye kT (Ta_e0 + r_e * t) (Ta_p0 + r_p * t)) := by
  intro t₁ t₂ ht
  have hy : 0 < meanMeridionalWidth dyp dye := meanMeridionalWidth_pos hdyp hdye
  have hc : 0 < dz * γ * αT / (meanMeridionalWidth dyp dye * kT) := by positivity
  have h1 : ∀ a b : ℝ, nondimEta1 dz γ αT dyp dye kT a b =
      dz * γ * αT / (meanMeridionalWidth dyp dye * kT) * (a - b) := fun _ _ ↦ rfl
  change nondimEta1 dz γ αT dyp dye kT (Ta_e0 + r_e * t₂) (Ta_p0 + r_p * t₂) <
    nondimEta1 dz γ αT dyp dye kT (Ta_e0 + r_e * t₁) (Ta_p0 + r_p * t₁)
  rw [h1, h1]
  refine mul_lt_mul_of_pos_left ?_ hc
  subst hr
  have hsub : (Ta_e0 + r_e * t₂ - (Ta_p0 + 2 * r_e * t₂)) -
      (Ta_e0 + r_e * t₁ - (Ta_p0 + 2 * r_e * t₁)) = -(r_e * (t₂ - t₁)) := by ring
  have hneg : -(r_e * (t₂ - t₁)) < 0 := neg_neg_of_pos (mul_pos hre (sub_pos.mpr ht))
  linarith

/-! ### 4. Parameter Initialization Objective (Eq. (16)) -/

/-- Weighted least-squares objective (Eq. (16)) for parameter initialization. -/
@[expose] noncomputable def paramInitObjective
    (dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ : ℝ) : ℝ :=
  (dT - dTeq) ^ 2 / (σTe ^ 2 + σTp ^ 2) +
    (dS - dSeq) ^ 2 / (σSe ^ 2 + σSp ^ 2) +
    (Q - Qeq) ^ 2 / σQ ^ 2

theorem paramInitObjective_def
    (dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ : ℝ) :
    paramInitObjective dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ =
      (dT - dTeq) ^ 2 / (σTe ^ 2 + σTp ^ 2) +
        (dS - dSeq) ^ 2 / (σSe ^ 2 + σSp ^ 2) +
        (Q - Qeq) ^ 2 / σQ ^ 2 := rfl

/-- Nonnegativity of `paramInitObjective` (Eq. (16)). -/
theorem paramInitObjective_nonneg
    (dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ : ℝ) :
    0 ≤ paramInitObjective dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ := by
  rw [paramInitObjective_def]; positivity

/-- Exact vanishing characterization of `paramInitObjective` when denominators are nonzero. -/
theorem paramInitObjective_eq_zero_iff
    {dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ : ℝ}
    (hT : σTe ^ 2 + σTp ^ 2 ≠ 0) (hS : σSe ^ 2 + σSp ^ 2 ≠ 0) (hQ : σQ ≠ 0) :
    paramInitObjective dT dTeq σTe σTp dS dSeq σSe σSp Q Qeq σQ = 0 ↔
      dT = dTeq ∧ dS = dSeq ∧ Q = Qeq := by
  rw [paramInitObjective_def]
  have h1 : 0 ≤ (dT - dTeq) ^ 2 / (σTe ^ 2 + σTp ^ 2) := by positivity
  have h2 : 0 ≤ (dS - dSeq) ^ 2 / (σSe ^ 2 + σSp ^ 2) := by positivity
  have h3 : 0 ≤ (Q - Qeq) ^ 2 / σQ ^ 2 := by positivity
  have h12 : 0 ≤ (dT - dTeq) ^ 2 / (σTe ^ 2 + σTp ^ 2) +
      (dS - dSeq) ^ 2 / (σSe ^ 2 + σSp ^ 2) := add_nonneg h1 h2
  rw [add_eq_zero_iff_of_nonneg h12 h3, add_eq_zero_iff_of_nonneg h1 h2]
  simp only [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, hT, hS, hQ, or_false, and_assoc]

/-! ### 5. Augmented ETKF Update and Multivariate Log-Normal Mode (Appendix B) -/

/-- Observation matrix `H : \mathbb{R}^7 \to \mathbb{R}^4` sending
`[T_{e*}, T_{p*}, S_{e*}, S_{p*}, \log \tilde{\kappa}_T, \log \tilde{\kappa}_S,
 \log \tilde{\gamma}]^{\mathsf{T}}` to `[T_{p*}, T_{e*}, S_{p*}, S_{e*}]^{\mathsf{T}}`. -/
@[expose] def stommelObsMatrix : Matrix (Fin 4) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 3 => 1
    | 3, 2 => 1
    | _, _ => 0

theorem stommelObsMatrix_def :
    stommelObsMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0 := rfl

@[simp, grind =] theorem stommelObsMatrix_apply (i : Fin 4) (j : Fin 7) :
    stommelObsMatrix i j = match i, j with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0 := rfl

/-- Action of `stommelObsMatrix` on an augmented 7-vector. -/
theorem stommelObsMatrix_mulVec (x : Fin 7 → ℝ) :
    stommelObsMatrix.mulVec x = ![x 1, x 0, x 3, x 2] := by
  ext i
  fin_cases i <;> simp [stommelObsMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

section BayesianDensityRecursion

open MeasureTheory
open scoped ENNReal

/-- Prediction step (a priori density at time `t`) in Eq. (18):
`p(\mathbf{x}_t \mid \mathbf{d}_{0:t-1}) =
 \int p(\mathbf{x}_t \mid \mathbf{x}_{t-1}) p(\mathbf{x}_{t-1} \mid \mathbf{d}_{0:t-1})
 \, \mathrm{d}\mathbf{x}_{t-1}`. -/
@[expose] noncomputable def bayesPredictDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (trans : X → X → ℝ) (postPrev : X → ℝ) (x : X) : ℝ :=
  ∫ xprev, trans x xprev * postPrev xprev ∂μ

theorem bayesPredictDensity_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (trans : X → X → ℝ) (postPrev : X → ℝ) (x : X) :
    bayesPredictDensity μ trans postPrev x = ∫ xprev, trans x xprev * postPrev xprev ∂μ := rfl

/-- Normalization constant `Z = \int p(\mathbf{d}_t \mid \mathbf{x}_t)
p(\mathbf{x}_t \mid \mathbf{d}_{0:t-1}) \, \mathrm{d}\mathbf{x}_t` in Bayes' rule
(Eq. (18)). -/
@[expose] noncomputable def bayesNormConst {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (lik prior : X → ℝ) : ℝ :=
  ∫ x, lik x * prior x ∂μ

theorem bayesNormConst_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (lik prior : X → ℝ) :
    bayesNormConst μ lik prior = ∫ x, lik x * prior x ∂μ := rfl

/-- Bayesian update step (a posteriori density) in Eq. (18):
`p(\mathbf{x}_t \mid \mathbf{d}_{0:t}) = p(\mathbf{d}_t \mid \mathbf{x}_t)
p(\mathbf{x}_t \mid \mathbf{d}_{0:t-1}) / Z_t`. -/
@[expose] noncomputable def bayesUpdateDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (lik prior : X → ℝ) (x : X) : ℝ :=
  lik x * prior x / bayesNormConst μ lik prior

theorem bayesUpdateDensity_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (lik prior : X → ℝ) (x : X) :
    bayesUpdateDensity μ lik prior x = lik x * prior x / bayesNormConst μ lik prior := rfl

/-- Inductive a priori density `p(\mathbf{x}_t \mid \mathbf{d}_{0:t-1})` generated from
initial prior `p_0`, transition densities `trans`, and observation likelihoods `lik`
(Eq. (18)). -/
@[expose] noncomputable def bayesPriorDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p₀ : X → ℝ) (trans : ℕ → X → X → ℝ) (lik : ℕ → X → ℝ) :
    ℕ → X → ℝ
  | 0 => p₀
  | t + 1 =>
      bayesPredictDensity μ (trans (t + 1))
        (bayesUpdateDensity μ (lik t) (bayesPriorDensity μ p₀ trans lik t))

/-- Inductive a posteriori density `p(\mathbf{x}_t \mid \mathbf{d}_{0:t})` generated by
Eq. (18) at timestep `t`. -/
@[expose] noncomputable def bayesPostDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p₀ : X → ℝ) (trans : ℕ → X → X → ℝ) (lik : ℕ → X → ℝ)
    (t : ℕ) (x : X) : ℝ :=
  bayesUpdateDensity μ (lik t) (bayesPriorDensity μ p₀ trans lik t) x

theorem bayesPriorDensity_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p₀ : X → ℝ) (trans : ℕ → X → X → ℝ) (lik : ℕ → X → ℝ) :
    bayesPriorDensity μ p₀ trans lik 0 = p₀ := rfl

theorem bayesPriorDensity_succ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p₀ : X → ℝ) (trans : ℕ → X → X → ℝ) (lik : ℕ → X → ℝ) (t : ℕ) :
    bayesPriorDensity μ p₀ trans lik (t + 1) =
      bayesPredictDensity μ (trans (t + 1)) (bayesPostDensity μ p₀ trans lik t) := rfl

theorem bayesPostDensity_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p₀ : X → ℝ) (trans : ℕ → X → X → ℝ) (lik : ℕ → X → ℝ)
    (t : ℕ) (x : X) :
    bayesPostDensity μ p₀ trans lik t x =
      lik t x * bayesPriorDensity μ p₀ trans lik t x /
        bayesNormConst μ (lik t) (bayesPriorDensity μ p₀ trans lik t) := rfl

private lemma bayesUpdate_step_wellposed {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {lik prior : X → ℝ}
    (hprior_nn : ∀ x, 0 ≤ prior x) (hprior_meas : Measurable prior)
    (hprior_int : Integrable prior μ) (hprior_one : ∫ x, prior x ∂μ = 1)
    (hlik_meas : Measurable lik) (hlik_pos : ∀ x, 0 < lik x)
    (hlik_bdd : ∃ C : ℝ, ∀ x, lik x ≤ C) :
    0 < bayesNormConst μ lik prior ∧
      (∀ x, 0 ≤ bayesUpdateDensity μ lik prior x) ∧
      Measurable (bayesUpdateDensity μ lik prior) ∧
      Integrable (bayesUpdateDensity μ lik prior) μ ∧
      ∫ x, bayesUpdateDensity μ lik prior x ∂μ = 1 := by
  obtain ⟨C, hC⟩ := hlik_bdd
  have hprod_nn : ∀ x, 0 ≤ lik x * prior x :=
    fun x ↦ mul_nonneg (hlik_pos x).le (hprior_nn x)
  have hprod_meas : Measurable (fun x ↦ lik x * prior x) := hlik_meas.mul hprior_meas
  have hprod_int : Integrable (fun x ↦ lik x * prior x) μ := by
    refine (hprior_int.const_mul C).mono' hprod_meas.aestronglyMeasurable ?_
    refine ae_of_all μ fun x ↦ ?_
    rw [Real.norm_of_nonneg (hprod_nn x)]
    exact mul_le_mul_of_nonneg_right (hC x) (hprior_nn x)
  have hZ_nn : 0 ≤ bayesNormConst μ lik prior := integral_nonneg hprod_nn
  have hZ_pos : 0 < bayesNormConst μ lik prior := by
    refine lt_of_le_of_ne hZ_nn ?_
    intro hZ0
    have hae : (fun x ↦ lik x * prior x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ hprod_nn) hprod_int).mp hZ0.symm
    have hprior_ae0 : prior =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      exact (mul_eq_zero.mp hx).resolve_left (hlik_pos x).ne'
    have hint0 : ∫ x, prior x ∂μ = 0 := integral_eq_zero_of_ae hprior_ae0
    linarith
  refine ⟨hZ_pos, ?_, ?_, ?_, ?_⟩
  · exact fun x ↦ div_nonneg (hprod_nn x) hZ_pos.le
  · exact hprod_meas.div_const _
  · exact hprod_int.div_const _
  · simp only [bayesUpdateDensity_def, integral_div]
    exact div_self hZ_pos.ne'

private lemma bayesPredict_step_wellposed {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {trans : X → X → ℝ} {post : X → ℝ}
    (htrans_meas : Measurable (Function.uncurry trans))
    (htrans_nn : ∀ x xprev, 0 ≤ trans x xprev)
    (htrans_int : ∀ xprev, Integrable (fun x ↦ trans x xprev) μ)
    (htrans_one : ∀ xprev, ∫ x, trans x xprev ∂μ = 1)
    (hpost_nn : ∀ x, 0 ≤ post x) (hpost_meas : Measurable post)
    (hpost_int : Integrable post μ) (hpost_one : ∫ x, post x ∂μ = 1) :
    (∀ x, 0 ≤ bayesPredictDensity μ trans post x) ∧
      Measurable (bayesPredictDensity μ trans post) ∧
      Integrable (bayesPredictDensity μ trans post) μ ∧
      ∫ x, bayesPredictDensity μ trans post x ∂μ = 1 := by
  let F : X × X → ℝ := fun p ↦ trans p.1 p.2 * post p.2
  have hF_meas : Measurable F := htrans_meas.mul (hpost_meas.comp measurable_snd)
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ mul_nonneg (htrans_nn p.1 p.2) (hpost_nn p.2)
  have hlint_post : ∫⁻ xprev, ENNReal.ofReal (post xprev) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpost_int (ae_of_all μ hpost_nn), hpost_one,
      ENNReal.ofReal_one]
  have hlint_F : ∫⁻ p, ENNReal.ofReal (F p) ∂(μ.prod μ) < ⊤ := by
    rw [lintegral_prod (fun p ↦ ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    rw [lintegral_lintegral_swap
      (f := fun x xprev ↦ ENNReal.ofReal (trans x xprev * post xprev))
      (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    have hinner : ∀ xprev,
        (∫⁻ x, ENNReal.ofReal (trans x xprev * post xprev) ∂μ) = ENNReal.ofReal (post xprev) := by
      intro xprev
      have heq : (fun x ↦ ENNReal.ofReal (trans x xprev * post xprev)) =
          fun x ↦ ENNReal.ofReal (trans x xprev) * ENNReal.ofReal (post xprev) := by
        ext x; exact ENNReal.ofReal_mul (htrans_nn x xprev)
      have htx : Measurable (fun x ↦ ENNReal.ofReal (trans x xprev)) :=
        ENNReal.measurable_ofReal.comp (htrans_meas.comp (measurable_id.prodMk measurable_const))
      rw [heq, lintegral_mul_const _ htx]
      rw [← ofReal_integral_eq_lintegral_ofReal (htrans_int xprev)
        (ae_of_all μ (fun x ↦ htrans_nn x xprev)), htrans_one xprev, ENNReal.ofReal_one, one_mul]
    simp_rw [hinner, hlint_post]
    exact ENNReal.one_lt_top
  have hF_int : Integrable F (μ.prod μ) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖F p‖ₑ ∂(μ.prod μ) < ⊤
    have heq : (fun p ↦ ‖F p‖ₑ) = fun p ↦ ENNReal.ofReal (F p) := by
      ext p; exact Real.eNorm_of_nonneg (hF_nn p)
    rwa [heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun x ↦ integral_nonneg (fun xprev ↦ hF_nn (x, xprev))
  · exact (StronglyMeasurable.integral_prod_right' (ν := μ) hF_meas.stronglyMeasurable).measurable
  · exact hF_int.integral_prod_left
  · calc
      ∫ x, bayesPredictDensity μ trans post x ∂μ
          = ∫ x, (∫ xprev, trans x xprev * post xprev ∂μ) ∂μ := rfl
      _ = ∫ xprev, (∫ x, trans x xprev * post xprev ∂μ) ∂μ := integral_integral_swap hF_int
      _ = ∫ xprev, (∫ x, trans x xprev ∂μ) * post xprev ∂μ := by
            congr 1; ext xprev; exact integral_mul_const (post xprev) (fun x ↦ trans x xprev)
      _ = ∫ xprev, post xprev ∂μ := by
            congr 1; ext xprev; rw [htrans_one xprev, one_mul]
      _ = 1 := hpost_one

/-- **Inductive well-posedness of Bayesian filtering (Eq. (18))**: starting from a
normalized initial prior `p_0` with Markov transition densities `trans` and positive bounded
measurable likelihoods `lik`, every prior density `bayesPriorDensity` and posterior density
`bayesPostDensity` for `t ≥ 0` is nonnegative, measurable, integrable with total integral `1`,
and has strictly positive normalizing constant `bayesNormConst`. -/
theorem bayesFilter_inductive_wellposed {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {p₀ : X → ℝ} {trans : ℕ → X → X → ℝ} {lik : ℕ → X → ℝ}
    (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hp₀_int : Integrable p₀ μ) (hp₀_one : ∫ x, p₀ x ∂μ = 1)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (trans t)))
    (htrans_nn : ∀ t x xprev, 0 ≤ trans t x xprev)
    (htrans_int : ∀ t xprev, Integrable (fun x ↦ trans t x xprev) μ)
    (htrans_one : ∀ t xprev, ∫ x, trans t x xprev ∂μ = 1)
    (hlik_meas : ∀ t, Measurable (lik t)) (hlik_pos : ∀ t x, 0 < lik t x)
    (hlik_bdd : ∀ t, ∃ C : ℝ, ∀ x, lik t x ≤ C) (t : ℕ) :
    ((∀ x, 0 ≤ bayesPriorDensity μ p₀ trans lik t x) ∧
      Measurable (bayesPriorDensity μ p₀ trans lik t) ∧
      Integrable (bayesPriorDensity μ p₀ trans lik t) μ ∧
      ∫ x, bayesPriorDensity μ p₀ trans lik t x ∂μ = 1) ∧
      0 < bayesNormConst μ (lik t) (bayesPriorDensity μ p₀ trans lik t) ∧
    ((∀ x, 0 ≤ bayesPostDensity μ p₀ trans lik t x) ∧
      Measurable (bayesPostDensity μ p₀ trans lik t) ∧
      Integrable (bayesPostDensity μ p₀ trans lik t) μ ∧
      ∫ x, bayesPostDensity μ p₀ trans lik t x ∂μ = 1) := by
  induction t with
  | zero =>
      have hupd := bayesUpdate_step_wellposed μ hp₀_nn hp₀_meas hp₀_int hp₀_one
        (hlik_meas 0) (hlik_pos 0) (hlik_bdd 0)
      exact ⟨⟨hp₀_nn, hp₀_meas, hp₀_int, hp₀_one⟩, hupd.1, hupd.2⟩
  | succ t ih =>
      rcases ih with ⟨_, _, hpost_nn, hpost_meas, hpost_int, hpost_one⟩
      have hpred := bayesPredict_step_wellposed μ (htrans_meas (t + 1)) (htrans_nn (t + 1))
        (htrans_int (t + 1)) (htrans_one (t + 1)) hpost_nn hpost_meas hpost_int hpost_one
      have hupd := bayesUpdate_step_wellposed μ hpred.1 hpred.2.1 hpred.2.2.1 hpred.2.2.2
        (hlik_meas (t + 1)) (hlik_pos (t + 1)) (hlik_bdd (t + 1))
      exact ⟨hpred, hupd.1, hupd.2⟩

/-- **Bayes density-recursion integral identity (Eq. (18))**: for every step
`t + 1 > 0`, the posterior density `p(\mathbf{x}_{t+1} \mid \mathbf{d}_{0:t+1})` is proportional
with positive normalization constant `Z_{t+1}^{-1}` to
`p(\mathbf{d}_{t+1} \mid \mathbf{x}_{t+1}) \int p(\mathbf{x}_{t+1} \mid \mathbf{x}_t)
p(\mathbf{x}_t \mid \mathbf{d}_{0:t}) \, \mathrm{d}\mathbf{x}_t` and integrates to `1`. -/
theorem bayesFilter_eq_bayes_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {p₀ : X → ℝ} {trans : ℕ → X → X → ℝ} {lik : ℕ → X → ℝ}
    (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hp₀_int : Integrable p₀ μ) (hp₀_one : ∫ x, p₀ x ∂μ = 1)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (trans t)))
    (htrans_nn : ∀ t x xprev, 0 ≤ trans t x xprev)
    (htrans_int : ∀ t xprev, Integrable (fun x ↦ trans t x xprev) μ)
    (htrans_one : ∀ t xprev, ∫ x, trans t x xprev ∂μ = 1)
    (hlik_meas : ∀ t, Measurable (lik t)) (hlik_pos : ∀ t x, 0 < lik t x)
    (hlik_bdd : ∀ t, ∃ C : ℝ, ∀ x, lik t x ≤ C) (t : ℕ) :
    let Z := bayesNormConst μ (lik (t + 1)) (bayesPriorDensity μ p₀ trans lik (t + 1))
    0 < Z ∧
      (∀ x, bayesPostDensity μ p₀ trans lik (t + 1) x =
        Z⁻¹ * (lik (t + 1) x *
          ∫ xprev, trans (t + 1) x xprev * bayesPostDensity μ p₀ trans lik t xprev ∂μ)) ∧
      ∫ x, bayesPostDensity μ p₀ trans lik (t + 1) x ∂μ = 1 := by
  have hwell := bayesFilter_inductive_wellposed μ hp₀_meas hp₀_nn hp₀_int hp₀_one
    htrans_meas htrans_nn htrans_int htrans_one hlik_meas hlik_pos hlik_bdd (t + 1)
  refine ⟨hwell.2.1, fun x ↦ ?_, hwell.2.2.2.2.2⟩
  rw [bayesPostDensity_def, bayesPriorDensity_succ, bayesPredictDensity_def, div_eq_inv_mul]

/-- Measure-level prediction and Bayesian update under a deterministic transition
`p(\mathbf{x}_t \mid \mathbf{x}_{t-1}) = \delta(\mathbf{x}_t - \mathcal{M}(\mathbf{x}_{t-1}))`
(Appendix B): pushforward of `postPrev` along `M`, followed by Bayes
reweighting by the observation likelihood `lik`. -/
@[expose] noncomputable def bayesDeterministicStepMeasure {X : Type*} [MeasurableSpace X]
    (M : X → X) (lik : X → ℝ) (postPrev : Measure X) : Measure X :=
  let prior := Measure.map M postPrev
  let Z := ∫⁻ x, ENNReal.ofReal (lik x) ∂prior
  Z⁻¹ • prior.withDensity (fun x ↦ ENNReal.ofReal (lik x))

theorem bayesDeterministicStepMeasure_isProbability {X : Type*} [MeasurableSpace X]
    {M : X → X} (hM : Measurable M) {lik : X → ℝ} (hlik_meas : Measurable lik)
    (hlik_pos : ∀ x, 0 < lik x) (hlik_bdd : ∃ C : ℝ, ∀ x, lik x ≤ C)
    {postPrev : Measure X} [IsProbabilityMeasure postPrev] :
    IsProbabilityMeasure (bayesDeterministicStepMeasure M lik postPrev) := by
  let prior := Measure.map M postPrev
  have : IsProbabilityMeasure prior :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  let Z := ∫⁻ x, ENNReal.ofReal (lik x) ∂prior
  obtain ⟨C, hC⟩ := hlik_bdd
  have hZ_ne_top : Z ≠ ⊤ := by
    have hle : Z ≤ ∫⁻ _ : X, ENNReal.ofReal C ∂prior :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hC x)
    have hfin : (∫⁻ _ : X, ENNReal.ofReal C ∂prior) < ⊤ := by simp
    exact (lt_of_le_of_lt hle hfin).ne
  have hZ_ne_zero : Z ≠ 0 := by
    intro hZ0
    have hae : (fun x ↦ ENNReal.ofReal (lik x)) =ᵐ[prior] 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hlik_meas)).mp hZ0
    obtain ⟨x, hx⟩ := hae.exists
    exact (ENNReal.ofReal_pos.mpr (hlik_pos x)).ne' hx
  refine ⟨?_⟩
  change (Z⁻¹ • prior.withDensity (fun x ↦ ENNReal.ofReal (lik x))) Set.univ = 1
  rw [smul_apply, smul_eq_mul,
    withDensity_apply (fun x ↦ ENNReal.ofReal (lik x)) MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hZ_ne_zero hZ_ne_top

/-- **Stommel augmented-state Bayesian filtering instantiation**: for the 7-dimensional
augmented state space `Fin 7 → ℝ` with Lebesgue measure, observation operator `stommelObsMatrix`,
diagonal covariance `obsErrCovDiag \sigma_{T,p} \sigma_{T,e} \sigma_{S,p} \sigma_{S,e}`
(nonzero standard deviations), and Gaussian observation likelihood `gaussianObsLikelihood`,
the inductive Bayesian density recursion (Eq. (18)) is well-posed at every timestep
`t : \mathbb{N}`. -/
theorem stommel_bayesFilter_wellposed
    {p₀ : (Fin 7 → ℝ) → ℝ} {trans : ℕ → (Fin 7 → ℝ) → (Fin 7 → ℝ) → ℝ}
    {σTp σTe σSp σSe : ℝ}
    (hTp : σTp ≠ 0) (hTe : σTe ≠ 0) (hSp : σSp ≠ 0) (hSe : σSe ≠ 0)
    (d : ℕ → Fin 4 → ℝ)
    (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ x, p₀ x ∂volume = 1)
    (htrans_meas : ∀ t, Measurable (Function.uncurry (trans t)))
    (htrans_nn : ∀ t x xprev, 0 ≤ trans t x xprev)
    (htrans_int : ∀ t xprev, Integrable (fun x ↦ trans t x xprev) volume)
    (htrans_one : ∀ t xprev, ∫ x, trans t x xprev ∂volume = 1) (t : ℕ) :
    let R := obsErrCovDiag σTp σTe σSp σSe
    let lik := fun k ↦ ProbabilityTheory.gaussianObsLikelihood R⁻¹ stommelObsMatrix.mulVec (d k)
    0 < bayesNormConst volume (lik (t + 1)) (bayesPriorDensity volume p₀ trans lik (t + 1)) ∧
      (∀ x, bayesPostDensity volume p₀ trans lik (t + 1) x =
        (bayesNormConst volume (lik (t + 1))
          (bayesPriorDensity volume p₀ trans lik (t + 1)))⁻¹ *
          (lik (t + 1) x * ∫ xprev, trans (t + 1) x xprev *
            bayesPostDensity volume p₀ trans lik t xprev ∂volume)) ∧
      ∫ x, bayesPostDensity volume p₀ trans lik (t + 1) x ∂volume = 1 := by
  let R := obsErrCovDiag σTp σTe σSp σSe
  have hR : R.PosDef := obsErrCovDiag_posDef hTp hTe hSp hSe
  have hRinv : R⁻¹.PosSemidef := hR.inv.posSemidef
  let lik : ℕ → (Fin 7 → ℝ) → ℝ :=
    fun k ↦ ProbabilityTheory.gaussianObsLikelihood R⁻¹ stommelObsMatrix.mulVec (d k)
  have hlik_meas : ∀ k, Measurable (lik k) := by
    intro k
    have hmul : Measurable (fun z : Fin 7 → ℝ ↦ stommelObsMatrix.mulVec z) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hdiff : Measurable (fun z : Fin 7 → ℝ ↦ stommelObsMatrix.mulVec z - d k) :=
      hmul.sub measurable_const
    have hRmul : Measurable (fun v : Fin 4 → ℝ ↦ R⁻¹.mulVec v) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hdot : Measurable (fun z : Fin 7 → ℝ ↦
        dotProduct (stommelObsMatrix.mulVec z - d k)
          (R⁻¹.mulVec (stommelObsMatrix.mulVec z - d k))) :=
      Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp hdiff).mul ((measurable_pi_apply i).comp (hRmul.comp hdiff))
    exact Real.measurable_exp.comp (measurable_const.mul hdot).neg
  have hlik_pos : ∀ k x, 0 < lik k x :=
    fun k x ↦ ProbabilityTheory.gaussianObsLikelihood_pos R⁻¹ stommelObsMatrix.mulVec (d k) x
  have hlik_bdd : ∀ k, ∃ C : ℝ, ∀ x, lik k x ≤ C :=
    fun k ↦ ⟨1, fun x ↦ ProbabilityTheory.gaussianObsLikelihood_le_one hRinv
      stommelObsMatrix.mulVec (d k) x⟩
  exact bayesFilter_eq_bayes_integral volume hp₀_meas hp₀_nn hp₀_int hp₀_one
    htrans_meas htrans_nn htrans_int htrans_one hlik_meas hlik_pos hlik_bdd t

/-- Non-vacuity witness for `stommel_bayesFilter_wellposed` using the unit-hypercube density
on `Fin 7 → ℝ` and the observational standard deviations from Table 2. -/
example (d : ℕ → Fin 4 → ℝ) (t : ℕ) :
    let s : Set (Fin 7 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let p₀ : (Fin 7 → ℝ) → ℝ := s.indicator (fun _ ↦ 1)
    let trans : ℕ → (Fin 7 → ℝ) → (Fin 7 → ℝ) → ℝ := fun _ x _ ↦ p₀ x
    let R := obsErrCovDiag (3 / 10) (5 / 10) (7 / 100) (7 / 100)
    let lik := fun k ↦ ProbabilityTheory.gaussianObsLikelihood R⁻¹ stommelObsMatrix.mulVec (d k)
    0 < bayesNormConst volume (lik (t + 1)) (bayesPriorDensity volume p₀ trans lik (t + 1)) ∧
      (∀ x, bayesPostDensity volume p₀ trans lik (t + 1) x =
        (bayesNormConst volume (lik (t + 1))
          (bayesPriorDensity volume p₀ trans lik (t + 1)))⁻¹ *
          (lik (t + 1) x * ∫ xprev, trans (t + 1) x xprev *
            bayesPostDensity volume p₀ trans lik t xprev ∂volume)) ∧
      ∫ x, bayesPostDensity volume p₀ trans lik (t + 1) x ∂volume = 1 := by
  let s : Set (Fin 7 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let p₀ : (Fin 7 → ℝ) → ℝ := s.indicator (fun _ ↦ 1)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hvol : volume s = 1 := by
    dsimp only [s]
    rw [volume_pi, Measure.pi_pi]
    simp
  have hp₀_meas : Measurable p₀ := measurable_const.indicator hs
  have hp₀_nn : ∀ x, 0 ≤ p₀ x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hp₀_int : Integrable p₀ volume := by
    rw [integrable_indicator_iff hs]
    exact integrableOn_const (by simp [hvol])
  have hp₀_one : ∫ x, p₀ x ∂volume = 1 := by
    simp [p₀, integral_indicator hs, Measure.real, hvol]
  exact stommel_bayesFilter_wellposed (p₀ := p₀) (trans := fun _ x _ ↦ p₀ x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    d hp₀_meas hp₀_nn hp₀_int hp₀_one
    (fun _ ↦ hp₀_meas.comp measurable_fst)
    (fun _ x _ ↦ hp₀_nn x) (fun _ _ ↦ hp₀_int) (fun _ _ ↦ hp₀_one) t

end BayesianDensityRecursion

/-- ETKF transform matrix `I_M - A^{\mathsf{T}} H^{\mathsf{T}} ((M - 1)\Sigma_d +
 H A A^{\mathsf{T}} H^{\mathsf{T}})^{-1} H A` (Appendix B). -/
@[expose] noncomputable def etkfTransformMatrix {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  1 - Aᵀ * Hᵀ * (((M : ℝ) - 1) • R + H * A * Aᵀ * Hᵀ)⁻¹ * H * A

theorem etkfTransformMatrix_def {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ) :
    etkfTransformMatrix A H R =
      1 - Aᵀ * Hᵀ * (((M : ℝ) - 1) • R + H * A * Aᵀ * Hᵀ)⁻¹ * H * A := rfl

@[simp, grind =] theorem etkfTransformMatrix_apply {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    (i j : Fin M) :
    etkfTransformMatrix A H R i j =
      ((1 : Matrix (Fin M) (Fin M) ℝ) -
        Aᵀ * Hᵀ * (((M : ℝ) - 1) • R + H * A * Aᵀ * Hᵀ)⁻¹ * H * A) i j := rfl

/-- Ensemble Kalman gain `K = A A^{\mathsf{T}} H^{\mathsf{T}} (H A A^{\mathsf{T}} H^{\mathsf{T}} +
 (M - 1)\Sigma_d)^{-1}` (Appendix B). -/
@[expose] noncomputable def etkfGain {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ) :
    Matrix ι ny ℝ :=
  A * Aᵀ * Hᵀ * (H * A * Aᵀ * Hᵀ + ((M : ℝ) - 1) • R)⁻¹

theorem etkfGain_def {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny] [DecidableEq ny]
    (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ) :
    etkfGain A H R = A * Aᵀ * Hᵀ * (H * A * Aᵀ * Hᵀ + ((M : ℝ) - 1) • R)⁻¹ := rfl

@[simp, grind =] theorem etkfGain_apply {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    (x : ι) (j : ny) :
    etkfGain A H R x j =
      (A * Aᵀ * Hᵀ * (H * A * Aᵀ * Hᵀ + ((M : ℝ) - 1) • R)⁻¹) x j := rfl

/-- ETKF analysis ensemble `\hat{\mathbf{x}}^{(n)} = \bar{\mathbf{x}}^f +
 K(\mathbf{d} - H\bar{\mathbf{x}}^f) + (A W)_{\cdot, n}` (Appendix B). -/
@[expose] noncomputable def etkfAnalysisEnsemble {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    (W : Matrix (Fin M) (Fin M) ℝ) (d : ny → ℝ) (n : Fin M) (x : ι) : ℝ :=
  let A := ProbabilityTheory.ensembleAnomalyMatrix xf
  ProbabilityTheory.ensembleMean xf x +
    (etkfGain A H R).mulVec (d - H.mulVec (ProbabilityTheory.ensembleMean xf)) x +
    (A * W) x n

theorem etkfAnalysisEnsemble_def {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    (W : Matrix (Fin M) (Fin M) ℝ) (d : ny → ℝ) :
    etkfAnalysisEnsemble xf H R W d = fun n x ↦
      let A := ProbabilityTheory.ensembleAnomalyMatrix xf
      ProbabilityTheory.ensembleMean xf x +
        (etkfGain A H R).mulVec (d - H.mulVec (ProbabilityTheory.ensembleMean xf)) x +
        (A * W) x n := rfl

@[simp, grind =] theorem etkfAnalysisEnsemble_apply {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    (W : Matrix (Fin M) (Fin M) ℝ) (d : ny → ℝ) (n : Fin M) (x : ι) :
    etkfAnalysisEnsemble xf H R W d n x =
      ProbabilityTheory.ensembleMean xf x +
        (etkfGain (ProbabilityTheory.ensembleAnomalyMatrix xf) H R).mulVec
          (d - H.mulVec (ProbabilityTheory.ensembleMean xf)) x +
        (ProbabilityTheory.ensembleAnomalyMatrix xf * W) x n := rfl

/-- Symmetry of `etkfTransformMatrix` whenever `\Sigma_d` is symmetric. -/
theorem etkfTransformMatrix_isSymm {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ) {R : Matrix ny ny ℝ}
    (hR : R.IsSymm) :
    (etkfTransformMatrix A H R).IsSymm := by
  rw [etkfTransformMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one]
  congr 1
  set S : Matrix ny ny ℝ := ((M : ℝ) - 1) • R + H * A * Aᵀ * Hᵀ
  have hS : Sᵀ = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_smul, hR.eq, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hS]
  simp only [Matrix.mul_assoc]

/-- Fixed-vector identity `T_{\mathrm{ETKF}} \mathbf{1}_M = \mathbf{1}_M` for `M ≥ 1`. -/
theorem etkfTransformMatrix_mulVec_ones {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (hM : 0 < M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ)
    (R : Matrix ny ny ℝ) :
    (etkfTransformMatrix (ProbabilityTheory.ensembleAnomalyMatrix xf) H R).mulVec
      (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ) := by
  have hA1 := ProbabilityTheory.ensembleAnomalyMatrix_mulVec_ones hM xf
  rw [etkfTransformMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hzero :
      ((ProbabilityTheory.ensembleAnomalyMatrix xf)ᵀ * Hᵀ *
        (((M : ℝ) - 1) • R + H * ProbabilityTheory.ensembleAnomalyMatrix xf *
          (ProbabilityTheory.ensembleAnomalyMatrix xf)ᵀ * Hᵀ)⁻¹ * H *
        ProbabilityTheory.ensembleAnomalyMatrix xf).mulVec (fun _ : Fin M ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_zero]
  rw [hzero, sub_zero]

/-- For `M ≥ 2` and `\Sigma_d \succ 0`, `etkfGain` equals `ProbabilityTheory.kalmanFilterGain`. -/
theorem etkfGain_eq_kalmanFilterGain {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (hM : 2 ≤ M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ)
    {R : Matrix ny ny ℝ} (hR : R.PosDef) :
    etkfGain (ProbabilityTheory.ensembleAnomalyMatrix xf) H R =
      ProbabilityTheory.kalmanFilterGain H R (ProbabilityTheory.ensembleCovarianceMatrix xf) := by
  have hc_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hc : (M : ℝ) - 1 ≠ 0 := hc_pos.ne'
  set c : ℝ := (M : ℝ) - 1
  set Pf := ProbabilityTheory.ensembleCovarianceMatrix xf
  set S : Matrix ny ny ℝ := ProbabilityTheory.kalmanInnovCov H R Pf
  have hS_pos : S.PosDef := ProbabilityTheory.posDef_kalmanInnovCov H
    (ProbabilityTheory.posSemidef_ensembleCovarianceMatrix hM xf) hR
  have hS_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pos.isUnit
  have hAA : ProbabilityTheory.ensembleAnomalyMatrix xf *
      (ProbabilityTheory.ensembleAnomalyMatrix xf)ᵀ = c • Pf :=
    (ProbabilityTheory.smul_ensembleCovarianceMatrix_eq_mul_transpose hM xf).symm
  have hS_eq : H * (c • Pf) * Hᵀ + c • R = c • S := by
    dsimp only [S]
    rw [ProbabilityTheory.kalmanInnovCov_def]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hinv_smul : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv S hS_unit, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  rw [etkfGain_def, ProbabilityTheory.kalmanFilterGain_def,
    Matrix.mul_assoc H (ProbabilityTheory.ensembleAnomalyMatrix xf) _, hAA]
  change (c • Pf) * Hᵀ * (H * (c • Pf) * Hᵀ + c • R)⁻¹ =
    Pf * Hᵀ * (H * Pf * Hᵀ + R)⁻¹
  rw [← ProbabilityTheory.kalmanInnovCov_def H R Pf]
  change (c • Pf) * Hᵀ * (H * (c • Pf) * Hᵀ + c • R)⁻¹ = Pf * Hᵀ * S⁻¹
  rw [hS_eq, hinv_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **ETKF analysis mean identity**: when `M ≥ 1` and `W \mathbf{1}_M = \mathbf{1}_M`,
the analysis mean equals `\bar{\mathbf{x}}^f + K(\mathbf{d} - H\bar{\mathbf{x}}^f)`. -/
theorem etkf_analysis_mean {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny] [DecidableEq ny]
    (hM : 0 < M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    {W : Matrix (Fin M) (Fin M) ℝ}
    (hW_ones : W.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ))
    (d : ny → ℝ) :
    ProbabilityTheory.ensembleMean (etkfAnalysisEnsemble xf H R W d) =
      ProbabilityTheory.ensembleMean xf +
        (etkfGain (ProbabilityTheory.ensembleAnomalyMatrix xf) H R).mulVec
          (d - H.mulVec (ProbabilityTheory.ensembleMean xf)) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hAW1 : (ProbabilityTheory.ensembleAnomalyMatrix xf * W).mulVec
      (fun _ : Fin M ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, hW_ones,
      ProbabilityTheory.ensembleAnomalyMatrix_mulVec_ones hM xf]
  ext x
  rw [ProbabilityTheory.ensembleMean_apply, Pi.add_apply]
  simp only [etkfAnalysisEnsemble_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_AW : ∑ n : Fin M, (ProbabilityTheory.ensembleAnomalyMatrix xf * W) x n = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAW1 x
  rw [hsum_AW, add_zero, ← mul_add, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul]

/-- **ETKF analysis anomaly transformation**: `A^a = A^f W` for `M ≥ 1` and
`W \mathbf{1}_M = \mathbf{1}_M`. -/
theorem etkf_analysis_anomaly {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny] [DecidableEq ny]
    (hM : 0 < M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ) (R : Matrix ny ny ℝ)
    {W : Matrix (Fin M) (Fin M) ℝ}
    (hW_ones : W.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ))
    (d : ny → ℝ) :
    ProbabilityTheory.ensembleAnomalyMatrix (etkfAnalysisEnsemble xf H R W d) =
      ProbabilityTheory.ensembleAnomalyMatrix xf * W := by
  ext x n
  rw [ProbabilityTheory.ensembleAnomalyMatrix_apply,
    etkf_analysis_mean hM xf H R hW_ones d,
    etkfAnalysisEnsemble_apply, Pi.add_apply]
  ring

/-- **ETKF transform matrix positivity**: for `M ≥ 2`, `\Sigma_d \succ 0`, and any
`(H A)^f`, the inverse precision matrix `(I_M + (M - 1)^{-1} A^{\mathsf{T}} H^{\mathsf{T}}
 \Sigma_d^{-1} H A)` is positive definite and `etkfTransformMatrix` equals its inverse and is
symmetric positive definite (Appendix B). -/
theorem etkfTransformMatrix_posDef {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ny] (hM : 2 ≤ M) (A : Matrix ι (Fin M) ℝ) (H : Matrix ny ι ℝ)
    {R : Matrix ny ny ℝ} (hR : R.PosDef) :
    (etkfTransformMatrix A H R).PosDef ∧
      etkfTransformMatrix A H R =
        (1 + ((M : ℝ) - 1)⁻¹ • ((H * A)ᵀ * R⁻¹ * (H * A)))⁻¹ := by
  have hc_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hc : (M : ℝ) - 1 ≠ 0 := hc_pos.ne'
  let c : ℝ := (M : ℝ) - 1
  have h1 : IsUnit (1 : Matrix (Fin M) (Fin M) ℝ) := isUnit_one
  have hRc : (c • R).PosDef := hR.smul hc_pos
  have hRcInv : (c • R)⁻¹ = c⁻¹ • R⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR.isUnit),
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hRinv : IsUnit (c • R)⁻¹ := by
    rw [Matrix.isUnit_nonsing_inv_iff]; exact hRc.isUnit
  have hHA : H * A * Aᵀ * Hᵀ = (H * A) * (1 : Matrix (Fin M) (Fin M) ℝ) * (H * A)ᵀ := by
    simp only [Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
  have hCap : IsUnit (((c • R)⁻¹)⁻¹ + (H * A) * (1 : Matrix (Fin M) (Fin M) ℝ)⁻¹ * (H * A)ᵀ) := by
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRc.isUnit),
      inv_one, ← hHA]
    have hPSD : (H * A * Aᵀ * Hᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_one, Matrix.mul_assoc] using
          (Matrix.PosSemidef.one (n := Fin M) (R := ℝ)).mul_mul_conjTranspose_same (H * A)
    exact (hRc.add_posSemidef hPSD).isUnit
  have hwood : (1 + (H * A)ᵀ * (c • R)⁻¹ * (H * A))⁻¹ =
      1 - Aᵀ * Hᵀ * (c • R + H * A * Aᵀ * Hᵀ)⁻¹ * H * A := by
    have hw := Matrix.add_mul_mul_inv_eq_sub (1 : Matrix (Fin M) (Fin M) ℝ) (H * A)ᵀ (c • R)⁻¹
      (H * A) h1 hRinv hCap
    rw [inv_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRc.isUnit)] at hw
    simpa only [Matrix.one_mul, Matrix.transpose_mul, Matrix.mul_assoc] using hw
  have hprec : (1 + c⁻¹ • ((H * A)ᵀ * R⁻¹ * (H * A))).PosDef := by
    refine Matrix.PosDef.one.add_posSemidef ?_
    have hquad : ((H * A)ᵀ * R⁻¹ * (H * A)).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR.inv.posSemidef.conjTranspose_mul_mul_same (H * A)
    exact hquad.smul (inv_nonneg.mpr hc_pos.le)
  have heq : etkfTransformMatrix A H R =
      (1 + c⁻¹ • ((H * A)ᵀ * R⁻¹ * (H * A)))⁻¹ := by
    rw [etkfTransformMatrix_def, ← hwood, hRcInv]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨by rw [heq]; exact hprec.inv, heq⟩

/-- Canonical symmetric square root `Q \Lambda^{1/2} Q^{\mathsf{T}}` of any real positive-definite
matrix `T` (Appendix B, analysis equation after (18)). -/
@[expose] noncomputable def symmMatrixSqrt {M : ℕ} (T : Matrix (Fin M) (Fin M) ℝ)
    (hT : T.IsHermitian) : Matrix (Fin M) (Fin M) ℝ :=
  (hT.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hT.eigenvalues i)) *
    (hT.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ

theorem symmMatrixSqrt_def {M : ℕ} (T : Matrix (Fin M) (Fin M) ℝ) (hT : T.IsHermitian) :
    symmMatrixSqrt T hT =
      (hT.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hT.eigenvalues i)) *
        (hT.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ := rfl

theorem symmMatrixSqrt_isSymm {M : ℕ} (T : Matrix (Fin M) (Fin M) ℝ) (hT : T.IsHermitian) :
    (symmMatrixSqrt T hT).IsSymm := by
  rw [symmMatrixSqrt_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem symmMatrixSqrt_sq {M : ℕ} {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.PosDef) :
    symmMatrixSqrt T hT.1 * (symmMatrixSqrt T hT.1)ᵀ = T := by
  have hsymm : (symmMatrixSqrt T hT.1).IsSymm := symmMatrixSqrt_isSymm T hT.1
  rw [hsymm.eq, symmMatrixSqrt_def]
  let U : Matrix (Fin M) (Fin M) ℝ := hT.1.eigenvectorUnitary
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (hT.1.eigenvalues i))
  have hUtU : Uᵀ * U = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hT.1.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hDD : D * D = Matrix.diagonal hT.1.eigenvalues := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Real.mul_self_sqrt (hT.eigenvalues_pos i).le]
    · simp [D, hij]
  have hspec := hT.1.spectral_theorem
  have hspec' : T = U * Matrix.diagonal hT.1.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hspec
  calc (U * D * Uᵀ) * (U * D * Uᵀ)
      = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = T := by rw [hDD, ← hspec']

theorem symmMatrixSqrt_mulVec_ones {M : ℕ} {T : Matrix (Fin M) (Fin M) ℝ} (hT : T.PosDef)
    (hT_ones : T.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ)) :
    (symmMatrixSqrt T hT.1).mulVec (fun _ : Fin M ↦ (1 : ℝ)) =
      fun _ : Fin M ↦ (1 : ℝ) := by
  let ones : Fin M → ℝ := fun _ ↦ 1
  let U : Matrix (Fin M) (Fin M) ℝ := hT.1.eigenvectorUnitary
  let v : Fin M → ℝ := Uᵀ.mulVec ones
  have hUtU : Uᵀ * U = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hT.1.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hUUt : U * Uᵀ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp hT.1.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hspec := hT.1.spectral_theorem
  have hspec' : T = U * Matrix.diagonal hT.1.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hspec
  have hv_eig : ∀ i : Fin M, hT.1.eigenvalues i * v i = v i := by
    have hmul : (Matrix.diagonal hT.1.eigenvalues).mulVec v = v := by
      calc (Matrix.diagonal hT.1.eigenvalues).mulVec v
          = (Uᵀ * U).mulVec ((Matrix.diagonal hT.1.eigenvalues).mulVec v) := by
              rw [hUtU, Matrix.one_mulVec]
        _ = Uᵀ.mulVec (U.mulVec ((Matrix.diagonal hT.1.eigenvalues).mulVec (Uᵀ.mulVec ones))) := by
              rw [← Matrix.mulVec_mulVec]
        _ = Uᵀ.mulVec ((U * Matrix.diagonal hT.1.eigenvalues * Uᵀ).mulVec ones) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = Uᵀ.mulVec (T.mulVec ones) := by rw [← hspec']
        _ = v := by rw [hT_ones]
    intro i
    have hi := congrFun hmul i
    simpa [Matrix.mulVec_diagonal] using hi
  have hv_sqrt : ∀ i : Fin M, Real.sqrt (hT.1.eigenvalues i) * v i = v i := by
    intro i
    by_cases hvi : v i = 0
    · simp [hvi]
    · have heig : hT.1.eigenvalues i = 1 := mul_right_cancel₀ hvi (by simpa using hv_eig i)
      simp [heig]
  have hdiag_sqrt :
      (Matrix.diagonal (fun i ↦ Real.sqrt (hT.1.eigenvalues i))).mulVec v = v := by
    ext i
    simpa [Matrix.mulVec_diagonal] using hv_sqrt i
  calc (symmMatrixSqrt T hT.1).mulVec ones
      = U.mulVec ((Matrix.diagonal (fun i ↦ Real.sqrt (hT.1.eigenvalues i))).mulVec v) := by
          rw [symmMatrixSqrt_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = U.mulVec v := by rw [hdiag_sqrt]
    _ = ones := by
        rw [show v = Uᵀ.mulVec ones from rfl, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]

/-- **ETKF posterior covariance theorem**: under `M ≥ 2`, `Σ_d \succ 0`,
`W W^{\mathsf{T}} = T_{\mathrm{ETKF}}`, and `W \mathbf{1}_M = \mathbf{1}_M`, the posterior sample
covariance equals `ProbabilityTheory.kalmanMeasUpdateCov`. -/
theorem etkf_analysis_covariance_eq_kalman {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ι] [DecidableEq ny] (hM : 2 ≤ M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ)
    {R : Matrix ny ny ℝ} (hR : R.PosDef) {W : Matrix (Fin M) (Fin M) ℝ}
    (hW_sq : W * Wᵀ = etkfTransformMatrix (ProbabilityTheory.ensembleAnomalyMatrix xf) H R)
    (hW_ones : W.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ))
    (d : ny → ℝ) :
    ProbabilityTheory.ensembleCovarianceMatrix (etkfAnalysisEnsemble xf H R W d) =
      ProbabilityTheory.kalmanMeasUpdateCov H R
        (ProbabilityTheory.ensembleCovarianceMatrix xf) := by
  have hMpos : 0 < M := by omega
  set A := ProbabilityTheory.ensembleAnomalyMatrix xf
  set Pf := ProbabilityTheory.ensembleCovarianceMatrix xf
  set c : ℝ := (M : ℝ) - 1
  rw [ProbabilityTheory.ensembleCovarianceMatrix_def,
    etkf_analysis_anomaly hMpos xf H R hW_ones d,
    Matrix.transpose_mul, ← Matrix.mul_assoc (A * W), Matrix.mul_assoc A W Wᵀ, hW_sq,
    etkfTransformMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub]
  have hPf_eq : c⁻¹ • (A * Aᵀ) = Pf :=
    (ProbabilityTheory.ensembleCovarianceMatrix_def xf).symm
  rw [hPf_eq]
  have hcomm : c • R + H * A * Aᵀ * Hᵀ = H * A * Aᵀ * Hᵀ + c • R := add_comm _ _
  rw [hcomm]
  have hsecond : c⁻¹ • (A * (Aᵀ * Hᵀ * (H * A * Aᵀ * Hᵀ + c • R)⁻¹ * H * A) * Aᵀ) =
      etkfGain A H R * H * Pf := by
    rw [etkfGain_def, ← hPf_eq]; dsimp only [c]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [hsecond, etkfGain_eq_kalmanFilterGain hM xf H hR,
    ProbabilityTheory.kalmanMeasUpdateCov_eq_sub]

/-- **ETKF Sherman–Morrison–Woodbury precision identity**: when `P^f \succ 0` and
`\Sigma_d \succ 0`, `(P^a)^{-1} = (P^f)^{-1} + H^{\mathsf{T}} \Sigma_d^{-1} H`. -/
theorem etkf_analysis_precision_woodbury {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ι] [DecidableEq ny] (hM : 2 ≤ M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ)
    {R : Matrix ny ny ℝ} (hR : R.PosDef)
    (hPf : (ProbabilityTheory.ensembleCovarianceMatrix xf).PosDef)
    {W : Matrix (Fin M) (Fin M) ℝ}
    (hW_sq : W * Wᵀ = etkfTransformMatrix (ProbabilityTheory.ensembleAnomalyMatrix xf) H R)
    (hW_ones : W.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ))
    (d : ny → ℝ) :
    (ProbabilityTheory.ensembleCovarianceMatrix (etkfAnalysisEnsemble xf H R W d))⁻¹ =
      (ProbabilityTheory.ensembleCovarianceMatrix xf)⁻¹ + Hᵀ * R⁻¹ * H := by
  rw [etkf_analysis_covariance_eq_kalman hM xf H hR hW_sq hW_ones d]
  exact ProbabilityTheory.inv_kalmanMeasUpdateCov_eq_precision H hPf hR

/-- **Unconditional ETKF analysis update via the spectral square root** `W = Q \Lambda^{1/2}
Q^{\mathsf{T}}`: for `M ≥ 2` and `\Sigma_d \succ 0`, `symmMatrixSqrt` of
`etkfTransformMatrix` satisfies `W \mathbf{1}_M = \mathbf{1}_M`, `W W^{\mathsf{T}} = T`, and the
exact Kalman posterior mean and covariance identities without extra hypotheses on `W`. -/
theorem etkf_spectral_update {M : ℕ} {ι ny : Type*} [Fintype ι] [Fintype ny]
    [DecidableEq ι] [DecidableEq ny] (hM : 2 ≤ M) (xf : Fin M → ι → ℝ) (H : Matrix ny ι ℝ)
    {R : Matrix ny ny ℝ} (hR : R.PosDef) (d : ny → ℝ) :
    let T := etkfTransformMatrix (ProbabilityTheory.ensembleAnomalyMatrix xf) H R
    let hT := etkfTransformMatrix_posDef hM (ProbabilityTheory.ensembleAnomalyMatrix xf) H hR
    let W := symmMatrixSqrt T hT.1.1
    ProbabilityTheory.ensembleMean (etkfAnalysisEnsemble xf H R W d) =
      ProbabilityTheory.ensembleMean xf +
        (etkfGain (ProbabilityTheory.ensembleAnomalyMatrix xf) H R).mulVec
          (d - H.mulVec (ProbabilityTheory.ensembleMean xf)) ∧
      ProbabilityTheory.ensembleCovarianceMatrix (etkfAnalysisEnsemble xf H R W d) =
        ProbabilityTheory.kalmanMeasUpdateCov H R
          (ProbabilityTheory.ensembleCovarianceMatrix xf) := by
  have hMpos : 0 < M := by omega
  dsimp only
  set T := etkfTransformMatrix (ProbabilityTheory.ensembleAnomalyMatrix xf) H R
  have hT := (etkfTransformMatrix_posDef hM (ProbabilityTheory.ensembleAnomalyMatrix xf) H hR).1
  set W := symmMatrixSqrt T hT.1
  have hT_ones : T.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ) :=
    etkfTransformMatrix_mulVec_ones hMpos xf H R
  have hW_ones : W.mulVec (fun _ : Fin M ↦ (1 : ℝ)) = fun _ : Fin M ↦ (1 : ℝ) :=
    symmMatrixSqrt_mulVec_ones hT hT_ones
  have hW_sq : W * Wᵀ = T := symmMatrixSqrt_sq hT
  exact ⟨etkf_analysis_mean hMpos xf H R hW_ones d,
    etkf_analysis_covariance_eq_kalman hM xf H hR hW_sq hW_ones d⟩

/-- **Joint Stommel 7D-to-4D ETKF instantiation**: combining `stommelObsMatrix` (`H`),
`obsErrCovDiag` (`\Sigma_d` with positive standard deviations), and `etkf_spectral_update` gives
an explicit posterior mean and Kalman covariance update on `M ≥ 2` augmented Stommel state
vectors. -/
theorem stommel_augmented_etkf_example {M : ℕ} (hM : 2 ≤ M)
    (xf : Fin M → Fin 7 → ℝ) {σTp σTe σSp σSe : ℝ}
    (hTp : σTp ≠ 0) (hTe : σTe ≠ 0) (hSp : σSp ≠ 0) (hSe : σSe ≠ 0)
    (d : Fin 4 → ℝ) :
    let H := stommelObsMatrix
    let R := obsErrCovDiag σTp σTe σSp σSe
    let hR := obsErrCovDiag_posDef hTp hTe hSp hSe
    let T := etkfTransformMatrix (ProbabilityTheory.ensembleAnomalyMatrix xf) H R
    let hT := etkfTransformMatrix_posDef hM (ProbabilityTheory.ensembleAnomalyMatrix xf) H hR
    let W := symmMatrixSqrt T hT.1.1
    ProbabilityTheory.ensembleMean (etkfAnalysisEnsemble xf H R W d) =
      ProbabilityTheory.ensembleMean xf +
        (etkfGain (ProbabilityTheory.ensembleAnomalyMatrix xf) H R).mulVec
          (d - H.mulVec (ProbabilityTheory.ensembleMean xf)) ∧
      ProbabilityTheory.ensembleCovarianceMatrix (etkfAnalysisEnsemble xf H R W d) =
        ProbabilityTheory.kalmanMeasUpdateCov H R
          (ProbabilityTheory.ensembleCovarianceMatrix xf) :=
  etkf_spectral_update hM xf stommelObsMatrix (obsErrCovDiag_posDef hTp hTe hSp hSe) d

/-- Unnormalized log-density `-\sum_i \log z_i -
 \frac{1}{2} \langle \log z - \mu, \Sigma^{-1} (\log z - \mu) \rangle` (Appendix B). -/
@[expose] noncomputable def logNormalLogDensityUnnorm {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (Pinv : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  -(∑ i : ι, Real.log (z i)) -
    (1 / 2 : ℝ) * dotProduct (fun i ↦ Real.log (z i) - μ i)
      (Pinv.mulVec (fun i ↦ Real.log (z i) - μ i))

theorem logNormalLogDensityUnnorm_def {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (Pinv : Matrix ι ι ℝ) (z : ι → ℝ) :
    logNormalLogDensityUnnorm μ Pinv z =
      -(∑ i : ι, Real.log (z i)) -
        (1 / 2 : ℝ) * dotProduct (fun i ↦ Real.log (z i) - μ i)
          (Pinv.mulVec (fun i ↦ Real.log (z i) - μ i)) := rfl

@[simp, grind =] theorem logNormalLogDensityUnnorm_apply {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (Pinv : Matrix ι ι ℝ) (z : ι → ℝ) :
    logNormalLogDensityUnnorm μ Pinv z =
      -(∑ i : ι, Real.log (z i)) -
        (1 / 2 : ℝ) * dotProduct (fun i ↦ Real.log (z i) - μ i)
          (Pinv.mulVec (fun i ↦ Real.log (z i) - μ i)) := rfl

/-- Multivariate log-normal mode `\exp(\mu - \Sigma \mathbf{1})` (Appendix B). -/
@[expose] noncomputable def logNormalMode {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) : ℝ :=
  Real.exp (μ i - (P.mulVec (fun _ ↦ 1)) i)

theorem logNormalMode_def {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) :
    logNormalMode μ P = fun i ↦ Real.exp (μ i - (P.mulVec (fun _ ↦ 1)) i) := rfl

@[simp, grind =] theorem logNormalMode_apply {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) :
    logNormalMode μ P i = Real.exp (μ i - (P.mulVec (fun _ ↦ 1)) i) := rfl

/-- Strict positivity of every coordinate of `logNormalMode`. -/
theorem logNormalMode_pos {ι : Type*} [Fintype ι]
    (μ : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) :
    0 < logNormalMode μ P i := Real.exp_pos _

private lemma logNormalLogDensityUnnorm_sub_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef) (z : ι → ℝ) :
    logNormalLogDensityUnnorm μ P⁻¹ (logNormalMode μ P) -
      logNormalLogDensityUnnorm μ P⁻¹ z =
      (1 / 2 : ℝ) * dotProduct
        (fun i ↦ Real.log (z i) - (μ i - (P.mulVec (fun _ ↦ 1)) i))
        (P⁻¹.mulVec (fun i ↦ Real.log (z i) - (μ i - (P.mulVec (fun _ ↦ 1)) i))) := by
  have hPinv_symm : P⁻¹.IsSymm := hP.inv.isHermitian.isSymm
  have hPinv_mul : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  set ones : ι → ℝ := fun _ ↦ 1
  set s : ι → ℝ := P.mulVec ones
  set u : ι → ℝ := fun i ↦ Real.log (z i) - μ i
  have hPinv_s : P⁻¹.mulVec s = ones := by
    rw [show s = P.mulVec ones from rfl, Matrix.mulVec_mulVec, hPinv_mul, Matrix.one_mulVec]
  have hmode_val : logNormalLogDensityUnnorm μ P⁻¹ (logNormalMode μ P) =
      -(∑ i : ι, (μ i - s i)) - (1 / 2 : ℝ) * dotProduct ones s := by
    rw [logNormalLogDensityUnnorm_apply]
    simp only [logNormalMode_apply, Real.log_exp]
    have hlog_eq : (fun i ↦ μ i - s i - μ i) = -s := by ext i; simp [Pi.neg_apply]
    rw [hlog_eq, Matrix.mulVec_neg, hPinv_s, neg_dotProduct, dotProduct_neg, neg_neg,
      dotProduct_comm]
  have hz_val : logNormalLogDensityUnnorm μ P⁻¹ z =
      -(∑ i : ι, (u i + μ i)) - (1 / 2 : ℝ) * dotProduct u (P⁻¹.mulVec u) := by
    rw [logNormalLogDensityUnnorm_apply]
    have hlog_eq : ∀ i : ι, Real.log (z i) = u i + μ i := fun i ↦ by simp [u]
    have hdiff_eq : (fun i ↦ Real.log (z i) - μ i) = u := rfl
    rw [hdiff_eq]; simp_rw [hlog_eq]
  have hus : (fun i ↦ Real.log (z i) - (μ i - s i)) = u + s := by
    ext i; simp only [Pi.add_apply, u]; ring
  rw [hus, Matrix.mulVec_add, hPinv_s, dotProduct_add, add_dotProduct, add_dotProduct]
  have hcross : dotProduct s (P⁻¹.mulVec u) = dotProduct u ones := by
    calc dotProduct s (P⁻¹.mulVec u)
        = dotProduct (Matrix.vecMul s P⁻¹) u := Matrix.dotProduct_mulVec s P⁻¹ u
      _ = dotProduct (P⁻¹.mulVec s) u := by rw [← Matrix.vecMul_transpose, hPinv_symm.eq]
      _ = dotProduct u ones := by rw [hPinv_s, dotProduct_comm]
  have hu_ones : dotProduct u ones = ∑ i : ι, u i := by simp [dotProduct, ones]
  have hsum_split : ∑ i : ι, (u i + μ i) = (∑ i : ι, u i) + ∑ i : ι, μ i :=
    Finset.sum_add_distrib
  have hsum_sub : ∑ i : ι, (μ i - s i) = (∑ i : ι, μ i) - ∑ i : ι, s i :=
    Finset.sum_sub_distrib (f := μ) (g := s)
  have hs_ones : dotProduct s ones = ∑ i : ι, s i := by simp [dotProduct, ones]
  have hones_s : dotProduct ones s = ∑ i : ι, s i := by rw [dotProduct_comm, hs_ones]
  rw [hmode_val, hz_val, hcross, hu_ones, hsum_split, hsum_sub, hs_ones, hones_s]
  ring

/-- **Strict global maximization at the multivariate log-normal mode**: for `\Sigma \succ 0`,
any strictly positive `z \in (0, \infty)^\iota` with `z ≠ logNormalMode \mu \Sigma` has strictly
smaller unnormalized log-density. -/
theorem logNormalLogDensityUnnorm_lt_mode_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef) {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    (hne : z ≠ logNormalMode μ P) :
    logNormalLogDensityUnnorm μ P⁻¹ z <
      logNormalLogDensityUnnorm μ P⁻¹ (logNormalMode μ P) := by
  have hv_ne : (fun i ↦ Real.log (z i) - (μ i - (P.mulVec (fun _ ↦ 1)) i)) ≠ 0 := by
    intro hv0
    apply hne
    ext i
    have hi : Real.log (z i) = μ i - (P.mulVec (fun _ ↦ 1)) i :=
      sub_eq_zero.mp (congrFun hv0 i)
    rw [logNormalMode_apply, ← hi, Real.exp_log (hz i)]
  have hpos : 0 < dotProduct
      (fun i ↦ Real.log (z i) - (μ i - (P.mulVec (fun _ ↦ 1)) i))
      (P⁻¹.mulVec (fun i ↦ Real.log (z i) - (μ i - (P.mulVec (fun _ ↦ 1)) i))) := by
    simpa only [star_trivial] using hP.inv.dotProduct_mulVec_pos hv_ne
  linarith [logNormalLogDensityUnnorm_sub_mode μ hP z]

/-- **Global maximization at the multivariate log-normal mode** (`\Sigma \succ 0`, `z > 0`). -/
theorem logNormalLogDensityUnnorm_le_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef) {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i) :
    logNormalLogDensityUnnorm μ P⁻¹ z ≤
      logNormalLogDensityUnnorm μ P⁻¹ (logNormalMode μ P) := by
  by_cases heq : z = logNormalMode μ P
  · rw [heq]
  · exact (logNormalLogDensityUnnorm_lt_mode_of_ne μ hP hz heq).le

/-- **Unique global maximizer characterization** at `logNormalMode μ \Sigma`. -/
theorem logNormalLogDensityUnnorm_eq_mode_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {P : Matrix ι ι ℝ} (hP : P.PosDef) {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i) :
    logNormalLogDensityUnnorm μ P⁻¹ z =
      logNormalLogDensityUnnorm μ P⁻¹ (logNormalMode μ P) ↔ z = logNormalMode μ P :=
  ⟨fun heq ↦ by_contra fun hne ↦ (logNormalLogDensityUnnorm_lt_mode_of_ne μ hP hz hne).ne heq,
    by rintro rfl; rfl⟩

end Papers.arxiv_2404_07134
