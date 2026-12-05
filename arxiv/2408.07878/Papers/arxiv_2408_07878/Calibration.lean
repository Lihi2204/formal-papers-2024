module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sridhar B Mudhangulla, Naveen K Rajarajan, Olugbenga Moses Anubi, "Passive Stability and Adaptive
Control of Teleoperated System using Wave Variables and Predictor Techniques", arXiv:2408.07878v1
(2024), https://arxiv.org/abs/2408.07878. Original paper copyright (c) 2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2408_07878.Defs

/-!
# Zero-Delay Wave Impedance Calibration (`arXiv:2408.07878`, Section 5.2)

This module formalizes the zero-delay impedance-matched wave-variable calibration results from
Section 5.2 of Sridhar B Mudhangulla, Naveen K Rajarajan, and Olugbenga Moses Anubi, *Passive
Stability and Adaptive Control of Teleoperated System using Wave Variables and Predictor
Techniques* (`arXiv:2408.07878v1`).

## Main declarations

- **General vector-space calibration (`ZeroDelayWaveCalibration`)**:
  - `Papers.arxiv_2408_07878.operatorOutput_eq_of_zeroDelay_impedanceMatched`: zero-delay
    reduction of the
    impedance-matched operator feedback law to `y_o = (b / 2) • x_o + (1 / 2) • y_r`.
  - `Papers.arxiv_2408_07878.remoteInput_eq_of_zeroDelay_impedanceMatched`: zero-delay reduction
    of the
    impedance-matched remote command law to `x_r = -(1 / (2 * b)) • y_r + (1 / 2) • x_o`.
  - `Papers.arxiv_2408_07878.operatorWaveEquiv_symm_snd_eq_of_zeroDelay`: derivation of the same
    closed-form
    operator output relation from the inverse scattering transform `operatorWaveEquiv.symm`.
  - `Papers.arxiv_2408_07878.operatorWaveEquiv_symm_terminated_iff`,
    `Papers.arxiv_2408_07878.remoteWaveEquiv_symm_terminated_iff`, and
    `Papers.arxiv_2408_07878.operatorWaveEquiv_symm_eq_remoteWaveEquiv_symm_of_zeroDelay`: exact
    equivalence
    between the terminated scattering equations and the impedance-matched wave relations, plus
    zero-delay port equality.
  - `Papers.arxiv_2408_07878.operatorOutput_sub_remoteOutput_eq`,
    `Papers.arxiv_2408_07878.impedance_calibration_iff`,
    `Papers.arxiv_2408_07878.impedance_calibration_of_zeroDelay_iff`, and
    `Papers.arxiv_2408_07878.impedance_calibration_of_operatorWaveEquiv_iff`: equilibrium-tracking
    equivalence `y_o = y_r ↔ b • x_o = y_r`.
  - `Papers.arxiv_2408_07878.impedance_unique_of_smul_eq`,
    `Papers.arxiv_2408_07878.impedance_unique_of_zeroDelay_matching`, and
    `Papers.arxiv_2408_07878.impedance_unique_of_operatorWaveEquiv_matching`: uniqueness of the
    matched
    impedance `b` whenever `x_o ≠ 0`.
- **Normed-space and inner-product calibration (`NormedAndInnerProductCalibration`)**:
  - `Papers.arxiv_2408_07878.norm_operatorOutput_sub_remoteOutput`: tracking-error norm identity.
  - `Papers.arxiv_2408_07878.impedance_eq_norm_div_of_zeroDelay_matching`: `b = ‖y_r‖ / ‖x_o‖`
    under
    zero-delay output matching.
  - `Papers.arxiv_2408_07878.wavePower_eq_zero_of_zeroDelay` and
    `Papers.arxiv_2408_07878.twoPortPower_terminated_eq_zero_of_zeroDelay`: zero net wave and
    terminated
    port power under zero delay.
  - `Papers.arxiv_2408_07878.impedance_eq_inner_div_norm_sq_of_zeroDelay_matching`: inner-product
    formula
    `b = ⟪x_o, y_r⟫_ℝ / ‖x_o‖ ^ 2`.
- **Scalar specialization (`ScalarCalibration`)**:
  - `Papers.arxiv_2408_07878.scalar_operatorOutput_eq_of_zeroDelay_impedanceMatched`,
    `Papers.arxiv_2408_07878.scalar_impedance_calibration_iff`,
    `Papers.arxiv_2408_07878.scalar_impedance_eq_div_of_zeroDelay_matching`,
    `Papers.arxiv_2408_07878.scalar_impedance_existsUnique_of_pos`, and
    `Papers.arxiv_2408_07878.scalar_calibrated_output_mem_Icc`.
- **Experimental calibration witnesses (`ExperimentalWitnesses`)**:
  - `Papers.arxiv_2408_07878.experimental_impedance_calibration_7_5`: exact scalar calibration
    witness for
    `b = 7.5 = 15 / 2` at `x_o = 1`, `y_o = y_r = 7.5`.
  - `Papers.arxiv_2408_07878.experimental_f1_tenth_calibration_fin2`: two-channel witness on
    `EuclideanSpace ℝ (Fin 2)` modeling `(throttle, steering)` and `(linear_velocity,
    angular_velocity)`.
  - `Papers.arxiv_2408_07878.experimental_half_input_scaling_7_5`: half-maximum step-input scaling
    witness
    (`x_o = 0.5 ↦ 3.75` under `b = 7.5`) alongside comparison with the Case 1 empirical `3.5 m/s`
    equilibrium.

## Source correspondence

- `main.tex` (`arXiv:2408.07878v1`):
  - Section 3.2 (Eq. (4), lines 115–137) and Section 4 (Eq. (9), lines 231–237).
  - Section 5.2 (lines 317–324, especially line 321): impedance calibration `b = 7.5` on the
    F1/10th experimental platform (`x_o = 1`, `y_o = y_r = 7.5`).
  - Section 5.2.1 Case 1 (line 329): zero-delay half-amplitude step input.
-/

@[expose] public section

namespace Papers.arxiv_2408_07878

open scoped InnerProductSpace

/-! ### 1. Zero-Delay Impedance-Matched Calibration on Real Vector Spaces -/

section ZeroDelayWaveCalibration

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Under zero-delay wave transmission (`v_o = u_r`) and the impedance-matched wave relations
`u_r = waveAlpha b • y_r` and `y_o = (b / 2) • x_o + waveBeta b • v_o` with `0 < b`, the
operator feedback simplifies to `y_o = (b / 2) • x_o + (1 / 2) • y_r`. -/
theorem operatorOutput_eq_of_zeroDelay_impedanceMatched
    {b : ℝ} (hb : 0 < b) {x_o y_o u_r v_o y_r : E}
    (hur : u_r = waveAlpha b • y_r) (hzd : v_o = u_r)
    (hyo : y_o = (b / 2 : ℝ) • x_o + waveBeta b • v_o) :
    y_o = (b / 2 : ℝ) • x_o + (1 / 2 : ℝ) • y_r := by
  rw [hyo, hzd, hur, smul_smul, mul_comm (waveBeta b) (waveAlpha b), waveAlpha_mul_waveBeta hb]

/-- Under zero-delay wave transmission (`v_r = u_o`) and the impedance-matched wave relations
`u_o = waveBeta b • x_o` and `x_r = -(1 / (2 * b)) • y_r + waveAlpha b • v_r` with `0 < b`, the
remote input simplifies to `x_r = -(1 / (2 * b)) • y_r + (1 / 2) • x_o`. -/
theorem remoteInput_eq_of_zeroDelay_impedanceMatched
    {b : ℝ} (hb : 0 < b) {x_o u_o x_r v_r y_r : E}
    (huo : u_o = waveBeta b • x_o) (hzd : v_r = u_o)
    (hxr : x_r = -(1 / (2 * b) : ℝ) • y_r + waveAlpha b • v_r) :
    x_r = -(1 / (2 * b) : ℝ) • y_r + (1 / 2 : ℝ) • x_o := by
  rw [hxr, hzd, huo, smul_smul, waveAlpha_mul_waveBeta hb]

/-- Direct derivation from the inverse operator scattering map `(operatorWaveEquiv hb).symm`: when
`y_o = ((operatorWaveEquiv hb).symm (u_o, v_o)).2`, `u_o = waveBeta b • x_o`,
`u_r = waveAlpha b • y_r`, and zero delay `v_o = u_r` holds (`0 < b`), the operator feedback
satisfies `y_o = (b / 2) • x_o + (1 / 2) • y_r`. -/
theorem operatorWaveEquiv_symm_snd_eq_of_zeroDelay
    {b : ℝ} (hb : 0 < b) {x_o y_o u_o v_o u_r y_r : E}
    (hyo : y_o = ((operatorWaveEquiv hb).symm (u_o, v_o)).2)
    (huo : u_o = waveBeta b • x_o)
    (hur : u_r = waveAlpha b • y_r)
    (hzd : v_o = u_r) :
    y_o = (b / 2 : ℝ) • x_o + (1 / 2 : ℝ) • y_r := by
  rw [hyo, operatorWaveEquiv_symm_apply]
  dsimp only
  rw [huo, hzd, hur, smul_smul, smul_smul, ← sq, waveBeta_sq hb,
    mul_comm (waveBeta b) (waveAlpha b), waveAlpha_mul_waveBeta hb]

private theorem waveBeta_div_self_eq_waveAlpha {b : ℝ} (hb : 0 < b) :
    (1 / b) * waveBeta b = waveAlpha b := by
  have hba : waveBeta b / waveAlpha b = b := waveBeta_div_waveAlpha hb
  have ha : waveAlpha b ≠ 0 := waveAlpha_ne_zero hb
  have hbne : b ≠ 0 := hb.ne'
  calc
    (1 / b) * waveBeta b = (1 / b) * (b * waveAlpha b) := by
      congr 1
      exact (div_eq_iff ha).mp hba
    _ = waveAlpha b := by field_simp [hbne]

private theorem mul_waveAlpha_eq_waveBeta {b : ℝ} (hb : 0 < b) :
    b * waveAlpha b = waveBeta b := by
  have hba : waveBeta b / waveAlpha b = b := waveBeta_div_waveAlpha hb
  have ha : waveAlpha b ≠ 0 := waveAlpha_ne_zero hb
  exact ((div_eq_iff ha).mp hba).symm

/-- Equivalence between the impedance-terminated operator-end inverse scattering equation
`(operatorWaveEquiv hb).symm (u_o, v_o) = (x_o - (1 / b) • y_o, y_o)` and the impedance-matched
operator wave relations `u_o = waveBeta b • x_o` and `y_o = (b / 2) • x_o + waveBeta b • v_o` for
`0 < b`. -/
theorem operatorWaveEquiv_symm_terminated_iff
    {b : ℝ} (hb : 0 < b) (x_o y_o u_o v_o : E) :
    (operatorWaveEquiv hb).symm (u_o, v_o) = (x_o - (1 / b) • y_o, y_o) ↔
      u_o = waveBeta b • x_o ∧ y_o = (b / 2 : ℝ) • x_o + waveBeta b • v_o := by
  rw [operatorWaveEquiv_symm_apply, Prod.ext_iff]
  dsimp
  have hdiv : (1 / b) * waveBeta b = waveAlpha b := waveBeta_div_self_eq_waveAlpha hb
  have hαβ : 2 * waveAlpha b * waveBeta b = 1 := two_mul_waveAlpha_mul_waveBeta hb
  have hβsq : waveBeta b * waveBeta b = b / 2 := by rw [← sq, waveBeta_sq hb]
  have hbne : b ≠ 0 := hb.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : waveAlpha b • u_o - waveAlpha b • v_o =
        x_o - waveAlpha b • u_o - waveAlpha b • v_o := by
      calc
        waveAlpha b • u_o - waveAlpha b • v_o = x_o - (1 / b) • y_o := h1
        _ = x_o - (1 / b) • (waveBeta b • u_o + waveBeta b • v_o) := by rw [← h2]
        _ = x_o - (((1 / b) * waveBeta b) • u_o + ((1 / b) * waveBeta b) • v_o) := by
          rw [smul_add, smul_smul, smul_smul]
        _ = x_o - waveAlpha b • u_o - waveAlpha b • v_o := by
          rw [hdiv, sub_sub]
    have h2α : (2 * waveAlpha b) • u_o = x_o := by
      have hadd : waveAlpha b • u_o + waveAlpha b • u_o = x_o := by
        calc
          waveAlpha b • u_o + waveAlpha b • u_o
              = (waveAlpha b • u_o - waveAlpha b • v_o) +
                  (waveAlpha b • u_o + waveAlpha b • v_o) := by abel
          _ = (x_o - waveAlpha b • u_o - waveAlpha b • v_o) +
                  (waveAlpha b • u_o + waveAlpha b • v_o) := by rw [h1']
          _ = x_o := by abel
      calc
        (2 * waveAlpha b) • u_o = (waveAlpha b + waveAlpha b) • u_o := by ring_nf
        _ = waveAlpha b • u_o + waveAlpha b • u_o := add_smul _ _ _
        _ = x_o := hadd
    have huo : u_o = waveBeta b • x_o := by
      calc
        u_o = (1 : ℝ) • u_o := (one_smul ℝ u_o).symm
        _ = (waveBeta b * (2 * waveAlpha b)) • u_o := by
          have hmul : waveBeta b * (2 * waveAlpha b) = 1 := by linarith
          rw [hmul]
        _ = waveBeta b • ((2 * waveAlpha b) • u_o) := (smul_smul _ _ _).symm
        _ = waveBeta b • x_o := by rw [h2α]
    refine ⟨huo, ?_⟩
    rw [← h2, huo, smul_smul, hβsq]
  · rintro ⟨huo, hyo⟩
    refine ⟨?_, ?_⟩
    · rw [huo, hyo, smul_smul, waveAlpha_mul_waveBeta hb, smul_add, smul_smul, smul_smul, hdiv]
      have hcoef : (1 / b) * (b / 2) = 1 / 2 := by field_simp [hbne]
      rw [hcoef]
      calc
        (1 / 2 : ℝ) • x_o - waveAlpha b • v_o
            = (1 : ℝ) • x_o - (1 / 2 : ℝ) • x_o - waveAlpha b • v_o := by
              have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
              rw [← sub_smul, this]
        _ = x_o - ((1 / 2 : ℝ) • x_o + waveAlpha b • v_o) := by
              rw [one_smul, sub_sub]
    · rw [huo, smul_smul, hβsq, hyo]

/-- Equivalence between the impedance-terminated remote-end inverse scattering equation
`(remoteWaveEquiv hb).symm (u_r, v_r) = (x_r, y_r + b • x_r)` and the impedance-matched remote
wave relations `u_r = waveAlpha b • y_r` and `x_r = -(1 / (2 * b)) • y_r + waveAlpha b • v_r` for
`0 < b`. -/
theorem remoteWaveEquiv_symm_terminated_iff
    {b : ℝ} (hb : 0 < b) (x_r y_r u_r v_r : E) :
    (remoteWaveEquiv hb).symm (u_r, v_r) = (x_r, y_r + b • x_r) ↔
      u_r = waveAlpha b • y_r ∧ x_r = -(1 / (2 * b) : ℝ) • y_r + waveAlpha b • v_r := by
  rw [remoteWaveEquiv_symm_apply, Prod.ext_iff]
  dsimp
  have hmul : b * waveAlpha b = waveBeta b := mul_waveAlpha_eq_waveBeta hb
  have hαβ : 2 * waveAlpha b * waveBeta b = 1 := two_mul_waveAlpha_mul_waveBeta hb
  have hαsq : waveAlpha b * waveAlpha b = 1 / (2 * b) := by rw [← sq, waveAlpha_sq hb]
  have hbne : b ≠ 0 := hb.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : waveBeta b • u_r + waveBeta b • v_r =
        y_r - waveBeta b • u_r + waveBeta b • v_r := by
      calc
        waveBeta b • u_r + waveBeta b • v_r = y_r + b • x_r := h2
        _ = y_r + b • (-(waveAlpha b • u_r) + waveAlpha b • v_r) := by rw [← h1]
        _ = y_r + (-((b * waveAlpha b) • u_r) + (b * waveAlpha b) • v_r) := by
          rw [smul_add, smul_neg, smul_smul, smul_smul]
        _ = y_r - waveBeta b • u_r + waveBeta b • v_r := by
          rw [hmul, sub_eq_add_neg, add_assoc]
    have h2β : (2 * waveBeta b) • u_r = y_r := by
      have hadd : waveBeta b • u_r + waveBeta b • u_r = y_r := by
        calc
          waveBeta b • u_r + waveBeta b • u_r
              = (waveBeta b • u_r + waveBeta b • v_r) -
                  (waveBeta b • v_r - waveBeta b • u_r) := by abel
          _ = (y_r - waveBeta b • u_r + waveBeta b • v_r) -
                  (waveBeta b • v_r - waveBeta b • u_r) := by rw [h2']
          _ = y_r := by abel
      calc
        (2 * waveBeta b) • u_r = (waveBeta b + waveBeta b) • u_r := by ring_nf
        _ = waveBeta b • u_r + waveBeta b • u_r := add_smul _ _ _
        _ = y_r := hadd
    have hur : u_r = waveAlpha b • y_r := by
      calc
        u_r = (1 : ℝ) • u_r := (one_smul ℝ u_r).symm
        _ = (waveAlpha b * (2 * waveBeta b)) • u_r := by
          have hmul1 : waveAlpha b * (2 * waveBeta b) = 1 := by linarith
          rw [hmul1]
        _ = waveAlpha b • ((2 * waveBeta b) • u_r) := (smul_smul _ _ _).symm
        _ = waveAlpha b • y_r := by rw [h2β]
    refine ⟨hur, ?_⟩
    rw [← h1, hur, smul_smul, hαsq, ← neg_smul]
  · rintro ⟨hur, hxr⟩
    refine ⟨?_, ?_⟩
    · rw [hur, smul_smul, hαsq, ← neg_smul, hxr]
    · rw [hur, hxr, smul_smul, mul_comm (waveBeta b) (waveAlpha b), waveAlpha_mul_waveBeta hb,
        smul_add, smul_smul, smul_smul, hmul]
      have hcoef : b * -(1 / (2 * b)) = -(1 / 2) := by field_simp [hbne]
      rw [hcoef]
      calc
        (1 / 2 : ℝ) • y_r + waveBeta b • v_r
            = (1 : ℝ) • y_r - (1 / 2 : ℝ) • y_r + waveBeta b • v_r := by
              have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
              rw [← sub_smul, this]
        _ = y_r + ((-(1 / 2 : ℝ)) • y_r + waveBeta b • v_r) := by
              rw [one_smul, neg_smul, sub_eq_add_neg, add_assoc]

/-- Under zero-delay wave transmission (`v_o = u_r` and `v_r = u_o`), the operator and remote
inverse wave scattering maps yield identical port pairs. -/
theorem operatorWaveEquiv_symm_eq_remoteWaveEquiv_symm_of_zeroDelay
    {b : ℝ} (hb : 0 < b) {u_o v_o u_r v_r : E} (hvo : v_o = u_r) (hvr : v_r = u_o) :
    (operatorWaveEquiv hb).symm (u_o, v_o) = (remoteWaveEquiv hb).symm (u_r, v_r) := by
  subst hvo
  subst hvr
  ext <;> simp only [operatorWaveEquiv_symm_apply, remoteWaveEquiv_symm_apply] <;> abel

/-- Tracking-error identity for the zero-delay impedance-matched operator output relation:
if `y_o = (b / 2) • x_o + (1 / 2) • y_r`, then `y_o - y_r = (1 / 2) • (b • x_o - y_r)`. -/
theorem operatorOutput_sub_remoteOutput_eq
    {b : ℝ} {x_o y_o y_r : E} (hyo : y_o = (b / 2 : ℝ) • x_o + (1 / 2 : ℝ) • y_r) :
    y_o - y_r = (1 / 2 : ℝ) • (b • x_o - y_r) := by
  rw [hyo, smul_sub, smul_smul]
  have hmul : (1 / 2 : ℝ) * b = b / 2 := by ring
  rw [hmul]
  have hsub : (1 / 2 : ℝ) • y_r - y_r = -((1 / 2 : ℝ) • y_r) := by
    calc
      (1 / 2 : ℝ) • y_r - y_r = (1 / 2 : ℝ) • y_r - (1 : ℝ) • y_r := by rw [one_smul]
      _ = (1 / 2 - 1 : ℝ) • y_r := (sub_smul _ _ _).symm
      _ = (-(1 / 2 : ℝ)) • y_r := by norm_num
      _ = -((1 / 2 : ℝ) • y_r) := neg_smul _ _
  calc
    (b / 2 : ℝ) • x_o + (1 / 2 : ℝ) • y_r - y_r
        = (b / 2 : ℝ) • x_o + ((1 / 2 : ℝ) • y_r - y_r) := add_sub_assoc _ _ _
    _ = (b / 2 : ℝ) • x_o - (1 / 2 : ℝ) • y_r := by rw [hsub, sub_eq_add_neg]

/-- Equilibrium-tracking impedance calibration equivalence: whenever
`y_o = (b / 2) • x_o + (1 / 2) • y_r`, the operator feedback matches the remote output
(`y_o = y_r`) if and only if `b • x_o = y_r`. -/
theorem impedance_calibration_iff
    {b : ℝ} {x_o y_o y_r : E} (hyo : y_o = (b / 2 : ℝ) • x_o + (1 / 2 : ℝ) • y_r) :
    y_o = y_r ↔ b • x_o = y_r := by
  rw [← sub_eq_zero, operatorOutput_sub_remoteOutput_eq hyo, smul_eq_zero, sub_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]

/-- Zero-delay impedance calibration equivalence directly from the impedance-matched wave
equations (`u_r = waveAlpha b • y_r`, `v_o = u_r`, `y_o = (b / 2) • x_o + waveBeta b • v_o`) for
`0 < b`: `y_o = y_r ↔ b • x_o = y_r`. -/
theorem impedance_calibration_of_zeroDelay_iff
    {b : ℝ} (hb : 0 < b) {x_o y_o u_r v_o y_r : E}
    (hur : u_r = waveAlpha b • y_r) (hzd : v_o = u_r)
    (hyo : y_o = (b / 2 : ℝ) • x_o + waveBeta b • v_o) :
    y_o = y_r ↔ b • x_o = y_r :=
  impedance_calibration_iff (operatorOutput_eq_of_zeroDelay_impedanceMatched hb hur hzd hyo)

/-- Zero-delay impedance calibration equivalence via `(operatorWaveEquiv hb).symm` for `0 < b`:
when `y_o = ((operatorWaveEquiv hb).symm (u_o, v_o)).2`, `u_o = waveBeta b • x_o`,
`u_r = waveAlpha b • y_r`, and `v_o = u_r`, we have `y_o = y_r ↔ b • x_o = y_r`. -/
theorem impedance_calibration_of_operatorWaveEquiv_iff
    {b : ℝ} (hb : 0 < b) {x_o y_o u_o v_o u_r y_r : E}
    (hyo : y_o = ((operatorWaveEquiv hb).symm (u_o, v_o)).2)
    (huo : u_o = waveBeta b • x_o) (hur : u_r = waveAlpha b • y_r) (hzd : v_o = u_r) :
    y_o = y_r ↔ b • x_o = y_r :=
  impedance_calibration_iff (operatorWaveEquiv_symm_snd_eq_of_zeroDelay hb hyo huo hur hzd)

/-- Uniqueness of the scalar multiplier `b` in `b • x_o = y_r` whenever `x_o ≠ 0`. -/
theorem impedance_unique_of_smul_eq
    {x_o y_r : E} (hx : x_o ≠ 0) {b b' : ℝ} (hb : b • x_o = y_r) (hb' : b' • x_o = y_r) :
    b' = b := by
  have hsub : (b' - b) • x_o = 0 := by rw [sub_smul, hb', hb, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hx

/-- Uniqueness of the calibrated impedance `b` under zero-delay impedance-matched output matching:
if `x_o ≠ 0` and `b • x_o = y_r`, then any `b' > 0` satisfying the zero-delay wave relations with
`y_o' = y_r` must equal `b`. -/
theorem impedance_unique_of_zeroDelay_matching
    {x_o y_r : E} (hx : x_o ≠ 0) {b b' : ℝ} (hb' : 0 < b') {y_o' u_r' v_o' : E}
    (hm : b • x_o = y_r) (hur' : u_r' = waveAlpha b' • y_r) (hzd' : v_o' = u_r')
    (hyo' : y_o' = (b' / 2 : ℝ) • x_o + waveBeta b' • v_o') (heq' : y_o' = y_r) :
    b' = b :=
  impedance_unique_of_smul_eq hx hm
    ((impedance_calibration_of_zeroDelay_iff hb' hur' hzd' hyo').mp heq')

/-- Uniqueness of the calibrated impedance `b` under zero-delay output matching via
`(operatorWaveEquiv hb').symm`: if `x_o ≠ 0` and `b • x_o = y_r`, then any `b' > 0` producing
`y_o' = y_r` from `u_o' = waveBeta b' • x_o` and `v_o' = u_r' = waveAlpha b' • y_r` equals `b`. -/
theorem impedance_unique_of_operatorWaveEquiv_matching
    {x_o y_r : E} (hx : x_o ≠ 0) {b b' : ℝ} (hb' : 0 < b') {y_o' u_o' v_o' u_r' : E}
    (hm : b • x_o = y_r) (hyo' : y_o' = ((operatorWaveEquiv hb').symm (u_o', v_o')).2)
    (huo' : u_o' = waveBeta b' • x_o) (hur' : u_r' = waveAlpha b' • y_r) (hzd' : v_o' = u_r')
    (heq' : y_o' = y_r) :
    b' = b :=
  impedance_unique_of_smul_eq hx hm
    ((impedance_calibration_of_operatorWaveEquiv_iff hb' hyo' huo' hur' hzd').mp heq')

end ZeroDelayWaveCalibration

/-! ### 2. Normed-Space and Inner-Product Calibration Formulas -/

section NormedAndInnerProductCalibration

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm of the zero-delay tracking error: if `y_o = (b / 2) • x_o + (1 / 2) • y_r`, then
`‖y_o - y_r‖ = (1 / 2) * ‖b • x_o - y_r‖`. -/
theorem norm_operatorOutput_sub_remoteOutput
    {b : ℝ} {x_o y_o y_r : E} (hyo : y_o = (b / 2 : ℝ) • x_o + (1 / 2 : ℝ) • y_r) :
    ‖y_o - y_r‖ = (1 / 2 : ℝ) * ‖b • x_o - y_r‖ := by
  rw [operatorOutput_sub_remoteOutput_eq hyo, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Norm-ratio formula for the matched impedance in a normed real vector space: when `0 < b`,
`x_o ≠ 0`, and the zero-delay impedance-matched system tracks `y_o = y_r`, we have
`b = ‖y_r‖ / ‖x_o‖`. -/
theorem impedance_eq_norm_div_of_zeroDelay_matching
    {b : ℝ} (hb : 0 < b) {x_o y_o u_r v_o y_r : E} (hx : x_o ≠ 0)
    (hur : u_r = waveAlpha b • y_r) (hzd : v_o = u_r)
    (hyo : y_o = (b / 2 : ℝ) • x_o + waveBeta b • v_o) (heq : y_o = y_r) :
    b = ‖y_r‖ / ‖x_o‖ := by
  have hm : b • x_o = y_r := (impedance_calibration_of_zeroDelay_iff hb hur hzd hyo).mp heq
  have hnorm : ‖y_r‖ = b * ‖x_o‖ := by
    rw [← hm, norm_smul, Real.norm_of_nonneg hb.le]
  have hxnorm : ‖x_o‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [hnorm, mul_div_cancel_right₀ b hxnorm]

end NormedSpace

section WavePowerZeroDelay

variable {E : Type*} [NormedAddCommGroup E]

/-- Under zero-delay wave transmission (`v_o = u_r` and `v_r = u_o`), the instantaneous two-port
wave power vanishes identically. -/
theorem wavePower_eq_zero_of_zeroDelay
    {u_o v_o u_r v_r : ℝ → E}
    (hvo : ∀ t : ℝ, v_o t = u_r t) (hvr : ∀ t : ℝ, v_r t = u_o t) (t : ℝ) :
    wavePower u_o v_o u_r v_r t = 0 := by
  rw [wavePower_apply, hvo t, hvr t]
  ring

end WavePowerZeroDelay

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product Rayleigh formula for the matched impedance in a real inner product space: when
`0 < b`, `x_o ≠ 0`, and the zero-delay impedance-matched system tracks `y_o = y_r`, we have
`b = ⟪x_o, y_r⟫_ℝ / ‖x_o‖ ^ 2`. -/
theorem impedance_eq_inner_div_norm_sq_of_zeroDelay_matching
    {b : ℝ} (hb : 0 < b) {x_o y_o u_r v_o y_r : E} (hx : x_o ≠ 0)
    (hur : u_r = waveAlpha b • y_r) (hzd : v_o = u_r)
    (hyo : y_o = (b / 2 : ℝ) • x_o + waveBeta b • v_o) (heq : y_o = y_r) :
    b = ⟪x_o, y_r⟫_ℝ / ‖x_o‖ ^ 2 := by
  have hm : b • x_o = y_r := (impedance_calibration_of_zeroDelay_iff hb hur hzd hyo).mp heq
  have hinner : ⟪x_o, y_r⟫_ℝ = b * ‖x_o‖ ^ 2 := by
    rw [← hm, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hxsq : ‖x_o‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [hinner, mul_div_cancel_right₀ b hxsq]

/-- Under zero-delay wave transmission and the impedance-matched wave relations, the net two-port
power flow across the terminated operator and remote ports vanishes identically. -/
theorem twoPortPower_terminated_eq_zero_of_zeroDelay
    {b : ℝ} (hb : 0 < b) {x_o y_o x_r y_r u_o v_o u_r v_r : ℝ → E}
    (huo : ∀ t : ℝ, u_o t = waveBeta b • x_o t)
    (hur : ∀ t : ℝ, u_r t = waveAlpha b • y_r t)
    (hvo : ∀ t : ℝ, v_o t = u_r t)
    (hvr : ∀ t : ℝ, v_r t = u_o t)
    (hyo : ∀ t : ℝ, y_o t = (b / 2 : ℝ) • x_o t + waveBeta b • v_o t)
    (hxr : ∀ t : ℝ, x_r t = -(1 / (2 * b) : ℝ) • y_r t + waveAlpha b • v_r t)
    (t : ℝ) :
    twoPortPower (fun s ↦ x_o s - (1 / b) • y_o s) y_o x_r (fun s ↦ y_r s + b • x_r s) t = 0 := by
  have ho : (operatorWaveEquiv hb).symm (u_o t, v_o t) = (x_o t - (1 / b) • y_o t, y_o t) :=
    (operatorWaveEquiv_symm_terminated_iff hb (x_o t) (y_o t) (u_o t) (v_o t)).mpr
      ⟨huo t, hyo t⟩
  have hr : (remoteWaveEquiv hb).symm (u_r t, v_r t) = (x_r t, y_r t + b • x_r t) :=
    (remoteWaveEquiv_symm_terminated_iff hb (x_r t) (y_r t) (u_r t) (v_r t)).mpr
      ⟨hur t, hxr t⟩
  have hport : (x_o t - (1 / b) • y_o t, y_o t) = (x_r t, y_r t + b • x_r t) := by
    rw [← ho, ← hr]
    exact operatorWaveEquiv_symm_eq_remoteWaveEquiv_symm_of_zeroDelay hb (hvo t) (hvr t)
  rcases Prod.ext_iff.mp hport with ⟨hx_eq, hy_eq⟩
  dsimp at hx_eq hy_eq
  rw [twoPortPower_apply, hx_eq, hy_eq, sub_self]

end InnerProduct

end NormedAndInnerProductCalibration

/-! ### 3. Scalar Specialization (`ℝ`) -/

section ScalarCalibration

/-- Scalar specialization of `operatorOutput_eq_of_zeroDelay_impedanceMatched` on `ℝ`. -/
theorem scalar_operatorOutput_eq_of_zeroDelay_impedanceMatched
    {b : ℝ} (hb : 0 < b) {x_o y_o u_r v_o y_r : ℝ}
    (hur : u_r = waveAlpha b * y_r) (hzd : v_o = u_r)
    (hyo : y_o = (b / 2) * x_o + waveBeta b * v_o) :
    y_o = (b / 2) * x_o + (1 / 2) * y_r :=
  operatorOutput_eq_of_zeroDelay_impedanceMatched hb hur hzd hyo

/-- Scalar specialization of `impedance_calibration_iff` on `ℝ`. -/
theorem scalar_impedance_calibration_iff
    {b x_o y_o y_r : ℝ} (hyo : y_o = (b / 2) * x_o + (1 / 2) * y_r) :
    y_o = y_r ↔ b * x_o = y_r :=
  impedance_calibration_iff (E := ℝ) hyo

/-- Scalar impedance formula `b = y_r / x_o` under zero-delay output matching for `0 < b` and
`x_o ≠ 0`. -/
theorem scalar_impedance_eq_div_of_zeroDelay_matching
    {b : ℝ} (hb : 0 < b) {x_o y_o u_r v_o y_r : ℝ} (hx : x_o ≠ 0)
    (hur : u_r = waveAlpha b * y_r) (hzd : v_o = u_r)
    (hyo : y_o = (b / 2) * x_o + waveBeta b * v_o) (heq : y_o = y_r) :
    b = y_r / x_o := by
  have hm : b * x_o = y_r :=
    (scalar_impedance_calibration_iff
      (scalar_operatorOutput_eq_of_zeroDelay_impedanceMatched hb hur hzd hyo)).mp heq
  exact (eq_div_iff hx).mpr hm

/-- Existence and uniqueness of the calibrated positive wave impedance `b` for strictly positive
scalar operator input `x_o` and remote output `y_r`. -/
theorem scalar_impedance_existsUnique_of_pos
    {x_o y_r : ℝ} (hx : 0 < x_o) (hy : 0 < y_r) :
    ∃! b : ℝ, 0 < b ∧ ∃ u_o u_r v_o : ℝ,
      u_o = waveBeta b * x_o ∧ u_r = waveAlpha b * y_r ∧ v_o = u_r ∧
        y_r = (b / 2) * x_o + waveBeta b * v_o := by
  refine ⟨y_r / x_o, ⟨div_pos hy hx, waveBeta (y_r / x_o) * x_o,
    waveAlpha (y_r / x_o) * y_r, waveAlpha (y_r / x_o) * y_r, rfl, rfl, rfl, ?_⟩, ?_⟩
  · have hb : 0 < y_r / x_o := div_pos hy hx
    have hmul : waveBeta (y_r / x_o) * (waveAlpha (y_r / x_o) * y_r) = (1 / 2) * y_r := by
      rw [← mul_assoc, mul_comm (waveBeta _) (waveAlpha _), waveAlpha_mul_waveBeta hb]
    rw [hmul]
    have hdiv : (y_r / x_o / 2) * x_o = (1 / 2) * y_r := by
      field_simp [hx.ne']
    rw [hdiv]
    ring
  · rintro b' ⟨hb', _, u_r', v_o', _, hur', hzd', hyo'⟩
    exact scalar_impedance_eq_div_of_zeroDelay_matching hb' hx.ne' hur' hzd' hyo' rfl

/-- Bounded operator inputs `x_o ∈ [-1, 1]` map under calibrated scaling `b * x_o` (`0 ≤ b`)
into `[-b, b]`. -/
theorem scalar_calibrated_output_mem_Icc
    {b : ℝ} (hb : 0 ≤ b) {x_o : ℝ} (hx : x_o ∈ Set.Icc (-1 : ℝ) 1) :
    b * x_o ∈ Set.Icc (-b) b := by
  refine ⟨?_, ?_⟩
  · calc
      -b = b * (-1) := by ring
      _ ≤ b * x_o := mul_le_mul_of_nonneg_left hx.1 hb
  · calc
      b * x_o ≤ b * 1 := mul_le_mul_of_nonneg_left hx.2 hb
      _ = b := mul_one b

end ScalarCalibration

/-! ### 4. Experimental Calibration Witnesses (Section 5.2 and Section 5.2.1 Case 1) -/

section ExperimentalWitnesses

private lemma sqrt_15_ne_zero : Real.sqrt 15 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma waveAlpha_7_5 : waveAlpha (7.5 : ℝ) = 1 / Real.sqrt 15 := by
  rw [waveAlpha_def]
  have h15 : (2 : ℝ) * 7.5 = 15 := by norm_num
  rw [h15]

private lemma waveBeta_7_5 : waveBeta (7.5 : ℝ) = Real.sqrt 15 / 2 := by
  rw [waveBeta_def]
  have hdiv : (7.5 : ℝ) / 2 = 15 / 4 := by norm_num
  rw [hdiv, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma waveAlpha_7_5_mul_7_5 : waveAlpha (7.5 : ℝ) * 7.5 = Real.sqrt 15 / 2 := by
  rw [waveAlpha_7_5]
  have hsq : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 15 ≠ 0 := sqrt_15_ne_zero
  field_simp [hne]
  linarith

/-- Experimental impedance calibration witness from Section 5.2 (line 321):
for `x_o = 1` and zero-delay output matching `y_o = y_r = 7.5`, the characteristic impedance
`b₀ = 7.5 = 15 / 2` satisfies all wave-scattering and impedance-terminated equations with wave
values `u_o = v_o = u_r = v_r = √15 / 2` (`15 / (2 √15) = √15 / 2`), and is the unique positive
impedance doing so via either the terminated relations or `(operatorWaveEquiv hb).symm`. -/
theorem experimental_impedance_calibration_7_5 :
    let b₀ : ℝ := 7.5
    let hb₀ : 0 < b₀ := by norm_num
    let x_o : ℝ := 1
    let y_o : ℝ := 7.5
    let y_r : ℝ := 7.5
    let w : ℝ := Real.sqrt 15 / 2
    b₀ = 15 / 2 ∧
      waveAlpha b₀ = 1 / Real.sqrt 15 ∧
      waveBeta b₀ = w ∧
      15 / (2 * Real.sqrt 15) = w ∧
      w = waveBeta b₀ * x_o ∧
      w = waveAlpha b₀ * y_r ∧
      y_o = (b₀ / 2) * x_o + waveBeta b₀ * w ∧
      (0 : ℝ) = -(1 / (2 * b₀)) * y_r + waveAlpha b₀ * w ∧
      (operatorWaveEquiv hb₀).symm (w, w) = (x_o - (1 / b₀) * y_o, y_o) ∧
      (remoteWaveEquiv hb₀).symm (w, w) = (0, y_r + b₀ * 0) ∧
      operatorWaveEquiv hb₀ (0, y_o) = (w, w) ∧
      remoteWaveEquiv hb₀ (0, y_r) = (w, w) ∧
      (∀ {b : ℝ} (hb : 0 < b) {u_o u_r v_o : ℝ},
        u_o = waveBeta b * x_o →
        u_r = waveAlpha b * y_r →
        v_o = u_r →
        y_o = ((operatorWaveEquiv hb).symm (u_o, v_o)).2 →
        b = 7.5) ∧
      (∀ {b : ℝ}, 0 < b → ∀ {u_r v_o : ℝ},
        u_r = waveAlpha b * y_r →
        v_o = u_r →
        y_o = (b / 2) * x_o + waveBeta b * v_o →
        b = 7.5) := by
  intro b₀ hb₀ x_o y_o y_r w
  have hb_eq : b₀ = 15 / 2 := by norm_num [b₀]
  have hα : waveAlpha b₀ = 1 / Real.sqrt 15 := waveAlpha_7_5
  have hβ : waveBeta b₀ = w := waveBeta_7_5
  have hα_mul : waveAlpha b₀ * y_r = w := waveAlpha_7_5_mul_7_5
  have hw_frac : 15 / (2 * Real.sqrt 15) = w := by
    have h1 : 15 / (2 * Real.sqrt 15) = waveAlpha b₀ * y_r := by
      rw [hα]
      norm_num [y_r]
      ring
    exact h1.trans hα_mul
  have hw_β : w = waveBeta b₀ * x_o := by rw [hβ, mul_one]
  have hyo_eq : y_o = (b₀ / 2) * x_o + waveBeta b₀ * w := by
    have hsub : waveBeta b₀ * w = (1 / 2) * y_r := by
      rw [← hα_mul, ← mul_assoc, mul_comm (waveBeta b₀) (waveAlpha b₀),
        waveAlpha_mul_waveBeta hb₀]
    rw [hsub]
    norm_num [b₀, x_o, y_o, y_r]
  have hxr_eq : (0 : ℝ) = -(1 / (2 * b₀)) * y_r + waveAlpha b₀ * w := by
    have hmul : waveAlpha b₀ * w = (1 / 2) * x_o := by
      rw [hw_β, ← mul_assoc, waveAlpha_mul_waveBeta hb₀]
    rw [hmul]
    norm_num [b₀, x_o, y_r]
  have hop_symm : (operatorWaveEquiv hb₀).symm (w, w) = (x_o - (1 / b₀) * y_o, y_o) := by
    simpa only [smul_eq_mul] using
      (operatorWaveEquiv_symm_terminated_iff (E := ℝ) hb₀ x_o y_o w w).mpr ⟨hw_β, hyo_eq⟩
  have hrem_symm : (remoteWaveEquiv hb₀).symm (w, w) = (0, y_r + b₀ * 0) := by
    simpa only [smul_eq_mul] using
      (remoteWaveEquiv_symm_terminated_iff (E := ℝ) hb₀ 0 y_r w w).mpr ⟨hα_mul.symm, hxr_eq⟩
  have hop_fwd : operatorWaveEquiv hb₀ (0, y_o) = (w, w) := by
    have h0 : x_o - (1 / b₀) * y_o = 0 := by norm_num [b₀, x_o, y_o]
    have hop' : (operatorWaveEquiv hb₀).symm (w, w) = (0, y_o) := by rwa [h0] at hop_symm
    exact (operatorWaveEquiv hb₀).eq_symm_apply.mp hop'.symm
  have hrem_fwd : remoteWaveEquiv hb₀ (0, y_r) = (w, w) := by
    have h0 : y_r + b₀ * 0 = y_r := by ring
    have hrem' : (remoteWaveEquiv hb₀).symm (w, w) = (0, y_r) := by rwa [h0] at hrem_symm
    exact (remoteWaveEquiv hb₀).eq_symm_apply.mp hrem'.symm
  refine ⟨hb_eq, hα, hβ, hw_frac, hw_β, hα_mul.symm, hyo_eq, hxr_eq, hop_symm, hrem_symm,
    hop_fwd, hrem_fwd, ?_, ?_⟩
  · intro b hb u_o u_r v_o huo hur hvo hyo
    have hm := (impedance_calibration_of_operatorWaveEquiv_iff (E := ℝ) hb hyo huo hur hvo).mp rfl
    norm_num [x_o, y_r] at hm
    linarith
  · intro b hb u_r v_o hur hvo hyo
    have hm := scalar_impedance_eq_div_of_zeroDelay_matching hb (by norm_num [x_o]) hur hvo hyo rfl
    norm_num [x_o, y_r] at hm
    linarith

/-- Two-channel F1/10th experimental calibration witness on `EuclideanSpace ℝ (Fin 2)`, where
`x_o = !₂[1, 1]` represents `(throttle, steering)` and `y_o = y_r = !₂[7.5, 7.5]` represents
`(linear_velocity, angular_velocity)` (Section 5.2, lines 317 and 321): `b₀ = 7.5` uniquely
calibrates the two-channel zero-delay system with balanced wave variables and zero net two-port
power flow. -/
theorem experimental_f1_tenth_calibration_fin2 :
    let b₀ : ℝ := 7.5
    let hb₀ : 0 < b₀ := by norm_num
    let x_o : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let y_r : EuclideanSpace ℝ (Fin 2) := !₂[7.5, 7.5]
    let u_o : EuclideanSpace ℝ (Fin 2) := waveBeta b₀ • x_o
    let u_r : EuclideanSpace ℝ (Fin 2) := waveAlpha b₀ • y_r
    let v_o : EuclideanSpace ℝ (Fin 2) := u_r
    let v_r : EuclideanSpace ℝ (Fin 2) := u_o
    let y_o : EuclideanSpace ℝ (Fin 2) := (b₀ / 2 : ℝ) • x_o + waveBeta b₀ • v_o
    let x_r : EuclideanSpace ℝ (Fin 2) := -(1 / (2 * b₀) : ℝ) • y_r + waveAlpha b₀ • v_r
    x_o ≠ 0 ∧
      y_o = y_r ∧
      b₀ • x_o = y_r ∧
      x_r = 0 ∧
      u_o = v_o ∧
      v_o = u_r ∧
      u_r = v_r ∧
      (operatorWaveEquiv hb₀).symm (u_o, v_o) = (x_o - (1 / b₀) • y_o, y_o) ∧
      (remoteWaveEquiv hb₀).symm (u_r, v_r) = (x_r, y_r + b₀ • x_r) ∧
      wavePower (fun _ ↦ u_o) (fun _ ↦ v_o) (fun _ ↦ u_r) (fun _ ↦ v_r) 0 = 0 ∧
      twoPortPower (fun _ ↦ x_o - (1 / b₀) • y_o) (fun _ ↦ y_o)
        (fun _ ↦ x_r) (fun _ ↦ y_r + b₀ • x_r) 0 = 0 ∧
      (∀ {b : ℝ}, 0 < b → ∀ {y_o' u_r' v_o' : EuclideanSpace ℝ (Fin 2)},
        u_r' = waveAlpha b • y_r →
        v_o' = u_r' →
        y_o' = (b / 2 : ℝ) • x_o + waveBeta b • v_o' →
        y_o' = y_r →
        b = 7.5) := by
  intro b₀ hb₀ x_o y_r u_o u_r v_o v_r y_o x_r
  have hx_ne : x_o ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp only [x_o, PiLp.zero_apply, Matrix.cons_val_zero] at h1
    norm_num at h1
  have hm : b₀ • x_o = y_r := by
    ext i
    fin_cases i <;> simp [b₀, x_o, y_r]
  have hyo_eq : y_o = y_r :=
    (impedance_calibration_of_zeroDelay_iff hb₀ rfl rfl rfl).mpr hm
  have hxr_eq : x_r = 0 := by
    have hred : x_r = -(1 / (2 * b₀) : ℝ) • y_r + (1 / 2 : ℝ) • x_o :=
      remoteInput_eq_of_zeroDelay_impedanceMatched hb₀ rfl rfl rfl
    rw [hred, ← hm, smul_smul]
    have hcoef : -(1 / (2 * b₀) : ℝ) * b₀ = -(1 / 2 : ℝ) := by norm_num [b₀]
    rw [hcoef, neg_smul, neg_add_cancel]
  have huo_eq : u_o = u_r := by
    simp only [u_o, u_r]
    rw [← hm, smul_smul, mul_comm (waveAlpha b₀) b₀, mul_waveAlpha_eq_waveBeta hb₀]
  have hop_symm : (operatorWaveEquiv hb₀).symm (u_o, v_o) = (x_o - (1 / b₀) • y_o, y_o) :=
    (operatorWaveEquiv_symm_terminated_iff hb₀ x_o y_o u_o v_o).mpr ⟨rfl, rfl⟩
  have hrem_symm : (remoteWaveEquiv hb₀).symm (u_r, v_r) = (x_r, y_r + b₀ • x_r) :=
    (remoteWaveEquiv_symm_terminated_iff hb₀ x_r y_r u_r v_r).mpr ⟨rfl, rfl⟩
  have hwp : wavePower (fun _ ↦ u_o) (fun _ ↦ v_o) (fun _ ↦ u_r) (fun _ ↦ v_r) 0 = 0 :=
    wavePower_eq_zero_of_zeroDelay (fun _ ↦ rfl) (fun _ ↦ rfl) 0
  have htp : twoPortPower (fun _ ↦ x_o - (1 / b₀) • y_o) (fun _ ↦ y_o)
      (fun _ ↦ x_r) (fun _ ↦ y_r + b₀ • x_r) 0 = 0 :=
    twoPortPower_terminated_eq_zero_of_zeroDelay hb₀
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) 0
  refine ⟨hx_ne, hyo_eq, hm, hxr_eq, huo_eq, rfl, huo_eq.symm, hop_symm, hrem_symm, hwp, htp, ?_⟩
  intro b hb y_o' u_r' v_o' hur' hvo' hyo' heq'
  exact impedance_unique_of_zeroDelay_matching hx_ne hb hm hur' hvo' hyo' heq'

/-- Half-maximum step-input scaling witness under calibrated impedance `b₀ = 7.5`:
at `x_o = 0.5` (half of maximum input `1`, Section 5.2.1 Case 1, line 329), zero-delay output
matching `y_o = y_r` with `b₀ = 7.5` holds iff `y_r = 3.75` (`15 / 4`), and in the two-channel
F1/10th domain `(0.5, 0)` scales to `(3.75, 0)`. (Note that Section 5.2.1 Case 1 reports an
empirical/model equilibrium of `3.5 m/s` for the half-amplitude step input, which differs from
the linear `b₀ = 7.5` scaling value `3.75`.) -/
theorem experimental_half_input_scaling_7_5 :
    let b₀ : ℝ := 7.5
    let hb₀ : 0 < b₀ := by norm_num
    let x_o : ℝ := 0.5
    let y_eq : ℝ := 3.75
    let u_o : ℝ := waveBeta b₀ * x_o
    let u_r : ℝ := waveAlpha b₀ * y_eq
    let v_o : ℝ := u_r
    y_eq = (b₀ / 2) * x_o + waveBeta b₀ * v_o ∧
      ((operatorWaveEquiv hb₀).symm (u_o, v_o)).2 = y_eq ∧
      b₀ * x_o = y_eq ∧
      b₀ • (!₂[0.5, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[3.75, 0] ∧
      (∀ {y_o y_r u_r' v_o' : ℝ},
        u_r' = waveAlpha b₀ * y_r →
        v_o' = u_r' →
        y_o = (b₀ / 2) * x_o + waveBeta b₀ * v_o' →
        (y_o = y_r ↔ y_r = 3.75)) ∧
      (3.75 : ℝ) ≠ 3.5 := by
  intro b₀ hb₀ x_o y_eq u_o u_r v_o
  have hmul : b₀ * x_o = y_eq := by norm_num [b₀, x_o, y_eq]
  have hveq : waveBeta b₀ * v_o = (1 / 2) * y_eq := by
    simp only [v_o, u_r]
    rw [← mul_assoc, mul_comm (waveBeta b₀) (waveAlpha b₀), waveAlpha_mul_waveBeta hb₀]
  have hyo_eq : y_eq = (b₀ / 2) * x_o + waveBeta b₀ * v_o := by
    rw [hveq]
    norm_num [b₀, x_o, y_eq]
  have hsymm_snd : ((operatorWaveEquiv hb₀).symm (u_o, v_o)).2 = y_eq := by
    have hy : ((operatorWaveEquiv hb₀).symm (u_o, v_o)).2 = (b₀ / 2) * x_o + (1 / 2) * y_eq :=
      operatorWaveEquiv_symm_snd_eq_of_zeroDelay (E := ℝ) hb₀ rfl rfl rfl rfl
    rw [hy]
    norm_num [b₀, x_o, y_eq]
  have hfin2 : b₀ • (!₂[0.5, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[3.75, 0] := by
    ext i
    fin_cases i <;> simp [b₀]; norm_num
  refine ⟨hyo_eq, hsymm_snd, hmul, hfin2, ?_, by norm_num⟩
  intro y_o y_r u_r' v_o' hur' hvo' hyo'
  rw [scalar_impedance_calibration_iff
    (scalar_operatorOutput_eq_of_zeroDelay_impedanceMatched hb₀ hur' hvo' hyo'), hmul]
  exact eq_comm

end ExperimentalWitnesses

end Papers.arxiv_2408_07878
