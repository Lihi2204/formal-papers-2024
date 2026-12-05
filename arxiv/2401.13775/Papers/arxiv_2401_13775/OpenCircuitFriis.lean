module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl F. Warnick, Frederic Broyde, Lukas
   Jelinek, Miloslav Capek, Evelyne Clavelier, "Generalized Friis Transmission Formula Using
   Active Antenna Available Power and Unnamed Power Gain", arXiv:2401.13775 (v1),
   https://arxiv.org/abs/2401.13775, DOI: https://doi.org/10.1109/TAP.2024.3427400. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.13775/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2401_13775.MatrixRayleigh

/-!
# Open-Circuit Generalized Friis Formula and Unnamed Power Gain

Formalization of the classical Friis formula, two-port network power gains, active antenna
available power calibration via isotropic noise response, and the ideal open-circuit loaded
multiport antenna system:

1. **Classical Friis gain and two-port network power gains**: `friisGain`,
   `transducerPowerGain`, `availablePowerGain`, `operatingPowerGain`,
   `unnamedPowerGainTwoPort`, `insertionPowerGain`, and the multiplicative match factorizations.
2. **Active antenna available power**: noise-referenced output scaling
   `activeAvailablePowerFromNoise` and scale invariance under electronic or DSP gain scaling.
3. **Ideal open-circuit multiport network**: block impedance reciprocity characterization
   (`fromBlocks_isSymm_iff`), open-circuit voltages (`openCircuitVoltage`), beam output voltage
   and power (`beamOutputVoltage`, `beamOutputPower`), accepted power equivalence with Hermitian
   and real-part quadratic forms (`acceptedPower`, `acceptedPowerRealPart`), isotropic thermal
   noise calibration (`isotropicNoiseResponse`, `isotropicNoiseResponseScaled`), active antenna
   available power (`activeAvailablePowerOC`), active antenna unnamed power gain
   (`activeUnnamedPowerGainOC`), weight-scaling invariance, and link-direction reciprocity under
   conjugated transmit-receive pattern matching.

## Main declarations

- `Papers.«arxiv-2401.13775».friisGain`, `Papers.«arxiv-2401.13775».unnamedPowerGainTwoPort`
- `Papers.«arxiv-2401.13775».activeAvailablePowerFromNoise`,
  `Papers.«arxiv-2401.13775».activeAvailablePowerFromNoise_scale_invariant`
- `Papers.«arxiv-2401.13775».fromBlocks_isSymm_iff`
- `Papers.«arxiv-2401.13775».acceptedPower_eq_hermitianPart`,
  `Papers.«arxiv-2401.13775».acceptedPower_eq_realPart_of_isSymm`
- `Papers.«arxiv-2401.13775».activeAvailablePowerOC_eq_from_scaled_noise`
- `Papers.«arxiv-2401.13775».activeUnnamedPowerGainOC`,
  `Papers.«arxiv-2401.13775».activeUnnamedPowerGainOC_reciprocity`
-/

public section

namespace Papers.arxiv_2401_13775

open scoped Matrix

section TwoPortGains

/-- Classical Friis transmission formula gain factor
`G₁ * G₂ * (wavelength / (4 * π * r)) ^ 2`. -/
noncomputable def friisGain (G₁ G₂ wavelength r : ℝ) : ℝ :=
  G₁ * G₂ * (wavelength / (4 * Real.pi * r)) ^ 2

/-- Unfolding lemma for `friisGain`. -/
theorem friisGain_def (G₁ G₂ wavelength r : ℝ) :
    friisGain G₁ G₂ wavelength r = G₁ * G₂ * (wavelength / (4 * Real.pi * r)) ^ 2 := by rfl

/-- Symmetry of `friisGain` under swapping the two antenna gains `G₁` and `G₂`. -/
theorem friisGain_symm (G₁ G₂ wavelength r : ℝ) :
    friisGain G₁ G₂ wavelength r = friisGain G₂ G₁ wavelength r := by
  rw [friisGain_def, friisGain_def, mul_comm G₁ G₂]

/-- Nonnegativity of `friisGain` when both antenna gains are nonnegative. -/
theorem friisGain_nonneg {G₁ G₂ : ℝ} (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (wavelength r : ℝ) :
    0 ≤ friisGain G₁ G₂ wavelength r := by
  rw [friisGain_def]
  exact mul_nonneg (mul_nonneg hG₁ hG₂) (sq_nonneg _)

/-- Positivity of `friisGain` when both gains are positive and `wavelength, r ≠ 0`. -/
theorem friisGain_pos {G₁ G₂ wavelength r : ℝ} (hG₁ : 0 < G₁) (hG₂ : 0 < G₂)
    (hwl : wavelength ≠ 0) (hr : r ≠ 0) :
    0 < friisGain G₁ G₂ wavelength r := by
  rw [friisGain_def]
  have hden : 4 * Real.pi * r ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr
  have hratio : wavelength / (4 * Real.pi * r) ≠ 0 := div_ne_zero hwl hden
  exact mul_pos (mul_pos hG₁ hG₂) (sq_pos_of_ne_zero hratio)

/-- Two-port transducer power gain `P_L / P_avs`. -/
noncomputable def transducerPowerGain (P_L P_avs : ℝ) : ℝ :=
  P_L / P_avs

/-- Unfolding lemma for `transducerPowerGain`. -/
theorem transducerPowerGain_def (P_L P_avs : ℝ) :
    transducerPowerGain P_L P_avs = P_L / P_avs := by rfl

/-- Two-port available power gain `P_avn / P_avs`. -/
noncomputable def availablePowerGain (P_avn P_avs : ℝ) : ℝ :=
  P_avn / P_avs

/-- Unfolding lemma for `availablePowerGain`. -/
theorem availablePowerGain_def (P_avn P_avs : ℝ) :
    availablePowerGain P_avn P_avs = P_avn / P_avs := by rfl

/-- Two-port operating power gain `P_L / P_in`. -/
noncomputable def operatingPowerGain (P_L P_in : ℝ) : ℝ :=
  P_L / P_in

/-- Unfolding lemma for `operatingPowerGain`. -/
theorem operatingPowerGain_def (P_L P_in : ℝ) :
    operatingPowerGain P_L P_in = P_L / P_in := by rfl

/-- Two-port unnamed power gain `P_avn / P_in` (ratio of available output power to accepted
input power). -/
noncomputable def unnamedPowerGainTwoPort (P_avn P_in : ℝ) : ℝ :=
  P_avn / P_in

/-- Unfolding lemma for `unnamedPowerGainTwoPort`. -/
theorem unnamedPowerGainTwoPort_def (P_avn P_in : ℝ) :
    unnamedPowerGainTwoPort P_avn P_in = P_avn / P_in := by rfl

/-- Two-port insertion power gain `P_L / P_L0`. -/
noncomputable def insertionPowerGain (P_L P_L0 : ℝ) : ℝ :=
  P_L / P_L0

/-- Unfolding lemma for `insertionPowerGain`. -/
theorem insertionPowerGain_def (P_L P_L0 : ℝ) :
    insertionPowerGain P_L P_L0 = P_L / P_L0 := by rfl

/-- Available power gain equals unnamed power gain times the input match factor
`P_in / P_avs`. -/
theorem availablePowerGain_mul_unnamedPowerGainTwoPort {P_avn P_in P_avs : ℝ}
    (hPin : P_in ≠ 0) :
    unnamedPowerGainTwoPort P_avn P_in * (P_in / P_avs) = availablePowerGain P_avn P_avs := by
  rw [unnamedPowerGainTwoPort_def, availablePowerGain_def, div_mul_div_cancel₀ hPin]

/-- Operating power gain equals unnamed power gain times the load match factor
`P_L / P_avn`. -/
theorem operatingPowerGain_eq_unnamed_mul_loadMatch {P_L P_avn P_in : ℝ}
    (hPavn : P_avn ≠ 0) :
    unnamedPowerGainTwoPort P_avn P_in * (P_L / P_avn) = operatingPowerGain P_L P_in := by
  rw [unnamedPowerGainTwoPort_def, operatingPowerGain_def, mul_comm, div_mul_div_cancel₀ hPavn]

/-- Transducer power gain equals available power gain times the load match factor
`P_L / P_avn`. -/
theorem transducerPowerGain_eq_available_mul_loadMatch {P_L P_avn P_avs : ℝ}
    (hPavn : P_avn ≠ 0) :
    availablePowerGain P_avn P_avs * (P_L / P_avn) = transducerPowerGain P_L P_avs := by
  rw [availablePowerGain_def, transducerPowerGain_def, mul_comm, div_mul_div_cancel₀ hPavn]

/-- Transducer power gain factors into unnamed power gain, input match factor `P_in / P_avs`,
and load match factor `P_L / P_avn`. -/
theorem transducerPowerGain_eq_unnamed_mul_matches {P_L P_avn P_in P_avs : ℝ}
    (hPin : P_in ≠ 0) (hPavn : P_avn ≠ 0) :
    unnamedPowerGainTwoPort P_avn P_in * (P_in / P_avs) * (P_L / P_avn) =
      transducerPowerGain P_L P_avs := by
  rw [availablePowerGain_mul_unnamedPowerGainTwoPort hPin,
    transducerPowerGain_eq_available_mul_loadMatch hPavn]

/-- Identification of the classical Friis ratio `P_A2 / P_in1` with the two-port unnamed power
gain. -/
theorem friis_unnamedPowerGainTwoPort {P_A2 P_in1 G₁ G₂ wavelength r : ℝ}
    (h : unnamedPowerGainTwoPort P_A2 P_in1 = friisGain G₁ G₂ wavelength r) :
    P_A2 / P_in1 = G₁ * G₂ * (wavelength / (4 * Real.pi * r)) ^ 2 := by
  simpa [unnamedPowerGainTwoPort_def, friisGain_def] using h

end TwoPortGains

section ActiveAvailablePower

/-- Active antenna available power calibrated by isotropic thermal noise response:
`P_out * (kB * T₀ * B / P_iso)`. -/
noncomputable def activeAvailablePowerFromNoise (P_out P_iso kB T₀ B : ℝ) : ℝ :=
  P_out * (kB * T₀ * B / P_iso)

/-- Unfolding lemma for `activeAvailablePowerFromNoise`. -/
theorem activeAvailablePowerFromNoise_def (P_out P_iso kB T₀ B : ℝ) :
    activeAvailablePowerFromNoise P_out P_iso kB T₀ B = P_out * (kB * T₀ * B / P_iso) := by rfl

/-- Equivalent expression as beam output power divided by the active antenna available gain
`P_iso / (kB * T₀ * B)`. -/
theorem activeAvailablePowerFromNoise_eq_div_gain (P_out P_iso kB T₀ B : ℝ) :
    activeAvailablePowerFromNoise P_out P_iso kB T₀ B = P_out / (P_iso / (kB * T₀ * B)) := by
  rw [activeAvailablePowerFromNoise_def, div_div_eq_mul_div]
  ring

/-- Scale invariance of active antenna available power under uniform positive/nonzero scaling `α`
of both the beam output power and the isotropic noise response. -/
theorem activeAvailablePowerFromNoise_scale_invariant {α P_out P_iso kB T₀ B : ℝ}
    (hα : α ≠ 0) (hkB : kB ≠ 0) (hT₀ : T₀ ≠ 0) (hB : B ≠ 0) (hPiso : P_iso ≠ 0) :
    activeAvailablePowerFromNoise (α * P_out) (α * P_iso) kB T₀ B =
      activeAvailablePowerFromNoise P_out P_iso kB T₀ B := by
  have hnoise : kB * T₀ * B ≠ 0 := mul_ne_zero (mul_ne_zero hkB hT₀) hB
  rw [activeAvailablePowerFromNoise_eq_div_gain, activeAvailablePowerFromNoise_eq_div_gain]
  field_simp [hα, hPiso, hnoise]

end ActiveAvailablePower

section OpenCircuitMultiport

/-- Reciprocity characterization of a block impedance matrix `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂`:
the full `(n₁ ⊕ n₂)`-port impedance matrix is symmetric iff `Z₁₁` and `Z₂₂` are symmetric and
`Z₂₁ = Z₁₂ᵀ`. -/
theorem fromBlocks_isSymm_iff {n₁ n₂ : Type*}
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₁₂ : Matrix n₁ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) :
    (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm ↔
      Z₁₁.IsSymm ∧ Z₂₂.IsSymm ∧ Z₂₁ = Z₁₂ᵀ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    · ext i j
      exact congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
    · ext i j
      exact (congrFun (congrFun h (Sum.inr i)) (Sum.inl j)).symm
  · rintro ⟨h11, h22, h21⟩
    ext i j
    cases i <;> cases j
    · exact congrFun (congrFun h11 _) _
    · exact congrFun (congrFun h21 _) _
    · exact (congrFun (congrFun h21 _) _).symm
    · exact congrFun (congrFun h22 _) _

/-- Open-circuit voltages `Z₂₁ *ᵥ i₁` induced at receiving array 2 by transmit currents `i₁` on
array 1. -/
def openCircuitVoltage {n₁ n₂ : Type*} [Fintype n₁]
    (Z₂₁ : Matrix n₂ n₁ ℂ) (i₁ : n₁ → ℂ) : n₂ → ℂ :=
  Z₂₁ *ᵥ i₁

/-- Unfolding lemma for `openCircuitVoltage`. -/
theorem openCircuitVoltage_def {n₁ n₂ : Type*} [Fintype n₁]
    (Z₂₁ : Matrix n₂ n₁ ℂ) (i₁ : n₁ → ℂ) :
    openCircuitVoltage Z₂₁ i₁ = Z₂₁ *ᵥ i₁ := by rfl

/-- Entrywise application lemma for `openCircuitVoltage`. -/
@[simp]
theorem openCircuitVoltage_apply {n₁ n₂ : Type*} [Fintype n₁]
    (Z₂₁ : Matrix n₂ n₁ ℂ) (i₁ : n₁ → ℂ) (j : n₂) :
    openCircuitVoltage Z₂₁ i₁ j = (Z₂₁ *ᵥ i₁) j := by rfl

/-- Beamformed output voltage `wᴴ v_oc` formed from combining weights `w` and open-circuit port
voltages `v_oc`. -/
def beamOutputVoltage {n : Type*} [Fintype n] (w v_oc : n → ℂ) : ℂ :=
  star w ⬝ᵥ v_oc

/-- Unfolding lemma for `beamOutputVoltage`. -/
theorem beamOutputVoltage_def {n : Type*} [Fintype n] (w v_oc : n → ℂ) :
    beamOutputVoltage w v_oc = star w ⬝ᵥ v_oc := by rfl

/-- Scaling the beamformer weights by `c` scales `beamOutputVoltage` by `star c`. -/
theorem beamOutputVoltage_smul_left {n : Type*} [Fintype n] (c : ℂ) (w v_oc : n → ℂ) :
    beamOutputVoltage (c • w) v_oc = star c * beamOutputVoltage w v_oc := by
  rw [beamOutputVoltage_def, beamOutputVoltage_def, star_smul, smul_dotProduct, smul_eq_mul]

/-- Beam output voltage expressed in terms of the mutual impedance block `Z₂₁` and transmit
currents `i₁`. -/
theorem beamOutputVoltage_openCircuit {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (w₂ : n₂ → ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ) (i₁ : n₁ → ℂ) :
    beamOutputVoltage w₂ (openCircuitVoltage Z₂₁ i₁) = star w₂ ⬝ᵥ (Z₂₁ *ᵥ i₁) := by
  rw [beamOutputVoltage_def, openCircuitVoltage_def]

/-- Power accepted by an array with input impedance matrix `Z_in` and port currents `i`:
`(1 / 2) * Re(iᴴ Z_in i)`. -/
noncomputable def acceptedPower {n : Type*} [Fintype n]
    (Z_in : Matrix n n ℂ) (i : n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (star i ⬝ᵥ (Z_in *ᵥ i)).re

/-- Unfolding lemma for `acceptedPower`. -/
theorem acceptedPower_def {n : Type*} [Fintype n] (Z_in : Matrix n n ℂ) (i : n → ℂ) :
    acceptedPower Z_in i = (1 / 2 : ℝ) * (star i ⬝ᵥ (Z_in *ᵥ i)).re := by rfl

/-- Power accepted written in terms of the elementwise real part `Re{Z_in}`:
`(1 / 2) * iᴴ Re{Z_in} i`. -/
noncomputable def acceptedPowerRealPart {n : Type*} [Fintype n]
    (Z_in : Matrix n n ℂ) (i : n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * weightedQuadForm (ofRealPart Z_in) i

/-- Unfolding lemma for `acceptedPowerRealPart`. -/
theorem acceptedPowerRealPart_def {n : Type*} [Fintype n]
    (Z_in : Matrix n n ℂ) (i : n → ℂ) :
    acceptedPowerRealPart Z_in i = (1 / 2 : ℝ) * weightedQuadForm (ofRealPart Z_in) i := by rfl

/-- General Hermitian-part identity `acceptedPower Z_in i = (1 / 2) * iᴴ H(Z_in) i`, valid
without assuming reciprocity (`Z_in` need not be symmetric). -/
theorem acceptedPower_eq_hermitianPart {n : Type*} [Fintype n]
    (Z_in : Matrix n n ℂ) (i : n → ℂ) :
    acceptedPower Z_in i = (1 / 2 : ℝ) * weightedQuadForm (hermitianPart Z_in) i := by
  rw [acceptedPower_def, weightedQuadForm_def, re_star_dotProduct_mulVec_hermitianPart]

/-- For a reciprocal (complex symmetric) impedance matrix `Z_inᵀ = Z_in`, the accepted power
reduces to `(1 / 2) * iᴴ Re{Z_in} i`. -/
theorem acceptedPower_eq_realPart_of_isSymm {n : Type*} [Fintype n]
    {Z_in : Matrix n n ℂ} (hZ : Z_in.IsSymm) (i : n → ℂ) :
    acceptedPower Z_in i = acceptedPowerRealPart Z_in i := by
  rw [acceptedPower_eq_hermitianPart, hermitianPart_eq_ofRealPart_of_isSymm hZ,
    acceptedPowerRealPart_def]

/-- Scaling the excitation currents by `c` scales `acceptedPowerRealPart` by `‖c‖²`. -/
theorem acceptedPowerRealPart_smul {n : Type*} [Fintype n]
    (Z_in : Matrix n n ℂ) (c : ℂ) (i : n → ℂ) :
    acceptedPowerRealPart Z_in (c • i) = Complex.normSq c * acceptedPowerRealPart Z_in i := by
  rw [acceptedPowerRealPart_def, acceptedPowerRealPart_def, weightedQuadForm_smul]
  ring

/-- Beam output power `|v_out|² / (2 * R)` across reference resistance `R`. -/
noncomputable def beamOutputPower (R : ℝ) (v_out : ℂ) : ℝ :=
  Complex.normSq v_out / (2 * R)

/-- Unfolding lemma for `beamOutputPower`. -/
theorem beamOutputPower_def (R : ℝ) (v_out : ℂ) :
    beamOutputPower R v_out = Complex.normSq v_out / (2 * R) := by rfl

/-- At unit reference resistance `R = 1`, `beamOutputPower 1 v_out = (1 / 2) * |v_out|²`. -/
theorem beamOutputPower_unitResistance (v_out : ℂ) :
    beamOutputPower 1 v_out = (1 / 2 : ℝ) * Complex.normSq v_out := by
  rw [beamOutputPower_def, mul_one]
  ring

/-- At `R = 1 / 2`, `beamOutputPower (1 / 2) v_out = |v_out|²`. -/
theorem beamOutputPower_halfResistance (v_out : ℂ) :
    beamOutputPower (1 / 2) v_out = Complex.normSq v_out := by
  rw [beamOutputPower_def]
  norm_num

/-- Isotropic thermal noise response `8 * kB * T₀ * B * w₂ᴴ Re{Z₂₂} w₂` (matched to squared
voltage convention `P_out = |v_out|²`). -/
noncomputable def isotropicNoiseResponse {n₂ : Type*} [Fintype n₂]
    (kB T₀ B : ℝ) (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ : n₂ → ℂ) : ℝ :=
  8 * kB * T₀ * B * weightedQuadForm (ofRealPart Z₂₂) w₂

/-- Unfolding lemma for `isotropicNoiseResponse`. -/
theorem isotropicNoiseResponse_def {n₂ : Type*} [Fintype n₂]
    (kB T₀ B : ℝ) (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ : n₂ → ℂ) :
    isotropicNoiseResponse kB T₀ B Z₂₂ w₂ =
      8 * kB * T₀ * B * weightedQuadForm (ofRealPart Z₂₂) w₂ := by rfl

/-- Resistance-consistent isotropic thermal noise response
`(4 / R) * kB * T₀ * B * w₂ᴴ Re{Z₂₂} w₂` delivered across reference resistance `R`. -/
noncomputable def isotropicNoiseResponseScaled {n₂ : Type*} [Fintype n₂]
    (R kB T₀ B : ℝ) (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ : n₂ → ℂ) : ℝ :=
  (4 / R) * kB * T₀ * B * weightedQuadForm (ofRealPart Z₂₂) w₂

/-- Unfolding lemma for `isotropicNoiseResponseScaled`. -/
theorem isotropicNoiseResponseScaled_def {n₂ : Type*} [Fintype n₂]
    (R kB T₀ B : ℝ) (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ : n₂ → ℂ) :
    isotropicNoiseResponseScaled R kB T₀ B Z₂₂ w₂ =
      (4 / R) * kB * T₀ * B * weightedQuadForm (ofRealPart Z₂₂) w₂ := by rfl

/-- At `R = 1 / 2`, `isotropicNoiseResponseScaled` reduces to `isotropicNoiseResponse`. -/
theorem isotropicNoiseResponseScaled_half {n₂ : Type*} [Fintype n₂]
    (kB T₀ B : ℝ) (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ : n₂ → ℂ) :
    isotropicNoiseResponseScaled (1 / 2) kB T₀ B Z₂₂ w₂ =
      isotropicNoiseResponse kB T₀ B Z₂₂ w₂ := by
  rw [isotropicNoiseResponseScaled_def, isotropicNoiseResponse_def]
  norm_num

/-- Active antenna available power at the open-circuit receiving array beamformer output:
`|w₂ᴴ v_oc|² / (8 * w₂ᴴ Re{Z₂₂} w₂)`. -/
noncomputable def activeAvailablePowerOC {n₂ : Type*} [Fintype n₂]
    (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ v_oc : n₂ → ℂ) : ℝ :=
  Complex.normSq (star w₂ ⬝ᵥ v_oc) / (8 * weightedQuadForm (ofRealPart Z₂₂) w₂)

/-- Unfolding lemma for `activeAvailablePowerOC`. -/
theorem activeAvailablePowerOC_def {n₂ : Type*} [Fintype n₂]
    (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ v_oc : n₂ → ℂ) :
    activeAvailablePowerOC Z₂₂ w₂ v_oc =
      Complex.normSq (star w₂ ⬝ᵥ v_oc) / (8 * weightedQuadForm (ofRealPart Z₂₂) w₂) := by rfl

/-- Invariance of `activeAvailablePowerOC` under nonzero scalar scaling of the beamformer
weights `w₂`. -/
theorem activeAvailablePowerOC_smul_weights {n₂ : Type*} [Fintype n₂]
    (Z₂₂ : Matrix n₂ n₂ ℂ) {c : ℂ} (hc : c ≠ 0) (w₂ v_oc : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeAvailablePowerOC Z₂₂ (c • w₂) v_oc = activeAvailablePowerOC Z₂₂ w₂ v_oc := by
  have hc_norm : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hdot : star (c • w₂) ⬝ᵥ v_oc = star c * (star w₂ ⬝ᵥ v_oc) := by
    rw [← beamOutputVoltage_def, beamOutputVoltage_smul_left, beamOutputVoltage_def]
  rw [activeAvailablePowerOC_def, activeAvailablePowerOC_def, hdot, Complex.normSq_mul,
    Complex.star_def, Complex.normSq_conj, weightedQuadForm_smul]
  field_simp [hc_norm, hQ₂]

/-- Calibration identity: for any nonzero reference resistance `R`, noise bandwidth factors
`kB, T₀, B`, and nondegenerate weight quadratic form `w₂ᴴ Re{Z₂₂} w₂ ≠ 0`, dividing the beam
output power by the resistance-consistent isotropic noise gain recovers
`activeAvailablePowerOC`. -/
theorem activeAvailablePowerOC_eq_from_scaled_noise {n₂ : Type*} [Fintype n₂]
    {R kB T₀ B : ℝ} (hR : R ≠ 0) (hkB : kB ≠ 0) (hT₀ : T₀ ≠ 0) (hB : B ≠ 0)
    (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ v_oc : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeAvailablePowerFromNoise (beamOutputPower R (beamOutputVoltage w₂ v_oc))
        (isotropicNoiseResponseScaled R kB T₀ B Z₂₂ w₂) kB T₀ B =
      activeAvailablePowerOC Z₂₂ w₂ v_oc := by
  rw [activeAvailablePowerFromNoise_def, beamOutputPower_def, beamOutputVoltage_def,
    isotropicNoiseResponseScaled_def, activeAvailablePowerOC_def]
  field_simp [hR, hkB, hT₀, hB, hQ₂]
  ring

/-- With the voltage-squared convention `R = 1 / 2` (`beamOutputPower (1 / 2) v_out = |v_out|²`),
the unscaled `isotropicNoiseResponse` calibrates directly to `activeAvailablePowerOC`. -/
theorem activeAvailablePowerOC_eq_from_half_noise {n₂ : Type*} [Fintype n₂]
    {kB T₀ B : ℝ} (hkB : kB ≠ 0) (hT₀ : T₀ ≠ 0) (hB : B ≠ 0)
    (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ v_oc : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeAvailablePowerFromNoise (beamOutputPower (1 / 2) (beamOutputVoltage w₂ v_oc))
        (isotropicNoiseResponse kB T₀ B Z₂₂ w₂) kB T₀ B =
      activeAvailablePowerOC Z₂₂ w₂ v_oc := by
  rw [← isotropicNoiseResponseScaled_half]
  exact activeAvailablePowerOC_eq_from_scaled_noise (by norm_num) hkB hT₀ hB Z₂₂ w₂ v_oc hQ₂

/-- At unit resistance `R = 1` combined with unscaled `isotropicNoiseResponse`, the ratio
carries an extra factor of `1 / 2` relative to `activeAvailablePowerOC`. -/
theorem activeAvailablePowerFromNoise_unitResistance_unscaled {n₂ : Type*} [Fintype n₂]
    {kB T₀ B : ℝ} (hkB : kB ≠ 0) (hT₀ : T₀ ≠ 0) (hB : B ≠ 0)
    (Z₂₂ : Matrix n₂ n₂ ℂ) (w₂ v_oc : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeAvailablePowerFromNoise (beamOutputPower 1 (beamOutputVoltage w₂ v_oc))
        (isotropicNoiseResponse kB T₀ B Z₂₂ w₂) kB T₀ B =
      (1 / 2 : ℝ) * activeAvailablePowerOC Z₂₂ w₂ v_oc := by
  rw [activeAvailablePowerFromNoise_def, beamOutputPower_unitResistance, beamOutputVoltage_def,
    isotropicNoiseResponse_def, activeAvailablePowerOC_def]
  field_simp [hkB, hT₀, hB, hQ₂]

/-- Active antenna unnamed power gain in the open-circuit loaded system:
`|w₂ᴴ Z₂₁ i₁|² / (4 * (i₁ᴴ Re{Z₁₁} i₁) * (w₂ᴴ Re{Z₂₂} w₂))`. -/
noncomputable def activeUnnamedPowerGainOC {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ)
    (i₁ : n₁ → ℂ) (w₂ : n₂ → ℂ) : ℝ :=
  Complex.normSq (star w₂ ⬝ᵥ (Z₂₁ *ᵥ i₁)) /
    (4 * weightedQuadForm (ofRealPart Z₁₁) i₁ * weightedQuadForm (ofRealPart Z₂₂) w₂)

/-- Unfolding lemma for `activeUnnamedPowerGainOC`. -/
theorem activeUnnamedPowerGainOC_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ)
    (i₁ : n₁ → ℂ) (w₂ : n₂ → ℂ) :
    activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁ w₂ =
      Complex.normSq (star w₂ ⬝ᵥ (Z₂₁ *ᵥ i₁)) /
        (4 * weightedQuadForm (ofRealPart Z₁₁) i₁ * weightedQuadForm (ofRealPart Z₂₂) w₂) := by
  rfl

/-- Ratio of active antenna available power at array 2 to real-part accepted power at array 1
equals `activeUnnamedPowerGainOC`. -/
theorem activeAvailablePowerOC_div_acceptedPowerRealPart_eq {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ)
    (i₁ : n₁ → ℂ) (w₂ : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart Z₁₁) i₁ ≠ 0)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeAvailablePowerOC Z₂₂ w₂ (openCircuitVoltage Z₂₁ i₁) / acceptedPowerRealPart Z₁₁ i₁ =
      activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁ w₂ := by
  rw [activeAvailablePowerOC_def, openCircuitVoltage_def, acceptedPowerRealPart_def,
    activeUnnamedPowerGainOC_def]
  field_simp [hQ₁, hQ₂]
  ring

/-- When `Z₁₁` is symmetric, the ratio of active antenna available power at array 2 to accepted
power `acceptedPower Z₁₁ i₁` equals `activeUnnamedPowerGainOC`. -/
theorem activeAvailablePowerOC_div_acceptedPower_eq_of_isSymm {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    {Z₁₁ : Matrix n₁ n₁ ℂ} (hZ₁₁ : Z₁₁.IsSymm) (Z₂₂ : Matrix n₂ n₂ ℂ)
    (Z₂₁ : Matrix n₂ n₁ ℂ) (i₁ : n₁ → ℂ) (w₂ : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart Z₁₁) i₁ ≠ 0)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeAvailablePowerOC Z₂₂ w₂ (openCircuitVoltage Z₂₁ i₁) / acceptedPower Z₁₁ i₁ =
      activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁ w₂ := by
  rw [acceptedPower_eq_realPart_of_isSymm hZ₁₁,
    activeAvailablePowerOC_div_acceptedPowerRealPart_eq Z₁₁ Z₂₂ Z₂₁ i₁ w₂ hQ₁ hQ₂]

/-- Invariance of `activeUnnamedPowerGainOC` under nonzero scalar scaling of the receiving
beamformer weights `w₂`. -/
theorem activeUnnamedPowerGainOC_smul_weights {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ)
    (i₁ : n₁ → ℂ) {c : ℂ} (hc : c ≠ 0) (w₂ : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ ≠ 0) :
    activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁ (c • w₂) =
      activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁ w₂ := by
  have hc_norm : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hdot : star (c • w₂) ⬝ᵥ (Z₂₁ *ᵥ i₁) = star c * (star w₂ ⬝ᵥ (Z₂₁ *ᵥ i₁)) := by
    rw [← beamOutputVoltage_def, beamOutputVoltage_smul_left, beamOutputVoltage_def]
  rw [activeUnnamedPowerGainOC_def, activeUnnamedPowerGainOC_def, hdot, Complex.normSq_mul,
    Complex.star_def, Complex.normSq_conj, weightedQuadForm_smul]
  by_cases hQ₁ : weightedQuadForm (ofRealPart Z₁₁) i₁ = 0
  · simp [hQ₁]
  · field_simp [hc_norm, hQ₁, hQ₂]

/-- Invariance of `activeUnnamedPowerGainOC` under nonzero scalar scaling of the transmitting
currents `i₁`. -/
theorem activeUnnamedPowerGainOC_smul_currents {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ)
    {c : ℂ} (hc : c ≠ 0) (i₁ : n₁ → ℂ) (w₂ : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart Z₁₁) i₁ ≠ 0) :
    activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ (c • i₁) w₂ =
      activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁ w₂ := by
  have hc_norm : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hdot : star w₂ ⬝ᵥ (Z₂₁ *ᵥ (c • i₁)) = c * (star w₂ ⬝ᵥ (Z₂₁ *ᵥ i₁)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [activeUnnamedPowerGainOC_def, activeUnnamedPowerGainOC_def, hdot, Complex.normSq_mul,
    weightedQuadForm_smul]
  by_cases hQ₂ : weightedQuadForm (ofRealPart Z₂₂) w₂ = 0
  · simp [hQ₂]
  · field_simp [hc_norm, hQ₁, hQ₂]

/-- Real-part quadratic form invariance under entrywise complex conjugation:
`(star x)ᴴ Re{M} (star x) = xᴴ Re{M} x` for any complex square matrix `M`. -/
theorem weightedQuadForm_ofRealPart_star {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (x : n → ℂ) :
    weightedQuadForm (ofRealPart M) (star x) = weightedQuadForm (ofRealPart M) x := by
  rw [weightedQuadForm_def, weightedQuadForm_def]
  have hconj : star (star x ⬝ᵥ (ofRealPart M *ᵥ x)) =
      star (star x) ⬝ᵥ (ofRealPart M *ᵥ star x) := by
    rw [star_star]
    simp only [dotProduct, Matrix.mulVec, ofRealPart_apply, Pi.star_apply, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- Evaluation of `activeUnnamedPowerGainOC` when the array 2 receive beamformer weights satisfy
the pattern-matching condition `w₂ = c₂ • star i₂B` (`c₂ ≠ 0`). -/
theorem activeUnnamedPowerGainOC_eq_at_conj_currents {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (Z₁₁ : Matrix n₁ n₁ ℂ) (Z₂₂ : Matrix n₂ n₂ ℂ) (Z₂₁ : Matrix n₂ n₁ ℂ)
    (i₁A : n₁ → ℂ) {c₂ : ℂ} (hc₂ : c₂ ≠ 0) (i₂B : n₂ → ℂ)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) i₂B ≠ 0) :
    activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁A (c₂ • star i₂B) =
      Complex.normSq (i₂B ⬝ᵥ (Z₂₁ *ᵥ i₁A)) /
        (4 * weightedQuadForm (ofRealPart Z₁₁) i₁A * weightedQuadForm (ofRealPart Z₂₂) i₂B) := by
  have hQ₂_star : weightedQuadForm (ofRealPart Z₂₂) (star i₂B) ≠ 0 := by
    rwa [weightedQuadForm_ofRealPart_star]
  rw [activeUnnamedPowerGainOC_smul_weights Z₁₁ Z₂₂ Z₂₁ i₁A hc₂ (star i₂B) hQ₂_star,
    activeUnnamedPowerGainOC_def, star_star, weightedQuadForm_ofRealPart_star]

/-- Link-direction reciprocity for the open-circuit active antenna unnamed power gain: when the
block impedance matrix `Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂` is symmetric and both arrays satisfy
the conjugate transmit-receive pattern-matching constraints `w₂ = c₂ • star i₂B` and
`w₁ = c₁ • star i₁A`, the forward and reverse gains are equal (`G_AU^a = G_BU^a`). -/
theorem activeUnnamedPowerGainOC_reciprocity {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {Z₁₁ : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (i₁A : n₁ → ℂ) (i₂B : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart Z₁₁) i₁A ≠ 0)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) i₂B ≠ 0) :
    activeUnnamedPowerGainOC Z₁₁ Z₂₂ Z₂₁ i₁A (c₂ • star i₂B) =
      activeUnnamedPowerGainOC Z₂₂ Z₁₁ Z₁₂ i₂B (c₁ • star i₁A) := by
  obtain ⟨_, _, h21⟩ := (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mp hZ
  rw [activeUnnamedPowerGainOC_eq_at_conj_currents Z₁₁ Z₂₂ Z₂₁ i₁A hc₂ i₂B hQ₂,
    activeUnnamedPowerGainOC_eq_at_conj_currents Z₂₂ Z₁₁ Z₁₂ i₂B hc₁ i₁A hQ₁, h21]
  have hnum : i₂B ⬝ᵥ (Z₁₂ᵀ *ᵥ i₁A) = i₁A ⬝ᵥ (Z₁₂ *ᵥ i₂B) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hnum]
  field_simp [hQ₁, hQ₂]

/-- Power-ratio formulation of link-direction reciprocity in terms of `activeAvailablePowerOC` and
`acceptedPower`. -/
theorem activeAvailablePowerOC_div_acceptedPower_reciprocity {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    {Z₁₁ : Matrix n₁ n₁ ℂ} {Z₁₂ : Matrix n₁ n₂ ℂ}
    {Z₂₁ : Matrix n₂ n₁ ℂ} {Z₂₂ : Matrix n₂ n₂ ℂ}
    (hZ : (Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂).IsSymm)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (i₁A : n₁ → ℂ) (i₂B : n₂ → ℂ)
    (hQ₁ : weightedQuadForm (ofRealPart Z₁₁) i₁A ≠ 0)
    (hQ₂ : weightedQuadForm (ofRealPart Z₂₂) i₂B ≠ 0) :
    activeAvailablePowerOC Z₂₂ (c₂ • star i₂B) (openCircuitVoltage Z₂₁ i₁A) /
        acceptedPower Z₁₁ i₁A =
      activeAvailablePowerOC Z₁₁ (c₁ • star i₁A) (openCircuitVoltage Z₁₂ i₂B) /
        acceptedPower Z₂₂ i₂B := by
  obtain ⟨h11, h22, _⟩ := (fromBlocks_isSymm_iff Z₁₁ Z₁₂ Z₂₁ Z₂₂).mp hZ
  have hQ₁_w : weightedQuadForm (ofRealPart Z₁₁) (c₁ • star i₁A) ≠ 0 := by
    rw [weightedQuadForm_smul, weightedQuadForm_ofRealPart_star]
    exact mul_ne_zero (Complex.normSq_pos.mpr hc₁).ne' hQ₁
  have hQ₂_w : weightedQuadForm (ofRealPart Z₂₂) (c₂ • star i₂B) ≠ 0 := by
    rw [weightedQuadForm_smul, weightedQuadForm_ofRealPart_star]
    exact mul_ne_zero (Complex.normSq_pos.mpr hc₂).ne' hQ₂
  rw [activeAvailablePowerOC_div_acceptedPower_eq_of_isSymm h11 Z₂₂ Z₂₁ i₁A _ hQ₁ hQ₂_w,
    activeAvailablePowerOC_div_acceptedPower_eq_of_isSymm h22 Z₁₁ Z₁₂ i₂B _ hQ₂ hQ₁_w,
    activeUnnamedPowerGainOC_reciprocity hZ hc₁ hc₂ i₁A i₂B hQ₁ hQ₂]

end OpenCircuitMultiport

end Papers.arxiv_2401_13775
