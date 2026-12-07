module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sepideh Javadi, Sajad Faramarzi, Farshad
   Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck,
   George K. Karagiannidis, "SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
   Multiple Access", arXiv:2402.16629 (v2), https://arxiv.org/abs/2402.16629v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2402_16629.ChannelAndDimming

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Indoor Room Geometry, Vertical LoS Links, and Simulation Parameters

This module formalizes the 3D indoor room geometry, 6-LED ceiling array layout, vertical
line-of-sight (LoS) optical link geometry, and simulation parameter values from Section IV of
Sepideh Javadi, Sajad Faramarzi, Farshad Zeinali, Hosein Zarini, Mohammad Robat Mili,
Panagiotis D. Diamantoulakis, Eduard Jorswieck, and George K. Karagiannidis, *"SLIPT in Joint
Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access"* (`arXiv:2402.16629v2`).

## Main declarations

### 3D Indoor Room and 6-LED Ceiling Array Geometry
- `IndoorRoom`: rectangular room dimensions `(lengthX, widthY, heightZ, userMaxZ)`.
- `IsInRoomBox`, `IsInUserZone`, `IsInRoomBox.of_isInUserZone`: room and user-zone box membership.
- `paperRoom`: the `8 m × 8 m × 3 m` room with `1 m` maximum user height.
- `paperLedCoords`, `paperLedPos`: 3D coordinates of the `6` uniformly spaced ceiling LEDs.
- `paperLedPos_mem_room`, `paperLedPos_x_spacing`, `paperLedPos_y_spacing`,
  `paperLedPos_injective`, `paperLed_user_linkDistance_ge`: geometric spacing, distinctness, and
  minimum LED-to-user distance bounds.

### Vertical LoS Geometry Bridge
- `verticalCosAngle`, `verticalCosAngle_pos`, `verticalCosAngle_le_one`: cosine of the vertical
  irradiance/incidence angle between a ceiling LED and a user receiver.
- `verticalLosGain`, `verticalLosGain_nonneg`, `verticalLosGain_pos`: 3D coordinate vertical LoS
  optical channel DC gain.

### Simulation Parameters
- `table1FOV`, `table1RefractiveIndex`, `table1HalfPowerAngle`, `table1PDArea`,
  `table1CurrentHigh`, `table1CurrentLow`, `table1RefBias`, `table1DarkSat`,
  `table1ThermalVoltage`, `table1AmpFactor`, `table1ConvFactor`, `table1FillFactor`,
  `table1NumLEDs`, `table1PowerBudget`: physical and electrical simulation constants.
- `table1RefBias_eq_jdReferenceBias`, `table1LambertianOrder_eq_one`,
  `table1ConcentratorGain_zero`: exact consistency identities with the channel and dimming models.

## Source correspondence

- Section IV (line 306 of `ICC2024.tex`): `IndoorRoom`, `IsInRoomBox`, `IsInUserZone`, `paperRoom`,
  `paperLedCoords`, `paperLedPos`, `paperLedPos_mem_room`, `paperLedPos_x_spacing`,
  `paperLedPos_y_spacing`, `paperLedPos_injective`, `paperLed_user_linkDistance_ge`.
- Vertical LoS link geometry: `verticalCosAngle` and `verticalLosGain`.
- Section IV, Table I: `table1FOV` through `table1PowerBudget`,
  `table1RefBias_eq_jdReferenceBias`, `table1LambertianOrder_eq_one`,
  `table1ConcentratorGain_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_16629

/-! ### 3D Indoor Room and 6-LED Array Geometry -/

/-- Three-dimensional rectangular indoor room dimensions with maximum user receiver height. -/
@[ext]
structure IndoorRoom where
  /-- Room length along the `x`-axis in meters. -/
  lengthX : ℝ
  /-- Room width along the `y`-axis in meters. -/
  widthY : ℝ
  /-- Room ceiling height along the `z`-axis in meters. -/
  heightZ : ℝ
  /-- Maximum user receiver height along the `z`-axis in meters. -/
  userMaxZ : ℝ

/-- Membership predicate asserting that a 3D point `p` lies inside the closed room box
`[0, room.lengthX] × [0, room.widthY] × [0, room.heightZ]`. -/
def IsInRoomBox (room : IndoorRoom) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 ≤ p 0 ∧ p 0 ≤ room.lengthX ∧
    0 ≤ p 1 ∧ p 1 ≤ room.widthY ∧ 0 ≤ p 2 ∧ p 2 ≤ room.heightZ

/-- Definitional unfolding of `IsInRoomBox`. -/
theorem isInRoomBox_def (room : IndoorRoom) (p : EuclideanSpace ℝ (Fin 3)) :
    IsInRoomBox room p ↔
      0 ≤ p 0 ∧ p 0 ≤ room.lengthX ∧
        0 ≤ p 1 ∧ p 1 ≤ room.widthY ∧ 0 ≤ p 2 ∧ p 2 ≤ room.heightZ :=
  Iff.rfl

/-- Simp and grind characterization of `IsInRoomBox`. -/
@[simp, grind =]
theorem isInRoomBox_iff (room : IndoorRoom) (p : EuclideanSpace ℝ (Fin 3)) :
    IsInRoomBox room p ↔
      0 ≤ p 0 ∧ p 0 ≤ room.lengthX ∧
        0 ≤ p 1 ∧ p 1 ≤ room.widthY ∧ 0 ≤ p 2 ∧ p 2 ≤ room.heightZ :=
  Iff.rfl

/-- Membership predicate asserting that a 3D user position `p` lies inside the closed user zone
`[0, room.lengthX] × [0, room.widthY] × [0, room.userMaxZ]`. -/
def IsInUserZone (room : IndoorRoom) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 ≤ p 0 ∧ p 0 ≤ room.lengthX ∧
    0 ≤ p 1 ∧ p 1 ≤ room.widthY ∧ 0 ≤ p 2 ∧ p 2 ≤ room.userMaxZ

/-- Definitional unfolding of `IsInUserZone`. -/
theorem isInUserZone_def (room : IndoorRoom) (p : EuclideanSpace ℝ (Fin 3)) :
    IsInUserZone room p ↔
      0 ≤ p 0 ∧ p 0 ≤ room.lengthX ∧
        0 ≤ p 1 ∧ p 1 ≤ room.widthY ∧ 0 ≤ p 2 ∧ p 2 ≤ room.userMaxZ :=
  Iff.rfl

/-- Simp and grind characterization of `IsInUserZone`. -/
@[simp, grind =]
theorem isInUserZone_iff (room : IndoorRoom) (p : EuclideanSpace ℝ (Fin 3)) :
    IsInUserZone room p ↔
      0 ≤ p 0 ∧ p 0 ≤ room.lengthX ∧
        0 ≤ p 1 ∧ p 1 ≤ room.widthY ∧ 0 ≤ p 2 ∧ p 2 ≤ room.userMaxZ :=
  Iff.rfl

/-- Any point in the user zone lies in the full room box whenever `room.userMaxZ ≤ room.heightZ`. -/
theorem IsInRoomBox.of_isInUserZone {room : IndoorRoom} {p : EuclideanSpace ℝ (Fin 3)}
    (hZ : room.userMaxZ ≤ room.heightZ) (hp : IsInUserZone room p) :
    IsInRoomBox room p := by
  rw [isInUserZone_def] at hp
  rw [isInRoomBox_def]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, le_trans hp.2.2.2.2.2 hZ⟩

/-- Indoor room geometry `(8 m × 8 m × 3 m)` with maximum user height `1 m`. -/
def paperRoom : IndoorRoom := ⟨8, 8, 3, 1⟩

/-- Definitional unfolding of `paperRoom`. -/
theorem paperRoom_def : paperRoom = ⟨8, 8, 3, 1⟩ :=
  rfl

/-- Cartesian coordinates `(x, y, z)` in meters of the `6` uniformly spaced ceiling LEDs at
`x ∈ {2, 4, 6}`, `y ∈ {2, 6}`, and ceiling height `z = 3`. -/
def paperLedCoords : Fin 6 → Fin 3 → ℝ
  | 0 => ![2, 2, 3]
  | 1 => ![4, 2, 3]
  | 2 => ![6, 2, 3]
  | 3 => ![2, 6, 3]
  | 4 => ![4, 6, 3]
  | 5 => ![6, 6, 3]

/-- Definitional unfolding of `paperLedCoords`. -/
theorem paperLedCoords_def :
    paperLedCoords = ![
      ![2, 2, 3], ![4, 2, 3], ![6, 2, 3],
      ![2, 6, 3], ![4, 6, 3], ![6, 6, 3]
    ] := by
  ext n i
  fin_cases n <;> fin_cases i <;> rfl

/-- Three-dimensional Euclidean position of ceiling LED `n : Fin 6` in the `8 m × 8 m × 3 m`
room. -/
def paperLedPos (n : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (paperLedCoords n)

/-- Definitional unfolding of `paperLedPos`. -/
theorem paperLedPos_def (n : Fin 6) :
    paperLedPos n = (WithLp.equiv 2 (Fin 3 → ℝ)).symm (paperLedCoords n) :=
  rfl

/-- Coordinatewise evaluation of `paperLedPos`. -/
@[simp, grind =]
theorem paperLedPos_apply (n : Fin 6) (i : Fin 3) :
    paperLedPos n i = paperLedCoords n i :=
  rfl

/-- All `6` ceiling LEDs lie inside the closed `8 m × 8 m × 3 m` room box. -/
theorem paperLedPos_mem_room : ∀ n : Fin 6, IsInRoomBox paperRoom (paperLedPos n) := by
  intro n
  rw [isInRoomBox_def, paperRoom_def]
  fin_cases n <;> norm_num [paperLedPos_apply, paperLedCoords]

/-- Adjacent ceiling LEDs sharing the same `y`-coordinate have horizontal spacing `2 m`. -/
theorem paperLedPos_x_spacing :
    linkDistance (paperLedPos 0) (paperLedPos 1) = 2 ∧
      linkDistance (paperLedPos 1) (paperLedPos 2) = 2 ∧
      linkDistance (paperLedPos 3) (paperLedPos 4) = 2 ∧
      linkDistance (paperLedPos 4) (paperLedPos 5) = 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [linkDistance_eq_sqrt, paperLedPos_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · norm_num [paperLedCoords]
      exact hsqrt4

/-- Adjacent ceiling LEDs sharing the same `x`-coordinate have lateral spacing `4 m`. -/
theorem paperLedPos_y_spacing :
    linkDistance (paperLedPos 0) (paperLedPos 3) = 4 ∧
      linkDistance (paperLedPos 1) (paperLedPos 4) = 4 ∧
      linkDistance (paperLedPos 2) (paperLedPos 5) = 4 := by
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [linkDistance_eq_sqrt, paperLedPos_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
    · norm_num [paperLedCoords]
      exact hsqrt16

/-- The `6` ceiling LED positions are pairwise distinct. -/
theorem paperLedPos_injective : Function.Injective paperLedPos := by
  intro m n h
  have h0 : paperLedPos m 0 = paperLedPos n 0 := congrArg (fun p ↦ p 0) h
  have h1 : paperLedPos m 1 = paperLedPos n 1 := congrArg (fun p ↦ p 1) h
  clear h
  fin_cases m <;> fin_cases n <;> simp_all [paperLedPos_apply, paperLedCoords]

/-- Every user receiver inside `paperRoom`'s user zone has distance at least `2 m` from every
ceiling LED. -/
theorem paperLed_user_linkDistance_ge (n : Fin 6) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsInUserZone paperRoom u) :
    2 ≤ linkDistance (paperLedPos n) u := by
  rw [isInUserZone_def, paperRoom_def] at hu
  have hz : paperLedPos n 2 = 3 := by
    fin_cases n <;> norm_num [paperLedPos_apply, paperLedCoords]
  have hdz : 2 ≤ paperLedPos n 2 - u 2 := by linarith [hu.2.2.2.2.2]
  have hdzSq : (2 : ℝ) ^ 2 ≤ (paperLedPos n 2 - u 2) ^ 2 := by nlinarith
  have hsq :
      (2 : ℝ) ^ 2 ≤
        (paperLedPos n 0 - u 0) ^ 2 + (paperLedPos n 1 - u 1) ^ 2 +
          (paperLedPos n 2 - u 2) ^ 2 := by
    linarith [sq_nonneg (paperLedPos n 0 - u 0), sq_nonneg (paperLedPos n 1 - u 1)]
  rw [linkDistance_eq_sqrt]
  calc
    (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt ((paperLedPos n 0 - u 0) ^ 2 + (paperLedPos n 1 - u 1) ^ 2 +
          (paperLedPos n 2 - u 2) ^ 2) := Real.sqrt_le_sqrt hsq

/-! ### Vertical LoS Geometry Bridge -/

/-- Cosine `(ledPos 2 - userPos 2) / linkDistance ledPos userPos` of the vertical irradiance and
incidence angles between a downward-facing ceiling LED and an upward-facing user receiver. -/
noncomputable def verticalCosAngle (ledPos userPos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ledPos 2 - userPos 2) / linkDistance ledPos userPos

/-- Definitional unfolding of `verticalCosAngle`. -/
theorem verticalCosAngle_def (ledPos userPos : EuclideanSpace ℝ (Fin 3)) :
    verticalCosAngle ledPos userPos = (ledPos 2 - userPos 2) / linkDistance ledPos userPos :=
  rfl

/-- When the ceiling LED is strictly above the user (`userPos 2 < ledPos 2`), the vertical cosine
`verticalCosAngle ledPos userPos` is strictly positive. -/
theorem verticalCosAngle_pos {ledPos userPos : EuclideanSpace ℝ (Fin 3)}
    (hz : userPos 2 < ledPos 2) :
    0 < verticalCosAngle ledPos userPos := by
  have hne : ledPos ≠ userPos := by
    intro h
    rw [h] at hz
    exact lt_irrefl _ hz
  have hdist : 0 < linkDistance ledPos userPos := (linkDistance_pos_iff ledPos userPos).2 hne
  rw [verticalCosAngle_def]
  exact div_pos (sub_pos.mpr hz) hdist

/-- For any two distinct 3D positions `ledPos ≠ userPos`, `verticalCosAngle ledPos userPos ≤ 1`. -/
theorem verticalCosAngle_le_one {ledPos userPos : EuclideanSpace ℝ (Fin 3)}
    (hne : ledPos ≠ userPos) :
    verticalCosAngle ledPos userPos ≤ 1 := by
  have hdist : 0 < linkDistance ledPos userPos := (linkDistance_pos_iff ledPos userPos).2 hne
  rw [verticalCosAngle_def, div_le_one hdist, linkDistance_eq_sqrt]
  have hle : ledPos 2 - userPos 2 ≤ Real.sqrt ((ledPos 2 - userPos 2) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]
    exact le_abs_self _
  have hsq :
      (ledPos 2 - userPos 2) ^ 2 ≤
        (ledPos 0 - userPos 0) ^ 2 + (ledPos 1 - userPos 1) ^ 2 +
          (ledPos 2 - userPos 2) ^ 2 := by
    linarith [sq_nonneg (ledPos 0 - userPos 0), sq_nonneg (ledPos 1 - userPos 1)]
  exact hle.trans (Real.sqrt_le_sqrt hsq)

/-- Vertical line-of-sight optical channel DC gain between a downward-facing LED at `ledPos` and
an upward-facing single-PD receiver at `userPos`, using
`Real.arccos (verticalCosAngle ledPos userPos)` for both irradiance and incidence angles. -/
noncomputable def verticalLosGain (aOWC phiHalf nR psiC : ℝ)
    (ledPos userPos : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  losChannelGain aOWC phiHalf nR psiC (linkDistance ledPos userPos)
    (Real.arccos (verticalCosAngle ledPos userPos))
    (Real.arccos (verticalCosAngle ledPos userPos))

/-- Definitional unfolding of `verticalLosGain`. -/
theorem verticalLosGain_def (aOWC phiHalf nR psiC : ℝ)
    (ledPos userPos : EuclideanSpace ℝ (Fin 3)) :
    verticalLosGain aOWC phiHalf nR psiC ledPos userPos =
      losChannelGain aOWC phiHalf nR psiC (linkDistance ledPos userPos)
        (Real.arccos (verticalCosAngle ledPos userPos))
        (Real.arccos (verticalCosAngle ledPos userPos)) :=
  rfl

/-- The vertical line-of-sight optical channel gain is nonnegative for `0 ≤ aOWC`,
`0 < phiHalf < Real.pi / 2`, and `0 < psiC ≤ Real.pi / 2`. -/
theorem verticalLosGain_nonneg {aOWC phiHalf nR psiC : ℝ}
    {ledPos userPos : EuclideanSpace ℝ (Fin 3)}
    (ha : 0 ≤ aOWC) (hphiHalf0 : 0 < phiHalf) (hphiHalfPi : phiHalf < Real.pi / 2)
    (hpsiC0 : 0 < psiC) (hpsiCPi : psiC ≤ Real.pi / 2) :
    0 ≤ verticalLosGain aOWC phiHalf nR psiC ledPos userPos := by
  rw [verticalLosGain_def]
  set theta := Real.arccos (verticalCosAngle ledPos userPos)
  rcases le_total theta psiC with hle | hlt
  · exact losChannelGain_nonneg ha hphiHalf0 hphiHalfPi (Real.arccos_nonneg _)
      (hle.trans hpsiCPi) hpsiC0 hpsiCPi
  · rcases eq_or_lt_of_le hlt with hEq | hgt
    · exact losChannelGain_nonneg ha hphiHalf0 hphiHalfPi (Real.arccos_nonneg _)
        (hEq.symm.le.trans hpsiCPi) hpsiC0 hpsiCPi
    · rw [losChannelGain_of_gt hgt]

/-- The vertical line-of-sight optical channel gain is strictly positive when `0 < aOWC`,
`0 < phiHalf < Real.pi / 2`, `0 < nR`, `0 < psiC < Real.pi / 2`, `userPos 2 < ledPos 2`, and
`Real.cos psiC ≤ verticalCosAngle ledPos userPos`. -/
theorem verticalLosGain_pos {aOWC phiHalf nR psiC : ℝ}
    {ledPos userPos : EuclideanSpace ℝ (Fin 3)}
    (ha : 0 < aOWC) (hphiHalf0 : 0 < phiHalf) (hphiHalfPi : phiHalf < Real.pi / 2)
    (hnR : 0 < nR) (hpsiC0 : 0 < psiC) (hpsiCPi : psiC < Real.pi / 2)
    (hz : userPos 2 < ledPos 2) (hfov : Real.cos psiC ≤ verticalCosAngle ledPos userPos) :
    0 < verticalLosGain aOWC phiHalf nR psiC ledPos userPos := by
  have hne : ledPos ≠ userPos := by
    intro h
    rw [h] at hz
    exact lt_irrefl _ hz
  have hdist : 0 < linkDistance ledPos userPos := (linkDistance_pos_iff ledPos userPos).2 hne
  have hcosPos : 0 < verticalCosAngle ledPos userPos := verticalCosAngle_pos hz
  have hphiPi : Real.arccos (verticalCosAngle ledPos userPos) < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr hcosPos
  have hpsiC : Real.arccos (verticalCosAngle ledPos userPos) ≤ psiC := by
    have hpi : psiC ≤ Real.pi := le_trans hpsiCPi.le (half_le_self Real.pi_pos.le)
    calc
      Real.arccos (verticalCosAngle ledPos userPos)
          ≤ Real.arccos (Real.cos psiC) := Real.arccos_le_arccos hfov
      _ = psiC := Real.arccos_cos hpsiC0.le hpi
  rw [verticalLosGain_def]
  exact losChannelGain_pos ha hphiHalf0 hphiHalfPi hdist hnR hpsiC0 hpsiCPi
    (Real.arccos_nonneg _) hphiPi (Real.arccos_nonneg _) hpsiC

/-! ### Simulation Parameters -/

/-- Receiver field-of-view semi-angle `Real.pi / 3` (`60°`) in radians. -/
noncomputable def table1FOV : ℝ := Real.pi / 3

/-- Definitional unfolding of `table1FOV`. -/
theorem table1FOV_def : table1FOV = Real.pi / 3 := rfl

/-- Internal refractive index `1.5` of the optical concentrator. -/
noncomputable def table1RefractiveIndex : ℝ := 3 / 2

/-- Definitional unfolding of `table1RefractiveIndex`. -/
theorem table1RefractiveIndex_def : table1RefractiveIndex = 3 / 2 := rfl

/-- LED semi-angle at half-power `Real.pi / 3` (`60°`) in radians. -/
noncomputable def table1HalfPowerAngle : ℝ := Real.pi / 3

/-- Definitional unfolding of `table1HalfPowerAngle`. -/
theorem table1HalfPowerAngle_def : table1HalfPowerAngle = Real.pi / 3 := rfl

/-- Physical photodiode surface area `1 cm² = 10⁻⁴ m²`. -/
noncomputable def table1PDArea : ℝ := 1 / 10000

/-- Definitional unfolding of `table1PDArea`. -/
theorem table1PDArea_def : table1PDArea = 1 / 10000 := rfl

/-- Maximum permissible LED current `10 mA = 0.01 A`. -/
noncomputable def table1CurrentHigh : ℝ := 1 / 100

/-- Definitional unfolding of `table1CurrentHigh`. -/
theorem table1CurrentHigh_def : table1CurrentHigh = 1 / 100 := rfl

/-- Minimum permissible LED current `0 A`. -/
def table1CurrentLow : ℝ := 0

/-- Definitional unfolding of `table1CurrentLow`. -/
theorem table1CurrentLow_def : table1CurrentLow = 0 := rfl

/-- Reference DC bias current `5 mA = 0.005 A` at full illumination. -/
noncomputable def table1RefBias : ℝ := 1 / 200

/-- Definitional unfolding of `table1RefBias`. -/
theorem table1RefBias_def : table1RefBias = 1 / 200 := rfl

/-- Photodiode dark saturation current `10⁻⁹ A`. -/
noncomputable def table1DarkSat : ℝ := 1 / 1000000000

/-- Definitional unfolding of `table1DarkSat`. -/
theorem table1DarkSat_def : table1DarkSat = 1 / 1000000000 := rfl

/-- Thermal voltage `25 mV = 0.025 V`. -/
noncomputable def table1ThermalVoltage : ℝ := 1 / 40

/-- Definitional unfolding of `table1ThermalVoltage`. -/
theorem table1ThermalVoltage_def : table1ThermalVoltage = 1 / 40 := rfl

/-- Power amplifier efficiency factor `1.2`. -/
noncomputable def table1AmpFactor : ℝ := 6 / 5

/-- Definitional unfolding of `table1AmpFactor`. -/
theorem table1AmpFactor_def : table1AmpFactor = 6 / 5 := rfl

/-- Optical-to-electrical power conversion factor `1`. -/
def table1ConvFactor : ℝ := 1

/-- Definitional unfolding of `table1ConvFactor`. -/
theorem table1ConvFactor_def : table1ConvFactor = 1 := rfl

/-- Energy-harvesting fill factor `0.75`. -/
noncomputable def table1FillFactor : ℝ := 3 / 4

/-- Definitional unfolding of `table1FillFactor`. -/
theorem table1FillFactor_def : table1FillFactor = 3 / 4 := rfl

/-- Total number of ceiling LEDs `6`. -/
def table1NumLEDs : ℕ := 6

/-- Definitional unfolding of `table1NumLEDs`. -/
theorem table1NumLEDs_def : table1NumLEDs = 6 := rfl

/-- Total optical power budget `20 W` of the LED array. -/
def table1PowerBudget : ℝ := 20

/-- Definitional unfolding of `table1PowerBudget`. -/
theorem table1PowerBudget_def : table1PowerBudget = 20 := rfl

/-- The midpoint reference DC bias `(table1CurrentLow + table1CurrentHigh) / 2` equals
`table1RefBias` (`5 mA`). -/
theorem table1RefBias_eq_jdReferenceBias :
    jdReferenceBias table1CurrentLow table1CurrentHigh = table1RefBias := by
  rw [jdReferenceBias_def, table1CurrentLow_def, table1CurrentHigh_def, table1RefBias_def]
  norm_num

/-- At the `60°` half-power semi-angle `table1HalfPowerAngle`, the Lambertian emission order
equals `1`. -/
theorem table1LambertianOrder_eq_one :
    lambertianOrder table1HalfPowerAngle = 1 := by
  rw [table1HalfPowerAngle_def, lambertianOrder_pi_div_three]

/-- Within the `60°` receiver field of view `table1FOV` with refractive index `1.5`, the optical
concentrator gain equals `3`. -/
theorem table1ConcentratorGain_zero :
    concentratorGain table1RefractiveIndex table1FOV 0 = 3 := by
  have hsinSq : (Real.sin (Real.pi / 3)) ^ 2 = 3 / 4 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 3)
    rw [Real.cos_pi_div_three] at h
    linarith
  rw [table1RefractiveIndex_def, table1FOV_def,
    concentratorGain_of_mem le_rfl (by positivity), hsinSq]
  norm_num

end Papers.arxiv_2402_16629
