/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Dan, Hongjiang Lei, Ki-Hong Park,
   Weijia Lei, Gaofeng Pan, "Proactive Eavesdropping in Relay Systems via Trajectory and Power
   Optimization", arXiv:2407.07314 (v1), https://arxiv.org/abs/2407.07314v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# System Model for Proactive Eavesdropping in AF Relay Systems

This module formalizes the physical, geometric, channel, rate, and rotary-wing propulsion power
model of the UAV-assisted proactive eavesdropping system in `arXiv:2407.07314v1` (Section II).
An illegitimate terrestrial source `S` communicates with a ground destination `D` via an
amplify-and-forward (AF) full-duplex relay `R` mounted at height `zR`, while a legitimate
full-duplex UAV `E` intercepts the source and relay signals and transmits artificial noise (AN)
to degrade `D`'s reception.

## Main declarations

* `Papers.arxiv_2407_07314.lift3D`, `Papers.arxiv_2407_07314.norm_sq_lift3D_sub`: isometric
  embedding of horizontal planar coordinates and altitude into `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2407_07314.RelayNetwork`, `Papers.arxiv_2407_07314.RelayNetwork.IsWellFormed`,
  `Papers.arxiv_2407_07314.RelayNetwork.dt`: physical geometry, wireless channel, jamming power,
  rotary-wing propulsion, and discrete time-slot parameters.
* `Papers.arxiv_2407_07314.distSqSE`, `Papers.arxiv_2407_07314.distSqSR`,
  `Papers.arxiv_2407_07314.distSqRE`, `Papers.arxiv_2407_07314.distSqRD`,
  `Papers.arxiv_2407_07314.distSqED`: squared 3D Euclidean link distances.
* `Papers.arxiv_2407_07314.gainSqSE`, `Papers.arxiv_2407_07314.gainSqSR`,
  `Papers.arxiv_2407_07314.gainSqRE`, `Papers.arxiv_2407_07314.gainSqRD`,
  `Papers.arxiv_2407_07314.gainSqED`, `Papers.arxiv_2407_07314.relayAmpSq`,
  `Papers.arxiv_2407_07314.relayAmp`: LoS channel power gains and AF relay amplification factor.
* `Papers.arxiv_2407_07314.snrD`, `Papers.arxiv_2407_07314.snrE`,
  `Papers.arxiv_2407_07314.rateD`, `Papers.arxiv_2407_07314.rateE`,
  `Papers.arxiv_2407_07314.eavesdropRate`, `Papers.arxiv_2407_07314.avgEavesdropRate`:
  instantaneous SNRs, achievable rates, eavesdropping rate (ER), and average ER (AER).
* `Papers.arxiv_2407_07314.horizontalPower`, `Papers.arxiv_2407_07314.verticalPower`:
  rotary-wing horizontal and vertical propulsion power models.
* `Papers.arxiv_2407_07314.FlightPlan2D`, `Papers.arxiv_2407_07314.FlightPlan3D`,
  `Papers.arxiv_2407_07314.SlackTrajectory2D`, `Papers.arxiv_2407_07314.SlackTrajectory3D`:
  trajectory, velocity, acceleration, jamming power, and convexification slack variable bundles.

## Source correspondence

Read against `double0629.tex` (`arXiv:2407.07314v1`, Section II):

* Eqs. `(1)`–`(2)`:
  `distSqSE`, `distSqSR`, `distSqRE`, `distSqRD`, `distSqED`, `gainSqSE`, `gainSqSR`, `gainSqRE`,
  `gainSqRD`, `gainSqED`.
* Eqs. `(3)`–`(8)`: `relayAmp`, `snrD`, `snrE`, `rateD`, `rateE`,
  `eavesdropRate`, `avgEavesdropRate`.
* Eqs. `(9)`–`(10)`: `horizontalPower`,
  `verticalPower`.

## Formalization Notes

None in Section II.
-/

public section

namespace Papers.arxiv_2407_07314

/-- Embeds horizontal planar coordinates `q ∈ ℝ²` and altitude `z ∈ ℝ` into `ℝ³`. -/
noncomputable def lift3D (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, z]

@[simp, grind =]
theorem lift3D_apply_zero (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift3D q z 0 = q 0 := by rfl

@[simp, grind =]
theorem lift3D_apply_one (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift3D q z 1 = q 1 := by rfl

@[simp, grind =]
theorem lift3D_apply_two (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift3D q z 2 = z := by rfl

/-- Squared Euclidean distance in `ℝ³` decomposes orthogonally into horizontal squared distance
plus vertical squared separation. -/
theorem norm_sq_lift3D_sub (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    ‖lift3D q₁ z₁ - lift3D q₂ z₂‖ ^ 2 = ‖q₁ - q₂‖ ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Parameters of a two-hop amplify-and-forward relay network under UAV proactive eavesdropping. -/
@[ext]
structure RelayNetwork where
  /-- Horizontal coordinates of the illegitimate source `S`. -/
  qS : EuclideanSpace ℝ (Fin 2)
  /-- Horizontal coordinates of the ground destination `D`. -/
  qD : EuclideanSpace ℝ (Fin 2)
  /-- Horizontal coordinates of the amplify-and-forward relay `R`. -/
  qR : EuclideanSpace ℝ (Fin 2)
  /-- Initial horizontal coordinates of the UAV eavesdropper `E`. -/
  qI : EuclideanSpace ℝ (Fin 2)
  /-- Final horizontal coordinates of the UAV eavesdropper `E`. -/
  qF : EuclideanSpace ℝ (Fin 2)
  /-- Altitude of the relay `R`. -/
  zR : ℝ
  /-- Initial altitude of the UAV eavesdropper `E`. -/
  HI : ℝ
  /-- Final altitude of the UAV eavesdropper `E`. -/
  HF : ℝ
  /-- Minimum allowed UAV flight altitude. -/
  Hmin : ℝ
  /-- Maximum allowed UAV flight altitude. -/
  Hmax : ℝ
  /-- Maximum horizontal UAV speed. -/
  vMaxXY : ℝ
  /-- Maximum horizontal UAV acceleration magnitude. -/
  aMaxXY : ℝ
  /-- Maximum vertical UAV speed. -/
  vMaxZ : ℝ
  /-- Maximum vertical UAV acceleration magnitude. -/
  aMaxZ : ℝ
  /-- Receiver noise power `σ²`. -/
  sigmaSq : ℝ
  /-- Channel power gain `β₀` at the unit reference distance. -/
  beta0 : ℝ
  /-- Source transmit power `P_S`. -/
  PS : ℝ
  /-- Relay transmit power `P_R`. -/
  PR : ℝ
  /-- Maximum UAV artificial-noise jamming power `P_E^max`. -/
  PEmax : ℝ
  /-- Rotary-wing blade profile power `P_0`. -/
  P0 : ℝ
  /-- Rotary-wing induced power `P_i`. -/
  Pi : ℝ
  /-- Mean rotor induced velocity in hover `v_0`. -/
  v0 : ℝ
  /-- Rotor blade tip speed `U_tip`. -/
  Utip : ℝ
  /-- Fuselage drag ratio `d_0`. -/
  d0 : ℝ
  /-- Air density `ρ`. -/
  rho : ℝ
  /-- Rotor solidity `s`. -/
  s : ℝ
  /-- Rotor disc area `A`. -/
  A : ℝ
  /-- Average horizontal propulsion power budget `P_hor^ave`. -/
  PhorAve : ℝ
  /-- Average vertical propulsion power budget `P_ver^ave`. -/
  PverAve : ℝ
  /-- UAV weight `W`. -/
  W : ℝ
  /-- Number of discrete flight time slots `N`. -/
  N : ℕ
  /-- Total flight duration `T`. -/
  T : ℝ

namespace RelayNetwork

/-- Physical standing well-formedness assumptions on a `RelayNetwork`: positive slot count and
flight duration, positive noise/reference-gain/source-relay powers, positive obstacle-clearing
altitude bounds above the relay (`0 < zR < Hmin ≤ Hmax`), nonnegative kinematic and jamming
bounds, and positive rotary-wing propulsion parameters. -/
structure IsWellFormed (net : RelayNetwork) : Prop where
  /-- Positive number of discrete time slots. -/
  N_pos : 0 < net.N
  /-- Positive total flight duration. -/
  T_pos : 0 < net.T
  /-- Positive receiver noise power. -/
  sigmaSq_pos : 0 < net.sigmaSq
  /-- Positive channel power gain at reference distance. -/
  beta0_pos : 0 < net.beta0
  /-- Positive source transmit power. -/
  PS_pos : 0 < net.PS
  /-- Positive relay transmit power. -/
  PR_pos : 0 < net.PR
  /-- Nonnegative maximum UAV jamming power. -/
  PEmax_nonneg : 0 ≤ net.PEmax
  /-- Positive relay altitude. -/
  zR_pos : 0 < net.zR
  /-- Minimum UAV flight altitude strictly exceeds relay altitude. -/
  zR_lt_Hmin : net.zR < net.Hmin
  /-- Minimum flight altitude does not exceed maximum flight altitude. -/
  Hmin_le_Hmax : net.Hmin ≤ net.Hmax
  /-- Nonnegative maximum horizontal speed. -/
  vMaxXY_nonneg : 0 ≤ net.vMaxXY
  /-- Nonnegative maximum horizontal acceleration. -/
  aMaxXY_nonneg : 0 ≤ net.aMaxXY
  /-- Nonnegative maximum vertical speed. -/
  vMaxZ_nonneg : 0 ≤ net.vMaxZ
  /-- Nonnegative maximum vertical acceleration. -/
  aMaxZ_nonneg : 0 ≤ net.aMaxZ
  /-- Positive blade profile power. -/
  P0_pos : 0 < net.P0
  /-- Positive induced power. -/
  Pi_pos : 0 < net.Pi
  /-- Positive hover induced velocity. -/
  v0_pos : 0 < net.v0
  /-- Positive rotor tip speed. -/
  Utip_pos : 0 < net.Utip
  /-- Nonnegative fuselage drag ratio. -/
  d0_nonneg : 0 ≤ net.d0
  /-- Nonnegative air density. -/
  rho_nonneg : 0 ≤ net.rho
  /-- Nonnegative rotor solidity. -/
  s_nonneg : 0 ≤ net.s
  /-- Nonnegative rotor disc area. -/
  A_nonneg : 0 ≤ net.A
  /-- Nonnegative average horizontal flight power budget. -/
  PhorAve_nonneg : 0 ≤ net.PhorAve
  /-- Nonnegative average vertical flight power budget. -/
  PverAve_nonneg : 0 ≤ net.PverAve
  /-- Nonnegative aircraft weight. -/
  W_nonneg : 0 ≤ net.W

theorem IsWellFormed.Hmin_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < net.Hmin :=
  h.zR_pos.trans h.zR_lt_Hmin

theorem IsWellFormed.Hmax_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < net.Hmax :=
  h.Hmin_pos.trans_le h.Hmin_le_Hmax

/-- Time-slot duration `δ_t = T / N`. -/
noncomputable def dt (net : RelayNetwork) : ℝ := net.T / (net.N : ℝ)

theorem dt_def (net : RelayNetwork) : net.dt = net.T / (net.N : ℝ) := by rfl

theorem dt_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < net.dt :=
  div_pos h.T_pos (Nat.cast_pos.mpr h.N_pos)

/-- Effective source SNR normalized by noise power: `ρ_S = P_S / σ²`. -/
noncomputable def rhoS (net : RelayNetwork) : ℝ := net.PS / net.sigmaSq

theorem rhoS_def (net : RelayNetwork) : net.rhoS = net.PS / net.sigmaSq := by rfl

theorem rhoS_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < net.rhoS :=
  div_pos h.PS_pos h.sigmaSq_pos

end RelayNetwork

section ChannelsAndRates

/-- Squared 3D Euclidean distance `d_{SE} = ‖q_E - q_S‖² + z_E²` from source `S` to UAV `E`. -/
@[expose]
noncomputable def distSqSE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  ‖qE - net.qS‖ ^ 2 + zE ^ 2

/-- Squared 3D Euclidean distance `d_{SR} = ‖q_R - q_S‖² + z_R²` from source `S` to relay `R`. -/
@[expose] noncomputable def distSqSR (net : RelayNetwork) : ℝ :=
  ‖net.qR - net.qS‖ ^ 2 + net.zR ^ 2

/-- Squared 3D Euclidean distance `d_{RE} = ‖q_E - q_R‖² + (z_E - z_R)²` from relay `R` to `E`. -/
@[expose]
noncomputable def distSqRE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  ‖qE - net.qR‖ ^ 2 + (zE - net.zR) ^ 2

/-- Squared 3D Euclidean distance `d_{RD} = ‖q_R - q_D‖² + z_R²` from relay `R` to `D`. -/
@[expose] noncomputable def distSqRD (net : RelayNetwork) : ℝ :=
  ‖net.qR - net.qD‖ ^ 2 + net.zR ^ 2

/-- Squared 3D Euclidean distance `d_{ED} = ‖q_E - q_D‖² + z_E²` from UAV `E` to `D`. -/
@[expose]
noncomputable def distSqED (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  ‖qE - net.qD‖ ^ 2 + zE ^ 2

theorem distSqSE_eq_norm_sq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqSE net qE zE = ‖lift3D qE zE - lift3D net.qS 0‖ ^ 2 := by
  rw [norm_sq_lift3D_sub, sub_zero]
  rfl

theorem distSqSR_eq_norm_sq (net : RelayNetwork) :
    distSqSR net = ‖lift3D net.qR net.zR - lift3D net.qS 0‖ ^ 2 := by
  rw [norm_sq_lift3D_sub, sub_zero]
  rfl

theorem distSqRE_eq_norm_sq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqRE net qE zE = ‖lift3D qE zE - lift3D net.qR net.zR‖ ^ 2 := by
  rw [norm_sq_lift3D_sub]
  rfl

theorem distSqRD_eq_norm_sq (net : RelayNetwork) :
    distSqRD net = ‖lift3D net.qR net.zR - lift3D net.qD 0‖ ^ 2 := by
  rw [norm_sq_lift3D_sub, sub_zero]
  rfl

theorem distSqED_eq_norm_sq (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    distSqED net qE zE = ‖lift3D qE zE - lift3D net.qD 0‖ ^ 2 := by
  rw [norm_sq_lift3D_sub, sub_zero]
  rfl

theorem distSqSE_pos (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ}
    (hz : zE ≠ 0) : 0 < distSqSE net qE zE :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)

theorem distSqSR_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < distSqSR net :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h.zR_pos.ne')

theorem distSqRE_pos (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ}
    (hz : zE ≠ net.zR) : 0 < distSqRE net qE zE :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))

theorem distSqRD_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < distSqRD net :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h.zR_pos.ne')

theorem distSqED_pos (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ}
    (hz : zE ≠ 0) : 0 < distSqED net qE zE :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)

/-- LoS channel power gain `h_{SE}² = β₀ / d_{SE}`. -/
@[expose]
noncomputable def gainSqSE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  net.beta0 / distSqSE net qE zE

/-- LoS channel power gain `h_{SR}² = β₀ / d_{SR}`. -/
@[expose] noncomputable def gainSqSR (net : RelayNetwork) : ℝ :=
  net.beta0 / distSqSR net

/-- LoS channel power gain `h_{RE}² = β₀ / d_{RE}`. -/
@[expose]
noncomputable def gainSqRE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  net.beta0 / distSqRE net qE zE

/-- LoS channel power gain `h_{RD}² = β₀ / d_{RD}`. -/
@[expose] noncomputable def gainSqRD (net : RelayNetwork) : ℝ :=
  net.beta0 / distSqRD net

/-- LoS channel power gain `h_{ED}² = β₀ / d_{ED}`. -/
@[expose]
noncomputable def gainSqED (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  net.beta0 / distSqED net qE zE

/-- LoS channel amplitude gain `h_{SE} = √(h_{SE}²)`. -/
@[expose]
noncomputable def gainSE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  Real.sqrt (gainSqSE net qE zE)

/-- LoS channel amplitude gain `h_{SR} = √(h_{SR}²)`. -/
@[expose] noncomputable def gainSR (net : RelayNetwork) : ℝ :=
  Real.sqrt (gainSqSR net)

/-- LoS channel amplitude gain `h_{RE} = √(h_{RE}²)`. -/
@[expose]
noncomputable def gainRE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  Real.sqrt (gainSqRE net qE zE)

/-- LoS channel amplitude gain `h_{RD} = √(h_{RD}²)`. -/
@[expose] noncomputable def gainRD (net : RelayNetwork) : ℝ :=
  Real.sqrt (gainSqRD net)

/-- LoS channel amplitude gain `h_{ED} = √(h_{ED}²)`. -/
@[expose]
noncomputable def gainED (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  Real.sqrt (gainSqED net qE zE)

theorem gainSqSE_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz : zE ≠ 0) : 0 < gainSqSE net qE zE :=
  div_pos h.beta0_pos (distSqSE_pos net qE hz)

theorem gainSqSR_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < gainSqSR net :=
  div_pos h.beta0_pos (distSqSR_pos h)

theorem gainSqRE_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz : zE ≠ net.zR) : 0 < gainSqRE net qE zE :=
  div_pos h.beta0_pos (distSqRE_pos net qE hz)

theorem gainSqRD_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < gainSqRD net :=
  div_pos h.beta0_pos (distSqRD_pos h)

theorem gainSqED_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz : zE ≠ 0) : 0 < gainSqED net qE zE :=
  div_pos h.beta0_pos (distSqED_pos net qE hz)

@[simp]
theorem gainSE_sq {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz : zE ≠ 0) :
    gainSE net qE zE ^ 2 = gainSqSE net qE zE :=
  Real.sq_sqrt (gainSqSE_pos h qE hz).le

@[simp]
theorem gainSR_sq {net : RelayNetwork} (h : net.IsWellFormed) :
    gainSR net ^ 2 = gainSqSR net :=
  Real.sq_sqrt (gainSqSR_pos h).le

@[simp]
theorem gainRE_sq {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz : zE ≠ net.zR) :
    gainRE net qE zE ^ 2 = gainSqRE net qE zE :=
  Real.sq_sqrt (gainSqRE_pos h qE hz).le

@[simp]
theorem gainRD_sq {net : RelayNetwork} (h : net.IsWellFormed) :
    gainRD net ^ 2 = gainSqRD net :=
  Real.sq_sqrt (gainSqRD_pos h).le

@[simp]
theorem gainED_sq {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz : zE ≠ 0) :
    gainED net qE zE ^ 2 = gainSqED net qE zE :=
  Real.sq_sqrt (gainSqED_pos h qE hz).le

/-- Squared AF relay amplification factor `K² = P_R / (σ² + P_S h_{SR}²)`. -/
@[expose] noncomputable def relayAmpSq (net : RelayNetwork) : ℝ :=
  net.PR / (net.sigmaSq + net.PS * gainSqSR net)

/-- AF relay amplification factor `K = √(P_R / (σ² + P_S h_{SR}²))`. -/
@[expose] noncomputable def relayAmp (net : RelayNetwork) : ℝ :=
  Real.sqrt (relayAmpSq net)

theorem relayAmpSq_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < relayAmpSq net :=
  div_pos h.PR_pos (add_pos_of_pos_of_nonneg h.sigmaSq_pos
    (mul_nonneg h.PS_pos.le (gainSqSR_pos h).le))

theorem relayAmp_pos {net : RelayNetwork} (h : net.IsWellFormed) : 0 < relayAmp net :=
  Real.sqrt_pos.mpr (relayAmpSq_pos h)

@[simp]
theorem relayAmp_sq {net : RelayNetwork} (h : net.IsWellFormed) :
    relayAmp net ^ 2 = relayAmpSq net :=
  Real.sq_sqrt (relayAmpSq_pos h).le

/-- Instantaneous SNR at ground destination `D` when UAV `E` is at `(qE, zE)` with jamming
power `PE`:
`γ_D = (P_S K² h_{SR}² h_{RD}²) / ((1 + K² h_{RD}²) σ² + P_E h_{ED}²)`. -/
@[expose]
noncomputable def snrD (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) : ℝ :=
  (net.PS * relayAmpSq net * gainSqSR net * gainSqRD net) /
    ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE)

/-- Instantaneous SNR at aerial eavesdropper `E` at `(qE, zE)`:
`γ_E = P_S (h_{SE} + K h_{SR} h_{RE})² / ((1 + K² h_{RE}²) σ²)`. -/
@[expose]
noncomputable def snrE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  (net.PS * (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2) /
    ((1 + relayAmpSq net * gainSqRE net qE zE) * net.sigmaSq)

theorem snrD_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE PE : ℝ} (hz : zE ≠ 0) (hPE : 0 ≤ PE) :
    0 < snrD net qE zE PE := by
  unfold snrD
  have hK2 := relayAmpSq_pos h
  have hSR := gainSqSR_pos h
  have hRD := gainSqRD_pos h
  have hED := gainSqED_pos h qE hz
  have hnum : 0 < net.PS * relayAmpSq net * gainSqSR net * gainSqRD net :=
    mul_pos (mul_pos (mul_pos h.PS_pos hK2) hSR) hRD
  have hden : 0 < (1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE :=
    add_pos_of_pos_of_nonneg
      (mul_pos (add_pos zero_lt_one (mul_pos hK2 hRD)) h.sigmaSq_pos)
      (mul_nonneg hPE hED.le)
  exact div_pos hnum hden

theorem snrE_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) :
    0 < snrE net qE zE := by
  unfold snrE
  have hK := relayAmp_pos h
  have hK2 := relayAmpSq_pos h
  have hSE_pos : 0 < gainSE net qE zE := Real.sqrt_pos.mpr (gainSqSE_pos h qE hz0)
  have hSR_pos : 0 < gainSR net := Real.sqrt_pos.mpr (gainSqSR_pos h)
  have hRE_pos : 0 < gainRE net qE zE := Real.sqrt_pos.mpr (gainSqRE_pos h qE hzR)
  have hamp : 0 < gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE :=
    add_pos hSE_pos (mul_pos (mul_pos hK hSR_pos) hRE_pos)
  have hnum : 0 < net.PS * (gainSE net qE zE + relayAmp net * gainSR net * gainRE net qE zE) ^ 2 :=
    mul_pos h.PS_pos (sq_pos_of_pos hamp)
  have hden : 0 < (1 + relayAmpSq net * gainSqRE net qE zE) * net.sigmaSq :=
    mul_pos (add_pos zero_lt_one (mul_pos hK2 (gainSqRE_pos h qE hzR))) h.sigmaSq_pos
  exact div_pos hnum hden

/-- Achievable rate `R_D = log₂(1 + γ_D)` of the relay communication link. -/
noncomputable def rateD (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) : ℝ :=
  Real.logb 2 (1 + snrD net qE zE PE)

/-- Achievable rate `R_E = log₂(1 + γ_E)` of the aerial eavesdropping link. -/
noncomputable def rateE (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) : ℝ :=
  Real.logb 2 (1 + snrE net qE zE)

theorem rateD_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    rateD net qE zE PE = Real.logb 2 (1 + snrD net qE zE PE) := by rfl

theorem rateE_def (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE : ℝ) :
    rateE net qE zE = Real.logb 2 (1 + snrE net qE zE) := by rfl

theorem rateD_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE PE : ℝ} (hz : zE ≠ 0) (hPE : 0 ≤ PE) :
    0 < rateD net qE zE PE :=
  Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (snrD_pos h qE hz hPE))

theorem rateE_pos {net : RelayNetwork} (h : net.IsWellFormed)
    (qE : EuclideanSpace ℝ (Fin 2)) {zE : ℝ} (hz0 : zE ≠ 0) (hzR : zE ≠ net.zR) :
    0 < rateE net qE zE :=
  Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (snrE_pos h qE hz0 hzR))

/-- Instantaneous proactive eavesdropping rate (ER): equals `R_D` when successful eavesdropping
`R_D ≤ R_E` holds, and `0` otherwise. -/
noncomputable def eavesdropRate (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2))
    (zE PE : ℝ) : ℝ :=
  if rateD net qE zE PE ≤ rateE net qE zE then rateD net qE zE PE else 0

/-- Average eavesdropping rate (AER) `Θ = (1 / N) ∑_{n=0}^N R_D[n]` over the flight period. -/
noncomputable def avgEavesdropRate (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
    (zE : Fin (net.N + 1) → ℝ) (PE : Fin (net.N + 1) → ℝ) : ℝ :=
  (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), rateD net (qE n) (zE n) (PE n)

theorem avgEavesdropRate_def (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
    (zE : Fin (net.N + 1) → ℝ) (PE : Fin (net.N + 1) → ℝ) :
    avgEavesdropRate net qE zE PE =
      (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), rateD net (qE n) (zE n) (PE n) := by rfl

/-- When successful eavesdropping `R_D[n] ≤ R_E[n]` holds in every slot, `avgEavesdropRate` equals
the average of `eavesdropRate`. -/
theorem avgEavesdropRate_eq_eavesdropRate (net : RelayNetwork)
    (qE : Fin (net.N + 1) → EuclideanSpace ℝ (Fin 2))
    (zE : Fin (net.N + 1) → ℝ) (PE : Fin (net.N + 1) → ℝ)
    (hsuc : ∀ n, rateD net (qE n) (zE n) (PE n) ≤ rateE net (qE n) (zE n)) :
    avgEavesdropRate net qE zE PE =
      (1 / (net.N : ℝ)) * ∑ n : Fin (net.N + 1), eavesdropRate net (qE n) (zE n) (PE n) := by
  simp only [avgEavesdropRate, eavesdropRate, hsuc, ↓reduceIte]

end ChannelsAndRates

section PropulsionPower

/-- Rotary-wing UAV horizontal flight propulsion power at horizontal speed `v`:
`P_hor(v) = P_0 (1 + 3 v² / U_tip²) + (1/2) d_0 ρ s A v³ +`
`P_i √(√(1 + v⁴ / (4 v_0⁴)) - v² / (2 v_0²))`. -/
noncomputable def horizontalPower (net : RelayNetwork) (v : ℝ) : ℝ :=
  net.P0 * (1 + 3 * v ^ 2 / net.Utip ^ 2) +
    (1 / 2 : ℝ) * net.d0 * net.rho * net.s * net.A * v ^ 3 +
    net.Pi * Real.sqrt (Real.sqrt (1 + v ^ 4 / (4 * net.v0 ^ 4)) - v ^ 2 / (2 * net.v0 ^ 2))

theorem horizontalPower_def (net : RelayNetwork) (v : ℝ) :
    horizontalPower net v =
      net.P0 * (1 + 3 * v ^ 2 / net.Utip ^ 2) +
        (1 / 2 : ℝ) * net.d0 * net.rho * net.s * net.A * v ^ 3 +
        net.Pi * Real.sqrt
          (Real.sqrt (1 + v ^ 4 / (4 * net.v0 ^ 4)) - v ^ 2 / (2 * net.v0 ^ 2)) := by rfl

/-- The inner radicand of the induced power term is strictly positive for every real speed `v`. -/
theorem horizontalPower_radicand_pos {net : RelayNetwork} (h : net.IsWellFormed) (v : ℝ) :
    0 < Real.sqrt (1 + v ^ 4 / (4 * net.v0 ^ 4)) - v ^ 2 / (2 * net.v0 ^ 2) := by
  have hv0 : 0 < net.v0 := h.v0_pos
  have hlt : v ^ 2 / (2 * net.v0 ^ 2) < Real.sqrt (1 + v ^ 4 / (4 * net.v0 ^ 4)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hsq : (v ^ 2 / (2 * net.v0 ^ 2)) ^ 2 = v ^ 4 / (4 * net.v0 ^ 4) := by ring
    linarith
  exact sub_pos.mpr hlt

/-- Rotary-wing UAV vertical flight power at vertical speed `v_z`: equals `W v_z` for ascent
(`v_z > 0`) and `0` for hover or descent (`v_z ≤ 0`). -/
noncomputable def verticalPower (net : RelayNetwork) (vz : ℝ) : ℝ :=
  if 0 < vz then net.W * vz else 0

theorem verticalPower_def (net : RelayNetwork) (vz : ℝ) :
    verticalPower net vz = if 0 < vz then net.W * vz else 0 := by rfl

/-- `verticalPower net |vz|` simplifies unconditionally to `W * |vz|`. -/
@[simp]
theorem verticalPower_abs (net : RelayNetwork) (vz : ℝ) :
    verticalPower net |vz| = net.W * |vz| := by
  unfold verticalPower
  split_ifs with hpos
  · rfl
  · have habs : |vz| = 0 := le_antisymm (not_lt.mp hpos) (abs_nonneg vz)
    rw [habs, mul_zero]

end PropulsionPower

section TrajectoryStructures

/-- Decision variables for the fixed-altitude 2D trajectory and jamming power problem. -/
@[ext]
structure FlightPlan2D (N : ℕ) where
  /-- Discrete horizontal trajectory `q_E[n] ∈ ℝ²` for `n = 0, ..., N`. -/
  qE : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Discrete horizontal velocity `v_{xy}[n] ∈ ℝ²` for `n = 0, ..., N`. -/
  vXY : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Discrete horizontal acceleration `a_{xy}[n] ∈ ℝ²` for `n = 0, ..., N`. -/
  aXY : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)
  /-- Discrete artificial-noise jamming power `P_E[n] ∈ ℝ` for `n = 0, ..., N`. -/
  PE : Fin (N + 1) → ℝ

/-- Decision variables and convexification slacks for Subproblem 1 (`P_{1.1a}`, `P_{1.1b}`,
and `P_{1.1c}`). -/
@[ext]
structure SlackTrajectory2D (N : ℕ) where
  /-- Underlying 2D flight plan and jamming power profile. -/
  plan : FlightPlan2D N
  /-- Lower-bound epigraph slack `S_1[n]` for `min(R_D[n], R_E[n])`. -/
  S1 : Fin (N + 1) → ℝ
  /-- Lower-bound epigraph slack `S_2[n]` for `R_{E1}[n]`. -/
  S2 : Fin (N + 1) → ℝ
  /-- Upper-bound epigraph slack `S_3[n]` for `R_{E2}[n]`. -/
  S3 : Fin (N + 1) → ℝ
  /-- Distance slack `d̂_{SE}[n] ≥ d_{SE}[n]`. -/
  dHatSE : Fin (N + 1) → ℝ
  /-- Distance slack `d̂_{RE}[n] ≥ d_{RE}[n]`. -/
  dHatRE : Fin (N + 1) → ℝ
  /-- Distance slack `d̂_{ED}[n] ≤ d_{ED}[n]`. -/
  dHatED : Fin (N + 1) → ℝ
  /-- Speed upper-bound slack `υ_n ≥ ‖v_{xy}[n]‖`. -/
  upsilon : Fin (N + 1) → ℝ
  /-- Induced-power slack `τ_n > 0`. -/
  tau : Fin (N + 1) → ℝ

/-- Decision variables for the varying-altitude 3D trajectory and jamming power problem. -/
@[ext]
structure FlightPlan3D (N : ℕ) where
  /-- Underlying horizontal trajectory, horizontal kinematics, and jamming power. -/
  plan2 : FlightPlan2D N
  /-- Discrete flight altitude `z_E[n] ∈ ℝ` for `n = 0, ..., N`. -/
  zE : Fin (N + 1) → ℝ
  /-- Discrete vertical velocity `v_z[n] ∈ ℝ` for `n = 0, ..., N`. -/
  vZ : Fin (N + 1) → ℝ
  /-- Discrete vertical acceleration `a_z[n] ∈ ℝ` for `n = 0, ..., N`. -/
  aZ : Fin (N + 1) → ℝ

/-- Decision variables and convexification slacks for vertical trajectory Subproblem 3 (`P_{2.2}`
and `P_{2.3}`). -/
@[ext]
structure SlackTrajectory3D (N : ℕ) where
  /-- Underlying 3D flight plan and jamming power profile. -/
  plan3 : FlightPlan3D N
  /-- Lower-bound epigraph slack `S_4[n]` for `min(R̃_D[n], R̃_E[n])`. -/
  S4 : Fin (N + 1) → ℝ
  /-- Lower-bound epigraph slack `S_5[n]` for `R̃_{E1}[n]`. -/
  S5 : Fin (N + 1) → ℝ
  /-- Upper-bound epigraph slack `S_6[n]` for `R̃_{E2}[n]`. -/
  S6 : Fin (N + 1) → ℝ
  /-- Altitude-squared lower slack `z_h[n] ≤ z_E[n]²`. -/
  zh : Fin (N + 1) → ℝ
  /-- Relative-height-squared upper slack `z_{ER}[n] ≥ (z_E[n] - z_R)²`. -/
  zER : Fin (N + 1) → ℝ

end TrajectoryStructures

end Papers.arxiv_2407_07314
