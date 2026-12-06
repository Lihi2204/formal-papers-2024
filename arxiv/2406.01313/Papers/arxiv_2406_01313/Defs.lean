module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park,
   Gaofeng Pan, "3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS
   Channel", arXiv:2406.01313 (v1), https://arxiv.org/abs/2406.01313v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Core Definitions for Aerial Cognitive Radio Network Trajectory Optimization

Core parameter structures, state spaces, channel/rate/propulsion/interference definitions, and
problem `P₀` feasibility predicates for Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park, and Gaofeng Pan,
*3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS Channel*
(`arXiv:2406.01313v1`, Sections II–III, eqs. `(1a)`–`(10m)`).
-/

public section

namespace Papers.arxiv_2406_01313

/-- System parameters for the aerial cognitive radio network with `R` terrestrial cognitive
users, one primary user `D`, and `N` discrete time slots. -/
@[ext]
structure SystemParams (R : ℕ) where
  /-- Number of time slots `N`. -/
  N : ℕ
  /-- Total flight period `T` (in seconds). -/
  T : ℝ
  /-- Horizontal coordinates of the `R` cognitive users `w_{U_r}`. -/
  wU : Fin R → EuclideanSpace ℝ (Fin 2)
  /-- Horizontal coordinate of the primary user `w_D`. -/
  wD : EuclideanSpace ℝ (Fin 2)
  /-- Environmental LoS probability parameter `a`. -/
  a : ℝ
  /-- Environmental LoS probability parameter `b`. -/
  b : ℝ
  /-- Reference channel power gain `ρ₀` at unit distance in LoS. -/
  rho0 : ℝ
  /-- Additive white Gaussian noise variance `σ²`. -/
  sigmaSq : ℝ
  /-- Additional NLoS signal attenuation factor `μ`. -/
  mu : ℝ
  /-- LoS path loss exponent `α_L`. -/
  alphaL : ℝ
  /-- NLoS path loss exponent `α_N`. -/
  alphaN : ℝ
  /-- Peak transmit power limit `P_B^{max}`. -/
  pBMax : ℝ
  /-- Average transmit power limit `P_B^{ave}`. -/
  pBAve : ℝ
  /-- Primary user peak interference temperature threshold `Γ`. -/
  gammaThresh : ℝ
  /-- Blade profile constant power `P₀`. -/
  p0 : ℝ
  /-- Induced hover power constant `P₁`. -/
  p1 : ℝ
  /-- Rotor blade tip speed `U_{tip}`. -/
  uTip : ℝ
  /-- Fuselage drag ratio `d₀`. -/
  d0 : ℝ
  /-- Air density `ρ`. -/
  rhoAir : ℝ
  /-- Rotor solidity `s`. -/
  sRotor : ℝ
  /-- Rotor disc area `A`. -/
  aDisc : ℝ
  /-- Mean rotor induced velocity `v₀`. -/
  v0 : ℝ
  /-- UAV weight `W`. -/
  weight : ℝ
  /-- Minimum flight altitude `H_{min}`. -/
  hMin : ℝ
  /-- Maximum flight altitude `H_{max}`. -/
  hMax : ℝ
  /-- Maximum horizontal speed `V_{max}`. -/
  vMax : ℝ
  /-- Maximum vertical speed `V̂_{max}`. -/
  vZMax : ℝ
  /-- Maximum horizontal acceleration `a_{max}`. -/
  aMax : ℝ
  /-- Average horizontal propulsion power budget `P_{hor}^{ave}`. -/
  pHorAve : ℝ
  /-- Average vertical propulsion power budget `P_{ver}^{ave}`. -/
  pVerAve : ℝ

/-- Duration `δ_t = T / N` of a single time slot. -/
noncomputable def SystemParams.deltaT {R : ℕ} (sys : SystemParams R) : ℝ :=
  sys.T / sys.N

/-- Definitional characterization of `SystemParams.deltaT`. -/
theorem SystemParams.deltaT_def {R : ℕ} (sys : SystemParams R) :
    sys.deltaT = sys.T / sys.N := by
  rfl

/-- Normalized reference SNR `γ = ρ₀ / σ²`. -/
noncomputable def SystemParams.gamma {R : ℕ} (sys : SystemParams R) : ℝ :=
  sys.rho0 / sys.sigmaSq

/-- Definitional characterization of `SystemParams.gamma`. -/
theorem SystemParams.gamma_def {R : ℕ} (sys : SystemParams R) :
    sys.gamma = sys.rho0 / sys.sigmaSq := by
  rfl

/-- Physical validity conditions on the system parameters `sys`. -/
structure SystemParams.Physical {R : ℕ} (sys : SystemParams R) : Prop where
  one_le_N : 1 ≤ sys.N
  T_pos : 0 < sys.T
  a_pos : 0 < sys.a
  b_pos : 0 < sys.b
  rho0_nonneg : 0 ≤ sys.rho0
  sigmaSq_pos : 0 < sys.sigmaSq
  mu_nonneg : 0 ≤ sys.mu
  one_le_alphaL : 1 ≤ sys.alphaL
  alphaL_le_alphaN : sys.alphaL ≤ sys.alphaN
  pBMax_nonneg : 0 ≤ sys.pBMax
  pBAve_nonneg : 0 ≤ sys.pBAve
  gammaThresh_nonneg : 0 ≤ sys.gammaThresh
  p0_nonneg : 0 ≤ sys.p0
  p1_nonneg : 0 ≤ sys.p1
  uTip_pos : 0 < sys.uTip
  d0_nonneg : 0 ≤ sys.d0
  rhoAir_nonneg : 0 ≤ sys.rhoAir
  sRotor_nonneg : 0 ≤ sys.sRotor
  aDisc_nonneg : 0 ≤ sys.aDisc
  v0_pos : 0 < sys.v0
  weight_nonneg : 0 ≤ sys.weight
  hMin_pos : 0 < sys.hMin
  hMin_le_hMax : sys.hMin ≤ sys.hMax
  vMax_nonneg : 0 ≤ sys.vMax
  vZMax_nonneg : 0 ≤ sys.vZMax
  aMax_nonneg : 0 ≤ sys.aMax
  pHorAve_nonneg : 0 ≤ sys.pHorAve
  pVerAve_nonneg : 0 ≤ sys.pVerAve

/-- Decision variables `(A, P, Θ, Q, H)` for the joint optimization problem over `N` time
slots and `R` cognitive users. -/
@[ext]
structure CRNState (N R : ℕ) where
  /-- User scheduling variables `α_r[n]`. -/
  alpha : Fin R → Fin N → ℝ
  /-- UAV transmit power `P_B[n]`. -/
  pB : Fin N → ℝ
  /-- Elevation angles `θ_{BU_r}[n]` (in degrees) from UAV to cognitive users. -/
  thetaBU : Fin R → Fin N → ℝ
  /-- Elevation angles `θ_{BD}[n]` (in degrees) from UAV to the primary user. -/
  thetaBD : Fin N → ℝ
  /-- UAV horizontal trajectory `q_B[n]`. -/
  qB : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- UAV horizontal velocity `v_{xy}[n]`. -/
  vXY : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- UAV altitude trajectory `z_B[n]`. -/
  zB : Fin N → ℝ
  /-- UAV vertical velocity `v_z[n]`. -/
  vZ : Fin N → ℝ

/-- Elevation angle (in degrees) between UAV position `(q, z)` and ground node `w`, eq. `(1)`. -/
noncomputable def elevationAngle (z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (180 / Real.pi) * Real.arctan (z / ‖q - w‖)

/-- Definitional characterization of `elevationAngle`. -/
theorem elevationAngle_def (z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) :
    elevationAngle z q w = (180 / Real.pi) * Real.arctan (z / ‖q - w‖) := by
  rfl

/-- Line-of-sight probability `P_{BX}^L = (1 + a * exp(-b * (θ - a)))⁻¹`. -/
noncomputable def losProb (a b theta : ℝ) : ℝ :=
  (1 + a * Real.exp (-b * (theta - a)))⁻¹

/-- Definitional characterization of `losProb`. -/
theorem losProb_def (a b theta : ℝ) :
    losProb a b theta = (1 + a * Real.exp (-b * (theta - a)))⁻¹ := by
  rfl

/-- Non-line-of-sight probability `P_{BX}^N = 1 - P_{BX}^L`. -/
noncomputable def nlosProb (a b theta : ℝ) : ℝ :=
  1 - losProb a b theta

/-- Definitional characterization of `nlosProb`. -/
theorem nlosProb_def (a b theta : ℝ) :
    nlosProb a b theta = 1 - losProb a b theta := by
  rfl

/-- Three-dimensional Euclidean distance `d_{BX} = √(z² + ‖q - w‖²)`. -/
noncomputable def dist3D (z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (z ^ 2 + ‖q - w‖ ^ 2)

/-- Definitional characterization of `dist3D`. -/
theorem dist3D_def (z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) :
    dist3D z q w = Real.sqrt (z ^ 2 + ‖q - w‖ ^ 2) := by
  rfl

/-- LoS channel power gain `h_{BX}^{LoS} = ρ₀ d^{-α_L}`, eq. `(2)`. -/
noncomputable def losChannelGain {R : ℕ} (sys : SystemParams R) (d : ℝ) : ℝ :=
  sys.rho0 * d ^ (-sys.alphaL)

/-- Definitional characterization of `losChannelGain`. -/
theorem losChannelGain_def {R : ℕ} (sys : SystemParams R) (d : ℝ) :
    losChannelGain sys d = sys.rho0 * d ^ (-sys.alphaL) := by
  rfl

/-- NLoS channel power gain `h_{BX}^{NLoS} = μ ρ₀ d^{-α_N}`, eq. `(2)`. -/
noncomputable def nlosChannelGain {R : ℕ} (sys : SystemParams R) (d : ℝ) : ℝ :=
  sys.mu * sys.rho0 * d ^ (-sys.alphaN)

/-- Definitional characterization of `nlosChannelGain`. -/
theorem nlosChannelGain_def {R : ℕ} (sys : SystemParams R) (d : ℝ) :
    nlosChannelGain sys d = sys.mu * sys.rho0 * d ^ (-sys.alphaN) := by
  rfl

/-- LoS achievable rate `R_r^L = log₂(1 + P_B * γ / d^{α_L})`. -/
noncomputable def losRate {R : ℕ} (sys : SystemParams R) (pB d : ℝ) : ℝ :=
  Real.logb 2 (1 + pB * sys.gamma / d ^ sys.alphaL)

/-- Definitional characterization of `losRate`. -/
theorem losRate_def {R : ℕ} (sys : SystemParams R) (pB d : ℝ) :
    losRate sys pB d = Real.logb 2 (1 + pB * sys.gamma / d ^ sys.alphaL) := by
  rfl

/-- NLoS achievable rate `R_r^N = log₂(1 + P_B * γ * μ / d^{α_N})`. -/
noncomputable def nlosRate {R : ℕ} (sys : SystemParams R) (pB d : ℝ) : ℝ :=
  Real.logb 2 (1 + pB * sys.gamma * sys.mu / d ^ sys.alphaN)

/-- Definitional characterization of `nlosRate`. -/
theorem nlosRate_def {R : ℕ} (sys : SystemParams R) (pB d : ℝ) :
    nlosRate sys pB d = Real.logb 2 (1 + pB * sys.gamma * sys.mu / d ^ sys.alphaN) := by
  rfl

/-- Expected achievable rate `R̄_r[n]` of user `r` in slot `n`, eq. `(3)`. -/
noncomputable def expectedSlotRate {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) : ℝ :=
  losProb sys.a sys.b (s.thetaBU r n) *
      losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) +
    nlosProb sys.a sys.b (s.thetaBU r n) *
      nlosRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r))

/-- Definitional characterization of `expectedSlotRate`. -/
theorem expectedSlotRate_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) :
    expectedSlotRate sys s r n =
      losProb sys.a sys.b (s.thetaBU r n) *
          losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) +
        nlosProb sys.a sys.b (s.thetaBU r n) *
          nlosRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) := by rfl

/-- Lower-bound achievable rate `R̄_r^{lb}[n]` of user `r` in slot `n`, eq. `(4)`.
-/
noncomputable def slotRateLB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) : ℝ :=
  losProb sys.a sys.b (s.thetaBU r n) *
    losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r))

/-- Definitional characterization of `slotRateLB`. -/
theorem slotRateLB_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) :
    slotRateLB sys s r n =
      losProb sys.a sys.b (s.thetaBU r n) *
        losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) := by rfl

/-- Scheduled sum rate lower bound `Φ[n] = ∑_r α_r[n] R̄_r^{lb}[n]` in slot `n`. -/
noncomputable def sumSlotRateLB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) : ℝ :=
  ∑ r : Fin R, s.alpha r n * slotRateLB sys s r n

/-- Definitional characterization of `sumSlotRateLB`. -/
theorem sumSlotRateLB_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) :
    sumSlotRateLB sys s n = ∑ r : Fin R, s.alpha r n * slotRateLB sys s r n := by rfl

/-- Average achievable rate lower bound `Φ̄ = (1 / N) ∑_n Φ[n]`, eq. `(8)`. -/
noncomputable def avgRateLB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) : ℝ :=
  (∑ n : Fin sys.N, sumSlotRateLB sys s n) / sys.N

/-- Definitional characterization of `avgRateLB`. -/
theorem avgRateLB_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    avgRateLB sys s = (∑ n : Fin sys.N, sumSlotRateLB sys s n) / sys.N := by rfl

/-- Exact average expected achievable rate `(1 / N) ∑_n ∑_r α_r[n] R̄_r[n]`. -/
noncomputable def avgExpectedRate {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) : ℝ :=
  (∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n * expectedSlotRate sys s r n) / sys.N

/-- Definitional characterization of `avgExpectedRate`. -/
theorem avgExpectedRate_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    avgExpectedRate sys s =
      (∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n * expectedSlotRate sys s r n) / sys.N := by rfl

/-- Rotary-wing horizontal propulsion power `P_{hor}(v)`, eq. `(5)`. -/
noncomputable def horPropPower {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sys.p0 * (1 + 3 * ‖v‖ ^ 2 / sys.uTip ^ 2) +
    (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v‖ ^ 3 +
    sys.p1 * Real.sqrt
      (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2))

/-- Definitional characterization of `horPropPower`. -/
theorem horPropPower_def {R : ℕ} (sys : SystemParams R) (v : EuclideanSpace ℝ (Fin 2)) :
    horPropPower sys v =
      sys.p0 * (1 + 3 * ‖v‖ ^ 2 / sys.uTip ^ 2) +
        (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v‖ ^ 3 +
        sys.p1 * Real.sqrt
          (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2)) := by
  rfl

/-- Rotary-wing vertical propulsion power `P_{ver}(v_z)`, eq. `(6)`. -/
noncomputable def verPropPower {R : ℕ} (sys : SystemParams R) (vz : ℝ) : ℝ :=
  if 0 < vz then sys.weight * vz else 0

/-- Definitional characterization of `verPropPower`. -/
theorem verPropPower_def {R : ℕ} (sys : SystemParams R) (vz : ℝ) :
    verPropPower sys vz = if 0 < vz then sys.weight * vz else 0 := by
  rfl

/-- Expected normalized interference power at `D` in slot `n`, eq. `(9)`. -/
noncomputable def interferenceAtPU {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) : ℝ :=
  let d := dist3D (s.zB n) (s.qB n) sys.wD
  losProb sys.a sys.b (s.thetaBD n) * (s.pB n * sys.gamma / d ^ sys.alphaL) +
    nlosProb sys.a sys.b (s.thetaBD n) * (s.pB n * sys.gamma * sys.mu / d ^ sys.alphaN)

/-- Definitional characterization of `interferenceAtPU`. -/
theorem interferenceAtPU_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) :
    interferenceAtPU sys s n =
      losProb sys.a sys.b (s.thetaBD n) *
          (s.pB n * sys.gamma / dist3D (s.zB n) (s.qB n) sys.wD ^ sys.alphaL) +
        nlosProb sys.a sys.b (s.thetaBD n) *
          (s.pB n * sys.gamma * sys.mu / dist3D (s.zB n) (s.qB n) sys.wD ^ sys.alphaN) := by rfl

/-- Repaired feasibility predicate for problem `P₀` (Section III), with signed kinematic
difference equations `(10g)` and `(10k)`. -/
structure IsFeasibleP0 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) : Prop where
  pB_nonneg : ∀ n : Fin sys.N, 0 ≤ s.pB n
  pB_le_max : ∀ n : Fin sys.N, s.pB n ≤ sys.pBMax
  pB_avg_le : (∑ n : Fin sys.N, s.pB n) / sys.N ≤ sys.pBAve
  horPower_avg_le : (∑ n : Fin sys.N, horPropPower sys (s.vXY n)) / sys.N ≤ sys.pHorAve
  verPower_avg_le : (∑ n : Fin sys.N, verPropPower sys (s.vZ n)) / sys.N ≤ sys.pVerAve
  qB_periodic : ∀ h0 : 0 < sys.N,
    s.qB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = s.qB ⟨0, h0⟩
  qB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    s.qB ⟨n.1 + 1, hn⟩ - s.qB n = sys.deltaT • s.vXY n
  vXY_norm_le : ∀ n : Fin sys.N, ‖s.vXY n‖ ≤ sys.vMax
  vXY_accel_le : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    ‖s.vXY ⟨n.1 + 1, hn⟩ - s.vXY n‖ ≤ sys.deltaT * sys.aMax
  zB_periodic : ∀ h0 : 0 < sys.N,
    s.zB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = s.zB ⟨0, h0⟩
  zB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    s.zB ⟨n.1 + 1, hn⟩ - s.zB n = sys.deltaT * s.vZ n
  vZ_abs_le : ∀ n : Fin sys.N, |s.vZ n| ≤ sys.vZMax
  zB_ge_hMin : ∀ n : Fin sys.N, sys.hMin ≤ s.zB n
  zB_le_hMax : ∀ n : Fin sys.N, s.zB n ≤ sys.hMax
  thetaBU_eq : ∀ r n, s.thetaBU r n = elevationAngle (s.zB n) (s.qB n) (sys.wU r)
  thetaBD_eq : ∀ n, s.thetaBD n = elevationAngle (s.zB n) (s.qB n) sys.wD
  alpha_sum_le : ∀ n, ∑ r : Fin R, s.alpha r n ≤ 1
  alpha_binary : ∀ r n, s.alpha r n = 0 ∨ s.alpha r n = 1
  interference_le : ∀ n, interferenceAtPU sys s n ≤ sys.gammaThresh

/-- Literal feasibility predicate for problem `P₀`, preserving the norm/abs on the LHS of
`(10g)` and `(10k)` as written in `double.tex:471, 475`. -/
structure IsFeasibleP0Literal {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) : Prop where
  pB_nonneg : ∀ n : Fin sys.N, 0 ≤ s.pB n
  pB_le_max : ∀ n : Fin sys.N, s.pB n ≤ sys.pBMax
  pB_avg_le : (∑ n : Fin sys.N, s.pB n) / sys.N ≤ sys.pBAve
  horPower_avg_le : (∑ n : Fin sys.N, horPropPower sys (s.vXY n)) / sys.N ≤ sys.pHorAve
  verPower_avg_le : (∑ n : Fin sys.N, verPropPower sys (s.vZ n)) / sys.N ≤ sys.pVerAve
  qB_periodic : ∀ h0 : 0 < sys.N,
    s.qB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = s.qB ⟨0, h0⟩
  qB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    ‖s.qB ⟨n.1 + 1, hn⟩ - s.qB n‖ = sys.deltaT * ‖s.vXY n‖
  vXY_norm_le : ∀ n : Fin sys.N, ‖s.vXY n‖ ≤ sys.vMax
  vXY_accel_le : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    ‖s.vXY ⟨n.1 + 1, hn⟩ - s.vXY n‖ ≤ sys.deltaT * sys.aMax
  zB_periodic : ∀ h0 : 0 < sys.N,
    s.zB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = s.zB ⟨0, h0⟩
  zB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    |s.zB ⟨n.1 + 1, hn⟩ - s.zB n| = sys.deltaT * s.vZ n
  vZ_abs_le : ∀ n : Fin sys.N, |s.vZ n| ≤ sys.vZMax
  zB_ge_hMin : ∀ n : Fin sys.N, sys.hMin ≤ s.zB n
  zB_le_hMax : ∀ n : Fin sys.N, s.zB n ≤ sys.hMax
  thetaBU_eq : ∀ r n, s.thetaBU r n = elevationAngle (s.zB n) (s.qB n) (sys.wU r)
  thetaBD_eq : ∀ n, s.thetaBD n = elevationAngle (s.zB n) (s.qB n) sys.wD
  alpha_sum_le : ∀ n, ∑ r : Fin R, s.alpha r n ≤ 1
  alpha_binary : ∀ r n, s.alpha r n = 0 ∨ s.alpha r n = 1
  interference_le : ∀ n, interferenceAtPU sys s n ≤ sys.gammaThresh

/-- Condition that the UAV horizontal trajectory never coincides with any ground node. -/
def TrajAvoidsUsers {R : ℕ} (sys : SystemParams R)
    (qB : Fin sys.N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ n r, qB n ≠ sys.wU r) ∧ (∀ n, qB n ≠ sys.wD)

/-- Definitional equivalence for `TrajAvoidsUsers`. -/
theorem TrajAvoidsUsers_iff {R : ℕ} (sys : SystemParams R)
    (qB : Fin sys.N → EuclideanSpace ℝ (Fin 2)) :
    TrajAvoidsUsers sys qB ↔ (∀ n r, qB n ≠ sys.wU r) ∧ (∀ n, qB n ≠ sys.wD) := by
  rfl

attribute [nolint defsWithUnderscore] SystemParams.N SystemParams.T SystemParams.wU
  SystemParams.wD SystemParams.a SystemParams.b SystemParams.rho0 SystemParams.sigmaSq
  SystemParams.mu SystemParams.alphaL SystemParams.alphaN SystemParams.pBMax SystemParams.pBAve
  SystemParams.gammaThresh SystemParams.p0 SystemParams.p1 SystemParams.uTip SystemParams.d0
  SystemParams.rhoAir SystemParams.sRotor SystemParams.aDisc SystemParams.v0 SystemParams.weight
  SystemParams.hMin SystemParams.hMax SystemParams.vMax SystemParams.vZMax SystemParams.aMax
  SystemParams.pHorAve SystemParams.pVerAve SystemParams.deltaT SystemParams.gamma
  CRNState.alpha CRNState.pB CRNState.thetaBU CRNState.thetaBD CRNState.qB CRNState.vXY
  CRNState.zB CRNState.vZ elevationAngle losProb nlosProb dist3D losChannelGain nlosChannelGain
  losRate nlosRate expectedSlotRate slotRateLB sumSlotRateLB avgRateLB avgExpectedRate
  horPropPower verPropPower interferenceAtPU TrajAvoidsUsers

end Papers.arxiv_2406_01313
