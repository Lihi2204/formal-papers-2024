module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Popovski, "Time, Simultaneity, and
   Causality in Wireless Networks with Sensing and Communications", arXiv:2401.08258 (v1),
   https://arxiv.org/abs/2401.08258. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: System Model for Timing, Simultaneity, and Causality

This module formalizes the system model of Section 2 of Petar Popovski, *"Time, Simultaneity,
and Causality in Wireless Networks with Sensing and Communications"* (`arXiv:2401.08258v1`),
under standard Lean axioms.

## Main declarations

- **Sensing and digital timing primitives**:
  - `syncSensorDetectionTime`, `syncSensorDetectionTime_def`, `syncSensorDetectionTime_apply`,
    `syncSensorDetectionTime_mem_Ico`
  - `asyncSensorDetectionTime`, `asyncSensorDetectionTime_def`, `asyncSensorDetectionTime_apply`,
    `syncSensorDetectionTime_zero_offset`
  - `sensorMaxRate`, `sensorMaxRate_def`, `sensorMaxRate_apply`
  - `digitalTransmissionTime`, `digitalTransmissionTime_def`, `digitalTransmissionTime_apply`
  - `transparentSensingSenderTime`, `transparentSensingSenderTime_def`,
    `transparentSensingSenderTime_apply`
  - `ageOfInformation`, `ageOfInformation_def`, `ageOfInformation_apply`,
    `digitalTransmissionTime_transparentSensing`
- **Temporal Window of Integration (TWI) timestamping**:
  - `twiTimestamp`, `twiTimestamp_def`, `twiTimestamp_apply`, `twiTimestamp_monotone`,
    `twiTimestamp_lt_iff`, `twiTimestamp_lt_of_sub_ge`
  - `shiftedTwiTimestamp`, `shiftedTwiTimestamp_def`, `shiftedTwiTimestamp_apply`,
    `shiftedTwiTimestamp_zero`, `shiftedTwiTimestamp_monotone`, `shiftedTwiTimestamp_lt_iff`,
    `shiftedTwiTimestamp_lt_of_sub_ge`, `shiftedTwiTimestamp_add_int_mul`,
    `shiftedTwiTimestamp_le_add_int_mul_iff`
- **Chronology, simultaneity, causality violations, and throughput loss**:
  - `twiHappenedBefore`, `twiHappenedBefore_def`, `twiHappenedBefore_iff`
  - `twiSimultaneous`, `twiSimultaneous_def`, `twiSimultaneous_iff`
  - `IsCausalityViolation`, `IsCausalityViolation_def`, `IsCausalityViolation_iff`,
    `not_isCausalityViolation_of_twiSimultaneous`
  - `IsSimultaneityViolation`, `IsSimultaneityViolation_def`, `IsSimultaneityViolation_iff`,
    `isSimultaneityViolation_iff_lt_or_gt`
  - `shiftedCausalityViolation`, `shiftedCausalityViolation_def`,
    `shiftedCausalityViolation_iff`, `shiftedCausalityViolation_iff_not_le`
  - `shiftedSimultaneityViolation`, `shiftedSimultaneityViolation_def`,
    `shiftedSimultaneityViolation_iff`, `shiftedSimultaneityViolation_iff_lt_or_gt`
  - `shiftedNSimultaneityViolation`, `shiftedNSimultaneityViolation_def`,
    `shiftedNSimultaneityViolation_iff`, `shiftedNSimultaneityViolation_iff_inf_lt_sup`
  - `eventThroughputLoss`, `eventThroughputLoss_def`, `eventThroughputLoss_apply`

## Source correspondence

- **Section 2.1 (Processes and Events)**:
  - Synchronous sensor detection time $T_{p,s} = \tau_s + \phi_s + T_s$ (eq. (1)) and its support
    $[\tau_s + T_s, \tau_s + 2 T_s)$ when $\phi_s \in [0, T_s)$: `syncSensorDetectionTime` and
    `syncSensorDetectionTime_mem_Ico`.
  - Maximum sensor observation rate $R_s = D_s / T_s$: `sensorMaxRate`.
  - Asynchronous sensor detection time $T_{p,s} = \tau_s + T_s$ obtained at $\phi_s = 0$:
    `asyncSensorDetectionTime` and `syncSensorDetectionTime_zero_offset`.
  - Digital transmission time $T_{AB} = T_A + \tau_d + T_B$ (eq. (2)), transparent sensing sender
    delay $T_A = \tau_s + \phi_s + T_s + T_{\mathrm{proc}}$, and Age of Information
    $T_{\mathrm{AoI}} = T_{\mathrm{proc}} + \tau_d + T_B$: `digitalTransmissionTime`,
    `transparentSensingSenderTime`, `ageOfInformation`, and
    `digitalTransmissionTime_transparentSensing`.
- **Section 2.2 (Temporal Windows for Timestamping)**:
  - TWI timestamping function $s(t) = \lceil t / W \rceil$ (eq. (3)): `twiTimestamp`, together with
    monotonicity and window-boundary separation lemmas.
- **Section 2.3 (Logical Clocks and Causality Violation) & Section 4 ($N$-input shifted TWIs)**:
  - Perceived happened-before ($\to$) and happens-simultaneously-with ($\leftrightarrow$) relations:
    `twiHappenedBefore` and `twiSimultaneous`.
  - Definition 2.1 for causality violation $\mathcal{V}_c$ and simultaneity violation
    $\mathcal{V}_s$: `IsCausalityViolation`, `not_isCausalityViolation_of_twiSimultaneous`,
    `IsSimultaneityViolation`, and `isSimultaneityViolation_iff_lt_or_gt`.
  - Shifted TWI timestamp $s_\omega(t) = \lceil (t - \omega) / W \rceil$ with window offset
    $\omega$, shifted two-event violations, $N$-input simultaneity violation characterization via
    $\min_i t_i$ and $\max_i t_i$, and event throughput loss $W / T_0$: `shiftedTwiTimestamp`,
    `shiftedCausalityViolation`, `shiftedSimultaneityViolation`, `shiftedNSimultaneityViolation`,
    and `eventThroughputLoss`.
-/

public section

namespace Papers.arxiv_2401_08258

/-! ### Sensing and Digital Process Timing -/

/-- Total time between a physical event and its detection by a synchronous sensor with
propagation delay `τ_s`, window phase offset `φ_s`, and sensor integration window `T_s`. -/
@[expose] def syncSensorDetectionTime (τ_s φ_s T_s : ℝ) : ℝ :=
  τ_s + φ_s + T_s

/-- Definitional unfolding of `syncSensorDetectionTime`. -/
theorem syncSensorDetectionTime_def (τ_s φ_s T_s : ℝ) :
    syncSensorDetectionTime τ_s φ_s T_s = τ_s + φ_s + T_s :=
  rfl

/-- Evaluation lemma for `syncSensorDetectionTime`. -/
@[simp, grind =]
theorem syncSensorDetectionTime_apply (τ_s φ_s T_s : ℝ) :
    syncSensorDetectionTime τ_s φ_s T_s = τ_s + φ_s + T_s :=
  rfl

/-- When `0 ≤ φ_s` and `φ_s < T_s`, the synchronous sensor detection time lies in the half-open
interval `[τ_s + T_s, τ_s + 2 * T_s)`. -/
theorem syncSensorDetectionTime_mem_Ico {τ_s φ_s T_s : ℝ} (h₀ : 0 ≤ φ_s) (hT : φ_s < T_s) :
    syncSensorDetectionTime τ_s φ_s T_s ∈ Set.Ico (τ_s + T_s) (τ_s + 2 * T_s) := by
  simp only [syncSensorDetectionTime_apply, Set.mem_Ico]
  constructor <;> linarith

/-- Total time between a physical event and its detection by an asynchronous (event-triggered)
sensor with propagation delay `τ_s` and sensor integration window `T_s`. -/
@[expose] def asyncSensorDetectionTime (τ_s T_s : ℝ) : ℝ :=
  τ_s + T_s

/-- Definitional unfolding of `asyncSensorDetectionTime`. -/
theorem asyncSensorDetectionTime_def (τ_s T_s : ℝ) :
    asyncSensorDetectionTime τ_s T_s = τ_s + T_s :=
  rfl

/-- Evaluation lemma for `asyncSensorDetectionTime`. -/
@[simp, grind =]
theorem asyncSensorDetectionTime_apply (τ_s T_s : ℝ) :
    asyncSensorDetectionTime τ_s T_s = τ_s + T_s :=
  rfl

/-- Setting the phase offset to zero in `syncSensorDetectionTime` recovers
`asyncSensorDetectionTime`. -/
theorem syncSensorDetectionTime_zero_offset (τ_s T_s : ℝ) :
    syncSensorDetectionTime τ_s 0 T_s = asyncSensorDetectionTime τ_s T_s := by
  simp [syncSensorDetectionTime_apply, asyncSensorDetectionTime_apply]

/-- Maximum observation data rate `D_s / T_s` of a sensor producing `D_s` bits per integration
window of duration `T_s`. -/
@[expose] noncomputable def sensorMaxRate (D_s T_s : ℝ) : ℝ :=
  D_s / T_s

/-- Definitional unfolding of `sensorMaxRate`. -/
theorem sensorMaxRate_def (D_s T_s : ℝ) :
    sensorMaxRate D_s T_s = D_s / T_s :=
  rfl

/-- Evaluation lemma for `sensorMaxRate`. -/
@[simp, grind =]
theorem sensorMaxRate_apply (D_s T_s : ℝ) :
    sensorMaxRate D_s T_s = D_s / T_s :=
  rfl

/-- Total digital transmission time `T_A + τ_d + T_B` from an initiating event at sender `A`
(with sender encoding/wait time `T_A`, link propagation time `τ_d`, and receiver decoding time
`T_B`) to the decoded digital event at receiver `B`. -/
@[expose] def digitalTransmissionTime (T_A τ_d T_B : ℝ) : ℝ :=
  T_A + τ_d + T_B

/-- Definitional unfolding of `digitalTransmissionTime`. -/
theorem digitalTransmissionTime_def (T_A τ_d T_B : ℝ) :
    digitalTransmissionTime T_A τ_d T_B = T_A + τ_d + T_B :=
  rfl

/-- Evaluation lemma for `digitalTransmissionTime`. -/
@[simp, grind =]
theorem digitalTransmissionTime_apply (T_A τ_d T_B : ℝ) :
    digitalTransmissionTime T_A τ_d T_B = T_A + τ_d + T_B :=
  rfl

/-- Sender-side delay `τ_s + φ_s + T_s + T_proc` when sender `A` transmits transparent sensing
data of a physical event with post-sensing processing time `T_proc`. -/
@[expose] def transparentSensingSenderTime (τ_s φ_s T_s T_proc : ℝ) : ℝ :=
  τ_s + φ_s + T_s + T_proc

/-- Definitional unfolding of `transparentSensingSenderTime`. -/
theorem transparentSensingSenderTime_def (τ_s φ_s T_s T_proc : ℝ) :
    transparentSensingSenderTime τ_s φ_s T_s T_proc = τ_s + φ_s + T_s + T_proc :=
  rfl

/-- Evaluation lemma for `transparentSensingSenderTime`. -/
@[simp, grind =]
theorem transparentSensingSenderTime_apply (τ_s φ_s T_s T_proc : ℝ) :
    transparentSensingSenderTime τ_s φ_s T_s T_proc = τ_s + φ_s + T_s + T_proc :=
  rfl

/-- Age of Information `T_proc + τ_d + T_B` of timestamped sensing data upon decoding at receiver
`B`, where `T_proc` is post-sensing sender processing time, `τ_d` is propagation delay, and `T_B`
is receiver decoding time. -/
@[expose] def ageOfInformation (T_proc τ_d T_B : ℝ) : ℝ :=
  T_proc + τ_d + T_B

/-- Definitional unfolding of `ageOfInformation`. -/
theorem ageOfInformation_def (T_proc τ_d T_B : ℝ) :
    ageOfInformation T_proc τ_d T_B = T_proc + τ_d + T_B :=
  rfl

/-- Evaluation lemma for `ageOfInformation`. -/
@[simp, grind =]
theorem ageOfInformation_apply (T_proc τ_d T_B : ℝ) :
    ageOfInformation T_proc τ_d T_B = T_proc + τ_d + T_B :=
  rfl

/-- For transparent sensing, total digital transmission time decomposes as the sum of the
synchronous sensor detection time at the sender and the Age of Information at the receiver. -/
theorem digitalTransmissionTime_transparentSensing (τ_s φ_s T_s T_proc τ_d T_B : ℝ) :
    digitalTransmissionTime (transparentSensingSenderTime τ_s φ_s T_s T_proc) τ_d T_B =
      syncSensorDetectionTime τ_s φ_s T_s + ageOfInformation T_proc τ_d T_B := by
  simp only [digitalTransmissionTime_apply, transparentSensingSenderTime_apply,
    syncSensorDetectionTime_apply, ageOfInformation_apply]
  ring

/-! ### Temporal Windows of Integration (TWI) -/

/-- Timestamping function `⌈t / W⌉` mapping a real arrival time `t` to an integer Temporal
Window of Integration (TWI) index for window duration `W`. -/
@[expose] noncomputable def twiTimestamp (W t : ℝ) : ℤ :=
  ⌈t / W⌉

/-- Definitional unfolding of `twiTimestamp`. -/
theorem twiTimestamp_def (W t : ℝ) :
    twiTimestamp W t = ⌈t / W⌉ :=
  rfl

/-- Evaluation lemma for `twiTimestamp`. -/
@[simp, grind =]
theorem twiTimestamp_apply (W t : ℝ) :
    twiTimestamp W t = ⌈t / W⌉ :=
  rfl

/-- For any positive window size `W > 0`, `twiTimestamp W` is monotone in the arrival time. -/
theorem twiTimestamp_monotone {W : ℝ} (hW : 0 < W) : Monotone (twiTimestamp W) := by
  intro t₁ t₂ ht
  simp only [twiTimestamp_apply]
  exact Int.ceil_le_ceil (div_le_div_of_nonneg_right ht hW.le)

/-- For `W > 0`, `twiTimestamp W t₁ < twiTimestamp W t₂` if and only if some integer TWI
boundary `k * W` satisfies `t₁ ≤ k * W` and `k * W < t₂`. -/
theorem twiTimestamp_lt_iff {W t₁ t₂ : ℝ} (hW : 0 < W) :
    twiTimestamp W t₁ < twiTimestamp W t₂ ↔
      ∃ k : ℤ, t₁ ≤ (k : ℝ) * W ∧ (k : ℝ) * W < t₂ := by
  simp only [twiTimestamp_apply]
  constructor
  · intro h
    refine ⟨⌈t₁ / W⌉, ?_, ?_⟩
    · exact (div_le_iff₀ hW).mp (Int.le_ceil (t₁ / W))
    · exact (lt_div_iff₀ hW).mp (Int.lt_ceil.mp h)
  · rintro ⟨k, hk₁, hk₂⟩
    have h₁ : ⌈t₁ / W⌉ ≤ k := Int.ceil_le.mpr ((div_le_iff₀ hW).mpr hk₁)
    have h₂ : k < ⌈t₂ / W⌉ := Int.lt_ceil.mpr ((lt_div_iff₀ hW).mpr hk₂)
    exact lt_of_le_of_lt h₁ h₂

/-- For `W > 0`, if `W ≤ t₂ - t₁`, then `twiTimestamp W t₁ < twiTimestamp W t₂`. -/
theorem twiTimestamp_lt_of_sub_ge {W t₁ t₂ : ℝ} (hW : 0 < W) (h : W ≤ t₂ - t₁) :
    twiTimestamp W t₁ < twiTimestamp W t₂ := by
  rw [twiTimestamp_lt_iff hW]
  refine ⟨⌈t₁ / W⌉, (div_le_iff₀ hW).mp (Int.le_ceil (t₁ / W)), ?_⟩
  have hceil : (⌈t₁ / W⌉ : ℝ) < t₁ / W + 1 := Int.ceil_lt_add_one (t₁ / W)
  have hmul : (⌈t₁ / W⌉ : ℝ) * W < (t₁ / W + 1) * W := mul_lt_mul_of_pos_right hceil hW
  have hring : (t₁ / W + 1) * W = t₁ + W := by
    field_simp
  linarith

/-- Shifted TWI timestamping function `⌈(t - ω) / W⌉` for synchronous integration windows of
size `W` offset by `ω`. -/
@[expose] noncomputable def shiftedTwiTimestamp (W ω t : ℝ) : ℤ :=
  ⌈(t - ω) / W⌉

/-- Definitional unfolding of `shiftedTwiTimestamp`. -/
theorem shiftedTwiTimestamp_def (W ω t : ℝ) :
    shiftedTwiTimestamp W ω t = ⌈(t - ω) / W⌉ :=
  rfl

/-- Evaluation lemma for `shiftedTwiTimestamp`. -/
@[simp, grind =]
theorem shiftedTwiTimestamp_apply (W ω t : ℝ) :
    shiftedTwiTimestamp W ω t = ⌈(t - ω) / W⌉ :=
  rfl

/-- Setting the window offset `ω = 0` in `shiftedTwiTimestamp` recovers `twiTimestamp`. -/
theorem shiftedTwiTimestamp_zero (W t : ℝ) :
    shiftedTwiTimestamp W 0 t = twiTimestamp W t := by
  simp [shiftedTwiTimestamp_apply, twiTimestamp_apply]

/-- For any positive window size `W > 0` and any offset `ω`, `shiftedTwiTimestamp W ω` is
monotone in the arrival time. -/
theorem shiftedTwiTimestamp_monotone {W : ℝ} (hW : 0 < W) (ω : ℝ) :
    Monotone (shiftedTwiTimestamp W ω) := by
  intro t₁ t₂ ht
  simp only [shiftedTwiTimestamp_apply]
  exact Int.ceil_le_ceil (div_le_div_of_nonneg_right (sub_le_sub_right ht ω) hW.le)

/-- For `W > 0`, `shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂` if and only if
there exists an integer `k` such that `t₁ - k * W ≤ ω` and `ω < t₂ - k * W`. -/
theorem shiftedTwiTimestamp_lt_iff {W ω t₁ t₂ : ℝ} (hW : 0 < W) :
    shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂ ↔
      ∃ k : ℤ, t₁ - (k : ℝ) * W ≤ ω ∧ ω < t₂ - (k : ℝ) * W := by
  have h : shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂ ↔
      twiTimestamp W (t₁ - ω) < twiTimestamp W (t₂ - ω) := by
    simp only [shiftedTwiTimestamp_apply, twiTimestamp_apply]
  rw [h, twiTimestamp_lt_iff hW]
  refine exists_congr fun k => ?_
  rw [sub_le_comm, lt_sub_comm]

/-- For `W > 0`, if `W ≤ t₂ - t₁`, then for every offset `ω`,
`shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂`. -/
theorem shiftedTwiTimestamp_lt_of_sub_ge {W ω t₁ t₂ : ℝ} (hW : 0 < W) (h : W ≤ t₂ - t₁) :
    shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂ := by
  have hsub : W ≤ (t₂ - ω) - (t₁ - ω) := by linarith
  exact twiTimestamp_lt_of_sub_ge hW hsub

/-- Shifting an arrival time by an integer multiple `k * W` with `W ≠ 0` shifts
`shiftedTwiTimestamp W ω` by `k`. -/
theorem shiftedTwiTimestamp_add_int_mul {W ω t : ℝ} (hW : W ≠ 0) (k : ℤ) :
    shiftedTwiTimestamp W ω (t + (k : ℝ) * W) = shiftedTwiTimestamp W ω t + k := by
  simp only [shiftedTwiTimestamp_apply]
  have hdiv : (t + (k : ℝ) * W - ω) / W = (t - ω) / W + (k : ℝ) := by
    field_simp
    ring
  rw [hdiv, Int.ceil_add_intCast]

/-- For `W ≠ 0`, ordering of `shiftedTwiTimestamp W ω` is invariant under shifting both
arrival times by the same integer multiple `k * W`. -/
theorem shiftedTwiTimestamp_le_add_int_mul_iff {W ω t₁ t₂ : ℝ} (hW : W ≠ 0) (k : ℤ) :
    shiftedTwiTimestamp W ω (t₁ + (k : ℝ) * W) ≤
        shiftedTwiTimestamp W ω (t₂ + (k : ℝ) * W) ↔
      shiftedTwiTimestamp W ω t₁ ≤ shiftedTwiTimestamp W ω t₂ := by
  rw [shiftedTwiTimestamp_add_int_mul hW k, shiftedTwiTimestamp_add_int_mul hW k]
  exact Int.add_le_add_iff_right k

/-! ### Chronology, Simultaneity, Causality Violations, and Throughput Loss -/

/-- Perceived happened-before relation under TWI timestamping: an event received at `t₁` is
registered before an event received at `t₂` when `twiTimestamp W t₁ < twiTimestamp W t₂`. -/
@[expose] def twiHappenedBefore (W t₁ t₂ : ℝ) : Prop :=
  twiTimestamp W t₁ < twiTimestamp W t₂

/-- Definitional unfolding of `twiHappenedBefore`. -/
theorem twiHappenedBefore_def (W t₁ t₂ : ℝ) :
    twiHappenedBefore W t₁ t₂ = (twiTimestamp W t₁ < twiTimestamp W t₂) :=
  rfl

/-- Characterization of `twiHappenedBefore` via TWI timestamps. -/
@[simp, grind =]
theorem twiHappenedBefore_iff (W t₁ t₂ : ℝ) :
    twiHappenedBefore W t₁ t₂ ↔ twiTimestamp W t₁ < twiTimestamp W t₂ :=
  Iff.rfl

/-- Perceived happens-simultaneously-with relation under TWI timestamping: events received at
`t₁` and `t₂` are perceived as simultaneous when `twiTimestamp W t₁ = twiTimestamp W t₂`. -/
@[expose] def twiSimultaneous (W t₁ t₂ : ℝ) : Prop :=
  twiTimestamp W t₁ = twiTimestamp W t₂

/-- Definitional unfolding of `twiSimultaneous`. -/
theorem twiSimultaneous_def (W t₁ t₂ : ℝ) :
    twiSimultaneous W t₁ t₂ = (twiTimestamp W t₁ = twiTimestamp W t₂) :=
  rfl

/-- Characterization of `twiSimultaneous` via TWI timestamps. -/
@[simp, grind =]
theorem twiSimultaneous_iff (W t₁ t₂ : ℝ) :
    twiSimultaneous W t₁ t₂ ↔ twiTimestamp W t₁ = twiTimestamp W t₂ :=
  Iff.rfl

/-- Causality violation for two causally ordered events whose perceived arrival times are `t₁`
and `t₂`: the second event is registered strictly before the first (`twiTimestamp W t₂ <
twiTimestamp W t₁`). -/
@[expose] def IsCausalityViolation (W t₁ t₂ : ℝ) : Prop :=
  twiTimestamp W t₂ < twiTimestamp W t₁

/-- Definitional unfolding of `IsCausalityViolation`. -/
theorem IsCausalityViolation_def (W t₁ t₂ : ℝ) :
    IsCausalityViolation W t₁ t₂ = (twiTimestamp W t₂ < twiTimestamp W t₁) :=
  rfl

/-- Characterization of `IsCausalityViolation` via TWI timestamps. -/
@[simp, grind =]
theorem IsCausalityViolation_iff (W t₁ t₂ : ℝ) :
    IsCausalityViolation W t₁ t₂ ↔ twiTimestamp W t₂ < twiTimestamp W t₁ :=
  Iff.rfl

/-- If two events are perceived as simultaneous (`twiSimultaneous W t₁ t₂`), no causality
violation occurs between them. -/
theorem not_isCausalityViolation_of_twiSimultaneous {W t₁ t₂ : ℝ}
    (h : twiSimultaneous W t₁ t₂) : ¬ IsCausalityViolation W t₁ t₂ := by
  simp only [twiSimultaneous_iff, IsCausalityViolation_iff] at h ⊢
  omega

/-- Simultaneity violation for two events that should be perceived as simultaneous, occurring when
their received TWI timestamps differ (`twiTimestamp W t₁ ≠ twiTimestamp W t₂`). -/
@[expose] def IsSimultaneityViolation (W t₁ t₂ : ℝ) : Prop :=
  twiTimestamp W t₁ ≠ twiTimestamp W t₂

/-- Definitional unfolding of `IsSimultaneityViolation`. -/
theorem IsSimultaneityViolation_def (W t₁ t₂ : ℝ) :
    IsSimultaneityViolation W t₁ t₂ = (twiTimestamp W t₁ ≠ twiTimestamp W t₂) :=
  rfl

/-- Characterization of `IsSimultaneityViolation` via TWI timestamps. -/
@[simp, grind =]
theorem IsSimultaneityViolation_iff (W t₁ t₂ : ℝ) :
    IsSimultaneityViolation W t₁ t₂ ↔ twiTimestamp W t₁ ≠ twiTimestamp W t₂ :=
  Iff.rfl

/-- Simultaneity violation holds if and only if one event receives a strictly smaller TWI
timestamp than the other. -/
theorem isSimultaneityViolation_iff_lt_or_gt (W t₁ t₂ : ℝ) :
    IsSimultaneityViolation W t₁ t₂ ↔
      twiTimestamp W t₁ < twiTimestamp W t₂ ∨ twiTimestamp W t₂ < twiTimestamp W t₁ := by
  simp only [IsSimultaneityViolation_iff]
  exact ne_iff_lt_or_gt

/-- Causality violation under shifted TWI timestamping with window size `W` and offset `ω`: the
second event's shifted timestamp is strictly smaller than the first's. -/
@[expose] def shiftedCausalityViolation (W ω t₁ t₂ : ℝ) : Prop :=
  shiftedTwiTimestamp W ω t₂ < shiftedTwiTimestamp W ω t₁

/-- Definitional unfolding of `shiftedCausalityViolation`. -/
theorem shiftedCausalityViolation_def (W ω t₁ t₂ : ℝ) :
    shiftedCausalityViolation W ω t₁ t₂ =
      (shiftedTwiTimestamp W ω t₂ < shiftedTwiTimestamp W ω t₁) :=
  rfl

/-- Characterization of `shiftedCausalityViolation` via shifted TWI timestamps. -/
@[simp, grind =]
theorem shiftedCausalityViolation_iff (W ω t₁ t₂ : ℝ) :
    shiftedCausalityViolation W ω t₁ t₂ ↔
      shiftedTwiTimestamp W ω t₂ < shiftedTwiTimestamp W ω t₁ :=
  Iff.rfl

/-- Shifted causality violation is equivalent to the failure of non-decreasing shifted TWI
timestamps. -/
theorem shiftedCausalityViolation_iff_not_le (W ω t₁ t₂ : ℝ) :
    shiftedCausalityViolation W ω t₁ t₂ ↔
      ¬ shiftedTwiTimestamp W ω t₁ ≤ shiftedTwiTimestamp W ω t₂ := by
  simp only [shiftedCausalityViolation_iff]
  exact lt_iff_not_ge

/-- Simultaneity violation for two events under shifted TWI timestamping with window size `W`
and offset `ω`: their shifted TWI timestamps are unequal. -/
@[expose] def shiftedSimultaneityViolation (W ω t₁ t₂ : ℝ) : Prop :=
  shiftedTwiTimestamp W ω t₁ ≠ shiftedTwiTimestamp W ω t₂

/-- Definitional unfolding of `shiftedSimultaneityViolation`. -/
theorem shiftedSimultaneityViolation_def (W ω t₁ t₂ : ℝ) :
    shiftedSimultaneityViolation W ω t₁ t₂ =
      (shiftedTwiTimestamp W ω t₁ ≠ shiftedTwiTimestamp W ω t₂) :=
  rfl

/-- Characterization of `shiftedSimultaneityViolation` via shifted TWI timestamps. -/
@[simp, grind =]
theorem shiftedSimultaneityViolation_iff (W ω t₁ t₂ : ℝ) :
    shiftedSimultaneityViolation W ω t₁ t₂ ↔
      shiftedTwiTimestamp W ω t₁ ≠ shiftedTwiTimestamp W ω t₂ :=
  Iff.rfl

/-- Shifted simultaneity violation holds if and only if one event receives a strictly smaller
shifted TWI timestamp than the other. -/
theorem shiftedSimultaneityViolation_iff_lt_or_gt (W ω t₁ t₂ : ℝ) :
    shiftedSimultaneityViolation W ω t₁ t₂ ↔
      shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂ ∨
        shiftedTwiTimestamp W ω t₂ < shiftedTwiTimestamp W ω t₁ := by
  simp only [shiftedSimultaneityViolation_iff]
  exact ne_iff_lt_or_gt

/-- Simultaneity violation across `N` received events with arrival times `t : Fin N → ℝ` under
shifted TWI timestamping: not all `N` events receive the same shifted TWI timestamp. -/
@[expose] def shiftedNSimultaneityViolation {N : ℕ} (W ω : ℝ) (t : Fin N → ℝ) : Prop :=
  ¬ ∀ i j : Fin N, shiftedTwiTimestamp W ω (t i) = shiftedTwiTimestamp W ω (t j)

/-- Definitional unfolding of `shiftedNSimultaneityViolation`. -/
theorem shiftedNSimultaneityViolation_def {N : ℕ} (W ω : ℝ) (t : Fin N → ℝ) :
    shiftedNSimultaneityViolation W ω t =
      (¬ ∀ i j : Fin N, shiftedTwiTimestamp W ω (t i) = shiftedTwiTimestamp W ω (t j)) :=
  rfl

/-- Characterization of `shiftedNSimultaneityViolation` via pairwise equality of shifted TWI
timestamps. -/
@[simp, grind =]
theorem shiftedNSimultaneityViolation_iff {N : ℕ} (W ω : ℝ) (t : Fin N → ℝ) :
    shiftedNSimultaneityViolation W ω t ↔
      ¬ ∀ i j : Fin N, shiftedTwiTimestamp W ω (t i) = shiftedTwiTimestamp W ω (t j) :=
  Iff.rfl

/-- For `N ≠ 0` and `W > 0`, an `N`-input simultaneity violation occurs under shifted TWI
timestamping if and only if the minimum arrival time and maximum arrival time receive strictly
different shifted TWI timestamps. -/
theorem shiftedNSimultaneityViolation_iff_inf_lt_sup {N : ℕ} [NeZero N] {W : ℝ} (hW : 0 < W)
    (ω : ℝ) (t : Fin N → ℝ) :
    shiftedNSimultaneityViolation W ω t ↔
      shiftedTwiTimestamp W ω (Finset.univ.inf' Finset.univ_nonempty t) <
        shiftedTwiTimestamp W ω (Finset.univ.sup' Finset.univ_nonempty t) := by
  simp only [shiftedNSimultaneityViolation_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨i, j, hij⟩
    have hmono := shiftedTwiTimestamp_monotone hW ω
    have hi₁ : shiftedTwiTimestamp W ω (Finset.univ.inf' Finset.univ_nonempty t) ≤
        shiftedTwiTimestamp W ω (t i) :=
      hmono (Finset.inf'_le t (Finset.mem_univ i))
    have hi₂ : shiftedTwiTimestamp W ω (t i) ≤
        shiftedTwiTimestamp W ω (Finset.univ.sup' Finset.univ_nonempty t) :=
      hmono (Finset.le_sup' t (Finset.mem_univ i))
    have hj₁ : shiftedTwiTimestamp W ω (Finset.univ.inf' Finset.univ_nonempty t) ≤
        shiftedTwiTimestamp W ω (t j) :=
      hmono (Finset.inf'_le t (Finset.mem_univ j))
    have hj₂ : shiftedTwiTimestamp W ω (t j) ≤
        shiftedTwiTimestamp W ω (Finset.univ.sup' Finset.univ_nonempty t) :=
      hmono (Finset.le_sup' t (Finset.mem_univ j))
    refine lt_of_le_of_ne (hi₁.trans hi₂) ?_
    intro heq
    rw [heq] at hi₁ hj₁
    exact hij ((le_antisymm hi₂ hi₁).trans (le_antisymm hj₂ hj₁).symm)
  · intro hlt hconst
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t
    rw [hi, hj] at hlt
    exact hlt.ne (hconst i j)

/-- Event throughput loss `W / T₀` resulting from applying a TWI of duration `W` to an input
stream whose minimal detectable inter-event time is `T₀`. -/
@[expose] noncomputable def eventThroughputLoss (W T₀ : ℝ) : ℝ :=
  W / T₀

/-- Definitional unfolding of `eventThroughputLoss`. -/
theorem eventThroughputLoss_def (W T₀ : ℝ) :
    eventThroughputLoss W T₀ = W / T₀ :=
  rfl

/-- Evaluation lemma for `eventThroughputLoss`. -/
@[simp, grind =]
theorem eventThroughputLoss_apply (W T₀ : ℝ) :
    eventThroughputLoss W T₀ = W / T₀ :=
  rfl

end Papers.arxiv_2401_08258
