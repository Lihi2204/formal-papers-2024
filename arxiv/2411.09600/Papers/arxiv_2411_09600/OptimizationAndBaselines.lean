module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09600.BeamAssociation
public import Papers.arxiv_2411_09600.ChannelAndInterference
public import Papers.arxiv_2411_09600.QueueLatency

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Downlink Optimization, Baseline Schemes, and Analytical Scaling Laws

Formalization under standard Lean axioms of the mixed-integer downlink resource-allocation
optimization problem (Section II-D), Walker Delta simulation configuration, reference baseline
schemes, and analytical throughput/latency scaling laws (Section IV) from Qianqian Zhang, Ye Hu,
and Minchae Jung, *Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern
and Interference Control* (`arXiv:2411.09600v1`).

## Main declarations

- **Mixed-integer downlink scheduling problem**: `Papers.arxiv_2411_09600.DownlinkSchedule`,
  `Papers.arxiv_2411_09600.PowerSumConstraint`,
  `Papers.arxiv_2411_09600.PowerNonnegConstraint`, `Papers.arxiv_2411_09600.EpfdConstraint`,
  `Papers.arxiv_2411_09600.ChannelCapConstraint`,
  `Papers.arxiv_2411_09600.BeamSingleUtConstraint`,
  `Papers.arxiv_2411_09600.IsFeasibleSchedule`,
  `Papers.arxiv_2411_09600.IsFeasibleSchedule.mono_budget`,
  `Papers.arxiv_2411_09600.scheduleSlotRate`, `Papers.arxiv_2411_09600.scheduleQueue`,
  `Papers.arxiv_2411_09600.scheduleTotalLatency`,
  `Papers.arxiv_2411_09600.exists_min_schedule_in_finset`, and
  `Papers.arxiv_2411_09600.exists_min_beamUt_schedule`.
- **Walker Delta simulation configuration and baselines**:
  `Papers.arxiv_2411_09600.ConstellationConfig`,
  `Papers.arxiv_2411_09600.paperConstellationConfig`,
  `Papers.arxiv_2411_09600.fullFrequencyReusePower`,
  `Papers.arxiv_2411_09600.sum_fullFrequencyReusePower`,
  `Papers.arxiv_2411_09600.fullFrequencyReuse_channelCap_iff`,
  `Papers.arxiv_2411_09600.singleChannelPower`,
  `Papers.arxiv_2411_09600.sum_singleChannelPower`,
  `Papers.arxiv_2411_09600.singleChannel_channelCap`, and
  `Papers.arxiv_2411_09600.singleChannel_intraCci_eq_zero_of_inj`.
- **Analytical scaling laws**: `Papers.arxiv_2411_09600.interSatelliteCci_mono_neighbors`,
  `Papers.arxiv_2411_09600.downlinkSinr_anti_neighborCount`,
  `Papers.arxiv_2411_09600.downlinkRate_anti_neighborCount`,
  `Papers.arxiv_2411_09600.downlinkRate_le_of_epfd_cap`,
  `Papers.arxiv_2411_09600.scheduleSlotRate_le_of_epfd_cap`,
  `Papers.arxiv_2411_09600.downlinkRate_mono_signalPower`,
  `Papers.arxiv_2411_09600.scheduleSlotRate_mono_beamPower`,
  `Papers.arxiv_2411_09600.uniformRate_totalLatency_eq`,
  `Papers.arxiv_2411_09600.uniformRate_totalLatency_mono_users`,
  `Papers.arxiv_2411_09600.uniformRate_totalLatency_add_users`, and
  `Papers.arxiv_2411_09600.uniformRate_totalLatency_mono_init`.
- **End-to-end 3D ECI witness**:
  `Papers.arxiv_2411_09600.exists_feasible_3d_schedule_witness`.

## Source correspondence

From `LEO_satellite_multi-beam.tex` (`arXiv:2411.09600v1`):

- Section II-D (`\label{equsOpt}`--`\label{con_beamchannel}`): mixed-integer downlink latency
  minimization problem over binary beam-UT indicators `c^t_{u,s,b} ∈ {0, 1}` and continuous
  per-beam-channel transmit powers `P^t_{s,b,m} ≥ 0`, subject to total power budget, EPFD limit,
  per-beam channel aggregation cap `N`, and single-UT-per-beam association.
- Section IV: Walker Delta constellation parameters (`240` satellites at `550` km, `25°` minimum
  elevation, `12` GHz carrier, `M = 8` channels of `250` MHz, `B = 16` spot beams, ITU-R
  S.1528/S.465-6 radiation parameters, `-160` dBW/m² EPFD limit), full frequency reuse baseline,
  single-channel baseline, and throughput/latency scaling laws with neighbor count, EPFD cap,
  transmit power, and user/backlog load.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

open scoped InnerProductSpace

/-! ### Mixed-Integer Downlink Optimization Problem -/

section OptimizationProblem

/-- Mixed-integer downlink resource-allocation schedule over `T` time slots, `U` ground user
terminals (UTs), `B` spot beams, and `M` frequency channels, pairing binary beam-UT assignment
indicators `beamUt` with per-beam-channel transmit powers `power`. -/
@[ext]
structure DownlinkSchedule (T U B M : ℕ) where
  /-- Binary beam-UT assignment indicator `beamUt t u b` in slot `t`. -/
  beamUt : Fin T → Fin U → Fin B → Bool
  /-- Downlink transmit power `power t b m` allocated to beam `b` on channel `m` in slot `t`. -/
  power : Fin T → Fin B → Fin M → ℝ

/-- Total satellite transmit power budget constraint across all beams and channels in every time
slot. -/
def PowerSumConstraint {T U B M : ℕ} (maxPower : Fin T → ℝ)
    (sched : DownlinkSchedule T U B M) : Prop :=
  ∀ t : Fin T, ∑ b : Fin B, ∑ m : Fin M, sched.power t b m ≤ maxPower t

/-- Definitional unfolding lemma for `PowerSumConstraint`. -/
lemma powerSumConstraint_def {T U B M : ℕ} (maxPower : Fin T → ℝ)
    (sched : DownlinkSchedule T U B M) :
    PowerSumConstraint maxPower sched =
      (∀ t : Fin T, ∑ b : Fin B, ∑ m : Fin M, sched.power t b m ≤ maxPower t) :=
  rfl

/-- Characterization of `PowerSumConstraint`. -/
@[simp, grind =]
lemma powerSumConstraint_iff {T U B M : ℕ} (maxPower : Fin T → ℝ)
    (sched : DownlinkSchedule T U B M) :
    PowerSumConstraint maxPower sched ↔
      ∀ t : Fin T, ∑ b : Fin B, ∑ m : Fin M, sched.power t b m ≤ maxPower t :=
  Iff.rfl

/-- Nonnegativity constraint on per-beam-channel transmit powers across all slots, beams, and
channels. -/
def PowerNonnegConstraint {T U B M : ℕ} (sched : DownlinkSchedule T U B M) : Prop :=
  ∀ t : Fin T, ∀ b : Fin B, ∀ m : Fin M, 0 ≤ sched.power t b m

/-- Definitional unfolding lemma for `PowerNonnegConstraint`. -/
lemma powerNonnegConstraint_def {T U B M : ℕ} (sched : DownlinkSchedule T U B M) :
    PowerNonnegConstraint sched =
      (∀ t : Fin T, ∀ b : Fin B, ∀ m : Fin M, 0 ≤ sched.power t b m) :=
  rfl

/-- Characterization of `PowerNonnegConstraint`. -/
@[simp, grind =]
lemma powerNonnegConstraint_iff {T U B M : ℕ} (sched : DownlinkSchedule T U B M) :
    PowerNonnegConstraint sched ↔
      ∀ t : Fin T, ∀ b : Fin B, ∀ m : Fin M, 0 ≤ sched.power t b m :=
  Iff.rfl

/-- Regulatory equivalent power flux density (EPFD) interference constraint across all time slots
`t` and protected user terminals `r`. -/
def EpfdConstraint {T U B M R : ℕ} (protActive : Fin T → Fin R → Fin M → Bool)
    (gTxProt : Fin T → Fin R → Fin B → ℝ) (distProt gRxProt gRxMax : Fin R → ℝ)
    (kappa : ℝ) (sched : DownlinkSchedule T U B M) : Prop :=
  ∀ t : Fin T, ∀ r : Fin R,
    totalSatelliteEpfd (protActive t r) (sched.power t) (gTxProt t r)
      (distProt r) (gRxProt r) (gRxMax r) ≤ kappa

/-- Definitional unfolding lemma for `EpfdConstraint`. -/
lemma epfdConstraint_def {T U B M R : ℕ} (protActive : Fin T → Fin R → Fin M → Bool)
    (gTxProt : Fin T → Fin R → Fin B → ℝ) (distProt gRxProt gRxMax : Fin R → ℝ)
    (kappa : ℝ) (sched : DownlinkSchedule T U B M) :
    EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched =
      (∀ t : Fin T, ∀ r : Fin R,
        totalSatelliteEpfd (protActive t r) (sched.power t) (gTxProt t r)
          (distProt r) (gRxProt r) (gRxMax r) ≤ kappa) :=
  rfl

/-- Characterization of `EpfdConstraint`. -/
@[simp, grind =]
lemma epfdConstraint_iff {T U B M R : ℕ} (protActive : Fin T → Fin R → Fin M → Bool)
    (gTxProt : Fin T → Fin R → Fin B → ℝ) (distProt gRxProt gRxMax : Fin R → ℝ)
    (kappa : ℝ) (sched : DownlinkSchedule T U B M) :
    EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched ↔
      ∀ t : Fin T, ∀ r : Fin R,
        totalSatelliteEpfd (protActive t r) (sched.power t) (gTxProt t r)
          (distProt r) (gRxProt r) (gRxMax r) ≤ kappa :=
  Iff.rfl

/-- Per-beam channel aggregation capacity constraint limiting each spot beam in each slot to at
most `maxChannels` active frequency channels with positive transmit power. -/
def ChannelCapConstraint {T U B M : ℕ} (maxChannels : ℕ)
    (sched : DownlinkSchedule T U B M) : Prop :=
  ∀ t : Fin T, ∀ b : Fin B,
    (Finset.univ.filter fun m : Fin M ↦ 0 < sched.power t b m).card ≤ maxChannels

/-- Definitional unfolding lemma for `ChannelCapConstraint`. -/
lemma channelCapConstraint_def {T U B M : ℕ} (maxChannels : ℕ)
    (sched : DownlinkSchedule T U B M) :
    ChannelCapConstraint maxChannels sched =
      (∀ t : Fin T, ∀ b : Fin B,
        (Finset.univ.filter fun m : Fin M ↦ 0 < sched.power t b m).card ≤ maxChannels) :=
  rfl

/-- Characterization of `ChannelCapConstraint`. -/
@[simp, grind =]
lemma channelCapConstraint_iff {T U B M : ℕ} (maxChannels : ℕ)
    (sched : DownlinkSchedule T U B M) :
    ChannelCapConstraint maxChannels sched ↔
      ∀ t : Fin T, ∀ b : Fin B,
        (Finset.univ.filter fun m : Fin M ↦ 0 < sched.power t b m).card ≤ maxChannels :=
  Iff.rfl

/-- Single-UT-per-beam association constraint across all time slots and spot beams. -/
def BeamSingleUtConstraint {T U B M : ℕ} (sched : DownlinkSchedule T U B M) : Prop :=
  ∀ t : Fin T, IsSingleUtPerBeam (sched.beamUt t)

/-- Definitional unfolding lemma for `BeamSingleUtConstraint`. -/
lemma beamSingleUtConstraint_def {T U B M : ℕ} (sched : DownlinkSchedule T U B M) :
    BeamSingleUtConstraint sched =
      (∀ t : Fin T, IsSingleUtPerBeam (sched.beamUt t)) :=
  rfl

/-- Characterization of `BeamSingleUtConstraint`. -/
@[simp, grind =]
lemma beamSingleUtConstraint_iff {T U B M : ℕ} (sched : DownlinkSchedule T U B M) :
    BeamSingleUtConstraint sched ↔
      ∀ t : Fin T, IsSingleUtPerBeam (sched.beamUt t) :=
  Iff.rfl

/-- Combined feasibility predicate for a mixed-integer downlink schedule under total power budget,
nonnegative powers, EPFD regulation, per-beam channel aggregation limit, and single-UT-per-beam
association. -/
def IsFeasibleSchedule {T U B M R : ℕ} (maxPower : Fin T → ℝ)
    (protActive : Fin T → Fin R → Fin M → Bool) (gTxProt : Fin T → Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) (kappa : ℝ) (maxChannels : ℕ)
    (sched : DownlinkSchedule T U B M) : Prop :=
  PowerSumConstraint maxPower sched ∧
    PowerNonnegConstraint sched ∧
    EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched ∧
    ChannelCapConstraint maxChannels sched ∧
    BeamSingleUtConstraint sched

/-- Definitional unfolding lemma for `IsFeasibleSchedule`. -/
lemma isFeasibleSchedule_def {T U B M R : ℕ} (maxPower : Fin T → ℝ)
    (protActive : Fin T → Fin R → Fin M → Bool) (gTxProt : Fin T → Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) (kappa : ℝ) (maxChannels : ℕ)
    (sched : DownlinkSchedule T U B M) :
    IsFeasibleSchedule maxPower protActive gTxProt distProt gRxProt gRxMax
        kappa maxChannels sched =
      (PowerSumConstraint maxPower sched ∧
        PowerNonnegConstraint sched ∧
        EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched ∧
        ChannelCapConstraint maxChannels sched ∧
        BeamSingleUtConstraint sched) :=
  rfl

/-- Characterization of `IsFeasibleSchedule`. -/
@[simp, grind =]
lemma isFeasibleSchedule_iff {T U B M R : ℕ} (maxPower : Fin T → ℝ)
    (protActive : Fin T → Fin R → Fin M → Bool) (gTxProt : Fin T → Fin R → Fin B → ℝ)
    (distProt gRxProt gRxMax : Fin R → ℝ) (kappa : ℝ) (maxChannels : ℕ)
    (sched : DownlinkSchedule T U B M) :
    IsFeasibleSchedule maxPower protActive gTxProt distProt gRxProt gRxMax
        kappa maxChannels sched ↔
      PowerSumConstraint maxPower sched ∧
        PowerNonnegConstraint sched ∧
        EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched ∧
        ChannelCapConstraint maxChannels sched ∧
        BeamSingleUtConstraint sched :=
  Iff.rfl

/-- Schedule feasibility is preserved when the power budget `maxPower`, EPFD threshold `kappa`,
and channel aggregation cap `maxChannels` are relaxed. -/
theorem IsFeasibleSchedule.mono_budget {T U B M R : ℕ}
    {maxPower maxPower' : Fin T → ℝ} (hP : ∀ t, maxPower t ≤ maxPower' t)
    {protActive : Fin T → Fin R → Fin M → Bool} {gTxProt : Fin T → Fin R → Fin B → ℝ}
    {distProt gRxProt gRxMax : Fin R → ℝ}
    {kappa kappa' : ℝ} (hKappa : kappa ≤ kappa')
    {maxChannels maxChannels' : ℕ} (hChan : maxChannels ≤ maxChannels')
    {sched : DownlinkSchedule T U B M}
    (hfeas : IsFeasibleSchedule maxPower protActive gTxProt distProt gRxProt gRxMax
      kappa maxChannels sched) :
    IsFeasibleSchedule maxPower' protActive gTxProt distProt gRxProt gRxMax
      kappa' maxChannels' sched := by
  rcases hfeas with ⟨hSum, hNonneg, hEpfd, hCap, hBeam⟩
  refine ⟨fun t ↦ (hSum t).trans (hP t), hNonneg, fun t r ↦ (hEpfd t r).trans hKappa,
    fun t b ↦ (hCap t b).trans hChan, hBeam⟩

/-- Downlink Shannon data rate achieved for user terminal `u` in time slot `t` under schedule
`sched`, channel gain array `gain`, noise power `noisePower`, and inter-satellite co-channel
interference `interCci`. -/
noncomputable def scheduleSlotRate {T U B M : ℕ} (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (t : Fin T) (u : Fin U) : ℝ :=
  downlinkRate beta (sched.beamUt t u) fun b m ↦
    downlinkSinr (sched.power t b m) (gain t u b m ^ 2) noisePower
      (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b)
      (interCci t u m)

/-- Definitional unfolding lemma for `scheduleSlotRate`. -/
lemma scheduleSlotRate_def {T U B M : ℕ} (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (t : Fin T) (u : Fin U) :
    scheduleSlotRate beta noisePower gain interCci sched t u =
      downlinkRate beta (sched.beamUt t u) fun b m ↦
        downlinkSinr (sched.power t b m) (gain t u b m ^ 2) noisePower
          (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b)
          (interCci t u m) :=
  rfl

/-- Pointwise evaluation of `scheduleSlotRate`. -/
@[simp, grind =]
lemma scheduleSlotRate_apply {T U B M : ℕ} (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (t : Fin T) (u : Fin U) :
    scheduleSlotRate beta noisePower gain interCci sched t u =
      downlinkRate beta (sched.beamUt t u) fun b m ↦
        downlinkSinr (sched.power t b m) (gain t u b m ^ 2) noisePower
          (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b)
          (interCci t u m) :=
  rfl

/-- Induced downlink slot rate is nonnegative whenever channel bandwidth, noise power,
inter-satellite interference, and schedule transmit powers are nonnegative. -/
theorem scheduleSlotRate_nonneg {T U B M : ℕ} {beta noisePower : ℝ}
    (hBeta : 0 ≤ beta) (hNoise : 0 ≤ noisePower)
    {gain : Fin T → Fin U → Fin B → Fin M → ℝ}
    {interCci : Fin T → Fin U → Fin M → ℝ}
    (hInter : ∀ t u m, 0 ≤ interCci t u m)
    {sched : DownlinkSchedule T U B M} (hPower : PowerNonnegConstraint sched)
    (t : Fin T) (u : Fin U) :
    0 ≤ scheduleSlotRate beta noisePower gain interCci sched t u := by
  rw [scheduleSlotRate_def]
  refine downlinkRate_nonneg hBeta fun b m ↦ downlinkSinr_nonneg (hPower t b m) (sq_nonneg _)
    hNoise (intraSatelliteCci_nonneg (fun b' ↦ hPower t b' m) b) (hInter t u m)

/-- Buffer queue trajectory induced for user terminal `u` by schedule `sched` starting from initial
backlog `q0 u` with slot duration `slotLen` (extending rates beyond horizon `T` by `0`). -/
noncomputable def scheduleQueue {T U B M : ℕ} (q0 : Fin U → ℝ) (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (slotLen : ℝ) (u : Fin U) : ℕ → ℝ :=
  queueTrajectory (q0 u)
    (fun n ↦ if h : n < T then
      scheduleSlotRate beta noisePower gain interCci sched ⟨n, h⟩ u else 0)
    slotLen

/-- Definitional unfolding lemma for `scheduleQueue`. -/
lemma scheduleQueue_def {T U B M : ℕ} (q0 : Fin U → ℝ) (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (slotLen : ℝ) (u : Fin U) :
    scheduleQueue q0 beta noisePower gain interCci sched slotLen u =
      queueTrajectory (q0 u)
        (fun n ↦ if h : n < T then
          scheduleSlotRate beta noisePower gain interCci sched ⟨n, h⟩ u else 0)
        slotLen :=
  rfl

/-- Pointwise evaluation of `scheduleQueue`. -/
@[simp, grind =]
lemma scheduleQueue_apply {T U B M : ℕ} (q0 : Fin U → ℝ) (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (slotLen : ℝ) (u : Fin U) (n : ℕ) :
    scheduleQueue q0 beta noisePower gain interCci sched slotLen u n =
      queueTrajectory (q0 u)
        (fun k ↦ if h : k < T then
          scheduleSlotRate beta noisePower gain interCci sched ⟨k, h⟩ u else 0)
        slotLen n :=
  rfl

/-- Total downlink buffer waiting latency (in time slots) across all `U` ground user terminals
induced by schedule `sched`, given arrival slots `t0` and buffer-depletion witnesses `h`. -/
noncomputable def scheduleTotalLatency {T U B M : ℕ} (t0 : Fin U → ℕ) (q0 : Fin U → ℝ)
    (beta noisePower : ℝ) (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (slotLen : ℝ)
    (h : ∀ u, ∃ t ≥ t0 u,
      scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0) : ℕ :=
  totalBufferLatency t0
    (scheduleQueue q0 beta noisePower gain interCci sched slotLen) h

/-- Definitional unfolding lemma for `scheduleTotalLatency`. -/
lemma scheduleTotalLatency_def {T U B M : ℕ} (t0 : Fin U → ℕ) (q0 : Fin U → ℝ)
    (beta noisePower : ℝ) (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (slotLen : ℝ)
    (h : ∀ u, ∃ t ≥ t0 u,
      scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0) :
    scheduleTotalLatency t0 q0 beta noisePower gain interCci sched slotLen h =
      totalBufferLatency t0
        (scheduleQueue q0 beta noisePower gain interCci sched slotLen) h :=
  rfl

/-- Pointwise evaluation of `scheduleTotalLatency`. -/
@[simp, grind =]
lemma scheduleTotalLatency_apply {T U B M : ℕ} (t0 : Fin U → ℕ) (q0 : Fin U → ℝ)
    (beta noisePower : ℝ) (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ)
    (sched : DownlinkSchedule T U B M) (slotLen : ℝ)
    (h : ∀ u, ∃ t ≥ t0 u,
      scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0) :
    scheduleTotalLatency t0 q0 beta noisePower gain interCci sched slotLen h =
      totalBufferLatency t0
        (scheduleQueue q0 beta noisePower gain interCci sched slotLen) h :=
  rfl

/-- Existence of a global total-latency minimizer over any nonempty finite set `S` of downlink
schedules whose induced user buffers empty in finite time. -/
theorem exists_min_schedule_in_finset {T U B M : ℕ} (t0 : Fin U → ℕ) (q0 : Fin U → ℝ)
    (beta noisePower : ℝ) (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ) (slotLen : ℝ)
    (S : Finset (DownlinkSchedule T U B M)) (hne : S.Nonempty)
    (hS : ∀ sched ∈ S, ∀ u, ∃ t ≥ t0 u,
      scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0) :
    ∃ schedOpt ∈ S, ∃ hOpt : (∀ u, ∃ t ≥ t0 u,
      scheduleQueue q0 beta noisePower gain interCci schedOpt slotLen u t = 0),
      ∀ sched ∈ S, ∀ hSched : (∀ u, ∃ t ≥ t0 u,
        scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0),
        scheduleTotalLatency t0 q0 beta noisePower gain interCci schedOpt slotLen hOpt ≤
          scheduleTotalLatency t0 q0 beta noisePower gain interCci sched slotLen hSched := by
  classical
  let obj : DownlinkSchedule T U B M → ℕ := fun sched ↦
    if h : (∀ u, ∃ t ≥ t0 u,
        scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0) then
      scheduleTotalLatency t0 q0 beta noisePower gain interCci sched slotLen h
    else 0
  obtain ⟨schedOpt, hmemOpt, hmin⟩ := Finset.exists_min_image S obj hne
  have hOpt := hS schedOpt hmemOpt
  refine ⟨schedOpt, hmemOpt, hOpt, fun sched hmem hSched ↦ ?_⟩
  have hle := hmin sched hmem
  have h1 : obj schedOpt =
      scheduleTotalLatency t0 q0 beta noisePower gain interCci schedOpt slotLen hOpt := by
    dsimp only [obj]
    split_ifs
    rfl
  have h2 : obj sched =
      scheduleTotalLatency t0 q0 beta noisePower gain interCci sched slotLen hSched := by
    dsimp only [obj]
    split_ifs
    rfl
  rwa [h1, h2] at hle

/-- Existence of a globally optimal feasible binary beam-UT assignment `cOpt` minimizing total
downlink buffer latency among all feasible draining beam-UT assignments for fixed power allocation
`power`. -/
theorem exists_min_beamUt_schedule {T U B M R : ℕ}
    (maxPower : Fin T → ℝ) (protActive : Fin T → Fin R → Fin M → Bool)
    (gTxProt : Fin T → Fin R → Fin B → ℝ) (distProt gRxProt gRxMax : Fin R → ℝ)
    (kappa : ℝ) (maxChannels : ℕ)
    (power : Fin T → Fin B → Fin M → ℝ)
    (hSum : ∀ t : Fin T, ∑ b : Fin B, ∑ m : Fin M, power t b m ≤ maxPower t)
    (hNonneg : ∀ t : Fin T, ∀ b : Fin B, ∀ m : Fin M, 0 ≤ power t b m)
    (hEpfd : ∀ t : Fin T, ∀ r : Fin R,
      totalSatelliteEpfd (protActive t r) (power t) (gTxProt t r)
        (distProt r) (gRxProt r) (gRxMax r) ≤ kappa)
    (hCap : ∀ t : Fin T, ∀ b : Fin B,
      (Finset.univ.filter fun m : Fin M ↦ 0 < power t b m).card ≤ maxChannels)
    (t0 : Fin U → ℕ) (q0 : Fin U → ℝ) (beta noisePower : ℝ)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    (interCci : Fin T → Fin U → Fin M → ℝ) (slotLen : ℝ)
    (hFeas : ∃ c : Fin T → Fin U → Fin B → Bool,
      (∀ t : Fin T, IsSingleUtPerBeam (c t)) ∧
      ∀ u, ∃ t ≥ t0 u,
        scheduleQueue q0 beta noisePower gain interCci ⟨c, power⟩ slotLen u t = 0) :
    ∃ cOpt : Fin T → Fin U → Fin B → Bool,
      IsFeasibleSchedule maxPower protActive gTxProt distProt gRxProt gRxMax
        kappa maxChannels ⟨cOpt, power⟩ ∧
      ∃ hOpt : (∀ u, ∃ t ≥ t0 u,
        scheduleQueue q0 beta noisePower gain interCci ⟨cOpt, power⟩ slotLen u t = 0),
        ∀ c : Fin T → Fin U → Fin B → Bool,
          (∀ t : Fin T, IsSingleUtPerBeam (c t)) →
          ∀ hSched : (∀ u, ∃ t ≥ t0 u,
            scheduleQueue q0 beta noisePower gain interCci ⟨c, power⟩ slotLen u t = 0),
            scheduleTotalLatency t0 q0 beta noisePower gain interCci
              ⟨cOpt, power⟩ slotLen hOpt ≤
            scheduleTotalLatency t0 q0 beta noisePower gain interCci
              ⟨c, power⟩ slotLen hSched := by
  classical
  let C : Finset (Fin T → Fin U → Fin B → Bool) :=
    Finset.univ.filter fun c ↦
      (∀ t : Fin T, IsSingleUtPerBeam (c t)) ∧
      ∀ u, ∃ t ≥ t0 u,
        scheduleQueue q0 beta noisePower gain interCci ⟨c, power⟩ slotLen u t = 0
  let S : Finset (DownlinkSchedule T U B M) := C.image fun c ↦ ⟨c, power⟩
  obtain ⟨cWitness, hcWitness⟩ := hFeas
  have hcWMem : cWitness ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcWitness⟩
  have hSne : S.Nonempty := ⟨⟨cWitness, power⟩, Finset.mem_image_of_mem _ hcWMem⟩
  have hS : ∀ sched ∈ S, ∀ u, ∃ t ≥ t0 u,
      scheduleQueue q0 beta noisePower gain interCci sched slotLen u t = 0 := by
    intro sched hmem u
    obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_filter.mp hcC).2.2 u
  obtain ⟨schedOpt, hmemOpt, hOpt, hmin⟩ :=
    exists_min_schedule_in_finset t0 q0 beta noisePower gain interCci slotLen S hSne hS
  obtain ⟨cOpt, hcOpt, rfl⟩ := Finset.mem_image.mp hmemOpt
  have hSingleOpt : ∀ t : Fin T, IsSingleUtPerBeam (cOpt t) :=
    (Finset.mem_filter.mp hcOpt).2.1
  refine ⟨cOpt, ⟨hSum, hNonneg, hEpfd, hCap, hSingleOpt⟩, hOpt, fun c hc hSched ↦ ?_⟩
  have hcC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hSched⟩
  exact hmin ⟨c, power⟩ (Finset.mem_image_of_mem _ hcC) hSched

end OptimizationProblem

/-! ### Walker Delta Simulation Configuration and Reference Baselines -/

section ConstellationAndBaselines

/-- Simulation configuration parameters for a multi-beam LEO Walker Delta constellation with
ITU-R S.1528 satellite antenna patterns, ITU-R S.465-6 user terminal patterns, and EPFD
interference limits. -/
@[ext]
structure ConstellationConfig where
  /-- Total number of LEO satellites in the Walker Delta constellation. -/
  numSatellites : ℕ
  /-- Circular orbital altitude in kilometers. -/
  altitudeKm : ℝ
  /-- Minimum ground elevation angle in degrees. -/
  minElevationDeg : ℝ
  /-- Downlink carrier frequency in hertz. -/
  carrierFreqHz : ℝ
  /-- Number of frequency channels per satellite. -/
  numChannels : ℕ
  /-- Bandwidth per frequency channel in hertz. -/
  channelBandwidthHz : ℝ
  /-- Number of spot beams per satellite. -/
  numBeams : ℕ
  /-- Maximum satellite transmitter antenna gain in dBi. -/
  txMaxGainDbi : ℝ
  /-- Half of the 3-dB transmitter beamwidth in degrees. -/
  txHalfBeamwidthDeg : ℝ
  /-- Outer sidelobe threshold angle of the transmitter antenna in degrees. -/
  txMaxAngleDeg : ℝ
  /-- Far-out sidelobe gain level of the transmitter antenna in dBi. -/
  txFarSidelobeDbi : ℝ
  /-- Maximum user-terminal receiver antenna gain in dBi. -/
  rxMaxGainDbi : ℝ
  /-- Mainlobe-to-sidelobe transition angle of the receiver antenna in degrees. -/
  rxEdgeAngleDeg : ℝ
  /-- Outer sidelobe threshold angle of the receiver antenna in degrees. -/
  rxMaxAngleDeg : ℝ
  /-- Far-out sidelobe gain level of the receiver antenna in dBi. -/
  rxFarSidelobeDbi : ℝ
  /-- Equivalent power flux density (EPFD) threshold in dBW/m². -/
  epfdThresholdDbw : ℝ

/-- Concrete simulation parameter configuration for the 240-satellite Walker Delta LEO
constellation at 550 km altitude. -/
def paperConstellationConfig : ConstellationConfig where
  numSatellites := 240
  altitudeKm := 550
  minElevationDeg := 25
  carrierFreqHz := 12e9
  numChannels := 8
  channelBandwidthHz := 250e6
  numBeams := 16
  txMaxGainDbi := 40
  txHalfBeamwidthDeg := 1
  txMaxAngleDeg := 20
  txFarSidelobeDbi := 5
  rxMaxGainDbi := 35
  rxEdgeAngleDeg := 1
  rxMaxAngleDeg := 40
  rxFarSidelobeDbi := -5
  epfdThresholdDbw := -160

/-- In `paperConstellationConfig`, the number of frequency channels (`8`) is strictly smaller than
the number of spot beams (`16`), requiring frequency reuse across beams. -/
theorem paperConstellationConfig_numChannels_lt_numBeams :
    paperConstellationConfig.numChannels < paperConstellationConfig.numBeams := by
  decide

/-- Under perfect beam alignment (`phi = 0`), the transmitter antenna gain in
`paperConstellationConfig` achieves its peak value of `40` dBi. -/
theorem paperConstellationConfig_txGain_aligned :
    txGainDb paperConstellationConfig.txMaxGainDbi
      paperConstellationConfig.txHalfBeamwidthDeg
      paperConstellationConfig.txMaxAngleDeg
      paperConstellationConfig.txFarSidelobeDbi 0 = 40 := by
  apply txGainDb_mainlobe
  norm_num [paperConstellationConfig]

/-- Under perfect receiver alignment (`psi = 0`), the user-terminal receiver antenna gain in
`paperConstellationConfig` achieves its peak value of `35` dBi. -/
theorem paperConstellationConfig_rxGain_aligned :
    rxGainDb paperConstellationConfig.rxMaxGainDbi
      paperConstellationConfig.rxEdgeAngleDeg
      paperConstellationConfig.rxMaxAngleDeg
      paperConstellationConfig.rxFarSidelobeDbi 0 = 35 := by
  apply rxGainDb_mainlobe
  norm_num [paperConstellationConfig]

/-- The transmitter and receiver radiation pattern threshold angles in `paperConstellationConfig`
satisfy strict positivity and piecewise-region ordering. -/
theorem paperConstellationConfig_angle_order :
    0 < paperConstellationConfig.txHalfBeamwidthDeg ∧
      (3 / 2) * paperConstellationConfig.txHalfBeamwidthDeg <
        paperConstellationConfig.txMaxAngleDeg ∧
      0 < paperConstellationConfig.rxEdgeAngleDeg ∧
      paperConstellationConfig.rxEdgeAngleDeg < paperConstellationConfig.rxMaxAngleDeg := by
  norm_num [paperConstellationConfig]

/-- Full frequency reuse baseline power allocation: divides total satellite transmit power
`totalPower` evenly across all `B` spot beams and all `M` frequency channels. -/
noncomputable def fullFrequencyReusePower (B M : ℕ) (totalPower : ℝ) : Fin B → Fin M → ℝ :=
  fun _ _ ↦ totalPower / ((B : ℝ) * (M : ℝ))

/-- Definitional unfolding lemma for `fullFrequencyReusePower`. -/
lemma fullFrequencyReusePower_def (B M : ℕ) (totalPower : ℝ) :
    fullFrequencyReusePower B M totalPower =
      fun _ _ ↦ totalPower / ((B : ℝ) * (M : ℝ)) :=
  rfl

/-- Pointwise evaluation of `fullFrequencyReusePower`. -/
@[simp, grind =]
lemma fullFrequencyReusePower_apply (B M : ℕ) (totalPower : ℝ) (b : Fin B) (m : Fin M) :
    fullFrequencyReusePower B M totalPower b m = totalPower / ((B : ℝ) * (M : ℝ)) :=
  rfl

/-- Full frequency reuse transmit powers are nonnegative whenever `totalPower ≥ 0`. -/
theorem fullFrequencyReusePower_nonneg {B M : ℕ} {totalPower : ℝ} (hP : 0 ≤ totalPower)
    (b : Fin B) (m : Fin M) :
    0 ≤ fullFrequencyReusePower B M totalPower b m := by
  rw [fullFrequencyReusePower_apply]
  positivity

/-- Full frequency reuse saturates the satellite total power budget `totalPower` whenever `0 < B`
and `0 < M`. -/
theorem sum_fullFrequencyReusePower {B M : ℕ} (hB : 0 < B) (hM : 0 < M) (totalPower : ℝ) :
    ∑ b : Fin B, ∑ m : Fin M, fullFrequencyReusePower B M totalPower b m = totalPower := by
  simp only [fullFrequencyReusePower_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Under positive total power, positive beam count, and positive channel count, full frequency
reuse satisfies the per-beam channel aggregation limit `N` if and only if `M ≤ N`. -/
theorem fullFrequencyReuse_channelCap_iff {B M N : ℕ} {totalPower : ℝ}
    (hP : 0 < totalPower) (hB : 0 < B) (hM : 0 < M) :
    (∀ b : Fin B, (Finset.univ.filter fun m : Fin M ↦
      0 < fullFrequencyReusePower B M totalPower b m).card ≤ N) ↔ M ≤ N := by
  have hpos : 0 < totalPower / ((B : ℝ) * (M : ℝ)) := by positivity
  have hcard : ∀ b : Fin B, (Finset.univ.filter fun m : Fin M ↦
      0 < fullFrequencyReusePower B M totalPower b m).card = M := by
    intro b
    have hfilt : (Finset.univ.filter fun m : Fin M ↦
        0 < fullFrequencyReusePower B M totalPower b m) = Finset.univ := by
      ext m
      simp [fullFrequencyReusePower_apply, hpos]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro h
    exact (hcard ⟨0, hB⟩) ▸ h ⟨0, hB⟩
  · intro hMN b
    rw [hcard b]
    exact hMN

/-- Single-channel baseline power allocation: concentrates each spot beam `b`'s power
`beamPower b` onto a single chosen frequency channel `chosenChan b`. -/
def singleChannelPower {B M : ℕ} (beamPower : Fin B → ℝ) (chosenChan : Fin B → Fin M) :
    Fin B → Fin M → ℝ :=
  fun b m ↦ if m = chosenChan b then beamPower b else 0

/-- Definitional unfolding lemma for `singleChannelPower`. -/
lemma singleChannelPower_def {B M : ℕ} (beamPower : Fin B → ℝ) (chosenChan : Fin B → Fin M) :
    singleChannelPower beamPower chosenChan =
      fun b m ↦ if m = chosenChan b then beamPower b else 0 :=
  rfl

/-- Pointwise evaluation of `singleChannelPower`. -/
@[simp, grind =]
lemma singleChannelPower_apply {B M : ℕ} (beamPower : Fin B → ℝ)
    (chosenChan : Fin B → Fin M) (b : Fin B) (m : Fin M) :
    singleChannelPower beamPower chosenChan b m =
      if m = chosenChan b then beamPower b else 0 :=
  rfl

/-- Single-channel baseline transmit powers are nonnegative whenever per-beam powers are
nonnegative. -/
theorem singleChannelPower_nonneg {B M : ℕ} {beamPower : Fin B → ℝ}
    (hP : ∀ b, 0 ≤ beamPower b) (chosenChan : Fin B → Fin M) (b : Fin B) (m : Fin M) :
    0 ≤ singleChannelPower beamPower chosenChan b m := by
  rw [singleChannelPower_apply]
  split_ifs
  · exact hP b
  · exact le_rfl

/-- Total transmit power of the single-channel baseline equals the sum of per-beam powers. -/
theorem sum_singleChannelPower {B M : ℕ} (beamPower : Fin B → ℝ)
    (chosenChan : Fin B → Fin M) :
    ∑ b : Fin B, ∑ m : Fin M, singleChannelPower beamPower chosenChan b m =
      ∑ b : Fin B, beamPower b := by
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [singleChannelPower_apply]

/-- Single-channel baseline satisfies any per-beam channel aggregation limit `N ≥ 1`. -/
theorem singleChannel_channelCap {B M N : ℕ} (hN : 1 ≤ N) (beamPower : Fin B → ℝ)
    (chosenChan : Fin B → Fin M) :
    ∀ b : Fin B, (Finset.univ.filter fun m : Fin M ↦
      0 < singleChannelPower beamPower chosenChan b m).card ≤ N := by
  intro b
  have hsub : (Finset.univ.filter fun m : Fin M ↦
      0 < singleChannelPower beamPower chosenChan b m) ⊆ {chosenChan b} := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_singleton]
    by_contra hne
    have hzero : singleChannelPower beamPower chosenChan b m = 0 := by
      rw [singleChannelPower_apply, ite_eq_right_iff]
      intro heq
      exact absurd heq hne
    linarith [hm.2]
  exact ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)).trans hN

/-- When spot beams select pairwise distinct frequency channels (`Function.Injective chosenChan`),
the single-channel baseline eliminates intra-satellite co-channel interference completely. -/
theorem singleChannel_intraCci_eq_zero_of_inj {B M : ℕ}
    (beamPower : Fin B → ℝ) {chosenChan : Fin B → Fin M}
    (hinj : Function.Injective chosenChan) (gain : Fin B → Fin M → ℝ) (b : Fin B) :
    intraSatelliteCci
      (fun b' ↦ singleChannelPower beamPower chosenChan b' (chosenChan b))
      (fun b' ↦ gain b' (chosenChan b)) b = 0 := by
  rw [intraSatelliteCci_def]
  refine Finset.sum_eq_zero fun b' hb' ↦ ?_
  have hne : b' ≠ b := Finset.ne_of_mem_erase hb'
  have hchan : chosenChan b ≠ chosenChan b' := fun heq ↦ hne (hinj heq.symm)
  simp [singleChannelPower_apply, hchan]

end ConstellationAndBaselines

/-! ### Analytical Scaling Laws -/

section ScalingLaws

/-- Adding more overlapping neighboring satellites (`S₁ ≤ S₂`) with nonnegative transmit powers
monotonically increases inter-satellite co-channel interference. -/
theorem interSatelliteCci_mono_neighbors {S₁ S₂ B' : ℕ} (hS : S₁ ≤ S₂)
    (nbrPower nbrGain : Fin S₂ → Fin B' → ℝ)
    (hPower : ∀ s' b', 0 ≤ nbrPower s' b') :
    interSatelliteCci (fun s' b' ↦ nbrPower (Fin.castLE hS s') b')
      (fun s' b' ↦ nbrGain (Fin.castLE hS s') b') ≤
      interSatelliteCci nbrPower nbrGain := by
  rw [interSatelliteCci_def, interSatelliteCci_def]
  let f : Fin S₂ → ℝ := fun s' ↦ ∑ b' : Fin B', nbrPower s' b' * (nbrGain s' b') ^ 2
  have hf_nonneg : ∀ s' ∈ (Finset.univ : Finset (Fin S₂)), 0 ≤ f s' := fun s' _ ↦
    Finset.sum_nonneg fun b' _ ↦ mul_nonneg (hPower s' b') (sq_nonneg _)
  have himg :
      (∑ s' : Fin S₁, f (Fin.castLE hS s')) =
        ∑ s' ∈ (Finset.univ : Finset (Fin S₁)).image (Fin.castLE hS), f s' :=
    (Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hS hxy).symm
  change (∑ s' : Fin S₁, f (Fin.castLE hS s')) ≤ ∑ s' : Fin S₂, f s'
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun s' hs' _ ↦ hf_nonneg s' hs'

/-- Increasing the number of overlapping neighboring satellites (`S₁ ≤ S₂`) monotonically
decreases per-beam-channel downlink SINR. -/
theorem downlinkSinr_anti_neighborCount {S₁ S₂ B' : ℕ} (hS : S₁ ≤ S₂)
    {pSignal gainSq noisePower intraCci : ℝ}
    (hSig : 0 ≤ pSignal) (hGain : 0 ≤ gainSq)
    (hNoise : 0 < noisePower) (hIntra : 0 ≤ intraCci)
    (nbrPower nbrGain : Fin S₂ → Fin B' → ℝ)
    (hPower : ∀ s' b', 0 ≤ nbrPower s' b') :
    downlinkSinr pSignal gainSq noisePower intraCci
      (interSatelliteCci nbrPower nbrGain) ≤
    downlinkSinr pSignal gainSq noisePower intraCci
      (interSatelliteCci (fun s' b' ↦ nbrPower (Fin.castLE hS s') b')
        (fun s' b' ↦ nbrGain (Fin.castLE hS s') b')) := by
  have hInter1 : 0 ≤ interSatelliteCci (fun s' b' ↦ nbrPower (Fin.castLE hS s') b')
      (fun s' b' ↦ nbrGain (Fin.castLE hS s') b') :=
    interSatelliteCci_nonneg fun s' b' ↦ hPower (Fin.castLE hS s') b'
  exact downlinkSinr_anti_interference hSig hGain (by linarith) le_rfl
    (interSatelliteCci_mono_neighbors hS nbrPower nbrGain hPower)

/-- Increasing the number of overlapping neighboring satellites (`S₁ ≤ S₂`) monotonically
decreases aggregate downlink data rate. -/
theorem downlinkRate_anti_neighborCount {B M S₁ S₂ B' : ℕ} (hS : S₁ ≤ S₂)
    {beta noisePower : ℝ} (hBeta : 0 ≤ beta) (hNoise : 0 < noisePower)
    (beamAssigned : Fin B → Bool)
    {pSignal gain intraCci : Fin B → Fin M → ℝ}
    (hSig : ∀ b m, 0 ≤ pSignal b m) (hIntra : ∀ b m, 0 ≤ intraCci b m)
    (nbrPower nbrGain : Fin M → Fin S₂ → Fin B' → ℝ)
    (hPower : ∀ m s' b', 0 ≤ nbrPower m s' b') :
    downlinkRate beta beamAssigned (fun b m ↦
      downlinkSinr (pSignal b m) (gain b m ^ 2) noisePower (intraCci b m)
        (interSatelliteCci (nbrPower m) (nbrGain m))) ≤
    downlinkRate beta beamAssigned (fun b m ↦
      downlinkSinr (pSignal b m) (gain b m ^ 2) noisePower (intraCci b m)
        (interSatelliteCci (fun s' b' ↦ nbrPower m (Fin.castLE hS s') b')
          (fun s' b' ↦ nbrGain m (Fin.castLE hS s') b'))) := by
  refine downlinkRate_mono_sinr hBeta ?_ ?_
  · intro b m
    exact downlinkSinr_nonneg (hSig b m) (sq_nonneg _) hNoise.le (hIntra b m)
      (interSatelliteCci_nonneg fun s' b' ↦ hPower m s' b')
  · intro b m
    exact downlinkSinr_anti_neighborCount hS (hSig b m) (sq_nonneg _) hNoise (hIntra b m)
      (nbrPower m) (nbrGain m) (hPower m)

/-- When a protected user terminal `r` occupies channel `m` in slot `t`, the EPFD constraint
caps the transmit power on any beam `b` and channel `m`, bounding the resulting channel rate from
above. -/
theorem downlinkRate_le_of_epfd_cap {T U B M R : ℕ}
    {protActive : Fin T → Fin R → Fin M → Bool}
    {gTxProt : Fin T → Fin R → Fin B → ℝ}
    {distProt gRxProt gRxMax : Fin R → ℝ} {kappa : ℝ}
    {sched : DownlinkSchedule T U B M}
    (hEpfd : EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched)
    (hNonneg : PowerNonnegConstraint sched)
    {t : Fin T} {r : Fin R} {b : Fin B} {m : Fin M}
    (hActive : protActive t r m = true)
    (hTxNonneg : ∀ b', 0 ≤ gTxProt t r b') (hTxPos : 0 < gTxProt t r b)
    (hDist : 0 < distProt r) (hRx : 0 < gRxProt r) (hRxMax : 0 < gRxMax r)
    {beta gain noisePower intraCci interCci : ℝ}
    (hBeta : 0 ≤ beta) (hNoise : 0 < noisePower)
    (hIntra : 0 ≤ intraCci) (hInter : 0 ≤ interCci) :
    beta * Real.logb 2
      (1 + downlinkSinr (sched.power t b m) (gain ^ 2) noisePower intraCci interCci) ≤
    beta * Real.logb 2
      (1 + downlinkSinr
        (kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r))
        (gain ^ 2) noisePower intraCci interCci) := by
  have hcap : sched.power t b m ≤
      kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r) :=
    power_le_of_totalSatelliteEpfd_le (hEpfd t r) (hNonneg t) hTxNonneg hRx hRxMax hDist
      hActive hTxPos
  have hsinr0 :
      0 ≤ downlinkSinr (sched.power t b m) (gain ^ 2) noisePower intraCci interCci :=
    downlinkSinr_nonneg (hNonneg t b m) (sq_nonneg _) hNoise.le hIntra hInter
  have hsinr_le :
      downlinkSinr (sched.power t b m) (gain ^ 2) noisePower intraCci interCci ≤
      downlinkSinr
        (kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r))
        (gain ^ 2) noisePower intraCci interCci :=
    downlinkSinr_mono_signal hcap (sq_nonneg _) hNoise.le hIntra hInter
  refine mul_le_mul_of_nonneg_left ?_ hBeta
  exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)

/-- When a protected user terminal `r` occupies all `M` frequency channels in slot `t`, the EPFD
constraint caps every beam's transmit power and bounds `scheduleSlotRate` from above. -/
theorem scheduleSlotRate_le_of_epfd_cap {T U B M R : ℕ}
    {protActive : Fin T → Fin R → Fin M → Bool}
    {gTxProt : Fin T → Fin R → Fin B → ℝ}
    {distProt gRxProt gRxMax : Fin R → ℝ} {kappa : ℝ}
    {sched : DownlinkSchedule T U B M}
    (hEpfd : EpfdConstraint protActive gTxProt distProt gRxProt gRxMax kappa sched)
    (hNonneg : PowerNonnegConstraint sched)
    {t : Fin T} {r : Fin R}
    (hActive : ∀ m : Fin M, protActive t r m = true)
    (hTxPos : ∀ b : Fin B, 0 < gTxProt t r b)
    (hDist : 0 < distProt r) (hRx : 0 < gRxProt r) (hRxMax : 0 < gRxMax r)
    {beta noisePower : ℝ} (hBeta : 0 ≤ beta) (hNoise : 0 < noisePower)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    {interCci : Fin T → Fin U → Fin M → ℝ}
    (hInter : ∀ t' u' m', 0 ≤ interCci t' u' m') (u : Fin U) :
    scheduleSlotRate beta noisePower gain interCci sched t u ≤
      downlinkRate beta (sched.beamUt t u) fun b m ↦
        downlinkSinr
          (kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r))
          (gain t u b m ^ 2) noisePower 0 (interCci t u m) := by
  rw [scheduleSlotRate_def]
  refine downlinkRate_mono_sinr hBeta ?_ ?_
  · intro b m
    exact downlinkSinr_nonneg (hNonneg t b m) (sq_nonneg _) hNoise.le
      (intraSatelliteCci_nonneg (fun b' ↦ hNonneg t b' m) b) (hInter t u m)
  · intro b m
    have hcap : sched.power t b m ≤
        kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r) :=
      power_le_of_totalSatelliteEpfd_le (hEpfd t r) (hNonneg t)
        (fun b' ↦ (hTxPos b').le) hRx hRxMax hDist (hActive m) (hTxPos b)
    have hIntra : 0 ≤ intraSatelliteCci (fun b' ↦ sched.power t b' m)
        (fun b' ↦ gain t u b' m) b :=
      intraSatelliteCci_nonneg (fun b' ↦ hNonneg t b' m) b
    have h1 := downlinkSinr_mono_signal hcap (sq_nonneg (gain t u b m))
      hNoise.le hIntra (hInter t u m)
    have h2 : downlinkSinr
        (kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r))
        (gain t u b m ^ 2) noisePower
        (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b)
        (interCci t u m) ≤
      downlinkSinr
        (kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) / (gTxProt t r b * gRxProt r))
        (gain t u b m ^ 2) noisePower 0 (interCci t u m) := by
      have hcapNonneg : 0 ≤ kappa * (4 * Real.pi * distProt r ^ 2 * gRxMax r) /
          (gTxProt t r b * gRxProt r) :=
        (hNonneg t b m).trans hcap
      exact downlinkSinr_anti_interference hcapNonneg (sq_nonneg _)
        (by linarith [hInter t u m]) hIntra le_rfl
    exact h1.trans h2

/-- Increasing signal powers on assigned beams monotonically increases the downlink Shannon data
rate when interference terms are held fixed. -/
theorem downlinkRate_mono_signalPower {B M : ℕ} {beta noisePower : ℝ}
    {beamAssigned : Fin B → Bool}
    {p₁ p₂ gain intraCci interCci : Fin B → Fin M → ℝ}
    (hBeta : 0 ≤ beta) (hNoise : 0 ≤ noisePower)
    (hp₁ : ∀ b m, 0 ≤ p₁ b m) (hle : ∀ b m, p₁ b m ≤ p₂ b m)
    (hIntra : ∀ b m, 0 ≤ intraCci b m) (hInter : ∀ b m, 0 ≤ interCci b m) :
    downlinkRate beta beamAssigned
      (fun b m ↦ downlinkSinr (p₁ b m) (gain b m ^ 2) noisePower
        (intraCci b m) (interCci b m)) ≤
    downlinkRate beta beamAssigned
      (fun b m ↦ downlinkSinr (p₂ b m) (gain b m ^ 2) noisePower
        (intraCci b m) (interCci b m)) := by
  refine downlinkRate_mono_sinr hBeta ?_ ?_
  · intro b m
    exact downlinkSinr_nonneg (hp₁ b m) (sq_nonneg _) hNoise (hIntra b m) (hInter b m)
  · intro b m
    exact downlinkSinr_mono_signal (hle b m) (sq_nonneg _) hNoise (hIntra b m) (hInter b m)

/-- Increasing transmit power on a single serving beam `b₀` while holding all other beams'
powers fixed monotonically increases `scheduleSlotRate` for any user terminal served exclusively by
`b₀`. -/
theorem scheduleSlotRate_mono_beamPower {T U B M : ℕ} {beta noisePower : ℝ}
    (hBeta : 0 ≤ beta) (hNoise : 0 ≤ noisePower)
    (gain : Fin T → Fin U → Fin B → Fin M → ℝ)
    {interCci : Fin T → Fin U → Fin M → ℝ}
    (hInter : ∀ t u m, 0 ≤ interCci t u m)
    {sched₁ sched₂ : DownlinkSchedule T U B M}
    (hPower₁ : PowerNonnegConstraint sched₁)
    (hBeamEq : sched₂.beamUt = sched₁.beamUt)
    {t : Fin T} {u : Fin U} {b₀ : Fin B}
    (hExcl : ∀ b : Fin B, sched₁.beamUt t u b = decide (b = b₀))
    (hInc : ∀ m : Fin M, sched₁.power t b₀ m ≤ sched₂.power t b₀ m)
    (hOther : ∀ b : Fin B, b ≠ b₀ → ∀ m : Fin M, sched₂.power t b m = sched₁.power t b m) :
    scheduleSlotRate beta noisePower gain interCci sched₁ t u ≤
      scheduleSlotRate beta noisePower gain interCci sched₂ t u := by
  rw [scheduleSlotRate_def, scheduleSlotRate_def, hBeamEq, downlinkRate_def, downlinkRate_def]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb : b = b₀
  · subst hb
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hintraEq :
        intraSatelliteCci (fun b' ↦ sched₂.power t b' m) (fun b' ↦ gain t u b' m) b =
          intraSatelliteCci (fun b' ↦ sched₁.power t b' m) (fun b' ↦ gain t u b' m) b := by
      rw [intraSatelliteCci_def, intraSatelliteCci_def]
      refine Finset.sum_congr rfl fun b' hb' ↦ ?_
      rw [hOther b' (Finset.ne_of_mem_erase hb') m]
    have hsinr0 : 0 ≤ downlinkSinr (sched₁.power t b m) (gain t u b m ^ 2) noisePower
        (intraSatelliteCci (fun b' ↦ sched₁.power t b' m) (fun b' ↦ gain t u b' m) b)
        (interCci t u m) :=
      downlinkSinr_nonneg (hPower₁ t b m) (sq_nonneg _) hNoise
        (intraSatelliteCci_nonneg (fun b' ↦ hPower₁ t b' m) b) (hInter t u m)
    have hsinrLe :
        downlinkSinr (sched₁.power t b m) (gain t u b m ^ 2) noisePower
          (intraSatelliteCci (fun b' ↦ sched₁.power t b' m) (fun b' ↦ gain t u b' m) b)
          (interCci t u m) ≤
        downlinkSinr (sched₂.power t b m) (gain t u b m ^ 2) noisePower
          (intraSatelliteCci (fun b' ↦ sched₂.power t b' m) (fun b' ↦ gain t u b' m) b)
          (interCci t u m) := by
      rw [hintraEq]
      exact downlinkSinr_mono_signal (hInc m) (sq_nonneg _) hNoise
        (intraSatelliteCci_nonneg (fun b' ↦ hPower₁ t b' m) b) (hInter t u m)
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ hBeta
      exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
    · exact le_rfl
  · have hfalse : sched₁.beamUt t u b = false := by
      rw [hExcl b, decide_eq_false_iff_not]
      exact hb
    simp [hfalse]

private lemma queueTrajectory_const_rate_eq {q0 R slotLen : ℝ}
    (hq0 : 0 ≤ q0) (hR : 0 ≤ R) (hΔ : 0 ≤ slotLen) (t : ℕ) :
    queueTrajectory q0 (fun _ ↦ R) slotLen t = max 0 (q0 - (t : ℝ) * (R * slotLen)) := by
  induction t with
  | zero =>
    simp [max_eq_right hq0]
  | succ t ih =>
    rw [queueTrajectory_succ, ih, remainingQueue_eq_max_sub]
    rcases le_total (q0 - (t : ℝ) * (R * slotLen)) 0 with hle | hge
    · rw [max_eq_left hle]
      have hRS : 0 ≤ R * slotLen := mul_nonneg hR hΔ
      have h1 : 0 - R * slotLen ≤ 0 := by linarith
      have h2 : q0 - ((t + 1 : ℕ) : ℝ) * (R * slotLen) ≤ 0 := by
        push_cast
        linarith
      rw [max_eq_left h1, max_eq_left h2]
    · rw [max_eq_right hge]
      have hsub : q0 - (t : ℝ) * (R * slotLen) - R * slotLen =
          q0 - ((t + 1 : ℕ) : ℝ) * (R * slotLen) := by
        push_cast
        ring
      rw [hsub]

/-- Under constant positive service rate `R > 0` and slot duration `slotLen > 0`, the queue
trajectory starting from `q0 ≥ 0` vanishes at slot `t` if and only if `q0 ≤ t * (R * slotLen)`. -/
theorem queueTrajectory_const_rate_eq_zero_iff {q0 R slotLen : ℝ}
    (hq0 : 0 ≤ q0) (hR : 0 ≤ R) (hΔ : 0 ≤ slotLen) (t : ℕ) :
    queueTrajectory q0 (fun _ ↦ R) slotLen t = 0 ↔ q0 ≤ (t : ℝ) * (R * slotLen) := by
  rw [queueTrajectory_const_rate_eq hq0 hR hΔ t, max_eq_left_iff, sub_nonpos]

/-- For `U` ground user terminals each starting at slot `0` with initial queue backlog `q0 > 0`
and served at constant positive rate `R > 0` over slots of length `slotLen > 0`, there exist
finite depletion witnesses under which `totalBufferLatency` equals `U * completionSlot`, with
strictly positive completion slot. -/
theorem uniformRate_totalLatency_eq (U : ℕ) {q0 R slotLen : ℝ}
    (hq0 : 0 < q0) (hR : 0 < R) (hΔ : 0 < slotLen) :
    ∃ (h0 : ∃ t, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0)
      (hU : ∀ _u : Fin U, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0),
      totalBufferLatency (fun _ : Fin U ↦ 0)
        (fun _ : Fin U ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) hU =
        U * completionSlot (queueTrajectory q0 (fun _ ↦ R) slotLen) h0 ∧
      0 < completionSlot (queueTrajectory q0 (fun _ ↦ R) slotLen) h0 := by
  have h0 : ∃ t, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0 :=
    exists_queueTrajectory_eq_zero_of_pos_rate hq0.le hR (fun _ ↦ le_rfl) hΔ
  have hU : ∀ _u : Fin U, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0 :=
    fun _ ↦ ⟨completionSlot _ h0, Nat.zero_le _, completionSlot_spec _ h0⟩
  refine ⟨h0, hU, ?_, ?_⟩
  · rw [totalBufferLatency_apply,
      Finset.sum_congr rfl fun u _ ↦ bufferLatency_eq_completionSlot _ (hU u) h0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · refine Nat.pos_of_ne_zero fun hzero ↦ ?_
    have hspec := completionSlot_spec (queueTrajectory q0 (fun _ ↦ R) slotLen) h0
    rw [hzero, queueTrajectory_zero] at hspec
    linarith

/-- Under uniform positive service rate `R > 0` and initial backlog `q0 > 0`, total buffer
latency is additive and monotone in the number of served user terminals `U`. -/
theorem uniformRate_totalLatency_mono_users {U₁ U₂ : ℕ} (hUle : U₁ ≤ U₂)
    {q0 R slotLen : ℝ} (hq0 : 0 < q0) (hR : 0 < R) (hΔ : 0 < slotLen) :
    ∃ (h1 : ∀ _u : Fin U₁, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0)
      (h2 : ∀ _u : Fin U₂, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0),
      totalBufferLatency (fun _ : Fin U₁ ↦ 0)
        (fun _ : Fin U₁ ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h1 ≤
      totalBufferLatency (fun _ : Fin U₂ ↦ 0)
        (fun _ : Fin U₂ ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h2 := by
  obtain ⟨h0, h1, heq1, _⟩ := uniformRate_totalLatency_eq U₁ hq0 hR hΔ
  have h2 : ∀ _u : Fin U₂, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0 :=
    fun _ ↦ ⟨completionSlot _ h0, Nat.zero_le _, completionSlot_spec _ h0⟩
  refine ⟨h1, h2, ?_⟩
  have heq2 : totalBufferLatency (fun _ : Fin U₂ ↦ 0)
      (fun _ : Fin U₂ ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h2 =
      U₂ * completionSlot (queueTrajectory q0 (fun _ ↦ R) slotLen) h0 := by
    rw [totalBufferLatency_apply,
      Finset.sum_congr rfl fun u _ ↦ bufferLatency_eq_completionSlot _ (h2 u) h0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [heq1, heq2]
  exact Nat.mul_le_mul_right _ hUle

/-- Under uniform positive service rate `R > 0` and initial backlog `q0 > 0`, total buffer
latency is strictly additive (linear) in the number of served user terminals `U₁ + U₂`. -/
theorem uniformRate_totalLatency_add_users (U₁ U₂ : ℕ)
    {q0 R slotLen : ℝ} (hq0 : 0 < q0) (hR : 0 < R) (hΔ : 0 < slotLen) :
    ∃ (h1 : ∀ _u : Fin U₁, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0)
      (h2 : ∀ _u : Fin U₂, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0)
      (h12 : ∀ _u : Fin (U₁ + U₂), ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0),
      totalBufferLatency (fun _ : Fin (U₁ + U₂) ↦ 0)
        (fun _ : Fin (U₁ + U₂) ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h12 =
      totalBufferLatency (fun _ : Fin U₁ ↦ 0)
        (fun _ : Fin U₁ ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h1 +
      totalBufferLatency (fun _ : Fin U₂ ↦ 0)
        (fun _ : Fin U₂ ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h2 := by
  obtain ⟨h0, h1, heq1, _⟩ := uniformRate_totalLatency_eq U₁ hq0 hR hΔ
  have h2 : ∀ _u : Fin U₂, ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0 :=
    fun _ ↦ ⟨completionSlot _ h0, Nat.zero_le _, completionSlot_spec _ h0⟩
  have h12 : ∀ _u : Fin (U₁ + U₂), ∃ t ≥ 0, queueTrajectory q0 (fun _ ↦ R) slotLen t = 0 :=
    fun _ ↦ ⟨completionSlot _ h0, Nat.zero_le _, completionSlot_spec _ h0⟩
  refine ⟨h1, h2, h12, ?_⟩
  have heq2 : totalBufferLatency (fun _ : Fin U₂ ↦ 0)
      (fun _ : Fin U₂ ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h2 =
      U₂ * completionSlot (queueTrajectory q0 (fun _ ↦ R) slotLen) h0 := by
    rw [totalBufferLatency_apply,
      Finset.sum_congr rfl fun u _ ↦ bufferLatency_eq_completionSlot _ (h2 u) h0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have heq12 : totalBufferLatency (fun _ : Fin (U₁ + U₂) ↦ 0)
      (fun _ : Fin (U₁ + U₂) ↦ queueTrajectory q0 (fun _ ↦ R) slotLen) h12 =
      (U₁ + U₂) * completionSlot (queueTrajectory q0 (fun _ ↦ R) slotLen) h0 := by
    rw [totalBufferLatency_apply,
      Finset.sum_congr rfl fun u _ ↦ bufferLatency_eq_completionSlot _ (h12 u) h0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [heq12, heq1, heq2, Nat.add_mul]

/-- Under uniform positive service rate `R > 0`, total buffer latency across `U` user terminals
is monotone in the initial queue backlog `q0`. -/
theorem uniformRate_totalLatency_mono_init (U : ℕ) {q0₁ q0₂ R slotLen : ℝ}
    (hq0₁ : 0 < q0₁) (hqle : q0₁ ≤ q0₂) (hR : 0 < R) (hΔ : 0 < slotLen) :
    ∃ (h1 : ∀ _u : Fin U, ∃ t ≥ 0, queueTrajectory q0₁ (fun _ ↦ R) slotLen t = 0)
      (h2 : ∀ _u : Fin U, ∃ t ≥ 0, queueTrajectory q0₂ (fun _ ↦ R) slotLen t = 0),
      totalBufferLatency (fun _ : Fin U ↦ 0)
        (fun _ : Fin U ↦ queueTrajectory q0₁ (fun _ ↦ R) slotLen) h1 ≤
      totalBufferLatency (fun _ : Fin U ↦ 0)
        (fun _ : Fin U ↦ queueTrajectory q0₂ (fun _ ↦ R) slotLen) h2 := by
  obtain ⟨_, h1, _⟩ := uniformRate_totalLatency_eq U hq0₁ hR hΔ
  obtain ⟨_, h2, _⟩ := uniformRate_totalLatency_eq U (lt_of_lt_of_le hq0₁ hqle) hR hΔ
  exact ⟨h1, h2, totalBufferLatency_mono_init (fun _ ↦ 0) (fun _ ↦ hq0₁.le) (fun _ ↦ hqle)
    (fun _ _ ↦ R) slotLen h1 h2⟩

end ScalingLaws

/-! ### 3D ECI Feasibility and Latency Witness -/

section Witness

private lemma offAxisAngle_gt_pi_div_six_of_sq (b s u : EuclideanSpace ℝ (Fin 3))
    (hb : b ≠ 0) (hu : u - s ≠ 0)
    (hsq : 4 * ⟪b, u - s⟫_ℝ ^ 2 < 3 * (‖b‖ ^ 2 * ‖u - s‖ ^ 2)) :
    Real.pi / 6 < offAxisAngle b s u := by
  rw [offAxisAngle_def]
  let x : ℝ := ⟪b, u - s⟫_ℝ / (‖b‖ * ‖u - s‖)
  have hbNorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have huNorm : 0 < ‖u - s‖ := norm_pos_iff.mpr hu
  have hdenPos : 0 < ‖b‖ ^ 2 * ‖u - s‖ ^ 2 := mul_pos (sq_pos_of_pos hbNorm) (sq_pos_of_pos huNorm)
  have hxSq : x ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
    have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsqrt]
    have hxEq : x ^ 2 = ⟪b, u - s⟫_ℝ ^ 2 / (‖b‖ ^ 2 * ‖u - s‖ ^ 2) := by
      simp only [x]
      ring
    rw [hxEq, div_lt_div_iff₀ hdenPos (by norm_num)]
    linarith
  have hxLt : x < Real.sqrt 3 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hxSq
  have hxMem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_inner_div_norm_le_one b s u)
  have hcosEq : Real.sqrt 3 / 2 = Real.cos (Real.pi / 6) := Real.cos_pi_div_six.symm
  rw [hcosEq] at hxLt
  have hanti := Real.strictAntiOn_arccos hxMem (Real.cos_mem_Icc _) hxLt
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hanti

private lemma offAxisAngle_gt_pi_div_three_of_sq (b s u : EuclideanSpace ℝ (Fin 3))
    (hb : b ≠ 0) (hu : u - s ≠ 0)
    (hsq : 4 * ⟪b, u - s⟫_ℝ ^ 2 < ‖b‖ ^ 2 * ‖u - s‖ ^ 2) :
    Real.pi / 3 < offAxisAngle b s u := by
  rw [offAxisAngle_def]
  let x : ℝ := ⟪b, u - s⟫_ℝ / (‖b‖ * ‖u - s‖)
  have hbNorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have huNorm : 0 < ‖u - s‖ := norm_pos_iff.mpr hu
  have hdenPos : 0 < ‖b‖ ^ 2 * ‖u - s‖ ^ 2 := mul_pos (sq_pos_of_pos hbNorm) (sq_pos_of_pos huNorm)
  have hxSq : x ^ 2 < 1 / 4 := by
    have hxEq : x ^ 2 = ⟪b, u - s⟫_ℝ ^ 2 / (‖b‖ ^ 2 * ‖u - s‖ ^ 2) := by
      simp only [x]
      ring
    rw [hxEq, div_lt_div_iff₀ hdenPos (by norm_num)]
    linarith
  have hxLt : x < 1 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by norm_num; linarith)
  have hxMem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_inner_div_norm_le_one b s u)
  have hcosEq : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  rw [hcosEq] at hxLt
  have hanti := Real.strictAntiOn_arccos hxMem (Real.cos_mem_Icc _) hxLt
  rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hanti

/-- Concrete 3D Earth-Centered Inertial (ECI) non-vacuity witness constructing explicit
coordinates for one LEO satellite, two ground user terminals, and one protected radio-astronomy
terminal on a spherical Earth, computing `offAxisAngle`, `txGainDb`, `rxGainDb`,
`freeSpacePathLoss`, `channelGain`, `downlinkSinr`, `downlinkRate`, `totalSatelliteEpfd`,
`queueTrajectory`, and `totalBufferLatency`, and proving `IsFeasibleSchedule`,
`exists_min_beamUt_schedule`, strictly positive downlink rates, and exact two-slot buffer
completion. -/
theorem exists_feasible_3d_schedule_witness :
    ∃ (satPos : EuclideanSpace ℝ (Fin 3))
      (utPos : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (protPos : EuclideanSpace ℝ (Fin 3))
      (beamDir : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (sched : DownlinkSchedule 2 2 2 2),
      let cfg := paperConstellationConfig
      let phiHalf := cfg.txHalfBeamwidthDeg * Real.pi / 180
      let phiMax := cfg.txMaxAngleDeg * Real.pi / 180
      let psiEdge := cfg.rxEdgeAngleDeg * Real.pi / 180
      let psiMax := cfg.rxMaxAngleDeg * Real.pi / 180
      let gain : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ u b _ ↦
        channelGain
          (dbiToLinear (txGainDb cfg.txMaxGainDbi phiHalf phiMax cfg.txFarSidelobeDbi
            (offAxisAngle (beamDir b) satPos (utPos u))))
          (dbiToLinear (rxGainDb cfg.rxMaxGainDbi psiEdge psiMax cfg.rxFarSidelobeDbi 0))
          1
          (freeSpacePathLoss ‖utPos u - satPos‖ cfg.carrierFreqHz 3e8)
      let gTxProt : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ b ↦
        dbiToLinear (txGainDb cfg.txMaxGainDbi phiHalf phiMax cfg.txFarSidelobeDbi
          (offAxisAngle (beamDir b) satPos protPos))
      let gRxProt : Fin 1 → ℝ := fun _ ↦
        dbiToLinear (rxGainDb cfg.rxMaxGainDbi psiEdge psiMax cfg.rxFarSidelobeDbi
          (offAxisAngle protPos protPos satPos))
      let gRxMax : Fin 1 → ℝ := fun _ ↦ dbiToLinear cfg.rxMaxGainDbi
      let protActive : Fin 2 → Fin 1 → Fin 2 → Bool := fun _ _ m ↦ decide (m = 0)
      let kappa := dbiToLinear cfg.epfdThresholdDbw
      IsFeasibleSchedule (fun _ ↦ 1) protActive gTxProt
        (fun _ ↦ ‖protPos - satPos‖) gRxProt gRxMax kappa 1 sched ∧
      (∀ t r, totalSatelliteEpfd (protActive t r) (sched.power t) (gTxProt t r)
        ‖protPos - satPos‖ (gRxProt r) (gRxMax r) ≤ kappa) ∧
      (∀ t u b m, 0 ≤ downlinkSinr (sched.power t b m) (gain t u b m ^ 2) 1e-12
        (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b) 0) ∧
      (∀ t u, 0 < downlinkRate cfg.channelBandwidthHz (sched.beamUt t u) fun b m ↦
        downlinkSinr (sched.power t b m) (gain t u b m ^ 2) 1e-12
          (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b) 0) ∧
      (let rate := scheduleSlotRate cfg.channelBandwidthHz 1e-12 gain (fun _ _ _ ↦ 0) sched
       let q0 : Fin 2 → ℝ := fun u ↦ (3 / 2) * rate 0 u
       let q := scheduleQueue q0 cfg.channelBandwidthHz 1e-12 gain (fun _ _ _ ↦ 0) sched 1
       ∃ h : ∀ u : Fin 2, ∃ t ≥ 0, q u t = 0,
         (∀ u : Fin 2, queueTrajectory (q0 u) (fun n ↦ if hn : n < 2 then rate ⟨n, hn⟩ u else 0)
           1 2 = 0) ∧
         (∀ (u : Fin 2) (hu2 : q u 2 = 0), completionSlot (q u) ⟨2, hu2⟩ = 2) ∧
         scheduleTotalLatency (fun _ ↦ 0) q0 cfg.channelBandwidthHz 1e-12
           gain (fun _ _ _ ↦ 0) sched 1 h = 4 ∧
         ∃ cOpt : Fin 2 → Fin 2 → Fin 2 → Bool,
           IsFeasibleSchedule (fun _ ↦ 1) protActive gTxProt
             (fun _ ↦ ‖protPos - satPos‖) gRxProt gRxMax kappa 1 ⟨cOpt, sched.power⟩ ∧
           ∃ hOpt, ∀ c : Fin 2 → Fin 2 → Fin 2 → Bool,
             (∀ t : Fin 2, IsSingleUtPerBeam (c t)) →
             ∀ hSched,
               scheduleTotalLatency (fun _ ↦ 0) q0 cfg.channelBandwidthHz 1e-12
                 gain (fun _ _ _ ↦ 0) ⟨cOpt, sched.power⟩ 1 hOpt ≤
               scheduleTotalLatency (fun _ ↦ 0) q0 cfg.channelBandwidthHz 1e-12
                 gain (fun _ _ _ ↦ 0) ⟨c, sched.power⟩ 1 hSched) := by
  let satPos : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 6920940]
  let utPos : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun u ↦
    if u = 0 then !₂[0, 0, 6370940] else !₂[845700, 0, 6314560]
  let protPos : EuclideanSpace ℝ (Fin 3) := !₂[0, 845700, 6314560]
  let beamDir : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun b ↦ utPos b - satPos
  let sched : DownlinkSchedule 2 2 2 2 :=
    { beamUt := fun _ u b ↦ decide (u = b)
      power := fun _ b m ↦ if b = m then 1 / 2 else 0 }
  refine ⟨satPos, utPos, protPos, beamDir, sched, ?_⟩
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb0Ne : beamDir 0 ≠ 0 := by
    intro h
    have h2 : (beamDir 0) 2 = 0 := by rw [h]; rfl
    simp [beamDir, utPos, satPos] at h2
    norm_num at h2
  have hb1Ne : beamDir 1 ≠ 0 := by
    intro h
    have h0 : (beamDir 1) 0 = 0 := by rw [h]; rfl
    simp [beamDir, utPos, satPos] at h0
  have hprotDiffNe : protPos - satPos ≠ 0 := by
    intro h
    have h1 : (protPos - satPos) 1 = 0 := by rw [h]; rfl
    simp [protPos, satPos] at h1
  have hprotNe : protPos ≠ 0 := by
    intro h
    have h1 : protPos 1 = 0 := by rw [h]; rfl
    simp [protPos] at h1
  have hsatDiffNe : satPos - protPos ≠ 0 := by
    intro h
    have h1 : (satPos - protPos) 1 = 0 := by rw [h]; rfl
    simp [protPos, satPos] at h1
  have hangProt0 : Real.pi / 6 < offAxisAngle (beamDir 0) satPos protPos := by
    apply offAxisAngle_gt_pi_div_six_of_sq (beamDir 0) satPos protPos hb0Ne hprotDiffNe
    · simp only [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, beamDir,
        utPos, protPos, satPos, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hangProt1 : Real.pi / 6 < offAxisAngle (beamDir 1) satPos protPos := by
    apply offAxisAngle_gt_pi_div_six_of_sq (beamDir 1) satPos protPos hb1Ne hprotDiffNe
    · simp only [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, beamDir,
        utPos, protPos, satPos, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hangRxProt : Real.pi / 3 < offAxisAngle protPos protPos satPos := by
    apply offAxisAngle_gt_pi_div_three_of_sq protPos protPos satPos hprotNe hsatDiffNe
    · simp only [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, protPos,
        satPos, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
  have hgTxProtEq : ∀ b : Fin 2,
      txGainDb paperConstellationConfig.txMaxGainDbi
        (paperConstellationConfig.txHalfBeamwidthDeg * Real.pi / 180)
        (paperConstellationConfig.txMaxAngleDeg * Real.pi / 180)
        paperConstellationConfig.txFarSidelobeDbi
        (offAxisAngle (beamDir b) satPos protPos) = 5 := by
    intro b
    have hlt : Real.pi / 6 < offAxisAngle (beamDir b) satPos protPos := by
      fin_cases b
      · exact hangProt0
      · exact hangProt1
    apply txGainDb_far
    · simp only [paperConstellationConfig]; linarith
    · simp only [paperConstellationConfig]; linarith
    · simp only [paperConstellationConfig]; linarith
  have hgRxProtEq :
      rxGainDb paperConstellationConfig.rxMaxGainDbi
        (paperConstellationConfig.rxEdgeAngleDeg * Real.pi / 180)
        (paperConstellationConfig.rxMaxAngleDeg * Real.pi / 180)
        paperConstellationConfig.rxFarSidelobeDbi
        (offAxisAngle protPos protPos satPos) = -5 := by
    apply rxGainDb_far
    · simp only [paperConstellationConfig]; linarith
    · simp only [paperConstellationConfig]; linarith
  have hEpfd : ∀ t : Fin 2, ∀ r : Fin 1,
      totalSatelliteEpfd (fun m : Fin 2 ↦ decide (m = 0)) (sched.power t)
        (fun b ↦ dbiToLinear (txGainDb paperConstellationConfig.txMaxGainDbi
          (paperConstellationConfig.txHalfBeamwidthDeg * Real.pi / 180)
          (paperConstellationConfig.txMaxAngleDeg * Real.pi / 180)
          paperConstellationConfig.txFarSidelobeDbi
          (offAxisAngle (beamDir b) satPos protPos)))
        ‖protPos - satPos‖
        (dbiToLinear (rxGainDb paperConstellationConfig.rxMaxGainDbi
          (paperConstellationConfig.rxEdgeAngleDeg * Real.pi / 180)
          (paperConstellationConfig.rxMaxAngleDeg * Real.pi / 180)
          paperConstellationConfig.rxFarSidelobeDbi
          (offAxisAngle protPos protPos satPos)))
        (dbiToLinear paperConstellationConfig.rxMaxGainDbi) ≤
        dbiToLinear paperConstellationConfig.epfdThresholdDbw := by
    intro t r
    rw [totalSatelliteEpfd_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hgTxProtEq 0, hgTxProtEq 1, hgRxProtEq]
    have hp00 : sched.power t 0 0 = 1 / 2 := rfl
    have hp01 : sched.power t 0 1 = 0 := rfl
    have hp10 : sched.power t 1 0 = 0 := rfl
    have hp11 : sched.power t 1 1 = 1 / 2 := rfl
    have ha0 : decide ((0 : Fin 2) = 0) = true := rfl
    have ha1 : decide ((1 : Fin 2) = 0) = false := rfl
    rw [hp00, hp01, hp10, hp11, ha0, ha1]
    simp only [beamChannelEpfd_apply, ↓reduceIte, Bool.false_eq_true, add_zero,
      dbiToLinear_apply, paperConstellationConfig]
    have hTxLe : (10 : ℝ) ^ ((5 : ℝ) / 10) ≤ 10 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (10 : ℝ)) (by norm_num) (by norm_num :
        (5 : ℝ) / 10 ≤ 1)
      simpa using h
    have hRxRatio : (10 : ℝ) ^ ((-5 : ℝ) / 10) / (10 : ℝ) ^ ((35 : ℝ) / 10) =
        1 / 10000 := by
      rw [← Real.rpow_sub (by norm_num)]
      have hexp : (-5 : ℝ) / 10 - (35 : ℝ) / 10 = (-(4 : ℕ) : ℤ) := by norm_num
      rw [hexp, Real.rpow_intCast, zpow_neg, zpow_natCast]
      norm_num
    have hDistSq : (1000000000000 : ℝ) ≤ ‖protPos - satPos‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [protPos, satPos, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hDenLe : (12000000000000 : ℝ) ≤ 4 * Real.pi * ‖protPos - satPos‖ ^ 2 := by
      have h1 : (12 : ℝ) ≤ 4 * Real.pi := by linarith
      nlinarith
    have hDenPos : (0 : ℝ) < 4 * Real.pi * ‖protPos - satPos‖ ^ 2 := by positivity
    have hFracLe : (10 : ℝ) ^ ((5 : ℝ) / 10) / (4 * Real.pi * ‖protPos - satPos‖ ^ 2) ≤
        10 / 12000000000000 :=
      div_le_div₀ (by positivity) hTxLe (by norm_num) hDenLe
    have hKappa : (10 : ℝ) ^ ((-160 : ℝ) / 10) = 1 / 10000000000000000 := by
      have hexp : (-160 : ℝ) / 10 = (-(16 : ℕ) : ℤ) := by norm_num
      rw [hexp, Real.rpow_intCast, zpow_neg, zpow_natCast]
      norm_num
    rw [hRxRatio, hKappa]
    linarith
  have hNonneg : PowerNonnegConstraint sched := by
    intro t b m
    dsimp only [sched]
    split_ifs <;> norm_num
  have hFeas : IsFeasibleSchedule (R := 1) (fun _ ↦ 1) (fun _ _ m ↦ decide (m = 0))
      (fun _ _ b ↦ dbiToLinear (txGainDb paperConstellationConfig.txMaxGainDbi
        (paperConstellationConfig.txHalfBeamwidthDeg * Real.pi / 180)
        (paperConstellationConfig.txMaxAngleDeg * Real.pi / 180)
        paperConstellationConfig.txFarSidelobeDbi
        (offAxisAngle (beamDir b) satPos protPos)))
      (fun _ ↦ ‖protPos - satPos‖)
      (fun _ ↦ dbiToLinear (rxGainDb paperConstellationConfig.rxMaxGainDbi
        (paperConstellationConfig.rxEdgeAngleDeg * Real.pi / 180)
        (paperConstellationConfig.rxMaxAngleDeg * Real.pi / 180)
        paperConstellationConfig.rxFarSidelobeDbi
        (offAxisAngle protPos protPos satPos)))
      (fun _ ↦ dbiToLinear paperConstellationConfig.rxMaxGainDbi)
      (dbiToLinear paperConstellationConfig.epfdThresholdDbw) 1 sched := by
    refine ⟨?_, hNonneg, hEpfd, ?_, ?_⟩
    · intro t
      simp [sched]
    · intro t b
      fin_cases b
      · dsimp
        have hfilt : (Finset.univ.filter fun m : Fin 2 ↦ 0 < sched.power t 0 m) = {0} := by
          ext m
          fin_cases m <;> simp [sched]
        rw [hfilt, Finset.card_singleton]
      · dsimp
        have hfilt : (Finset.univ.filter fun m : Fin 2 ↦ 0 < sched.power t 1 m) = {1} := by
          ext m
          fin_cases m <;> simp [sched]
        rw [hfilt, Finset.card_singleton]
    · intro t b
      fin_cases b
      · dsimp
        have hfilt : (Finset.univ.filter fun u : Fin 2 ↦ sched.beamUt t u 0 = true) = {0} := by
          ext u
          fin_cases u <;> simp [sched]
        rw [hfilt, Finset.card_singleton]
      · dsimp
        have hfilt : (Finset.univ.filter fun u : Fin 2 ↦ sched.beamUt t u 1 = true) = {1} := by
          ext u
          fin_cases u <;> simp [sched]
        rw [hfilt, Finset.card_singleton]
  let gain : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ u b _ ↦
    channelGain
      (dbiToLinear (txGainDb paperConstellationConfig.txMaxGainDbi
        (paperConstellationConfig.txHalfBeamwidthDeg * Real.pi / 180)
        (paperConstellationConfig.txMaxAngleDeg * Real.pi / 180)
        paperConstellationConfig.txFarSidelobeDbi
        (offAxisAngle (beamDir b) satPos (utPos u))))
      (dbiToLinear (rxGainDb paperConstellationConfig.rxMaxGainDbi
        (paperConstellationConfig.rxEdgeAngleDeg * Real.pi / 180)
        (paperConstellationConfig.rxMaxAngleDeg * Real.pi / 180)
        paperConstellationConfig.rxFarSidelobeDbi 0))
      1
      (freeSpacePathLoss ‖utPos u - satPos‖ paperConstellationConfig.carrierFreqHz 3e8)
  have hGainPos : ∀ t u b m, 0 < gain t u b m := by
    intro t u b m
    refine channelGain_pos (dbiToLinear_pos _) (dbiToLinear_pos _) one_pos
      (freeSpacePathLoss_pos ?_ (by norm_num [paperConstellationConfig]) (by norm_num))
    fin_cases u
    · exact norm_pos_iff.mpr hb0Ne
    · exact norm_pos_iff.mpr hb1Ne
  have hRatePos : ∀ t u, 0 < downlinkRate paperConstellationConfig.channelBandwidthHz
      (sched.beamUt t u) fun b m ↦
      downlinkSinr (sched.power t b m) (gain t u b m ^ 2) 1e-12
        (intraSatelliteCci (fun b' ↦ sched.power t b' m) (fun b' ↦ gain t u b' m) b) 0 := by
    intro t u
    refine downlinkRate_pos_of_assigned (by norm_num [paperConstellationConfig]) (by norm_num)
      (fun b m ↦ hNonneg t b m)
      (fun b m ↦ intraSatelliteCci_nonneg (fun b' ↦ hNonneg t b' m) b)
      (fun _ _ ↦ le_rfl)
      ⟨u, u, ?_, ?_, (hGainPos t u u u).ne'⟩
    · simp [sched]
    · simp only [sched, ↓reduceIte]
      norm_num
  refine ⟨hFeas, hEpfd, ?_, hRatePos, ?_⟩
  · intro t u b m
    exact downlinkSinr_nonneg (hNonneg t b m) (sq_nonneg _) (by norm_num)
      (intraSatelliteCci_nonneg (fun b' ↦ hNonneg t b' m) b) le_rfl
  · let rate := scheduleSlotRate paperConstellationConfig.channelBandwidthHz 1e-12 gain
      (fun _ _ _ ↦ 0) sched
    let q0 : Fin 2 → ℝ := fun u ↦ (3 / 2) * rate 0 u
    let q := scheduleQueue q0 paperConstellationConfig.channelBandwidthHz 1e-12 gain
      (fun _ _ _ ↦ 0) sched 1
    have hratePos' : ∀ u : Fin 2, 0 < rate 0 u := fun u ↦ hRatePos 0 u
    have hq1 : ∀ u : Fin 2, q u 1 = (1 / 2) * rate 0 u := by
      intro u
      have h0 : q u 0 = (3 / 2) * rate 0 u := rfl
      change remainingQueue (q u 0) (if hn : (0 : ℕ) < 2 then rate ⟨0, hn⟩ u else 0) 1 =
        (1 / 2) * rate 0 u
      rw [h0]
      simp only [show (0 : ℕ) < 2 by norm_num, ↓reduceDIte, remainingQueue_apply]
      have hr0 : rate ⟨0, by norm_num⟩ u = rate 0 u := rfl
      have hle : rate 0 u * 1 ≤ (3 / 2) * rate 0 u := by linarith [hratePos' u]
      rw [hr0, min_eq_right hle]
      ring
    have hq2 : ∀ u : Fin 2, q u 2 = 0 := by
      intro u
      change remainingQueue (q u 1) (if hn : (1 : ℕ) < 2 then rate ⟨1, hn⟩ u else 0) 1 = 0
      rw [hq1 u]
      simp only [show (1 : ℕ) < 2 by norm_num, ↓reduceDIte, remainingQueue_apply]
      have hr1 : rate ⟨1, by norm_num⟩ u = rate 0 u := rfl
      have hle : (1 / 2) * rate 0 u ≤ rate 0 u * 1 := by linarith [hratePos' u]
      rw [hr1, min_eq_left hle, sub_self]
    have hEx : ∀ u : Fin 2, ∃ t ≥ 0, q u t = 0 := fun u ↦ ⟨2, Nat.zero_le 2, hq2 u⟩
    have hComp : ∀ u : Fin 2, completionSlot (q u) ⟨2, hq2 u⟩ = 2 := by
      intro u
      refine le_antisymm (completionSlot_le_of_eq_zero ⟨2, hq2 u⟩ (hq2 u)) ?_
      by_contra hlt
      have hlt2 : completionSlot (q u) ⟨2, hq2 u⟩ < 2 := Nat.lt_of_not_ge hlt
      have hspec := completionSlot_spec (q u) ⟨2, hq2 u⟩
      interval_cases k : completionSlot (q u) ⟨2, hq2 u⟩
      · have h0 : q u 0 = (3 / 2) * rate 0 u := rfl
        rw [h0] at hspec
        linarith [hratePos' u]
      · rw [hq1 u] at hspec
        linarith [hratePos' u]
    refine ⟨hEx, hq2, fun u _ ↦ hComp u, ?_, ?_⟩
    · rw [scheduleTotalLatency_apply, totalBufferLatency_apply, Fin.sum_univ_two]
      have h0 : bufferLatency 0 (q 0) (hEx 0) = 2 :=
        (bufferLatency_eq_completionSlot (q 0) (hEx 0) ⟨2, hq2 0⟩).trans (hComp 0)
      have h1 : bufferLatency 0 (q 1) (hEx 1) = 2 :=
        (bufferLatency_eq_completionSlot (q 1) (hEx 1) ⟨2, hq2 1⟩).trans (hComp 1)
      rw [h0, h1]
    · exact exists_min_beamUt_schedule (fun _ ↦ 1) (fun _ _ m ↦ decide (m = 0))
        (fun _ _ b ↦ dbiToLinear (txGainDb paperConstellationConfig.txMaxGainDbi
          (paperConstellationConfig.txHalfBeamwidthDeg * Real.pi / 180)
          (paperConstellationConfig.txMaxAngleDeg * Real.pi / 180)
          paperConstellationConfig.txFarSidelobeDbi
          (offAxisAngle (beamDir b) satPos protPos)))
        (fun _ ↦ ‖protPos - satPos‖)
        (fun _ ↦ dbiToLinear (rxGainDb paperConstellationConfig.rxMaxGainDbi
          (paperConstellationConfig.rxEdgeAngleDeg * Real.pi / 180)
          (paperConstellationConfig.rxMaxAngleDeg * Real.pi / 180)
          paperConstellationConfig.rxFarSidelobeDbi
          (offAxisAngle protPos protPos satPos)))
        (fun _ ↦ dbiToLinear paperConstellationConfig.rxMaxGainDbi)
        (dbiToLinear paperConstellationConfig.epfdThresholdDbw) 1 sched.power
        hFeas.1 hFeas.2.1 hFeas.2.2.1 hFeas.2.2.2.1 (fun _ ↦ 0) q0
        paperConstellationConfig.channelBandwidthHz 1e-12 gain (fun _ _ _ ↦ 0) 1
        ⟨sched.beamUt, hFeas.2.2.2.2, hEx⟩

end Witness

end Papers.arxiv_2411_09600
