module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sepideh Javadi, Sajad Faramarzi, Farshad
   Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck,
   George K. Karagiannidis, "SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
   Multiple Access", arXiv:2402.16629 (v1), https://arxiv.org/abs/2402.16629v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2402_16629.RateAndHarvesting

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Dimming and RSMA Resource Allocation Optimization Problem

This module formalizes the network-wide resource allocation optimization problem `P_1`
(Section II-F) of Sepideh Javadi, Sajad Faramarzi, Farshad Zeinali, Hosein Zarini, Mohammad Robat
Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck, and George K. Karagiannidis, *"SLIPT in
Joint Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access"* (`arXiv:2402.16629v1`),
together with its feasibility characterizations, parametric monotonicity, uniform capacity upper
bound, global optimal attainment, non-convexity, and NP-hardness reduction from two-way `Partition`.

## Main declarations

### Configuration and Resource Allocation (Section II-F)
- `OWCConfig`: physical channel, noise, LED dynamic-range, dimming, QoS, power-budget, and SLIPT
  energy-harvesting parameters for an `N`-LED, `K`-user OWC network.
- `ResourceAllocation`: decision variables consisting of common precoder `wCommon`, private
  precoders `wPrivate`, binary LED selection `activeLeds`, and common-rate split `rCommon`.
- `OWCConfig.iDC`, `ResourceAllocation.objRate`, `ResourceAllocation.totPower`,
  `ResourceAllocation.harPower`: derived joint-dimming bias current, aggregate data rate, total
  optical power consumption, and per-user harvested power.

### Feasibility (`C_1`–`C_7`) and Optimal Value
- `IsFeasibleP1`: feasibility predicate combining common-stream decoding (`C_1`), per-user QoS
  (`C_2`), total optical power budget (`C_3`), per-user energy harvesting (`C_4`), binary LED
  selection (`C_5`), target dimming ratio (`C_6`), and per-LED dynamic range (`C_7`).
- `IsFeasibleP1Nonneg`: feasibility strengthened with nonnegative common-rate allocations.
- `p1OptValue`: supremum of achievable aggregate rates over `IsFeasibleP1`.

### Structural Properties, Attainment, Non-Convexity, and Complexity
- `c6_iff_activeLedCount_eq`: equivalence between the dimming constraint `C_6` and matching the
  rounded active LED target.
- `objRate_ge_mul_qos_of_feasible`: lower bound `(K : ℝ) * cfg.minQoS ≤ alloc.objRate cfg`.
- `isFeasibleP1_antitone_minQoS`, `isFeasibleP1_antitone_minHarvestedPower`,
  `isFeasibleP1_monotone_powerBudget`: parametric feasibility and value monotonicity.
- `effectiveChannelInner_abs_le_of_dynamicRange`, `objRate_le_capBound_of_feasible`,
  `bddAbove_p1Rates`: dynamic-range channel bounds and uniform aggregate-rate upper bound.
- `exists_isGreatest_p1_of_feasible`: global optimal attainment on nonempty feasible instances.
- `not_concaveOn_commonRate`: non-concavity of the common-stream rate on dynamic-range boxes.
- `partitionConfig`, `exists_feasibleP1_partitionConfig_iff`: polynomial-time gadget reduction
  from two-way `Partition` to feasibility of `P_1`.

## Source correspondence

- Section II-F (`Problem Formulation`, `P_1`, `C_1`–`C_7`): `OWCConfig`, `ResourceAllocation`,
  `IsFeasibleP1`, `IsFeasibleP1Nonneg`, `p1OptValue`, and their structural properties.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_16629

/-! ### Configuration and Resource Allocation Structures -/

/-- System configuration parameters for an `N`-LED, `K`-user SLIPT-assisted joint-dimming RSMA
optical wireless communication network. -/
@[ext]
structure OWCConfig (N K : ℕ) where
  /-- Optical channel gain vector `h_k ∈ ℝ^N` for each user `k`. -/
  channel : Fin K → EuclideanSpace ℝ (Fin N)
  /-- Receiver AWGN noise variance `σ_k^2` for each user `k`. -/
  noiseVar : Fin K → ℝ
  /-- Minimum permissible LED current `I_l`. -/
  iLow : ℝ
  /-- Maximum permissible LED current `I_h`. -/
  iHigh : ℝ
  /-- Target illumination dimming ratio `η`. -/
  dimming : ℝ
  /-- Minimum homogeneous quality-of-service rate threshold `QoS` per user. -/
  minQoS : ℝ
  /-- Total optical transmitter power budget `P_max`. -/
  powerBudget : ℝ
  /-- Minimum homogeneous harvested energy threshold `P_min^Har` per user. -/
  minHarvestedPower : ℝ
  /-- Photovoltaic fill factor `τ`. -/
  fillFactor : ℝ
  /-- Thermal voltage `V_t`. -/
  thermalVoltage : ℝ
  /-- Dark saturation current `I_s`. -/
  darkSatCurrent : ℝ
  /-- Power amplifier efficiency factor `ζ`. -/
  ampFactor : ℝ
  /-- Electrical-to-optical conversion factor `φ`. -/
  convFactor : ℝ

/-- Decision variables for joint beamforming, binary LED selection, and common-rate splitting in
an `N`-LED, `K`-user RSMA OWC network. -/
@[ext]
structure ResourceAllocation (N K : ℕ) where
  /-- Common-stream transmit beamforming vector `w^(c) ∈ ℝ^N`. -/
  wCommon : EuclideanSpace ℝ (Fin N)
  /-- Private-stream transmit beamforming vector `w_k^(p) ∈ ℝ^N` for each user `k`. -/
  wPrivate : Fin K → EuclideanSpace ℝ (Fin N)
  /-- Binary LED activation indicator `a ∈ {0, 1}^N`. -/
  activeLeds : Fin N → Bool
  /-- Common-stream rate split `r_k^*` allocated to each user `k`. -/
  rCommon : Fin K → ℝ

/-- Uniform joint-dimming DC bias current `i_DC` determined by the configuration. -/
noncomputable def OWCConfig.iDC {N K : ℕ} (cfg : OWCConfig N K) : ℝ :=
  jdBiasCurrent cfg.dimming N cfg.iLow cfg.iHigh

/-- Definitional unfolding of `OWCConfig.iDC`. -/
theorem OWCConfig.iDC_def {N K : ℕ} (cfg : OWCConfig N K) :
    cfg.iDC = jdBiasCurrent cfg.dimming N cfg.iLow cfg.iHigh :=
  rfl

/-- Aggregate system data rate achieved by `alloc` under configuration `cfg`. -/
noncomputable def ResourceAllocation.objRate {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) : ℝ :=
  aggregateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon

/-- Definitional unfolding of `ResourceAllocation.objRate`. -/
theorem ResourceAllocation.objRate_def {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    alloc.objRate cfg =
      aggregateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon :=
  rfl

/-- Total optical power consumption `P^tot` of `alloc` under configuration `cfg`. -/
noncomputable def ResourceAllocation.totPower {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) : ℝ :=
  totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
    cfg.iDC cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds

/-- Definitional unfolding of `ResourceAllocation.totPower`. -/
theorem ResourceAllocation.totPower_def {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) :
    alloc.totPower cfg =
      totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
        cfg.iDC cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds :=
  rfl

/-- Nonlinear SLIPT DC harvested power `P_k^Har` at user `k` for `alloc` under `cfg`. -/
noncomputable def ResourceAllocation.harPower {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (k : Fin K) : ℝ :=
  harvestedPower cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent cfg.iDC cfg.channel
    alloc.activeLeds k

/-- Definitional unfolding of `ResourceAllocation.harPower`. -/
theorem ResourceAllocation.harPower_def {N K : ℕ} (cfg : OWCConfig N K)
    (alloc : ResourceAllocation N K) (k : Fin K) :
    alloc.harPower cfg k =
      harvestedPower cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent cfg.iDC cfg.channel
        alloc.activeLeds k :=
  rfl

/-! ### Feasibility Predicates and Optimal Value -/

/-- Feasibility predicate for the joint dimming and RSMA resource allocation problem, combining
common-stream decoding, per-user QoS, total power budget, per-user energy harvesting, target dimming
ratio, and per-LED dynamic-range constraints. -/
def IsFeasibleP1 {N K : ℕ} (cfg : OWCConfig N K) (alloc : ResourceAllocation N K) : Prop :=
  SatisfiesCommonDecoding cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar
    alloc.rCommon ∧
  (∀ k : Fin K, cfg.minQoS ≤
    alloc.rCommon k + privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k) ∧
  alloc.totPower cfg ≤ cfg.powerBudget ∧
  (∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k) ∧
  (activeLedCount alloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
    ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ∧
  SatisfiesDynamicRange alloc.wCommon alloc.wPrivate cfg.iDC cfg.iLow cfg.iHigh

/-- Definitional unfolding of `IsFeasibleP1`. -/
theorem isFeasibleP1_def {N K : ℕ} (cfg : OWCConfig N K) (alloc : ResourceAllocation N K) :
    IsFeasibleP1 cfg alloc ↔
      SatisfiesCommonDecoding cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar
        alloc.rCommon ∧
      (∀ k : Fin K, cfg.minQoS ≤
        alloc.rCommon k +
          privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k) ∧
      alloc.totPower cfg ≤ cfg.powerBudget ∧
      (∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k) ∧
      (activeLedCount alloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
        ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ∧
      SatisfiesDynamicRange alloc.wCommon alloc.wPrivate cfg.iDC cfg.iLow cfg.iHigh :=
  Iff.rfl

/-- Simp and grind characterization of `IsFeasibleP1` in normal form. -/
@[simp, grind =]
theorem isFeasibleP1_iff {N K : ℕ} (cfg : OWCConfig N K) (alloc : ResourceAllocation N K) :
    IsFeasibleP1 cfg alloc ↔
      (∀ k : Fin K, ∑ j : Fin K, alloc.rCommon j ≤
        commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k) ∧
      (∀ k : Fin K, cfg.minQoS ≤
        alloc.rCommon k +
          privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k) ∧
      alloc.totPower cfg ≤ cfg.powerBudget ∧
      (∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k) ∧
      (activeLedCount alloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
        ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ∧
      (∀ n : Fin N, |alloc.wCommon n| + ∑ k : Fin K, |alloc.wPrivate k n| ≤
        dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh) := by
  rw [isFeasibleP1_def, satisfiesCommonDecoding_iff, satisfiesDynamicRange_iff]

/-- Feasibility predicate strengthened with nonnegativity of every user's common-rate split. -/
def IsFeasibleP1Nonneg {N K : ℕ} (cfg : OWCConfig N K) (alloc : ResourceAllocation N K) : Prop :=
  IsFeasibleP1 cfg alloc ∧ ∀ k : Fin K, 0 ≤ alloc.rCommon k

/-- Definitional unfolding of `IsFeasibleP1Nonneg`. -/
theorem isFeasibleP1Nonneg_def {N K : ℕ} (cfg : OWCConfig N K) (alloc : ResourceAllocation N K) :
    IsFeasibleP1Nonneg cfg alloc ↔
      IsFeasibleP1 cfg alloc ∧ ∀ k : Fin K, 0 ≤ alloc.rCommon k :=
  Iff.rfl

/-- Simp and grind characterization of `IsFeasibleP1Nonneg` in normal form. -/
@[simp, grind =]
theorem isFeasibleP1Nonneg_iff {N K : ℕ} (cfg : OWCConfig N K) (alloc : ResourceAllocation N K) :
    IsFeasibleP1Nonneg cfg alloc ↔
      ((∀ k : Fin K, ∑ j : Fin K, alloc.rCommon j ≤
        commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k) ∧
      (∀ k : Fin K, cfg.minQoS ≤
        alloc.rCommon k +
          privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k) ∧
      alloc.totPower cfg ≤ cfg.powerBudget ∧
      (∀ k : Fin K, cfg.minHarvestedPower ≤ alloc.harPower cfg k) ∧
      (activeLedCount alloc.activeLeds : ℝ) * (cfg.iDC - cfg.iLow) /
        ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ∧
      (∀ n : Fin N, |alloc.wCommon n| + ∑ k : Fin K, |alloc.wPrivate k n| ≤
        dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh)) ∧
      (∀ k : Fin K, 0 ≤ alloc.rCommon k) := by
  rw [isFeasibleP1Nonneg_def, isFeasibleP1_iff]

/-- Optimal objective value of the resource allocation problem, defined as the supremum of
achievable aggregate data rates over all feasible allocations. -/
noncomputable def p1OptValue {N K : ℕ} (cfg : OWCConfig N K) : ℝ :=
  sSup {r : ℝ | ∃ alloc : ResourceAllocation N K, IsFeasibleP1 cfg alloc ∧ alloc.objRate cfg = r}

/-- Definitional unfolding of `p1OptValue`. -/
theorem p1OptValue_def {N K : ℕ} (cfg : OWCConfig N K) :
    p1OptValue cfg =
      sSup {r : ℝ | ∃ alloc : ResourceAllocation N K,
        IsFeasibleP1 cfg alloc ∧ alloc.objRate cfg = r} :=
  rfl

/-! ### Feasibility Characterization, Monotonicity, and Capacity Bounds -/

/-- Under standard joint-dimming operating assumptions (`1 ≤ N`, `1 / (2 * N) ≤ cfg.dimming`,
and `cfg.iLow < cfg.iHigh`), the dimming ratio constraint holds if and only if the active LED
count equals `jdActiveLedTarget cfg.dimming N`. -/
theorem c6_iff_activeLedCount_eq {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool)
    (hN : 1 ≤ N) (heta : 1 / (2 * (N : ℝ)) ≤ cfg.dimming) (hLH : cfg.iLow < cfg.iHigh) :
    (activeLedCount a : ℝ) * (cfg.iDC - cfg.iLow) /
        ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ↔
      (activeLedCount a : ℝ) = (jdActiveLedTarget cfg.dimming N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRefPos : 0 < jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow := by
    rw [jdReferenceBias_def]; linarith
  have hTarPos : (0 : ℝ) < (jdActiveLedTarget cfg.dimming N : ℝ) :=
    Int.cast_pos.mpr (jdActiveLedTarget_pos hN heta)
  have hetaPos : 0 < cfg.dimming := lt_of_lt_of_le (by positivity) heta
  have hId : (activeLedCount a : ℝ) * (cfg.iDC - cfg.iLow) /
      ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) =
      (activeLedCount a : ℝ) * cfg.dimming / (jdActiveLedTarget cfg.dimming N : ℝ) := by
    rw [OWCConfig.iDC_def, jdBiasCurrent_def]; field_simp; ring
  rw [hId]
  constructor
  · intro h
    have h' := congrArg (fun x ↦ x * (jdActiveLedTarget cfg.dimming N : ℝ)) h
    field_simp at h'; exact h'
  · intro h; rw [h]; field_simp

/-- Every feasible allocation achieves an aggregate data rate at least `K * cfg.minQoS`. -/
theorem objRate_ge_mul_qos_of_feasible {N K : ℕ} {cfg : OWCConfig N K}
    {alloc : ResourceAllocation N K} (hFeas : IsFeasibleP1 cfg alloc) :
    (K : ℝ) * cfg.minQoS ≤ alloc.objRate cfg := by
  rw [isFeasibleP1_def] at hFeas; rw [ResourceAllocation.objRate_def, aggregateRate_def]
  have hSum : ∑ _k : Fin K, cfg.minQoS ≤
      ∑ k : Fin K, (alloc.rCommon k +
        privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k) :=
    Finset.sum_le_sum fun k _ ↦ hFeas.2.1 k
  simpa using hSum

private lemma owcConfig_eq_of_minQoS {N K : ℕ} {c₁ c₂ : OWCConfig N K}
    (h : { c₁ with minQoS := c₂.minQoS } = c₂) :
    c₁.channel = c₂.channel ∧ c₁.noiseVar = c₂.noiseVar ∧ c₁.iLow = c₂.iLow ∧
    c₁.iHigh = c₂.iHigh ∧ c₁.dimming = c₂.dimming ∧ c₁.powerBudget = c₂.powerBudget ∧
    c₁.minHarvestedPower = c₂.minHarvestedPower ∧ c₁.fillFactor = c₂.fillFactor ∧
    c₁.thermalVoltage = c₂.thermalVoltage ∧ c₁.darkSatCurrent = c₂.darkSatCurrent ∧
    c₁.ampFactor = c₂.ampFactor ∧ c₁.convFactor = c₂.convFactor := by
  rcases c₁; rcases c₂; simpa [OWCConfig.mk.injEq] using h

private lemma owcConfig_eq_of_minHarvestedPower {N K : ℕ} {c₁ c₂ : OWCConfig N K}
    (h : { c₁ with minHarvestedPower := c₂.minHarvestedPower } = c₂) :
    c₁.channel = c₂.channel ∧ c₁.noiseVar = c₂.noiseVar ∧ c₁.iLow = c₂.iLow ∧
    c₁.iHigh = c₂.iHigh ∧ c₁.dimming = c₂.dimming ∧ c₁.minQoS = c₂.minQoS ∧
    c₁.powerBudget = c₂.powerBudget ∧ c₁.fillFactor = c₂.fillFactor ∧
    c₁.thermalVoltage = c₂.thermalVoltage ∧ c₁.darkSatCurrent = c₂.darkSatCurrent ∧
    c₁.ampFactor = c₂.ampFactor ∧ c₁.convFactor = c₂.convFactor := by
  rcases c₁; rcases c₂; simpa [OWCConfig.mk.injEq] using h

private lemma owcConfig_eq_of_powerBudget {N K : ℕ} {c₁ c₂ : OWCConfig N K}
    (h : { c₁ with powerBudget := c₂.powerBudget } = c₂) :
    c₁.channel = c₂.channel ∧ c₁.noiseVar = c₂.noiseVar ∧ c₁.iLow = c₂.iLow ∧
    c₁.iHigh = c₂.iHigh ∧ c₁.dimming = c₂.dimming ∧ c₁.minQoS = c₂.minQoS ∧
    c₁.minHarvestedPower = c₂.minHarvestedPower ∧ c₁.fillFactor = c₂.fillFactor ∧
    c₁.thermalVoltage = c₂.thermalVoltage ∧ c₁.darkSatCurrent = c₂.darkSatCurrent ∧
    c₁.ampFactor = c₂.ampFactor ∧ c₁.convFactor = c₂.convFactor := by
  rcases c₁; rcases c₂; simpa [OWCConfig.mk.injEq] using h

private lemma owcConfig_iDC_eq_of_fields {N K : ℕ} {c₁ c₂ : OWCConfig N K}
    (h1 : c₁.iLow = c₂.iLow) (h2 : c₁.iHigh = c₂.iHigh) (h3 : c₁.dimming = c₂.dimming) :
    c₁.iDC = c₂.iDC := by
  simp [OWCConfig.iDC_def, h1, h2, h3]

private lemma totPower_eq_of_fields {N K : ℕ} {c₁ c₂ : OWCConfig N K}
    (h1 : c₁.channel = c₂.channel) (h3 : c₁.iLow = c₂.iLow) (h4 : c₁.iHigh = c₂.iHigh)
    (h5 : c₁.dimming = c₂.dimming) (h8 : c₁.fillFactor = c₂.fillFactor)
    (h9 : c₁.thermalVoltage = c₂.thermalVoltage) (h10 : c₁.darkSatCurrent = c₂.darkSatCurrent)
    (h11 : c₁.ampFactor = c₂.ampFactor) (h12 : c₁.convFactor = c₂.convFactor)
    (alloc : ResourceAllocation N K) :
    alloc.totPower c₁ = alloc.totPower c₂ := by
  simp [ResourceAllocation.totPower_def, OWCConfig.iDC_def, h1, h3, h4, h5, h8, h9, h10, h11, h12]

private lemma harPower_eq_of_fields {N K : ℕ} {c₁ c₂ : OWCConfig N K}
    (h1 : c₁.channel = c₂.channel) (h3 : c₁.iLow = c₂.iLow) (h4 : c₁.iHigh = c₂.iHigh)
    (h5 : c₁.dimming = c₂.dimming) (h8 : c₁.fillFactor = c₂.fillFactor)
    (h9 : c₁.thermalVoltage = c₂.thermalVoltage) (h10 : c₁.darkSatCurrent = c₂.darkSatCurrent)
    (alloc : ResourceAllocation N K) (k : Fin K) :
    alloc.harPower c₁ k = alloc.harPower c₂ k := by
  simp [ResourceAllocation.harPower_def, OWCConfig.iDC_def, h1, h3, h4, h5, h8, h9, h10]

/-- Decreasing `minQoS` (with all other configuration fields held fixed) preserves feasibility. -/
theorem isFeasibleP1_antitone_minQoS {N K : ℕ} {cfg₁ cfg₂ : OWCConfig N K}
    {alloc : ResourceAllocation N K}
    (hOther : { cfg₁ with minQoS := cfg₂.minQoS } = cfg₂)
    (hQoS : cfg₁.minQoS ≤ cfg₂.minQoS)
    (hFeas : IsFeasibleP1 cfg₂ alloc) :
    IsFeasibleP1 cfg₁ alloc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := owcConfig_eq_of_minQoS hOther
  have hiDC := owcConfig_iDC_eq_of_fields h3 h4 h5
  have hTot := totPower_eq_of_fields h1 h3 h4 h5 h8 h9 h10 h11 h12 alloc
  have hHar := harPower_eq_of_fields h1 h3 h4 h5 h8 h9 h10 alloc
  rw [isFeasibleP1_def] at hFeas ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, hiDC, hTot]
  simp_rw [hHar]
  exact ⟨hFeas.1, fun k ↦ le_trans hQoS (hFeas.2.1 k), hFeas.2.2⟩

/-- Decreasing `minQoS` (with all other configuration fields held fixed) does not decrease
`p1OptValue` whenever the tighter problem is nonempty and the relaxed problem is bounded above. -/
theorem p1OptValue_antitone_minQoS {N K : ℕ} {cfg₁ cfg₂ : OWCConfig N K}
    (hOther : { cfg₁ with minQoS := cfg₂.minQoS } = cfg₂)
    (hQoS : cfg₁.minQoS ≤ cfg₂.minQoS)
    (hNE : ∃ alloc : ResourceAllocation N K, IsFeasibleP1 cfg₂ alloc)
    (hBdd : BddAbove
      {r : ℝ | ∃ alloc : ResourceAllocation N K,
        IsFeasibleP1 cfg₁ alloc ∧ alloc.objRate cfg₁ = r}) :
    p1OptValue cfg₂ ≤ p1OptValue cfg₁ := by
  rw [p1OptValue_def, p1OptValue_def]
  obtain ⟨alloc₀, hFeas₀⟩ := hNE
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _⟩ := owcConfig_eq_of_minQoS hOther
  have hRateEq : ∀ alloc : ResourceAllocation N K, alloc.objRate cfg₂ = alloc.objRate cfg₁ := by
    intro alloc; simp [ResourceAllocation.objRate_def, h1, h2]
  refine csSup_le_csSup hBdd ⟨alloc₀.objRate cfg₂, alloc₀, hFeas₀, rfl⟩ ?_
  rintro r ⟨alloc, hFeas, rfl⟩
  rw [hRateEq alloc]
  exact ⟨alloc, isFeasibleP1_antitone_minQoS hOther hQoS hFeas, rfl⟩

/-- Decreasing `minHarvestedPower` (with all other configuration fields held fixed) preserves
feasibility. -/
theorem isFeasibleP1_antitone_minHarvestedPower {N K : ℕ} {cfg₁ cfg₂ : OWCConfig N K}
    {alloc : ResourceAllocation N K}
    (hOther : { cfg₁ with minHarvestedPower := cfg₂.minHarvestedPower } = cfg₂)
    (hHar : cfg₁.minHarvestedPower ≤ cfg₂.minHarvestedPower)
    (hFeas : IsFeasibleP1 cfg₂ alloc) :
    IsFeasibleP1 cfg₁ alloc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    owcConfig_eq_of_minHarvestedPower hOther
  have hiDC := owcConfig_iDC_eq_of_fields h3 h4 h5
  have hTot := totPower_eq_of_fields h1 h3 h4 h5 h8 h9 h10 h11 h12 alloc
  have hHarEq := harPower_eq_of_fields h1 h3 h4 h5 h8 h9 h10 alloc
  rw [isFeasibleP1_def] at hFeas ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, hiDC, hTot]
  simp_rw [hHarEq]
  exact ⟨hFeas.1, hFeas.2.1, hFeas.2.2.1, fun k ↦ le_trans hHar (hFeas.2.2.2.1 k), hFeas.2.2.2.2⟩

/-- Decreasing `minHarvestedPower` (with all other configuration fields held fixed) does not
decrease `p1OptValue` whenever the tighter problem is nonempty and the relaxed problem is bounded
above. -/
theorem p1OptValue_antitone_minHarvestedPower {N K : ℕ} {cfg₁ cfg₂ : OWCConfig N K}
    (hOther : { cfg₁ with minHarvestedPower := cfg₂.minHarvestedPower } = cfg₂)
    (hHar : cfg₁.minHarvestedPower ≤ cfg₂.minHarvestedPower)
    (hNE : ∃ alloc : ResourceAllocation N K, IsFeasibleP1 cfg₂ alloc)
    (hBdd : BddAbove
      {r : ℝ | ∃ alloc : ResourceAllocation N K,
        IsFeasibleP1 cfg₁ alloc ∧ alloc.objRate cfg₁ = r}) :
    p1OptValue cfg₂ ≤ p1OptValue cfg₁ := by
  rw [p1OptValue_def, p1OptValue_def]
  obtain ⟨alloc₀, hFeas₀⟩ := hNE
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _⟩ := owcConfig_eq_of_minHarvestedPower hOther
  have hRateEq : ∀ alloc : ResourceAllocation N K, alloc.objRate cfg₂ = alloc.objRate cfg₁ := by
    intro alloc; simp [ResourceAllocation.objRate_def, h1, h2]
  refine csSup_le_csSup hBdd ⟨alloc₀.objRate cfg₂, alloc₀, hFeas₀, rfl⟩ ?_
  rintro r ⟨alloc, hFeas, rfl⟩
  rw [hRateEq alloc]
  exact ⟨alloc, isFeasibleP1_antitone_minHarvestedPower hOther hHar hFeas, rfl⟩

/-- Increasing `powerBudget` (with all other configuration fields held fixed) preserves
feasibility. -/
theorem isFeasibleP1_monotone_powerBudget {N K : ℕ} {cfg₁ cfg₂ : OWCConfig N K}
    {alloc : ResourceAllocation N K}
    (hOther : { cfg₁ with powerBudget := cfg₂.powerBudget } = cfg₂)
    (hPow : cfg₁.powerBudget ≤ cfg₂.powerBudget)
    (hFeas : IsFeasibleP1 cfg₁ alloc) :
    IsFeasibleP1 cfg₂ alloc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := owcConfig_eq_of_powerBudget hOther
  have hiDC := owcConfig_iDC_eq_of_fields h3 h4 h5
  have hTot := totPower_eq_of_fields h1 h3 h4 h5 h8 h9 h10 h11 h12 alloc
  have hHar := harPower_eq_of_fields h1 h3 h4 h5 h8 h9 h10 alloc
  rw [isFeasibleP1_def] at hFeas ⊢
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← hiDC, ← hTot]
  simp_rw [← hHar]
  exact ⟨hFeas.1, hFeas.2.1, le_trans hFeas.2.2.1 hPow, hFeas.2.2.2⟩

/-- Increasing `powerBudget` (with all other configuration fields held fixed) does not decrease
`p1OptValue` whenever the tighter problem is nonempty and the relaxed problem is bounded above. -/
theorem p1OptValue_monotone_powerBudget {N K : ℕ} {cfg₁ cfg₂ : OWCConfig N K}
    (hOther : { cfg₁ with powerBudget := cfg₂.powerBudget } = cfg₂)
    (hPow : cfg₁.powerBudget ≤ cfg₂.powerBudget)
    (hNE : ∃ alloc : ResourceAllocation N K, IsFeasibleP1 cfg₁ alloc)
    (hBdd : BddAbove
      {r : ℝ | ∃ alloc : ResourceAllocation N K,
        IsFeasibleP1 cfg₂ alloc ∧ alloc.objRate cfg₂ = r}) :
    p1OptValue cfg₁ ≤ p1OptValue cfg₂ := by
  rw [p1OptValue_def, p1OptValue_def]
  obtain ⟨alloc₀, hFeas₀⟩ := hNE
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _⟩ := owcConfig_eq_of_powerBudget hOther
  have hRateEq : ∀ alloc : ResourceAllocation N K, alloc.objRate cfg₁ = alloc.objRate cfg₂ := by
    intro alloc; simp [ResourceAllocation.objRate_def, h1, h2]
  refine csSup_le_csSup hBdd ⟨alloc₀.objRate cfg₁, alloc₀, hFeas₀, rfl⟩ ?_
  rintro r ⟨alloc, hFeas, rfl⟩
  rw [hRateEq alloc]
  exact ⟨alloc, isFeasibleP1_monotone_powerBudget hOther hPow hFeas, rfl⟩

private lemma abs_effectiveChannelInner_le_of_coord_le {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (w : EuclideanSpace ℝ (Fin N))
    {bound : ℝ} (hw : ∀ n : Fin N, |w n| ≤ bound) :
    |effectiveChannelInner v a w| ≤ bound * ∑ n : Fin N, |v n| := by
  rw [effectiveChannelInner_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [abs_mul, abs_mul]
  have hGate : |if a n then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have hwn : |w n| ≤ bound := hw n
  calc
    |v n| * |if a n then (1 : ℝ) else 0| * |w n| ≤ |v n| * 1 * bound := by gcongr
    _ = bound * |v n| := by ring

/-- Under the dynamic-range constraint, every active-LED effective channel inner product for the
common precoder or any private precoder is bounded in magnitude by
`dynamicRangeMargin iDC iLow iHigh * ∑ n, |h k n|`. -/
theorem effectiveChannelInner_abs_le_of_dynamicRange {N K : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wCommon : EuclideanSpace ℝ (Fin N))
    (wPrivate : Fin K → EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (iDC iLow iHigh : ℝ)
    (hDR : SatisfiesDynamicRange wCommon wPrivate iDC iLow iHigh) (k : Fin K) :
    |effectiveChannelInner (h k) a wCommon| ≤
        dynamicRangeMargin iDC iLow iHigh * ∑ n : Fin N, |h k n| ∧
      ∀ j : Fin K,
        |effectiveChannelInner (h k) a (wPrivate j)| ≤
          dynamicRangeMargin iDC iLow iHigh * ∑ n : Fin N, |h k n| := by
  rw [satisfiesDynamicRange_iff] at hDR
  refine ⟨abs_effectiveChannelInner_le_of_coord_le (h k) a wCommon fun n ↦ ?_, fun j ↦
    abs_effectiveChannelInner_le_of_coord_le (h k) a (wPrivate j) fun n ↦ ?_⟩
  · have hSumNonneg : 0 ≤ ∑ j : Fin K, |wPrivate j n| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [hDR n]
  · have hLeSum : |wPrivate j n| ≤ ∑ j' : Fin K, |wPrivate j' n| :=
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (wPrivate j' n)) (Finset.mem_univ j)
    linarith [abs_nonneg (wCommon n), hDR n]

/-- For `0 < K` and strictly positive noise variances, every feasible allocation's aggregate rate
is bounded above by an explicit capacity expression depending only on `cfg`. -/
theorem objRate_le_capBound_of_feasible {N K : ℕ} (cfg : OWCConfig N K)
    (hK : 0 < K) (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k)
    {alloc : ResourceAllocation N K} (hFeas : IsFeasibleP1 cfg alloc) :
    alloc.objRate cfg ≤
      ∑ k : Fin K,
        (Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
            ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) +
          Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
            ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k)) := by
  rw [isFeasibleP1_def] at hFeas
  obtain ⟨hDec, _, _, _, _, hDR⟩ := hFeas
  rw [ResourceAllocation.objRate_def]
  have hAgg := aggregateRate_le_minCommon_add_sum_private
    cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon hK hDec
  have hMinLe :
      minCommonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar hK ≤
        ∑ k : Fin K,
          commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k := by
    refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))).trans ?_
    exact Finset.single_le_sum (fun k _ ↦ commonRate_nonneg cfg.channel alloc.wCommon
      alloc.wPrivate alloc.activeLeds cfg.noiseVar k (hNoise k).le)
      (Finset.mem_univ (⟨0, hK⟩ : Fin K))
  have hPointwise :
      ∀ k : Fin K,
        commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k +
          privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k ≤
        Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
            ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) +
          Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
            ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) := by
    intro k
    obtain ⟨hCommonAbs, hPrivAbs⟩ := effectiveChannelInner_abs_le_of_dynamicRange
      cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.iDC cfg.iLow cfg.iHigh hDR k
    have hCommonSq :
        (effectiveChannelInner (cfg.channel k) alloc.activeLeds alloc.wCommon) ^ 2 ≤
          (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh * ∑ n : Fin N, |cfg.channel k n|) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (effectiveChannelInner (cfg.channel k)
        alloc.activeLeds alloc.wCommon), hCommonAbs]) hCommonAbs
    have hPrivSq :
        (effectiveChannelInner (cfg.channel k) alloc.activeLeds (alloc.wPrivate k)) ^ 2 ≤
          (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh * ∑ n : Fin N, |cfg.channel k n|) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (effectiveChannelInner (cfg.channel k)
        alloc.activeLeds (alloc.wPrivate k)), hPrivAbs k]) (hPrivAbs k)
    have hkNoise := hNoise k
    have hCommonRateLe :
        commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar k ≤
          Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
            ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) := by
      rw [commonRate_def, commonSinr_def]
      have hInterfNonneg : 0 ≤ ∑ j : Fin K,
          (effectiveChannelInner (cfg.channel k) alloc.activeLeds (alloc.wPrivate j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hDivLe :
          (effectiveChannelInner (cfg.channel k) alloc.activeLeds alloc.wCommon) ^ 2 /
            ((∑ j : Fin K,
              (effectiveChannelInner (cfg.channel k) alloc.activeLeds (alloc.wPrivate j)) ^ 2) +
              cfg.noiseVar k) ≤
            (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
              ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k :=
        (div_le_div_of_nonneg_left (sq_nonneg _) hkNoise
          (le_add_of_nonneg_left hInterfNonneg)).trans
          (div_le_div_of_nonneg_right hCommonSq hkNoise.le)
      have hArgPos : 0 < 1 +
          (effectiveChannelInner (cfg.channel k) alloc.activeLeds alloc.wCommon) ^ 2 /
            ((∑ j : Fin K,
              (effectiveChannelInner (cfg.channel k) alloc.activeLeds (alloc.wPrivate j)) ^ 2) +
              cfg.noiseVar k) := by positivity
      exact Real.logb_le_logb_of_le (by norm_num) hArgPos (by linarith)
    have hPrivRateLe :
        privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k ≤
          Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
            ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) := by
      refine (privateRate_le_interferenceFree cfg.channel alloc.wPrivate alloc.activeLeds
        cfg.noiseVar k hkNoise).trans ?_
      have hArgPos : 0 < 1 + (effectiveChannelInner (cfg.channel k) alloc.activeLeds
          (alloc.wPrivate k)) ^ 2 / cfg.noiseVar k := by positivity
      have hDivLe :
          (effectiveChannelInner (cfg.channel k) alloc.activeLeds (alloc.wPrivate k)) ^ 2 /
            cfg.noiseVar k ≤
            (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
              ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k :=
        div_le_div_of_nonneg_right hPrivSq hkNoise.le
      exact Real.logb_le_logb_of_le (by norm_num) hArgPos (by linarith)
    exact add_le_add hCommonRateLe hPrivRateLe
  calc
    aggregateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon
      ≤ minCommonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar hK +
          ∑ k : Fin K, privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k :=
        hAgg
    _ ≤ (∑ k : Fin K, commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds
            cfg.noiseVar k) +
          ∑ k : Fin K, privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k :=
        add_le_add hMinLe le_rfl
    _ = ∑ k : Fin K, (commonRate cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds
            cfg.noiseVar k +
          privateRate cfg.channel alloc.wPrivate alloc.activeLeds cfg.noiseVar k) :=
        Finset.sum_add_distrib.symm
    _ ≤ ∑ k : Fin K,
          (Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
              ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) +
            Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
              ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k)) :=
        Finset.sum_le_sum fun k _ ↦ hPointwise k

/-- For `0 < K` and strictly positive noise variances, the set of feasible aggregate rates is
bounded above. -/
theorem bddAbove_p1Rates {N K : ℕ} (cfg : OWCConfig N K)
    (hK : 0 < K) (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k) :
    BddAbove
      {r : ℝ | ∃ alloc : ResourceAllocation N K,
        IsFeasibleP1 cfg alloc ∧ alloc.objRate cfg = r} := by
  refine ⟨∑ k : Fin K,
      (Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
          ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k) +
        Real.logb 2 (1 + (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh *
          ∑ n : Fin N, |cfg.channel k n|) ^ 2 / cfg.noiseVar k)), ?_⟩
  rintro r ⟨alloc, hFeas, rfl⟩
  exact objRate_le_capBound_of_feasible cfg hK hNoise hFeas

/-! ### Global Optimal Attainment -/

private noncomputable def sliceObj {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool) (hK : 0 < K)
    (p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N))) : ℝ :=
  minCommonRate cfg.channel p.1 p.2 a cfg.noiseVar hK +
    ∑ k : Fin K, privateRate cfg.channel p.2 a cfg.noiseVar k

private lemma sliceObj_def {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool) (hK : 0 < K)
    (p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N))) :
    sliceObj cfg a hK p =
      minCommonRate cfg.channel p.1 p.2 a cfg.noiseVar hK +
        ∑ k : Fin K, privateRate cfg.channel p.2 a cfg.noiseVar k :=
  rfl

private def IsFeasibleSlice {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool) (hK : 0 < K)
    (p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N))) : Prop :=
  (K : ℝ) * cfg.minQoS ≤ sliceObj cfg a hK p ∧
  totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
    cfg.iDC cfg.channel p.1 p.2 a ≤ cfg.powerBudget ∧
  (∀ k : Fin K, cfg.minHarvestedPower ≤
    harvestedPower cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent cfg.iDC cfg.channel a k) ∧
  (activeLedCount a : ℝ) * (cfg.iDC - cfg.iLow) /
    ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ∧
  SatisfiesDynamicRange p.1 p.2 cfg.iDC cfg.iLow cfg.iHigh

private lemma isFeasibleSlice_def {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool) (hK : 0 < K)
    (p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N))) :
    IsFeasibleSlice cfg a hK p ↔
      (K : ℝ) * cfg.minQoS ≤ sliceObj cfg a hK p ∧
      totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
        cfg.iDC cfg.channel p.1 p.2 a ≤ cfg.powerBudget ∧
      (∀ k : Fin K, cfg.minHarvestedPower ≤
        harvestedPower cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent cfg.iDC
          cfg.channel a k) ∧
      (activeLedCount a : ℝ) * (cfg.iDC - cfg.iLow) /
        ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming ∧
      SatisfiesDynamicRange p.1 p.2 cfg.iDC cfg.iLow cfg.iHigh :=
  Iff.rfl

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hEq : (fun x ↦ (insert a s).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hs' (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_insert hs' (fun i ↦ f i x)
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_fst_coord {N K : ℕ} (n : Fin N) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      p.1 n) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_fst

private lemma continuous_snd_coord {N K : ℕ} (k : Fin K) (n : Fin N) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      p.2 k n) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp ((continuous_apply k).comp continuous_snd)

private lemma continuous_effectiveChannelInner_fst {N K : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      effectiveChannelInner v a p.1) := by
  have hEq :
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
        effectiveChannelInner v a p.1) =
      fun p ↦ ∑ n : Fin N, v n * (if a n then (1 : ℝ) else 0) * p.1 n := by
    ext p; rw [effectiveChannelInner_def]
  rw [hEq]
  exact continuous_finset_sum Finset.univ _ fun n _ ↦ continuous_const.mul (continuous_fst_coord n)

private lemma continuous_effectiveChannelInner_snd {N K : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) (a : Fin N → Bool) (j : Fin K) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      effectiveChannelInner v a (p.2 j)) := by
  have hEq :
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
        effectiveChannelInner v a (p.2 j)) =
      fun p ↦ ∑ n : Fin N, v n * (if a n then (1 : ℝ) else 0) * p.2 j n := by
    ext p; rw [effectiveChannelInner_def]
  rw [hEq]
  exact continuous_finset_sum Finset.univ _ fun n _ ↦
    continuous_const.mul (continuous_snd_coord j n)

private lemma continuous_commonRate_pair {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool)
    (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k) (k : Fin K) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      commonRate cfg.channel p.1 p.2 a cfg.noiseVar k) := by
  have hEq :
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
        commonRate cfg.channel p.1 p.2 a cfg.noiseVar k) =
      fun p ↦ Real.log (1 + (effectiveChannelInner (cfg.channel k) a p.1) ^ 2 /
        ((∑ j : Fin K, (effectiveChannelInner (cfg.channel k) a (p.2 j)) ^ 2) +
          cfg.noiseVar k)) / Real.log 2 := by
    ext p; rw [commonRate_def, commonSinr_def]; rfl
  rw [hEq]
  refine Continuous.div_const (Continuous.log ?_ fun p ↦ ?_) _
  · refine continuous_const.add (Continuous.div ?_ ?_ fun p ↦ ?_)
    · exact (continuous_effectiveChannelInner_fst (cfg.channel k) a).pow 2
    · exact (continuous_finset_sum Finset.univ _ fun j _ ↦
        (continuous_effectiveChannelInner_snd (cfg.channel k) a j).pow 2).add continuous_const
    · have hInterf : 0 ≤ ∑ j : Fin K,
          (effectiveChannelInner (cfg.channel k) a (p.2 j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hNoise k]
  · have hSinr : 0 ≤ (effectiveChannelInner (cfg.channel k) a p.1) ^ 2 /
        ((∑ j : Fin K, (effectiveChannelInner (cfg.channel k) a (p.2 j)) ^ 2) +
          cfg.noiseVar k) :=
      div_nonneg (sq_nonneg _)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hNoise k).le)
    linarith

private lemma continuous_privateRate_pair {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool)
    (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k) (k : Fin K) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      privateRate cfg.channel p.2 a cfg.noiseVar k) := by
  have hEq :
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
        privateRate cfg.channel p.2 a cfg.noiseVar k) =
      fun p ↦ Real.log (1 + (effectiveChannelInner (cfg.channel k) a (p.2 k)) ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
          (effectiveChannelInner (cfg.channel k) a (p.2 j)) ^ 2) +
          cfg.noiseVar k)) / Real.log 2 := by
    ext p; rw [privateRate_def, privateSinr_def]; rfl
  rw [hEq]
  refine Continuous.div_const (Continuous.log ?_ fun p ↦ ?_) _
  · refine continuous_const.add (Continuous.div ?_ ?_ fun p ↦ ?_)
    · exact (continuous_effectiveChannelInner_snd (cfg.channel k) a k).pow 2
    · exact (continuous_finset_sum (Finset.univ.erase k) _ fun j _ ↦
        (continuous_effectiveChannelInner_snd (cfg.channel k) a j).pow 2).add continuous_const
    · have hInterf : 0 ≤ ∑ j ∈ Finset.univ.erase k,
          (effectiveChannelInner (cfg.channel k) a (p.2 j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hNoise k]
  · have hSinr : 0 ≤ (effectiveChannelInner (cfg.channel k) a (p.2 k)) ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
          (effectiveChannelInner (cfg.channel k) a (p.2 j)) ^ 2) +
          cfg.noiseVar k) :=
      div_nonneg (sq_nonneg _)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hNoise k).le)
    linarith

private lemma continuous_sliceObj {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool)
    (hK : 0 < K) (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k) :
    Continuous (sliceObj cfg a hK) := by
  have hEq :
      sliceObj cfg a hK =
      fun p ↦ Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k ↦ commonRate cfg.channel p.1 p.2 a cfg.noiseVar k) +
        ∑ k : Fin K, privateRate cfg.channel p.2 a cfg.noiseVar k := by
    ext p; rw [sliceObj_def, minCommonRate_def]
  rw [hEq]
  refine Continuous.add ?_ (continuous_finset_sum Finset.univ _ fun k _ ↦
    continuous_privateRate_pair cfg a hNoise k)
  exact continuous_finset_inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
    continuous_commonRate_pair cfg a hNoise k

private lemma continuous_totalPower_pair {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
      totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
        cfg.iDC cfg.channel p.1 p.2 a) := by
  have hEq :
      (fun p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) ↦
        totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
          cfg.iDC cfg.channel p.1 p.2 a) =
      fun p ↦ cfg.ampFactor * (∑ n : Fin N, (if a n then (1 : ℝ) else 0) *
        (p.1 n + ∑ k : Fin K, p.2 k n)) + totalDCPower cfg.convFactor a cfg.iDC -
        ∑ k : Fin K, harvestedPower cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent
          cfg.iDC cfg.channel a k := by
    ext p; rw [totalPower_def]
  rw [hEq]
  refine Continuous.sub (Continuous.add (continuous_const.mul
    (continuous_finset_sum Finset.univ _ fun n _ ↦
      continuous_const.mul ((continuous_fst_coord n).add
        (continuous_finset_sum Finset.univ _ fun k _ ↦ continuous_snd_coord k n))))
    continuous_const) continuous_const

private lemma isCompact_feasibleSlice {N K : ℕ} (cfg : OWCConfig N K) (a : Fin N → Bool)
    (hK : 0 < K) (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k) :
    IsCompact {p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) |
      IsFeasibleSlice cfg a hK p} := by
  let Xi : ℝ := max 0 (dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh)
  let R : ℝ := Real.sqrt (N : ℝ) * Xi
  have hXi : 0 ≤ Xi := le_max_left 0 _
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) hXi
  have hSub : {p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) |
      IsFeasibleSlice cfg a hK p} ⊆ Metric.closedBall 0 R := by
    intro p hp
    change IsFeasibleSlice cfg a hK p at hp
    rw [isFeasibleSlice_def, satisfiesDynamicRange_iff] at hp
    have hDR := hp.2.2.2.2
    have hNormBound : ∀ w : EuclideanSpace ℝ (Fin N), (∀ n : Fin N, |w n| ≤ Xi) → ‖w‖ ≤ R := by
      intro w hw
      have hSq : ‖w‖ ^ 2 ≤ R ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hTerm : ∀ n : Fin N, ‖w n‖ ^ 2 ≤ Xi ^ 2 := by
          intro n; rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (w n), hw n]) (hw n)
        calc
          ∑ n : Fin N, ‖w n‖ ^ 2 ≤ ∑ _n : Fin N, Xi ^ 2 := Finset.sum_le_sum fun n _ ↦ hTerm n
          _ = (N : ℝ) * Xi ^ 2 := by simp
          _ = (Real.sqrt (N : ℝ) * Xi) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          _ = R ^ 2 := rfl
      exact (abs_le_of_sq_le_sq' hSq hR).2
    have hp1 : ‖p.1‖ ≤ R := by
      refine hNormBound p.1 fun n ↦ ?_
      have hSumNonneg : 0 ≤ ∑ k : Fin K, |p.2 k n| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact le_trans (by linarith [hDR n]) (le_max_right 0 _)
    have hp2 : ‖p.2‖ ≤ R := by
      rw [pi_norm_le_iff_of_nonneg hR]
      intro k
      refine hNormBound (p.2 k) fun n ↦ ?_
      have hLeSum : |p.2 k n| ≤ ∑ k' : Fin K, |p.2 k' n| :=
        Finset.single_le_sum (fun k' _ ↦ abs_nonneg (p.2 k' n)) (Finset.mem_univ k)
      exact le_trans (by linarith [abs_nonneg (p.1 n), hDR n]) (le_max_right 0 _)
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]; exact ⟨hp1, hp2⟩
  have hSetEq :
      {p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) |
        IsFeasibleSlice cfg a hK p} =
      {p | (K : ℝ) * cfg.minQoS ≤ sliceObj cfg a hK p} ∩
      ({p | totalPower cfg.ampFactor cfg.convFactor cfg.fillFactor cfg.thermalVoltage
        cfg.darkSatCurrent cfg.iDC cfg.channel p.1 p.2 a ≤ cfg.powerBudget} ∩
      ({p | ∀ k : Fin K, cfg.minHarvestedPower ≤
        harvestedPower cfg.fillFactor cfg.thermalVoltage cfg.darkSatCurrent cfg.iDC
          cfg.channel a k} ∩
      ({p | (activeLedCount a : ℝ) * (cfg.iDC - cfg.iLow) /
        ((N : ℝ) * (jdReferenceBias cfg.iLow cfg.iHigh - cfg.iLow)) = cfg.dimming} ∩
      ⋂ n : Fin N, {p | |p.1 n| + ∑ k : Fin K, |p.2 k n| ≤
        dynamicRangeMargin cfg.iDC cfg.iLow cfg.iHigh}))) := by
    ext p; rw [Set.mem_ofPred_eq, isFeasibleSlice_def, satisfiesDynamicRange_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hClosed : IsClosed {p : EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N)) |
      IsFeasibleSlice cfg a hK p} := by
    rw [hSetEq]
    refine IsClosed.inter (isClosed_le continuous_const (continuous_sliceObj cfg a hK hNoise)) ?_
    refine IsClosed.inter (isClosed_le (continuous_totalPower_pair cfg a) continuous_const) ?_
    refine IsClosed.inter isClosed_const (IsClosed.inter isClosed_const ?_)
    refine isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const
    exact (continuous_fst_coord n).abs.add
      (continuous_finset_sum Finset.univ _ fun k _ ↦ (continuous_snd_coord k n).abs)
  exact (isCompact_closedBall 0 R).of_isClosed_subset hClosed hSub

/-- For `0 < K` and strictly positive noise variances, whenever the joint-dimming RSMA feasible set
is nonempty, there exists a globally optimal allocation `allocStar` attaining the maximum aggregate
data rate over all feasible allocations. -/
theorem exists_isGreatest_p1_of_feasible {N K : ℕ} (cfg : OWCConfig N K)
    (hK : 0 < K) (hNoise : ∀ k : Fin K, 0 < cfg.noiseVar k)
    (hFeas : ∃ alloc : ResourceAllocation N K, IsFeasibleP1 cfg alloc) :
    ∃ allocStar : ResourceAllocation N K,
      IsFeasibleP1 cfg allocStar ∧
      ∀ alloc : ResourceAllocation N K, IsFeasibleP1 cfg alloc →
        alloc.objRate cfg ≤ allocStar.objRate cfg := by
  classical
  let S : (Fin N → Bool) →
      Set (EuclideanSpace ℝ (Fin N) × (Fin K → EuclideanSpace ℝ (Fin N))) :=
    fun a ↦ {p | IsFeasibleSlice cfg a hK p}
  have hP1ToSlice : ∀ alloc : ResourceAllocation N K,
      IsFeasibleP1 cfg alloc →
        (alloc.wCommon, alloc.wPrivate) ∈ S alloc.activeLeds ∧
          alloc.objRate cfg ≤ sliceObj cfg alloc.activeLeds hK (alloc.wCommon, alloc.wPrivate) := by
    intro alloc hF
    have hQoS := objRate_ge_mul_qos_of_feasible hF
    rw [isFeasibleP1_def] at hF
    obtain ⟨hDec, _, hPow, hHar, hDim, hDR⟩ := hF
    have hAgg := aggregateRate_le_minCommon_add_sum_private
      cfg.channel alloc.wCommon alloc.wPrivate alloc.activeLeds cfg.noiseVar alloc.rCommon hK hDec
    rw [← ResourceAllocation.objRate_def] at hAgg
    change alloc.objRate cfg ≤
      sliceObj cfg alloc.activeLeds hK (alloc.wCommon, alloc.wPrivate) at hAgg
    refine ⟨?_, hAgg⟩
    change IsFeasibleSlice cfg alloc.activeLeds hK (alloc.wCommon, alloc.wPrivate)
    rw [isFeasibleSlice_def]
    exact ⟨hQoS.trans hAgg, hPow, hHar, hDim, hDR⟩
  have hSliceMax : ∀ a : Fin N → Bool, (S a).Nonempty →
      ∃ p ∈ S a, IsMaxOn (sliceObj cfg a hK) (S a) p :=
    fun a ha ↦ (isCompact_feasibleSlice cfg a hK hNoise).exists_isMaxOn ha
      (continuous_sliceObj cfg a hK hNoise).continuousOn
  let bestVal : (Fin N → Bool) → ℝ := fun a ↦
    if h : (S a).Nonempty then sliceObj cfg a hK (Classical.choose (hSliceMax a h)) else 0
  let A : Finset (Fin N → Bool) := Finset.univ.filter fun a ↦ (S a).Nonempty
  obtain ⟨alloc₀, hFeas₀⟩ := hFeas
  have hA : A.Nonempty :=
    ⟨alloc₀.activeLeds, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨(alloc₀.wCommon, alloc₀.wPrivate), (hP1ToSlice alloc₀ hFeas₀).1⟩⟩⟩
  obtain ⟨aStar, haStarMem, haStarMax⟩ := Finset.exists_mem_eq_sup' hA bestVal
  have hSStarNE : (S aStar).Nonempty := (Finset.mem_filter.mp haStarMem).2
  set pStar := Classical.choose (hSliceMax aStar hSStarNE)
  have hpStarFeas : IsFeasibleSlice cfg aStar hK pStar :=
    (Classical.choose_spec (hSliceMax aStar hSStarNE)).1
  rw [isFeasibleSlice_def, sliceObj_def] at hpStarFeas
  obtain ⟨rCommonStar, hDecStar, hQoSStar, hAggStar⟩ := exists_commonSplit_eq_minCommon
    cfg.channel pStar.1 pStar.2 aStar cfg.noiseVar cfg.minQoS hK hpStarFeas.1
  let allocStar : ResourceAllocation N K :=
    { wCommon := pStar.1, wPrivate := pStar.2, activeLeds := aStar, rCommon := rCommonStar }
  refine ⟨allocStar, ?_, ?_⟩
  · rw [isFeasibleP1_def]
    exact ⟨hDecStar, hQoSStar, hpStarFeas.2.1, hpStarFeas.2.2.1, hpStarFeas.2.2.2.1,
      hpStarFeas.2.2.2.2⟩
  · intro alloc hF
    obtain ⟨hpMem, hObjLe⟩ := hP1ToSlice alloc hF
    have haMem : alloc.activeLeds ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(alloc.wCommon, alloc.wPrivate), hpMem⟩⟩
    have haNE : (S alloc.activeLeds).Nonempty := (Finset.mem_filter.mp haMem).2
    have hpSliceMax := (Classical.choose_spec (hSliceMax alloc.activeLeds haNE)).2
    have hSliceLe :
        sliceObj cfg alloc.activeLeds hK (alloc.wCommon, alloc.wPrivate) ≤
          bestVal alloc.activeLeds := by
      simp only [bestVal, haNE, ↓reduceDIte]; exact hpSliceMax hpMem
    have hBestLe : bestVal alloc.activeLeds ≤ bestVal aStar := by
      have hSupLe : bestVal alloc.activeLeds ≤ A.sup' hA bestVal := Finset.le_sup' bestVal haMem
      linarith [haStarMax]
    have hStarObj : allocStar.objRate cfg = bestVal aStar := by
      simp only [bestVal, hSStarNE, ↓reduceDIte]
      rw [ResourceAllocation.objRate_def, sliceObj_def]; exact hAggStar
    linarith

/-! ### Non-Convexity of Common-Stream Rate -/

/-- The common-stream achievable rate `commonRate` is not concave on any per-LED dynamic-range
box `{w | ∀ n, |w n| ≤ Xi}` (`0 < Xi`) whenever at least one active LED has a nonzero channel
gain `h ⟨0, hK⟩ ⟨0, hN⟩ ≠ 0` and strictly positive receiver noise variance. -/
theorem not_concaveOn_commonRate {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (h : Fin K → EuclideanSpace ℝ (Fin N)) (wPrivate : Fin K → EuclideanSpace ℝ (Fin N))
    (a : Fin N → Bool) (noiseVar : Fin K → ℝ) (Xi : ℝ)
    (hh : h ⟨0, hK⟩ ⟨0, hN⟩ ≠ 0) (ha : a ⟨0, hN⟩ = true)
    (hNoise : 0 < noiseVar ⟨0, hK⟩) (hXi : 0 < Xi) :
    ¬ ConcaveOn ℝ {w : EuclideanSpace ℝ (Fin N) | ∀ n : Fin N, |w n| ≤ Xi}
      (fun w ↦ commonRate h w wPrivate a noiseVar ⟨0, hK⟩) := by
  intro hConc
  let k0 : Fin K := ⟨0, hK⟩
  let n0 : Fin N := ⟨0, hN⟩
  let S : Set (EuclideanSpace ℝ (Fin N)) := {w : EuclideanSpace ℝ (Fin N) | ∀ n : Fin N, |w n| ≤ Xi}
  let e0 : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm (Pi.single (M := fun _ : Fin N ↦ ℝ) n0 (1 : ℝ))
  have hInner : ∀ t : ℝ, effectiveChannelInner (h k0) a (t • e0) = h k0 n0 * t := by
    intro t
    rw [effectiveChannelInner_def]
    have hterm : ∀ n : Fin N,
        h k0 n * (if a n then (1 : ℝ) else 0) * (t • e0) n =
          if n = n0 then h k0 n0 * t else 0 := by
      intro n
      have hcoord : (t • e0) n = if n = n0 then t else 0 := by simp [e0]
      rw [hcoord]
      rcases eq_or_ne n n0 with rfl | hne
      · rw [ha]; simp
      · simp [hne]
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n,
      Finset.sum_ite_eq' Finset.univ n0 (fun _ ↦ h k0 n0 * t)]
    simp
  let denom : ℝ :=
    (∑ j : Fin K, (effectiveChannelInner (h k0) a (wPrivate j)) ^ 2) + noiseVar k0
  have hDenomPos : 0 < denom := by
    have hInterf : 0 ≤ ∑ j : Fin K, (effectiveChannelInner (h k0) a (wPrivate j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let c : ℝ := (h k0 n0) ^ 2 / denom
  have hcPos : 0 < c := div_pos (sq_pos_of_ne_zero hh) hDenomPos
  let u : ℝ := min Xi (1 / Real.sqrt c)
  have huPos : 0 < u := lt_min hXi (one_div_pos.mpr (Real.sqrt_pos.mpr hcPos))
  have huXi : u ≤ Xi := min_le_left _ _
  have huSqrt : u ≤ 1 / Real.sqrt c := min_le_right _ _
  have h0Mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ S := fun n ↦ by simp [hXi.le]
  have huMem : u • e0 ∈ S := by
    intro n
    have hcoord : (u • e0) n = if n = n0 then u else 0 := by simp [e0]
    rw [hcoord]
    rcases eq_or_ne n n0 with rfl | hne
    · simpa [abs_of_pos huPos] using huXi
    · simp [hne, hXi.le]
  have hConcIneq := hConc.2 h0Mem huMem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hRate0 : commonRate h 0 wPrivate a noiseVar k0 = 0 := by
    rw [commonRate_def, commonSinr_def, effectiveChannelInner_def]; simp
  have hRateRay : ∀ t : ℝ,
      commonRate h (t • e0) wPrivate a noiseVar k0 = Real.logb 2 (1 + c * t ^ 2) := by
    intro t
    rw [commonRate_def, commonSinr_def, hInner t]
    congr 2
    change (h k0 n0 * t) ^ 2 / denom = ((h k0 n0) ^ 2 / denom) * t ^ 2
    ring
  have hMid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin N)) + (1 / 2 : ℝ) • (u • e0) =
      (u / 2) • e0 := by
    rw [smul_zero, zero_add, smul_smul]; congr 1; ring
  dsimp only at hConcIneq
  rw [hMid, hRate0, hRateRay u, hRateRay (u / 2)] at hConcIneq
  simp only [smul_eq_mul, Real.logb] at hConcIneq
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogIneq : Real.log (1 + c * u ^ 2) ≤ Real.log ((1 + c * (u / 2) ^ 2) ^ 2) := by
    have hMul := mul_le_mul_of_nonneg_left hConcIneq (by positivity : 0 ≤ 2 * Real.log 2)
    have hLHS : 2 * Real.log 2 * ((1 / 2 : ℝ) * (Real.log (1 + c * u ^ 2) / Real.log 2)) =
        Real.log (1 + c * u ^ 2) := by field_simp
    have hRHS : 2 * Real.log 2 * (Real.log (1 + c * (u / 2) ^ 2) / Real.log 2) =
        Real.log ((1 + c * (u / 2) ^ 2) ^ 2) := by
      rw [Real.log_pow]; push_cast; field_simp
    linarith
  have hPoly : 1 + c * u ^ 2 ≤ (1 + c * (u / 2) ^ 2) ^ 2 :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hLogIneq
  set z : ℝ := c * u ^ 2
  have hzPos : 0 < z := mul_pos hcPos (sq_pos_of_pos huPos)
  have hzLeOne : z ≤ 1 := by
    have huSq : u ^ 2 ≤ (1 / Real.sqrt c) ^ 2 := sq_le_sq' (by linarith) huSqrt
    have hInvSq : (1 / Real.sqrt c) ^ 2 = 1 / c := by
      rw [one_div, inv_pow, Real.sq_sqrt hcPos.le, one_div]
    calc
      z = c * u ^ 2 := rfl
      _ ≤ c * (1 / Real.sqrt c) ^ 2 := mul_le_mul_of_nonneg_left huSq hcPos.le
      _ = c * (1 / c) := by rw [hInvSq]
      _ = 1 := mul_one_div_cancel hcPos.ne'
  have hzSqLe : z ^ 2 ≤ z := by nlinarith
  have hExpand : (1 + c * (u / 2) ^ 2) ^ 2 = 1 + z / 2 + z ^ 2 / 16 := by simp only [z]; ring
  linarith

/-! ### NP-Hardness Reduction from Two-Way Partition -/

/-- Channel gain entry `(k, m)` for the three-user, `4 * N`-LED two-way `Partition` reduction
gadget. -/
def partitionChannelCoord {N : ℕ} (d : Fin N → ℕ) (k : Fin 3) (m : Fin (4 * N)) : ℝ :=
  let S : ℝ := (∑ n : Fin N, d n : ℕ)
  let M : ℝ := 10 * (S + 1)
  if h1 : m.val < N then
    match k with
    | 0 => 2 * (N : ℝ) * M + 2 * (N : ℝ) * (d ⟨m.val, h1⟩ : ℝ)
    | 1 => 2 * (N : ℝ) * M + S - 2 * (N : ℝ) * (d ⟨m.val, h1⟩ : ℝ)
    | 2 => 2 * (N : ℝ) * M
  else if m.val < 3 * N then
    match k with
    | 0 => 2 * (N : ℝ) * M
    | 1 => 2 * (N : ℝ) * M + S
    | 2 => 2 * (N : ℝ) * M + S
  else
    match k with
    | 0 => 0
    | 1 => S
    | 2 => 0

/-- Definitional unfolding of `partitionChannelCoord`. -/
theorem partitionChannelCoord_def {N : ℕ} (d : Fin N → ℕ) (k : Fin 3) (m : Fin (4 * N)) :
    partitionChannelCoord d k m =
      let S : ℝ := (∑ n : Fin N, d n : ℕ)
      let M : ℝ := 10 * (S + 1)
      if h1 : m.val < N then
        match k with
        | 0 => 2 * (N : ℝ) * M + 2 * (N : ℝ) * (d ⟨m.val, h1⟩ : ℝ)
        | 1 => 2 * (N : ℝ) * M + S - 2 * (N : ℝ) * (d ⟨m.val, h1⟩ : ℝ)
        | 2 => 2 * (N : ℝ) * M
      else if m.val < 3 * N then
        match k with
        | 0 => 2 * (N : ℝ) * M
        | 1 => 2 * (N : ℝ) * M + S
        | 2 => 2 * (N : ℝ) * M + S
      else
        match k with
        | 0 => 0
        | 1 => S
        | 2 => 0 :=
  rfl

/-- Three-user, `4 * N`-LED OWC configuration encoding an instance `d : Fin N → ℕ` of the
two-way `Partition` problem into feasibility of the joint dimming and RSMA resource allocation
problem. -/
noncomputable def partitionConfig {N : ℕ} (d : Fin N → ℕ) : OWCConfig (4 * N) 3 :=
  let S : ℝ := (∑ n : Fin N, d n : ℕ)
  let M : ℝ := 10 * (S + 1)
  { channel := fun k ↦ (WithLp.equiv 2 (Fin (4 * N) → ℝ)).symm (partitionChannelCoord d k)
    noiseVar := fun _ ↦ 1
    iLow := 0, iHigh := 2, dimming := 1 / 2, minQoS := 0
    powerBudget := 6 * (N : ℝ)
    minHarvestedPower :=
      (4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S) *
        Real.log (1 + (6 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S))
    fillFactor := 1, thermalVoltage := 1, darkSatCurrent := 1, ampFactor := 1, convFactor := 1 }

/-- Definitional unfolding of `partitionConfig`. -/
theorem partitionConfig_def {N : ℕ} (d : Fin N → ℕ) :
    partitionConfig d =
      let S : ℝ := (∑ n : Fin N, d n : ℕ)
      let M : ℝ := 10 * (S + 1)
      { channel := fun k ↦ (WithLp.equiv 2 (Fin (4 * N) → ℝ)).symm (partitionChannelCoord d k)
        noiseVar := fun _ ↦ 1
        iLow := 0, iHigh := 2, dimming := 1 / 2, minQoS := 0
        powerBudget := 6 * (N : ℝ)
        minHarvestedPower :=
          (4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S) *
            Real.log (1 + (6 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S))
        fillFactor := 1, thermalVoltage := 1, darkSatCurrent := 1
        ampFactor := 1, convFactor := 1 } :=
  rfl

private lemma sum_fin_four_mul {M₀ : Type*} [AddCommMonoid M₀] (N : ℕ) (g : Fin (4 * N) → M₀) :
    (∑ m : Fin (4 * N), g m) =
      (∑ i : Fin N, g ⟨i.val, by omega⟩) +
      (∑ j : Fin (2 * N), g ⟨N + j.val, by omega⟩) +
      (∑ l : Fin N, g ⟨3 * N + l.val, by omega⟩) := by
  have h : ∀ K₀ : ℕ, ∀ (f : Fin K₀ → M₀) (a b : ℕ) (hab : K₀ = a + b),
      (∑ m : Fin K₀, f m) =
        (∑ i : Fin a, f ⟨i.val, by omega⟩) + (∑ j : Fin b, f ⟨a + j.val, by omega⟩) := by
    intro K₀ f a b hab; subst hab; rw [Fin.sum_univ_add]; rfl
  rw [h (4 * N) g (3 * N) N (by omega),
    h (3 * N) (fun m ↦ g ⟨m.val, by omega⟩) N (2 * N) (by omega)]

private lemma partitionConfig_iDC {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ) :
    (partitionConfig d).iDC = 1 := by
  rw [OWCConfig.iDC_def, partitionConfig_def, jdBiasCurrent_def, jdReferenceBias_def,
    jdActiveLedTarget_def]
  have hFloor : ⌊(1 / 2 : ℝ) * ((4 * N : ℕ) : ℝ) + 1 / 2⌋ = ((2 * N : ℕ) : ℤ) := by
    have hEq : (1 / 2 : ℝ) * ((4 * N : ℕ) : ℝ) + 1 / 2 = (((2 * N : ℕ) : ℤ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hEq, Int.floor_intCast_add]; norm_num
  rw [hFloor]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast; field_simp; ring

private lemma partitionChannelCoord_mid {N : ℕ} (d : Fin N → ℕ) (k : Fin 3) (j : Fin (2 * N)) :
    partitionChannelCoord d k ⟨N + j.val, by omega⟩ =
      match k with
      | 0 => 2 * (N : ℝ) * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1))
      | 1 => 2 * (N : ℝ) * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) +
          ((∑ n : Fin N, d n : ℕ) : ℝ)
      | 2 => 2 * (N : ℝ) * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) +
          ((∑ n : Fin N, d n : ℕ) : ℝ) := by
  simp only [partitionChannelCoord_def]; split_ifs <;> [omega; rfl; omega]

private lemma partitionChannelCoord_hi {N : ℕ} (d : Fin N → ℕ) (k : Fin 3) (l : Fin N) :
    partitionChannelCoord d k ⟨3 * N + l.val, by omega⟩ =
      match k with | 0 => 0 | 1 => ((∑ n : Fin N, d n : ℕ) : ℝ) | 2 => 0 := by
  simp only [partitionChannelCoord_def]; split_ifs <;> [omega; omega; rfl]

private lemma partitionConfig_channel_sum {N : ℕ} (d : Fin N → ℕ) (k : Fin 3) :
    ∑ m : Fin (4 * N), (partitionConfig d).channel k m =
      6 * (N : ℝ) ^ 2 * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) +
        2 * (N : ℝ) * ((∑ n : Fin N, d n : ℕ) : ℝ) := by
  rw [partitionConfig_def]
  change ∑ m : Fin (4 * N), partitionChannelCoord d k m = _
  rw [sum_fin_four_mul N]
  have h1 : ∀ i : Fin N, partitionChannelCoord d k ⟨i.val, by omega⟩ =
      match k with
      | 0 => 2 * (N : ℝ) * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) + 2 * (N : ℝ) * (d i : ℝ)
      | 1 => 2 * (N : ℝ) * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) +
          ((∑ n : Fin N, d n : ℕ) : ℝ) - 2 * (N : ℝ) * (d i : ℝ)
      | 2 => 2 * (N : ℝ) * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) := by
    intro i; simp [partitionChannelCoord_def, i.isLt]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i,
    Finset.sum_congr rfl fun j _ ↦ partitionChannelCoord_mid d k j,
    Finset.sum_congr rfl fun l _ ↦ partitionChannelCoord_hi d k l]
  fin_cases k <;>
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      push_cast; ring

private lemma card_fin_filter_lt (M₀ K₀ : ℕ) (h : K₀ ≤ M₀) :
    (Finset.univ.filter fun j : Fin M₀ ↦ j.val < K₀).card = K₀ := by
  have hEq : (Finset.univ.filter fun j : Fin M₀ ↦ j.val < K₀) =
      (Finset.range K₀).attachFin (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) h) := by
    ext ⟨m, hm⟩; simp
  rw [hEq, Finset.card_attachFin, Finset.card_range]

private lemma partition_actSum_eq {N : ℕ} (d : Fin N → ℕ) (a : Fin (4 * N) → Bool) :
    let E : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ a ⟨i.val, by omega⟩ = true
    let k₂ : ℕ :=
      (Finset.univ.filter fun j : Fin (2 * N) ↦ a ⟨N + j.val, by omega⟩ = true).card
    let k₃ : ℕ :=
      (Finset.univ.filter fun l : Fin N ↦ a ⟨3 * N + l.val, by omega⟩ = true).card
    let S : ℝ := ((∑ n : Fin N, d n : ℕ) : ℝ)
    let M : ℝ := 10 * (S + 1)
    (∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) * (partitionConfig d).channel 0 m =
      ((E.card + k₂ : ℕ) : ℝ) * (2 * (N : ℝ) * M) +
        2 * (N : ℝ) * ((∑ i ∈ E, d i : ℕ) : ℝ)) ∧
    (∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) * (partitionConfig d).channel 1 m =
      ((E.card + k₂ : ℕ) : ℝ) * (2 * (N : ℝ) * M + S) -
        2 * (N : ℝ) * ((∑ i ∈ E, d i : ℕ) : ℝ) + (k₃ : ℝ) * S) ∧
    (∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) * (partitionConfig d).channel 2 m =
      ((E.card + k₂ : ℕ) : ℝ) * (2 * (N : ℝ) * M) + (k₂ : ℝ) * S) := by
  intro E k₂ k₃ S M
  have hActSum : ∀ k : Fin 3,
      ∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) * (partitionConfig d).channel k m =
        (∑ i : Fin N, (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) *
          partitionChannelCoord d k ⟨i.val, by omega⟩) +
        (∑ j : Fin (2 * N), (if a ⟨N + j.val, by omega⟩ then (1 : ℝ) else 0) *
          partitionChannelCoord d k ⟨N + j.val, by omega⟩) +
        (∑ l : Fin N, (if a ⟨3 * N + l.val, by omega⟩ then (1 : ℝ) else 0) *
          partitionChannelCoord d k ⟨3 * N + l.val, by omega⟩) := by
    intro k; rw [partitionConfig_def]
    change ∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) * partitionChannelCoord d k m = _
    exact sum_fin_four_mul N _
  have hk1 : (∑ i : Fin N, if a ⟨i.val, by omega⟩ = true then (1 : ℝ) else 0) =
      (E.card : ℝ) := by rw [Finset.sum_boole]
  have hk2 : (∑ j : Fin (2 * N),
      if a ⟨N + j.val, by omega⟩ = true then (1 : ℝ) else 0) = (k₂ : ℝ) := by
    rw [Finset.sum_boole]
  have hk3 : (∑ l : Fin N,
      if a ⟨3 * N + l.val, by omega⟩ = true then (1 : ℝ) else 0) = (k₃ : ℝ) := by
    rw [Finset.sum_boole]
  have hSumE : (∑ i : Fin N, if a ⟨i.val, by omega⟩ = true then (d i : ℝ) else 0) =
      ((∑ i ∈ E, d i : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]; simp only [Nat.cast_sum]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hActSum 0]
    have hG1 : ∀ i : Fin N, (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) *
        partitionChannelCoord d 0 ⟨i.val, by omega⟩ =
        (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) * (2 * (N : ℝ) * M) +
        2 * (N : ℝ) * (if a ⟨i.val, by omega⟩ then (d i : ℝ) else 0) := by
      intro i; simp only [partitionChannelCoord_def, i.isLt, ↓reduceDIte]; split_ifs <;> simp [S, M]
    simp_rw [partitionChannelCoord_mid, partitionChannelCoord_hi, mul_zero, Finset.sum_const_zero,
      add_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hG1 i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hk1, hk2, hSumE]
    dsimp only [S, M]; push_cast; ring
  · rw [hActSum 1]
    have hG1 : ∀ i : Fin N, (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) *
        partitionChannelCoord d 1 ⟨i.val, by omega⟩ =
        (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) * (2 * (N : ℝ) * M + S) -
        2 * (N : ℝ) * (if a ⟨i.val, by omega⟩ then (d i : ℝ) else 0) := by
      intro i; simp only [partitionChannelCoord_def, i.isLt, ↓reduceDIte]; split_ifs <;> simp [S, M]
    simp_rw [partitionChannelCoord_mid, partitionChannelCoord_hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hG1 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hk1, hk2, hk3, hSumE]
    dsimp only [S, M]; push_cast; ring
  · rw [hActSum 2]
    have hG1 : ∀ i : Fin N, (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) *
        partitionChannelCoord d 2 ⟨i.val, by omega⟩ =
        (if a ⟨i.val, by omega⟩ then (1 : ℝ) else 0) * (2 * (N : ℝ) * M) := by
      intro i; simp [partitionChannelCoord_def, i.isLt, S, M]
    simp_rw [partitionChannelCoord_mid, partitionChannelCoord_hi, mul_zero, Finset.sum_const_zero,
      add_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hG1 i, ← Finset.sum_mul, ← Finset.sum_mul, hk1, hk2]
    dsimp only [S, M]; push_cast; ring

private lemma partitionConfig_c6_iff {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ)
    (a : Fin (4 * N) → Bool) :
    ((activeLedCount a : ℝ) * ((partitionConfig d).iDC - (partitionConfig d).iLow) /
        (((4 * N : ℕ) : ℝ) *
          (jdReferenceBias (partitionConfig d).iLow (partitionConfig d).iHigh -
            (partitionConfig d).iLow)) = (partitionConfig d).dimming) ↔
      activeLedCount a = 2 * N := by
  have h4N : 1 ≤ 4 * N := by omega
  have heta : 1 / (2 * ((4 * N : ℕ) : ℝ)) ≤ (partitionConfig d).dimming := by
    rw [partitionConfig_def]
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [c6_iff_activeLedCount_eq (partitionConfig d) a h4N heta
    (by rw [partitionConfig_def]; norm_num)]
  have hTar : jdActiveLedTarget (partitionConfig d).dimming (4 * N) = ((2 * N : ℕ) : ℤ) := by
    rw [partitionConfig_def, jdActiveLedTarget_def]
    have hEq : (1 / 2 : ℝ) * ((4 * N : ℕ) : ℝ) + 1 / 2 =
        (((2 * N : ℕ) : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    rw [hEq, Int.floor_intCast_add]; norm_num
  rw [hTar, Int.cast_natCast, Nat.cast_inj]

private lemma partitionConfig_actCount_decomp {N : ℕ} (a : Fin (4 * N) → Bool) :
    activeLedCount a =
      (Finset.univ.filter fun i : Fin N ↦ a ⟨i.val, by omega⟩ = true).card +
      (Finset.univ.filter fun j : Fin (2 * N) ↦ a ⟨N + j.val, by omega⟩ = true).card +
      (Finset.univ.filter fun l : Fin N ↦ a ⟨3 * N + l.val, by omega⟩ = true).card := by
  rw [activeLedCount_def, sum_fin_four_mul N]; simp only [Finset.card_filter]

private lemma partitionConfig_harPower_eq {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ)
    (a : Fin (4 * N) → Bool) (k : Fin 3) :
    harvestedPower (partitionConfig d).fillFactor (partitionConfig d).thermalVoltage
        (partitionConfig d).darkSatCurrent (partitionConfig d).iDC (partitionConfig d).channel a k =
      (∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) * (partitionConfig d).channel k m) *
        Real.log (1 + (6 * (N : ℝ) ^ 2 * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) +
          2 * (N : ℝ) * ((∑ n : Fin N, d n : ℕ) : ℝ))) := by
  rw [harvestedPower_eq_mul_log, partitionConfig_iDC hN d]
  have hF : (partitionConfig d).fillFactor = 1 ∧ (partitionConfig d).thermalVoltage = 1 ∧
      (partitionConfig d).darkSatCurrent = 1 := by rw [partitionConfig_def]; exact ⟨rfl, rfl, rfl⟩
  rw [hF.1, hF.2.1, hF.2.2]
  have hCS : (∑ m : Fin (4 * N), (partitionConfig d).channel k m * 1) / 1 =
      6 * (N : ℝ) ^ 2 * (10 * (((∑ n : Fin N, d n : ℕ) : ℝ) + 1)) +
        2 * (N : ℝ) * ((∑ n : Fin N, d n : ℕ) : ℝ) := by
    simp only [mul_one, div_one]; exact partitionConfig_channel_sum d k
  rw [hCS]; ring

private lemma partitionConfig_har_log_pos {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ) :
    let S : ℝ := ((∑ n : Fin N, d n : ℕ) : ℝ)
    let M : ℝ := 10 * (S + 1)
    0 < Real.log (1 + (6 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S)) := by
  intro S M
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hM : 0 < M := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Real.log_pos ?_
  linarith [show 0 < 6 * (N : ℝ) ^ 2 * M by positivity, show 0 ≤ 2 * (N : ℝ) * S by positivity]

private lemma exists_feasibleP1_partitionConfig_mp {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ) :
    (∃ alloc : ResourceAllocation (4 * N) 3, IsFeasibleP1 (partitionConfig d) alloc) →
      ∃ E : Finset (Fin N), ∑ n ∈ E, d n = ∑ n ∈ Eᶜ, d n := by
  set S : ℝ := ((∑ n : Fin N, d n : ℕ) : ℝ)
  set M : ℝ := 10 * (S + 1)
  have hSnonneg : 0 ≤ S := Nat.cast_nonneg _
  have hMpos : 0 < M := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLogPos := partitionConfig_har_log_pos hN d
  have hMinHarVal : (partitionConfig d).minHarvestedPower =
      (4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S) *
        Real.log (1 + (6 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S)) := by rw [partitionConfig_def]
  rintro ⟨alloc, hFeas⟩
  rw [isFeasibleP1_def] at hFeas; obtain ⟨_, _, _, hHar, hDim, _⟩ := hFeas
  set a := alloc.activeLeds
  have hCount : activeLedCount a = 2 * N := (partitionConfig_c6_iff hN d a).mp hDim
  let E : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ a ⟨i.val, by omega⟩ = true
  let k₂ : ℕ := (Finset.univ.filter fun j : Fin (2 * N) ↦ a ⟨N + j.val, by omega⟩ = true).card
  let k₃ : ℕ := (Finset.univ.filter fun l : Fin N ↦ a ⟨3 * N + l.val, by omega⟩ = true).card
  have hSumCounts : E.card + k₂ + k₃ = 2 * N := by
    rw [← partitionConfig_actCount_decomp a]; exact hCount
  obtain ⟨hSum0, hSum1, hSum2⟩ := partition_actSum_eq d a
  have hHar2 : 4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S ≤
      ((E.card + k₂ : ℕ) : ℝ) * (2 * (N : ℝ) * M) + (k₂ : ℝ) * S := by
    have h2 := hHar 2
    rw [ResourceAllocation.harPower_def, partitionConfig_harPower_eq hN d a 2, hMinHarVal,
      mul_le_mul_iff_left₀ hLogPos, hSum2] at h2; exact h2
  have hk12Eq : E.card + k₂ = 2 * N := by
    by_contra hne
    have hle1 : ((E.card + k₂ : ℕ) : ℝ) ≤ 2 * (N : ℝ) - 1 := by
      have h' : ((E.card + k₂ + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : E.card + k₂ + 1 ≤ 2 * N)
      push_cast at h'; rw [Nat.cast_add]; linarith
    have hle2 : (k₂ : ℝ) ≤ 2 * (N : ℝ) := by
      have h' : (k₂ : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : k₂ ≤ 2 * N)
      push_cast at h'; exact h'
    have hBound : ((E.card + k₂ : ℕ) : ℝ) * (2 * (N : ℝ) * M) + (k₂ : ℝ) * S ≤
        (2 * (N : ℝ) - 1) * (2 * (N : ℝ) * M) + 2 * (N : ℝ) * S :=
      add_le_add (mul_le_mul_of_nonneg_right hle1 (by positivity))
        (mul_le_mul_of_nonneg_right hle2 hSnonneg)
    have hGap : (2 * (N : ℝ) - 1) * (2 * (N : ℝ) * M) + 2 * (N : ℝ) * S =
        4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S - (N : ℝ) * (2 * M - S) := by ring
    have hGapPos : 0 < (N : ℝ) * (2 * M - S) := mul_pos hNpos (by dsimp [M]; linarith)
    linarith
  have hk12R : ((E.card + k₂ : ℕ) : ℝ) = 2 * (N : ℝ) := by exact_mod_cast hk12Eq
  have hk3R : (k₃ : ℝ) = 0 := by exact_mod_cast (by omega : k₃ = 0)
  have hHar0 : 4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S ≤
      4 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * ((∑ i ∈ E, d i : ℕ) : ℝ) := by
    have h0 := hHar 0
    rw [ResourceAllocation.harPower_def, partitionConfig_harPower_eq hN d a 0, hMinHarVal,
      mul_le_mul_iff_left₀ hLogPos, hSum0, hk12R] at h0; linarith
  have hHar1 : 4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S ≤
      4 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S - 2 * (N : ℝ) * ((∑ i ∈ E, d i : ℕ) : ℝ) := by
    have h1 := hHar 1
    rw [ResourceAllocation.harPower_def, partitionConfig_harPower_eq hN d a 1, hMinHarVal,
      mul_le_mul_iff_left₀ hLogPos, hSum1, hk12R, hk3R] at h1; linarith
  have hEqR : 2 * ((∑ i ∈ E, d i : ℕ) : ℝ) = S :=
    le_antisymm (le_of_mul_le_mul_left (by linarith) hNpos)
      (le_of_mul_le_mul_left (by linarith) hNpos)
  have hEqNat : 2 * ∑ i ∈ E, d i = ∑ i : Fin N, d i := by dsimp [S] at hEqR; exact_mod_cast hEqR
  have hCompl := Finset.sum_add_sum_compl E d; exact ⟨E, by omega⟩

private lemma exists_feasibleP1_partitionConfig_mpr {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ) :
    (∃ E : Finset (Fin N), ∑ n ∈ E, d n = ∑ n ∈ Eᶜ, d n) →
      ∃ alloc : ResourceAllocation (4 * N) 3, IsFeasibleP1 (partitionConfig d) alloc := by
  set S : ℝ := ((∑ n : Fin N, d n : ℕ) : ℝ); set M : ℝ := 10 * (S + 1)
  have hSnonneg : 0 ≤ S := Nat.cast_nonneg _
  have hLogPos := partitionConfig_har_log_pos hN d
  have hiDC : (partitionConfig d).iDC = 1 := partitionConfig_iDC hN d
  have hMinHarVal : (partitionConfig d).minHarvestedPower =
      (4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S) *
        Real.log (1 + (6 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S)) := by rw [partitionConfig_def]
  rintro ⟨E, hPart⟩
  have hCardLe : E.card ≤ N := (Finset.card_le_univ E).trans_eq (Fintype.card_fin N)
  have hEqNat : 2 * ∑ i ∈ E, d i = ∑ i : Fin N, d i := by
    have hCompl := Finset.sum_add_sum_compl E d; omega
  have hEqR : 2 * ((∑ i ∈ E, d i : ℕ) : ℝ) = S := by dsimp [S]; exact_mod_cast hEqNat
  let a : Fin (4 * N) → Bool := fun m ↦
    if h1 : m.val < N then decide (⟨m.val, h1⟩ ∈ E)
    else if m.val < 3 * N then decide (m.val - N < 2 * N - E.card) else false
  let alloc : ResourceAllocation (4 * N) 3 :=
    { wCommon := 0, wPrivate := fun _ ↦ 0, activeLeds := a, rCommon := fun _ ↦ 0 }
  have hFilter1 : (Finset.univ.filter fun i : Fin N ↦ a ⟨i.val, by omega⟩ = true) = E := by
    ext i; simp [a]
  have hFilter2 : (Finset.univ.filter fun j : Fin (2 * N) ↦
      a ⟨N + j.val, by omega⟩ = true).card = 2 * N - E.card := by
    have hEq : (Finset.univ.filter fun j : Fin (2 * N) ↦ a ⟨N + j.val, by omega⟩ = true) =
        (Finset.univ.filter fun j : Fin (2 * N) ↦ j.val < 2 * N - E.card) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
      split_ifs <;> first | omega | simp
    rw [hEq]; exact card_fin_filter_lt (2 * N) (2 * N - E.card) (by omega)
  have hFilter3 : (Finset.univ.filter fun l : Fin N ↦
      a ⟨3 * N + l.val, by omega⟩ = true).card = 0 := by
    have hEq : (Finset.univ.filter fun l : Fin N ↦ a ⟨3 * N + l.val, by omega⟩ = true) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, a]; split_ifs <;> first | omega | decide
    rw [hEq, Finset.card_empty]
  have hCount : activeLedCount a = 2 * N := by
    rw [partitionConfig_actCount_decomp a, hFilter1, hFilter2, hFilter3]; omega
  obtain ⟨hSum0, hSum1, hSum2⟩ := partition_actSum_eq d a
  have hk12R : (((Finset.univ.filter fun i : Fin N ↦ a ⟨i.val, by omega⟩ = true).card +
      (Finset.univ.filter fun j : Fin (2 * N) ↦ a ⟨N + j.val, by omega⟩ = true).card :
        ℕ) : ℝ) = 2 * (N : ℝ) := by
    rw [hFilter1, hFilter2]; exact_mod_cast (by omega : E.card + (2 * N - E.card) = 2 * N)
  have hHarAll : ∀ k : Fin 3,
      (partitionConfig d).minHarvestedPower ≤ alloc.harPower (partitionConfig d) k := by
    intro k
    rw [ResourceAllocation.harPower_def, partitionConfig_harPower_eq hN d a k, hMinHarVal,
      mul_le_mul_iff_left₀ hLogPos]
    have h4N2 : 2 * (N : ℝ) * (2 * (N : ℝ) * M) = 4 * (N : ℝ) ^ 2 * M := by ring
    have h2NE : 2 * (N : ℝ) * ((∑ i ∈ E, d i : ℕ) : ℝ) = (N : ℝ) * S := by rw [← hEqR]; ring
    fin_cases k <;> dsimp
    · rw [hSum0, hk12R, hFilter1]; linarith
    · rw [hSum1, hk12R, hFilter1, hFilter3]; simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith [show 2 * (N : ℝ) * (2 * (N : ℝ) * M + S) =
        4 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S by ring]
    · rw [hSum2, hk12R, hFilter2]
      linarith [mul_le_mul_of_nonneg_right (by
        exact_mod_cast (by omega : N ≤ 2 * N - E.card) : (N : ℝ) ≤ ((2 * N - E.card : ℕ) : ℝ))
        hSnonneg]
  refine ⟨alloc, ?_⟩; rw [isFeasibleP1_def]
  refine ⟨?_, ?_, ?_, hHarAll, (partitionConfig_c6_iff hN d a).mpr hCount, ?_⟩
  · exact (rsma_reduces_to_sdma (partitionConfig d).channel (fun _ ↦ 0) a
      (partitionConfig d).noiseVar (fun _ ↦ by rw [partitionConfig_def]; norm_num)).1
  · intro k
    have hPriv := privateRate_nonneg (partitionConfig d).channel (fun _ ↦ 0) a
      (partitionConfig d).noiseVar k (by rw [partitionConfig_def]; norm_num)
    have hMinQoS : (partitionConfig d).minQoS = 0 := by rw [partitionConfig_def]
    change 0 ≤ 0 + privateRate (partitionConfig d).channel (fun _ ↦ 0) a
        (partitionConfig d).noiseVar k; linarith
  · rw [ResourceAllocation.totPower_def, totalPower_def, totalDCPower_def, hiDC]
    have hAC : ∑ m : Fin (4 * N), (if a m then (1 : ℝ) else 0) *
        ((0 : EuclideanSpace ℝ (Fin (4 * N))) m +
          ∑ _k : Fin 3, (0 : EuclideanSpace ℝ (Fin (4 * N))) m) = 0 := by simp
    have hSumHar : 0 ≤ ∑ k : Fin 3,
        harvestedPower (partitionConfig d).fillFactor (partitionConfig d).thermalVoltage
          (partitionConfig d).darkSatCurrent 1 (partitionConfig d).channel a k :=
      Finset.sum_nonneg fun k _ ↦ by
        have hHk := (mul_nonneg (by positivity) hLogPos.le :
          0 ≤ (4 * (N : ℝ) ^ 2 * M + (N : ℝ) * S) *
            Real.log (1 + (6 * (N : ℝ) ^ 2 * M + 2 * (N : ℝ) * S))).trans
          (hMinHarVal ▸ hHarAll k)
        rwa [ResourceAllocation.harPower_def, hiDC] at hHk
    have hF : (partitionConfig d).ampFactor = 1 ∧ (partitionConfig d).convFactor = 1 ∧
        (partitionConfig d).powerBudget = 6 * (N : ℝ) := by
      rw [partitionConfig_def]; exact ⟨rfl, rfl, rfl⟩
    rw [hF.1, hF.2.1, hF.2.2, hAC, hCount]; push_cast; linarith
  · exact satisfiesDynamicRange_zero _ _ _ (by rw [hiDC, partitionConfig_def]; norm_num)
      (by rw [hiDC, partitionConfig_def]; norm_num)

/-- Feasibility of the `4 * N`-LED, 3-user OWC resource allocation problem on `partitionConfig d`
is equivalent to the existence of a two-way equal-sum partition of `d : Fin N → ℕ`. -/
theorem exists_feasibleP1_partitionConfig_iff {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ) :
    (∃ alloc : ResourceAllocation (4 * N) 3, IsFeasibleP1 (partitionConfig d) alloc) ↔
      ∃ E : Finset (Fin N), ∑ n ∈ E, d n = ∑ n ∈ Eᶜ, d n :=
  ⟨exists_feasibleP1_partitionConfig_mp hN d, exists_feasibleP1_partitionConfig_mpr hN d⟩

/-- Concrete non-vacuity witness: the `8`-LED, `3`-user OWC network
`partitionConfig (fun _ : Fin 2 ↦ 1)` admits a feasible joint-dimming RSMA resource allocation. -/
theorem exists_feasibleP1_partition_two :
    ∃ alloc : ResourceAllocation 8 3,
      IsFeasibleP1 (partitionConfig (fun _ : Fin 2 ↦ 1)) alloc := by
  refine (exists_feasibleP1_partitionConfig_iff (by omega : 0 < 2)
    (fun _ : Fin 2 ↦ 1)).mpr ⟨{0}, ?_⟩
  decide

end Papers.arxiv_2402_16629
