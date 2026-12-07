module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Seyyed Shaho Alaviani,
   Olugbenga Moses Anubi, "Distributed Model-Predictive Energy Management Strategy for Shipboard
   Power Systems Considering Battery Degradation", arXiv:2407.14917,
   https://arxiv.org/abs/2407.14917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14917.CentralizedMPC

import Mathlib.Tactic.FinCases

/-!
# Single-Node Power-Sharing Trade-Offs, ZOH Degradation Bridge, and Pulsed-Load Witness

Formalization in Lean with standard Lean axioms of the single-PGM / single-PCM simulation
comparative statics, zero-order-hold (ZOH) continuous-time battery current energy and Arrhenius
capacity-loss percentage bounds, closed-form interior optimal power split, and a concrete
five-step pulsed-power-load active-ramp shipboard power system (SPS) witness.

## Main declarations

- **Single-node feasibility, quadratic objective, and delivered energy**: `singleNodeFeasibleSet`,
  `mem_singleNodeFeasibleSet_smul_oneVec_iff_mem_mpcFeasibleSet`, `singleNodeQuadObj`,
  `singleNodeQuadObj_eq_quadMPCObjective`, `discreteDeliveredEnergy`,
  `discreteDeliveredEnergy_add_eq_of_mem`.
- **Two-weight trade-off comparative statics**: `two_weight_tradeoff_ineq`,
  `batteryNormSq_anti_gamma`, `generatorDeviationSq_mono_gamma`, `generatorDeviationSq_anti_beta`,
  `batteryNormSq_mono_beta`, `discreteDeliveredEnergy_generator_mono_gamma_of_vecLe`,
  `discreteDeliveredEnergy_generator_anti_gamma_of_vecLe`,
  `discreteDeliveredEnergy_generator_mono_gamma_fin1_of_nonneg_sub`,
  `discreteDeliveredEnergy_generator_anti_gamma_fin1_of_nonneg_sub`.
- **ZOH continuous-time battery current and Arrhenius capacity loss %**: `zohHorizonSignal`,
  `zohBatteryCurrent`, `ahThroughput_zohBatteryCurrent_eq`,
  `truncatedL2EnergySq_zohBatteryCurrent_eq`, `arrheniusCapacityLoss_zohBatteryCurrent_eq`,
  `capacityLossPct_zohBatteryCurrent_eq`, `capacityLossPct_zohBatteryCurrent_le_l2_bound`,
  `capacityLossPct_l2_bound_anti_gamma`.
- **Interior closed-form power split and concrete pulsed-load witness**: `interiorPowerSplitB`,
  `interiorPowerSplitG`, `interiorPowerSplit_isMinOn_univ`, `interiorPowerSplitG_zero_gamma`,
  `exists_pulsedLoad_activeRamp_tradeoff_witness`.

## Source correspondence

In `main.tex` (`arXiv:2407.14917v2`):
- Section 5 (`\label{Sec: Simulation}`, lines 219–252):
  - Single-PGM / single-PCM energy conservation and weight trade-offs (Figs. 4–5,
    `\label{P_batt vs Weights}`, `\label{Gen_Power vs Weights}`): `singleNodeFeasibleSet`,
    `singleNodeQuadObj`, `discreteDeliveredEnergy`, `discreteDeliveredEnergy_add_eq_of_mem`,
    `two_weight_tradeoff_ineq`, `batteryNormSq_anti_gamma`, `generatorDeviationSq_mono_gamma`,
    `generatorDeviationSq_anti_beta`, `batteryNormSq_mono_beta`, and delivered-energy monotonicity
    corollaries.
  - ZOH continuous-time bridge to Eq. (4) capacity loss % (Fig. 6, `\label{Cap_loss vs Beta}`):
    `zohHorizonSignal`, `zohBatteryCurrent`, `ahThroughput_zohBatteryCurrent_eq`,
    `truncatedL2EnergySq_zohBatteryCurrent_eq`, `arrheniusCapacityLoss_zohBatteryCurrent_eq`,
    `capacityLossPct_zohBatteryCurrent_eq`, `capacityLossPct_zohBatteryCurrent_le_l2_bound`,
    `capacityLossPct_l2_bound_anti_gamma`.
  - Five-step (`h = 5`) pulsed-power-load active-ramp trade-off witness:
    `exists_pulsedLoad_activeRamp_tradeoff_witness`.
- Section 6 (`\label{Sec: Conclusion}`, lines 253–257):
  - Synthesis of generator rated tracking, battery $\mathcal{L}_2$ degradation heuristic, and
    optimal power-sharing trade-off: `interiorPowerSplitB`, `interiorPowerSplitG`,
    `interiorPowerSplit_isMinOn_univ`, `interiorPowerSplitG_zero_gamma`, and
    `exists_pulsedLoad_activeRamp_tradeoff_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14917

/-! ### Single-node feasibility, quadratic objective, and delivered horizon energy -/

/-- Feasible generator-battery power profile pairs `(pG, pB) ∈ xG ×ˢ xB` satisfying horizon-wide
power balance `pG + pB = pL` for a single PGM and a single PCM. -/
def singleNodeFeasibleSet {h : ℕ} (xG xB : Set (EuclideanSpace ℝ (Fin h)))
    (pL : EuclideanSpace ℝ (Fin h)) :
    Set (EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) :=
  {z | z.1 ∈ xG ∧ z.2 ∈ xB ∧ z.1 + z.2 = pL}
theorem singleNodeFeasibleSet_def {h : ℕ} (xG xB : Set (EuclideanSpace ℝ (Fin h)))
    (pL : EuclideanSpace ℝ (Fin h)) :
    singleNodeFeasibleSet xG xB pL = {z | z.1 ∈ xG ∧ z.2 ∈ xB ∧ z.1 + z.2 = pL} := rfl
@[simp, grind =] theorem mem_singleNodeFeasibleSet_iff {h : ℕ}
    {xG xB : Set (EuclideanSpace ℝ (Fin h))} {pL : EuclideanSpace ℝ (Fin h)}
    {z : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)} :
    z ∈ singleNodeFeasibleSet xG xB pL ↔ z.1 ∈ xG ∧ z.2 ∈ xB ∧ z.1 + z.2 = pL := Iff.rfl

/-- Equivalence between `singleNodeFeasibleSet xG xB (pF • oneVec h)` and the `nG = 1, nB = 1`
specialization of `mpcFeasibleSet`. -/
theorem mem_singleNodeFeasibleSet_smul_oneVec_iff_mem_mpcFeasibleSet {h : ℕ}
    {xG xB : Set (EuclideanSpace ℝ (Fin h))} {pF : ℝ} {pG pB : EuclideanSpace ℝ (Fin h)} :
    (pG, pB) ∈ singleNodeFeasibleSet xG xB (pF • oneVec h) ↔
      ((fun _ : Fin 1 ↦ pG), (fun _ : Fin 1 ↦ pB)) ∈
        mpcFeasibleSet (fun _ : Fin 1 ↦ xG) (fun _ : Fin 1 ↦ xB) pF := by
  simp [mem_singleNodeFeasibleSet_iff, sub_eq_zero]

/-- Single-PGM / single-PCM quadratic MPC objective
`(β / 2) * ‖pG - pRated‖ ^ 2 + (γ / 2) * ‖pB‖ ^ 2`. -/
noncomputable def singleNodeQuadObj {h : ℕ} (β γ : ℝ) (pRated : EuclideanSpace ℝ (Fin h))
    (z : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) : ℝ :=
  (β / 2) * ‖z.1 - pRated‖ ^ 2 + (γ / 2) * ‖z.2‖ ^ 2
theorem singleNodeQuadObj_def {h : ℕ} (β γ : ℝ) (pRated : EuclideanSpace ℝ (Fin h))
    (z : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) :
    singleNodeQuadObj β γ pRated z = (β / 2) * ‖z.1 - pRated‖ ^ 2 + (γ / 2) * ‖z.2‖ ^ 2 := rfl
@[simp, grind =] theorem singleNodeQuadObj_apply {h : ℕ} (β γ : ℝ)
    (pRated : EuclideanSpace ℝ (Fin h)) (z : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)) :
    singleNodeQuadObj β γ pRated z = (β / 2) * ‖z.1 - pRated‖ ^ 2 + (γ / 2) * ‖z.2‖ ^ 2 := rfl

/-- Agreement of `singleNodeQuadObj` with the `nG = 1, nB = 1` specialization of
`quadMPCObjective`. -/
theorem singleNodeQuadObj_eq_quadMPCObjective {h : ℕ} (β γ : ℝ)
    (pRated pG pB : EuclideanSpace ℝ (Fin h)) :
    singleNodeQuadObj β γ pRated (pG, pB) =
      quadMPCObjective (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
        (fun _ : Fin 1 ↦ pRated) (fun _ : Fin 1 ↦ pG) (fun _ : Fin 1 ↦ pB) := by
  simp [singleNodeQuadObj, quadMPCObjective_apply]

/-- Total discrete energy $T_d \sum_{k=0}^{h-1} p_k$ delivered over horizon `h` at time step
`tD`. -/
noncomputable def discreteDeliveredEnergy {h : ℕ} (tD : ℝ) (p : EuclideanSpace ℝ (Fin h)) : ℝ :=
  tD * ∑ k : Fin h, p.ofLp k
theorem discreteDeliveredEnergy_def {h : ℕ} (tD : ℝ) (p : EuclideanSpace ℝ (Fin h)) :
    discreteDeliveredEnergy tD p = tD * ∑ k : Fin h, p.ofLp k := rfl
@[simp, grind =] theorem discreteDeliveredEnergy_zero_step {h : ℕ}
    (p : EuclideanSpace ℝ (Fin h)) : discreteDeliveredEnergy 0 p = 0 := by
  simp [discreteDeliveredEnergy]
@[simp, grind =] theorem discreteDeliveredEnergy_zero_vec {h : ℕ} (tD : ℝ) :
    discreteDeliveredEnergy tD (0 : EuclideanSpace ℝ (Fin h)) = 0 := by
  simp [discreteDeliveredEnergy]

/-- Additivity of `discreteDeliveredEnergy` with respect to horizon power profiles. -/
theorem discreteDeliveredEnergy_add {h : ℕ} (tD : ℝ) (p q : EuclideanSpace ℝ (Fin h)) :
    discreteDeliveredEnergy tD (p + q) =
      discreteDeliveredEnergy tD p + discreteDeliveredEnergy tD q := by
  simp only [discreteDeliveredEnergy_def, WithLp.ofLp_add, Pi.add_apply,
    Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `discreteDeliveredEnergy`. -/
theorem discreteDeliveredEnergy_smul {h : ℕ} (tD c : ℝ) (p : EuclideanSpace ℝ (Fin h)) :
    discreteDeliveredEnergy tD (c • p) = c * discreteDeliveredEnergy tD p := by
  simp only [discreteDeliveredEnergy_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Monotonicity of `discreteDeliveredEnergy` under componentwise inequality `VecLe` when
`0 ≤ tD`. -/
theorem discreteDeliveredEnergy_mono_of_vecLe {h : ℕ} {tD : ℝ} (htD : 0 ≤ tD)
    {p q : EuclideanSpace ℝ (Fin h)} (hpq : VecLe p q) :
    discreteDeliveredEnergy tD p ≤ discreteDeliveredEnergy tD q := by
  rw [discreteDeliveredEnergy_def, discreteDeliveredEnergy_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpq k) htD

/-- **Complementary discrete energy conservation**: for any feasible pair `(pG, pB)` balancing load
`pL`, generator and battery delivered energies sum to the load delivered energy. -/
theorem discreteDeliveredEnergy_add_eq_of_mem {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pG pB : EuclideanSpace ℝ (Fin h)} (hmem : (pG, pB) ∈ singleNodeFeasibleSet xG xB pL)
    (tD : ℝ) :
    discreteDeliveredEnergy tD pG + discreteDeliveredEnergy tD pB =
      discreteDeliveredEnergy tD pL := by
  rw [← discreteDeliveredEnergy_add, hmem.2.2]

/-! ### Two-weight trade-off comparative statics -/

private lemma singleNodeQuadObj_le_of_isMinOn {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pRated : EuclideanSpace ℝ (Fin h)} {β γ : ℝ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin h) × EuclideanSpace ℝ (Fin h)}
    (hz₁Min : IsMinOn (singleNodeQuadObj β γ pRated) (singleNodeFeasibleSet xG xB pL) z₁)
    (hz₂Mem : z₂ ∈ singleNodeFeasibleSet xG xB pL) :
    (β / 2) * ‖z₁.1 - pRated‖ ^ 2 + (γ / 2) * ‖z₁.2‖ ^ 2 ≤
      (β / 2) * ‖z₂.1 - pRated‖ ^ 2 + (γ / 2) * ‖z₂.2‖ ^ 2 := hz₁Min hz₂Mem

/-- **Two-weight revealed-preference trade-off inequality**: for any two minimizers `(pG₁, pB₁)`
under `(β₁, γ₁)` and `(pG₂, pB₂)` under `(β₂, γ₂)` on `singleNodeFeasibleSet xG xB pL`,
`(β₂ - β₁) * (‖pG₂ - pRated‖ ^ 2 - ‖pG₁ - pRated‖ ^ 2) +
  (γ₂ - γ₁) * (‖pB₂‖ ^ 2 - ‖pB₁‖ ^ 2) ≤ 0`. -/
theorem two_weight_tradeoff_ineq {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pRated : EuclideanSpace ℝ (Fin h)} {β₁ γ₁ β₂ γ₂ : ℝ}
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β₁ γ₁ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β₂ γ₂ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂)) :
    (β₂ - β₁) * (‖pG₂ - pRated‖ ^ 2 - ‖pG₁ - pRated‖ ^ 2) +
      (γ₂ - γ₁) * (‖pB₂‖ ^ 2 - ‖pB₁‖ ^ 2) ≤ 0 := by
  have h1 := singleNodeQuadObj_le_of_isMinOn hz₁Min hz₂Mem
  have h2 := singleNodeQuadObj_le_of_isMinOn hz₂Min hz₁Mem
  linarith

/-- **Battery usage decreases with battery penalty `γ`** at fixed generator penalty `β`: for
`γ₁ < γ₂`, `‖pB₂‖ ^ 2 ≤ ‖pB₁‖ ^ 2`. -/
theorem batteryNormSq_anti_gamma {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pRated : EuclideanSpace ℝ (Fin h)} {β γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β γ₁ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β γ₂ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂)) :
    ‖pB₂‖ ^ 2 ≤ ‖pB₁‖ ^ 2 := by
  have htrade := two_weight_tradeoff_ineq hz₁Mem hz₁Min hz₂Mem hz₂Min
  rw [sub_self, zero_mul, zero_add] at htrade
  have hdiff : 0 < γ₂ - γ₁ := sub_pos.mpr hγ
  nlinarith

/-- **Generator deviation from rated power increases with battery penalty `γ`** at fixed `0 < β`
and `0 ≤ γ₁ < γ₂`: `‖pG₁ - pRated‖ ^ 2 ≤ ‖pG₂ - pRated‖ ^ 2` and
`‖pL - pRated - pB₁‖ ^ 2 ≤ ‖pL - pRated - pB₂‖ ^ 2`. -/
theorem generatorDeviationSq_mono_gamma {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pRated : EuclideanSpace ℝ (Fin h)} {β γ₁ γ₂ : ℝ}
    (hβ : 0 < β) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β γ₁ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β γ₂ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂)) :
    ‖pG₁ - pRated‖ ^ 2 ≤ ‖pG₂ - pRated‖ ^ 2 ∧
      ‖pL - pRated - pB₁‖ ^ 2 ≤ ‖pL - pRated - pB₂‖ ^ 2 := by
  have hb := batteryNormSq_anti_gamma hγ hz₁Mem hz₁Min hz₂Mem hz₂Min
  have h1 := singleNodeQuadObj_le_of_isMinOn hz₁Min hz₂Mem
  have hγb : (γ₁ / 2) * ‖pB₂‖ ^ 2 ≤ (γ₁ / 2) * ‖pB₁‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hb (div_nonneg hγ₁ zero_le_two)
  have hg : ‖pG₁ - pRated‖ ^ 2 ≤ ‖pG₂ - pRated‖ ^ 2 := by nlinarith
  have heq₁ : pL - pRated - pB₁ = pG₁ - pRated := by rw [← hz₁Mem.2.2]; abel
  have heq₂ : pL - pRated - pB₂ = pG₂ - pRated := by rw [← hz₂Mem.2.2]; abel
  exact ⟨hg, by rwa [heq₁, heq₂]⟩

/-- **Generator deviation from rated power decreases with generator penalty `β`** at fixed battery
penalty `γ`: for `β₁ < β₂`, `‖pG₂ - pRated‖ ^ 2 ≤ ‖pG₁ - pRated‖ ^ 2`. -/
theorem generatorDeviationSq_anti_beta {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pRated : EuclideanSpace ℝ (Fin h)} {β₁ β₂ γ : ℝ} (hβ : β₁ < β₂)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β₁ γ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β₂ γ pRated)
      (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂)) :
    ‖pG₂ - pRated‖ ^ 2 ≤ ‖pG₁ - pRated‖ ^ 2 := by
  have htrade := two_weight_tradeoff_ineq hz₁Mem hz₁Min hz₂Mem hz₂Min
  rw [sub_self, zero_mul, add_zero] at htrade
  have hdiff : 0 < β₂ - β₁ := sub_pos.mpr hβ
  nlinarith

/-- **Battery usage increases with generator penalty `β`** at fixed `0 < γ` and `0 ≤ β₁ < β₂`:
`‖pB₁‖ ^ 2 ≤ ‖pB₂‖ ^ 2`. -/
theorem batteryNormSq_mono_beta {h : ℕ} {xG xB : Set (EuclideanSpace ℝ (Fin h))}
    {pL pRated : EuclideanSpace ℝ (Fin h)} {β₁ β₂ γ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) (hγ : 0 < γ)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β₁ γ pRated) (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β₂ γ pRated) (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂)) :
    ‖pB₁‖ ^ 2 ≤ ‖pB₂‖ ^ 2 := by
  have hg := generatorDeviationSq_anti_beta hβ hz₁Mem hz₁Min hz₂Mem hz₂Min
  have h1 := singleNodeQuadObj_le_of_isMinOn hz₁Min hz₂Mem
  have hβg : (β₁ / 2) * ‖pG₂ - pRated‖ ^ 2 ≤ (β₁ / 2) * ‖pG₁ - pRated‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hg (div_nonneg hβ₁ zero_le_two)
  nlinarith

/-- Opposite delivered-energy trends under componentwise generator increase `VecLe pG₁ pG₂` on
`singleNodeFeasibleSet xG xB pL` (`0 ≤ tD`). -/
theorem discreteDeliveredEnergy_generator_mono_gamma_of_vecLe {h : ℕ}
    {xG xB : Set (EuclideanSpace ℝ (Fin h))} {pL pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    {tD : ℝ} (htD : 0 ≤ tD) (hvec : VecLe pG₁ pG₂) :
    discreteDeliveredEnergy tD pG₁ ≤ discreteDeliveredEnergy tD pG₂ ∧
      discreteDeliveredEnergy tD pB₂ ≤ discreteDeliveredEnergy tD pB₁ := by
  have hG := discreteDeliveredEnergy_mono_of_vecLe htD hvec
  have hcons₁ := discreteDeliveredEnergy_add_eq_of_mem hz₁Mem tD
  have hcons₂ := discreteDeliveredEnergy_add_eq_of_mem hz₂Mem tD
  exact ⟨hG, by linarith⟩

/-- Opposite delivered-energy trends under componentwise generator decrease `VecLe pG₂ pG₁` on
`singleNodeFeasibleSet xG xB pL` (`0 ≤ tD`). -/
theorem discreteDeliveredEnergy_generator_anti_gamma_of_vecLe {h : ℕ}
    {xG xB : Set (EuclideanSpace ℝ (Fin h))} {pL pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    {tD : ℝ} (htD : 0 ≤ tD) (hvec : VecLe pG₂ pG₁) :
    discreteDeliveredEnergy tD pG₂ ≤ discreteDeliveredEnergy tD pG₁ ∧
      discreteDeliveredEnergy tD pB₁ ≤ discreteDeliveredEnergy tD pB₂ := by
  have hG := discreteDeliveredEnergy_mono_of_vecLe htD hvec
  have hcons₁ := discreteDeliveredEnergy_add_eq_of_mem hz₁Mem tD
  have hcons₂ := discreteDeliveredEnergy_add_eq_of_mem hz₂Mem tD
  exact ⟨hG, by linarith⟩

/-- Single-step (`h = 1`) delivered-energy trade-off above rated generator power
(`VecLe pRated pG₁`, `VecLe pRated pG₂`): increasing `γ` increases generator delivered energy and
decreases battery delivered energy. -/
theorem discreteDeliveredEnergy_generator_mono_gamma_fin1_of_nonneg_sub
    {xG xB : Set (EuclideanSpace ℝ (Fin 1))} {pL pRated : EuclideanSpace ℝ (Fin 1)}
    {β γ₁ γ₂ tD : ℝ} (hβ : 0 < β) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (htD : 0 ≤ tD)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin 1)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β γ₁ pRated) (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β γ₂ pRated) (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂))
    (hge₁ : VecLe pRated pG₁) (hge₂ : VecLe pRated pG₂) :
    discreteDeliveredEnergy tD pG₁ ≤ discreteDeliveredEnergy tD pG₂ ∧
      discreteDeliveredEnergy tD pB₂ ≤ discreteDeliveredEnergy tD pB₁ := by
  have hdev := (generatorDeviationSq_mono_gamma hβ hγ₁ hγ hz₁Mem hz₁Min hz₂Mem hz₂Min).1
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs] at hdev
  have hd₁ : 0 ≤ pG₁.ofLp 0 - pRated.ofLp 0 := sub_nonneg.mpr (hge₁ 0)
  have hd₂ : 0 ≤ pG₂.ofLp 0 - pRated.ofLp 0 := sub_nonneg.mpr (hge₂ 0)
  have hvec : VecLe pG₁ pG₂ := fun k ↦ by
    fin_cases k; change pG₁.ofLp 0 ≤ pG₂.ofLp 0; nlinarith
  exact discreteDeliveredEnergy_generator_mono_gamma_of_vecLe hz₁Mem hz₂Mem htD hvec

/-- Single-step (`h = 1`) delivered-energy trade-off below rated generator power
(`VecLe pG₁ pRated`, `VecLe pG₂ pRated`): increasing `γ` decreases generator delivered energy and
increases battery delivered energy. -/
theorem discreteDeliveredEnergy_generator_anti_gamma_fin1_of_nonneg_sub
    {xG xB : Set (EuclideanSpace ℝ (Fin 1))} {pL pRated : EuclideanSpace ℝ (Fin 1)}
    {β γ₁ γ₂ tD : ℝ} (hβ : 0 < β) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (htD : 0 ≤ tD)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin 1)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β γ₁ pRated) (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β γ₂ pRated) (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂))
    (hle₁ : VecLe pG₁ pRated) (hle₂ : VecLe pG₂ pRated) :
    discreteDeliveredEnergy tD pG₂ ≤ discreteDeliveredEnergy tD pG₁ ∧
      discreteDeliveredEnergy tD pB₁ ≤ discreteDeliveredEnergy tD pB₂ := by
  have hdev := (generatorDeviationSq_mono_gamma hβ hγ₁ hγ hz₁Mem hz₁Min hz₂Mem hz₂Min).1
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs] at hdev
  have hd₁ : 0 ≤ pRated.ofLp 0 - pG₁.ofLp 0 := sub_nonneg.mpr (hle₁ 0)
  have hd₂ : 0 ≤ pRated.ofLp 0 - pG₂.ofLp 0 := sub_nonneg.mpr (hle₂ 0)
  have hvec : VecLe pG₂ pG₁ := fun k ↦ by
    fin_cases k; change pG₂.ofLp 0 ≤ pG₁.ofLp 0; nlinarith
  exact discreteDeliveredEnergy_generator_anti_gamma_of_vecLe hz₁Mem hz₂Mem htD hvec

/-! ### ZOH continuous-time battery current energy and Arrhenius capacity loss % -/

/-- Piecewise-constant zero-order-hold (ZOH) continuous-time signal over `[0, h * tD)` equal to
`p.ofLp k` on `[k * tD, (k + 1) * tD)` and `0` outside `[0, h * tD)`. -/
noncomputable def zohHorizonSignal {h : ℕ} (tD : ℝ) (p : EuclideanSpace ℝ (Fin h)) (t : ℝ) : ℝ := by
  classical
  exact if hk : ∃ k : Fin h, (k : ℝ) * tD ≤ t ∧ t < ((k : ℕ) + 1 : ℝ) * tD then
    p.ofLp (Classical.choose hk : Fin h)
  else 0
theorem zohHorizonSignal_def {h : ℕ} (tD : ℝ) (p : EuclideanSpace ℝ (Fin h)) (t : ℝ) :
    zohHorizonSignal tD p t = (by
      classical
      exact if hk : ∃ k : Fin h, (k : ℝ) * tD ≤ t ∧ t < ((k : ℕ) + 1 : ℝ) * tD then
        p.ofLp (Classical.choose hk : Fin h)
      else 0) := rfl
@[simp, grind =] theorem zohHorizonSignal_zero_vec {h : ℕ} (tD t : ℝ) :
    zohHorizonSignal tD (0 : EuclideanSpace ℝ (Fin h)) t = 0 := by
  classical simp [zohHorizonSignal]

/-- Evaluation of `zohHorizonSignal` inside the `k`-th sample interval
`[(k : ℝ) * tD, ((k : ℕ) + 1 : ℝ) * tD)` when `0 < tD`. -/
theorem zohHorizonSignal_of_mem_Ico {h : ℕ} {tD : ℝ} (htD : 0 < tD)
    (p : EuclideanSpace ℝ (Fin h)) (k : Fin h) {t : ℝ}
    (ht : t ∈ Set.Ico ((k : ℝ) * tD) (((k : ℕ) + 1 : ℝ) * tD)) :
    zohHorizonSignal tD p t = p.ofLp k := by
  classical
  rw [zohHorizonSignal_def]
  split_ifs with hk
  · obtain ⟨hlo, hhi⟩ := Classical.choose_spec hk
    have hlt1 : ((Classical.choose hk : Fin h) : ℝ) < (k : ℝ) + 1 := by
      have hdiv := (mul_lt_mul_iff_of_pos_right htD).mp (lt_of_le_of_lt hlo ht.2)
      simpa [Nat.cast_add] using hdiv
    have hlt2 : (k : ℝ) < ((Classical.choose hk : Fin h) : ℝ) + 1 := by
      have hdiv := (mul_lt_mul_iff_of_pos_right htD).mp (lt_of_le_of_lt ht.1 hhi)
      simpa [Nat.cast_add] using hdiv
    have hnat1 : ((Classical.choose hk : Fin h) : ℕ) < (k : ℕ) + 1 := by exact_mod_cast hlt1
    have hnat2 : (k : ℕ) < ((Classical.choose hk : Fin h) : ℕ) + 1 := by exact_mod_cast hlt2
    exact congrArg p.ofLp
      (Fin.ext (le_antisymm (Nat.le_of_lt_succ hnat1) (Nat.le_of_lt_succ hnat2)))
  · exact False.elim (hk ⟨k, ht.1, ht.2⟩)

/-- `zohHorizonSignal` vanishes outside `[0, h * tD)` when `0 < tD`. -/
theorem zohHorizonSignal_of_not_mem_Ico {h : ℕ} {tD : ℝ} (htD : 0 < tD)
    (p : EuclideanSpace ℝ (Fin h)) {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) ((h : ℝ) * tD)) :
    zohHorizonSignal tD p t = 0 := by
  classical
  rw [zohHorizonSignal_def]
  split_ifs with hk
  · obtain ⟨k, hlo, hhi⟩ := hk
    apply False.elim; apply ht
    refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) htD.le) hlo, ?_⟩
    have hklt : ((k : ℕ) + 1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast k.isLt
    exact lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_right hklt htD.le)
  · rfl

/-- Continuous-time ZOH battery current $i_b(t) = p_b(t) / v_{\mathrm{bus}}$ induced by discrete
battery power schedule `pB`. -/
noncomputable def zohBatteryCurrent {h : ℕ} (vBus tD : ℝ)
    (pB : EuclideanSpace ℝ (Fin h)) (t : ℝ) : ℝ :=
  zohHorizonSignal tD pB t / vBus
theorem zohBatteryCurrent_def {h : ℕ} (vBus tD : ℝ) (pB : EuclideanSpace ℝ (Fin h)) (t : ℝ) :
    zohBatteryCurrent vBus tD pB t = zohHorizonSignal tD pB t / vBus := rfl
@[simp, grind =] theorem zohBatteryCurrent_zero_vec {h : ℕ} (vBus tD t : ℝ) :
    zohBatteryCurrent vBus tD (0 : EuclideanSpace ℝ (Fin h)) t = 0 := by
  simp [zohBatteryCurrent]

private theorem integral_comp_zohHorizonSignal {h : ℕ} {tD : ℝ} (htD : 0 < tD)
    (p : EuclideanSpace ℝ (Fin h)) (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..((h : ℝ) * tD), f (zohHorizonSignal tD p t)) =
      tD * ∑ k : Fin h, f (p.ofLp k) := by
  have hind : ∀ (m : ℕ) (hm : m ≤ h),
      IntervalIntegrable (fun t ↦ f (zohHorizonSignal tD p t)) MeasureTheory.volume
        0 ((m : ℝ) * tD) ∧
      (∫ t in (0 : ℝ)..((m : ℝ) * tD), f (zohHorizonSignal tD p t)) =
        tD * ∑ k ∈ Finset.univ.filter (fun k : Fin h ↦ (k : ℕ) < m), f (p.ofLp k) := by
    intro m
    induction m with
    | zero => intro _; simp [IntervalIntegrable.refl]
    | succ m ih =>
      intro hm
      obtain ⟨hint_prev, heq_prev⟩ := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin h := ⟨m, Nat.lt_of_succ_le hm⟩
      let a : ℝ := (m : ℝ) * tD
      let b : ℝ := ((m + 1 : ℕ) : ℝ) * tD
      have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) htD.le
      have hae_ne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b := by
        rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
        have hcompl : {x : ℝ | x ≠ b}ᶜ = {b} := by ext t; simp
        rw [hcompl, MeasureTheory.measure_singleton]
      have hae : ∀ᵐ t ∂MeasureTheory.volume,
          t ∈ Set.uIoc a b → f (zohHorizonSignal tD p t) = f (p.ofLp k₀) := by
        filter_upwards [hae_ne] with t hne ht
        rw [Set.uIoc_of_le hab] at ht
        have hmem : t ∈ Set.Ico ((k₀ : ℝ) * tD) (((k₀ : ℕ) + 1 : ℝ) * tD) := by
          refine ⟨le_of_lt ht.1, ?_⟩
          simpa [k₀, b] using lt_of_le_of_ne ht.2 hne
        rw [zohHorizonSignal_of_mem_Ico htD p k₀ hmem]
      have hint_step : IntervalIntegrable (fun t ↦ f (zohHorizonSignal tD p t))
          MeasureTheory.volume a b :=
        (intervalIntegrable_const (c := f (p.ofLp k₀))).congr_ae
          (Filter.EventuallyEq.symm ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hae))
      have heq_step : (∫ t in a..b, f (zohHorizonSignal tD p t)) = tD * f (p.ofLp k₀) := by
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
        have hba : b - a = tD := by dsimp [a, b]; push_cast; ring
        rw [hba]
      have hfilt : Finset.univ.filter (fun k : Fin h ↦ (k : ℕ) < m + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin h ↦ (k : ℕ) < m)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]; omega
      refine ⟨hint_prev.trans hint_step, ?_⟩
      change (∫ t in (0 : ℝ)..b, f (zohHorizonSignal tD p t)) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step, heq_prev,
        heq_step, hfilt, Finset.sum_insert (by simp [k₀])]
      ring
  have hfull := (hind h le_rfl).2
  have huniv : Finset.univ.filter (fun k : Fin h ↦ (k : ℕ) < h) = Finset.univ := by ext k; simp
  rwa [huniv] at hfull

/-- **Exact ZOH ampere-hour throughput**: for `0 < tD` and `0 < vBus`, the continuous-time Ah
throughput of `zohBatteryCurrent` over `[0, h * tD]` equals `(tD / vBus) * vecL1Norm pB`. -/
theorem ahThroughput_zohBatteryCurrent_eq {h : ℕ} {vBus tD : ℝ} (hvBus : 0 < vBus) (htD : 0 < tD)
    (pB : EuclideanSpace ℝ (Fin h)) :
    ahThroughput (zohBatteryCurrent vBus tD pB) ((h : ℝ) * tD) =
      (tD / vBus) * vecL1Norm pB := by
  rw [ahThroughput_def]
  have heq : (fun t ↦ |zohBatteryCurrent vBus tD pB t|) =
      fun t ↦ |zohHorizonSignal tD pB t| / vBus := by
    ext t; simp [zohBatteryCurrent_def, abs_div, abs_of_pos hvBus]
  rw [heq, integral_comp_zohHorizonSignal htD pB (fun x ↦ |x| / vBus), vecL1Norm_def,
    ← Finset.sum_div]
  ring

/-- **Exact ZOH truncated $\mathcal{L}_2$ battery current energy**: for `0 < tD`,
`Dynamics.truncatedL2EnergySq (zohBatteryCurrent vBus tD pB) (h * tD) = (tD / vBus ^ 2) * ‖pB‖ ^ 2`.
-/
theorem truncatedL2EnergySq_zohBatteryCurrent_eq {h : ℕ} {tD : ℝ} (vBus : ℝ) (htD : 0 < tD)
    (pB : EuclideanSpace ℝ (Fin h)) :
    Dynamics.truncatedL2EnergySq (zohBatteryCurrent vBus tD pB) ((h : ℝ) * tD) =
      (tD / vBus ^ 2) * ‖pB‖ ^ 2 := by
  rw [Dynamics.truncatedL2EnergySq_def]
  have heq : (fun t ↦ (zohBatteryCurrent vBus tD pB t) ^ 2) =
      fun t ↦ (zohHorizonSignal tD pB t) ^ 2 / vBus ^ 2 := by
    ext t; simp [zohBatteryCurrent_def, div_pow]
  rw [heq, integral_comp_zohHorizonSignal htD pB (fun x ↦ x ^ 2 / vBus ^ 2),
    EuclideanSpace.norm_sq_eq, ← Finset.sum_div]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- **Exact ZOH Arrhenius capacity loss** over `[0, h * tD]` in ampere-hours. -/
theorem arrheniusCapacityLoss_zohBatteryCurrent_eq {h : ℕ}
    {ζ1 gasR tempK cRate vBus tD : ℝ} (ζ2 : ℝ) (hvBus : 0 < vBus) (htD : 0 < tD)
    (pB : EuclideanSpace ℝ (Fin h)) :
    arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate (zohBatteryCurrent vBus tD pB) ((h : ℝ) * tD) =
      arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * ((tD / vBus) * vecL1Norm pB) := by
  rw [arrheniusCapacityLoss_def, ahThroughput_zohBatteryCurrent_eq hvBus htD pB]

/-- **Exact ZOH relative capacity loss percentage** over `[0, h * tD]`. -/
theorem capacityLossPct_zohBatteryCurrent_eq {h : ℕ}
    {capQ ζ1 gasR tempK cRate vBus tD : ℝ} (ζ2 : ℝ) (hvBus : 0 < vBus) (htD : 0 < tD)
    (pB : EuclideanSpace ℝ (Fin h)) :
    capacityLossPct capQ
        (arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate
          (zohBatteryCurrent vBus tD pB) ((h : ℝ) * tD)) =
      100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * ((tD / vBus) * vecL1Norm pB) := by
  rw [capacityLossPct_def, arrheniusCapacityLoss_zohBatteryCurrent_eq ζ2 hvBus htD pB]
  ring

/-- **$\mathcal{L}_2$-heuristic upper bound on ZOH battery capacity loss %**: bounding
`vecL1Norm pB` by `Real.sqrt h * ‖pB‖` yields a degradation upper bound proportional to `‖pB‖`.
-/
theorem capacityLossPct_zohBatteryCurrent_le_l2_bound {h : ℕ}
    {capQ ζ1 gasR tempK cRate vBus tD : ℝ} (ζ2 : ℝ)
    (hQ : 0 < capQ) (hζ1 : 0 ≤ ζ1) (hvBus : 0 < vBus) (htD : 0 < tD)
    (pB : EuclideanSpace ℝ (Fin h)) :
    capacityLossPct capQ
        (arrheniusCapacityLoss ζ1 ζ2 gasR tempK cRate
          (zohBatteryCurrent vBus tD pB) ((h : ℝ) * tD)) ≤
      100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate *
        (tD * Real.sqrt h / vBus) * ‖pB‖ := by
  rw [capacityLossPct_zohBatteryCurrent_eq ζ2 hvBus htD pB]
  have hpre : 0 ≤ 100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * (tD / vBus) :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ.le)
      (arrheniusPrefactor_nonneg hζ1 ζ2 gasR tempK cRate)) (div_nonneg htD.le hvBus.le)
  have hmul := mul_le_mul_of_nonneg_left (vecL1Norm_le_sqrt_mul_norm pB) hpre
  linarith [show 100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * (tD / vBus) *
      (Real.sqrt h * ‖pB‖) = 100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate *
      (tD * Real.sqrt h / vBus) * ‖pB‖ by ring,
    show 100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * ((tD / vBus) * vecL1Norm pB) =
      100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate * (tD / vBus) * vecL1Norm pB by ring]

/-- **Monotone reduction of the $\mathcal{L}_2$ capacity-loss % bound with increasing `γ`**:
holding `β` fixed and increasing `γ₁ < γ₂` reduces the ZOH capacity-loss % upper bound. -/
theorem capacityLossPct_l2_bound_anti_gamma {h : ℕ}
    {xG xB : Set (EuclideanSpace ℝ (Fin h))} {pL pRated : EuclideanSpace ℝ (Fin h)}
    {β γ₁ γ₂ capQ ζ1 gasR tempK cRate vBus tD : ℝ} (ζ2 : ℝ)
    (hQ : 0 < capQ) (hζ1 : 0 ≤ ζ1) (hvBus : 0 < vBus) (htD : 0 < tD) (hγ : γ₁ < γ₂)
    {pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin h)}
    (hz₁Mem : (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₁Min : IsMinOn (singleNodeQuadObj β γ₁ pRated) (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁))
    (hz₂Mem : (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL)
    (hz₂Min : IsMinOn (singleNodeQuadObj β γ₂ pRated) (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂)) :
    100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate *
        (tD * Real.sqrt h / vBus) * ‖pB₂‖ ≤
      100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate *
        (tD * Real.sqrt h / vBus) * ‖pB₁‖ := by
  have hbSq := batteryNormSq_anti_gamma hγ hz₁Mem hz₁Min hz₂Mem hz₂Min
  have hbNorm : ‖pB₂‖ ≤ ‖pB₁‖ := by
    rw [← Real.sqrt_sq (norm_nonneg pB₁)]; exact Real.le_sqrt_of_sq_le hbSq
  have hpre : 0 ≤ 100 / capQ * arrheniusPrefactor ζ1 ζ2 gasR tempK cRate *
      (tD * Real.sqrt h / vBus) :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ.le)
      (arrheniusPrefactor_nonneg hζ1 ζ2 gasR tempK cRate))
      (div_nonneg (mul_nonneg htD.le (Real.sqrt_nonneg _)) hvBus.le)
  exact mul_le_mul_of_nonneg_left hbNorm hpre

/-! ### Closed-form interior power split and concrete pulsed-load witness -/

/-- Closed-form interior optimal battery power profile `(β / (β + γ)) • (pL - pRated)` balancing
load `pL` against generator rated power `pRated`. -/
noncomputable def interiorPowerSplitB {h : ℕ} (β γ : ℝ)
    (pRated pL : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  (β / (β + γ)) • (pL - pRated)
theorem interiorPowerSplitB_def {h : ℕ} (β γ : ℝ) (pRated pL : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitB β γ pRated pL = (β / (β + γ)) • (pL - pRated) := rfl
@[simp, grind =] theorem interiorPowerSplitB_self {h : ℕ} (β γ : ℝ)
    (pRated : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitB β γ pRated pRated = 0 := by simp [interiorPowerSplitB]

/-- Closed-form interior optimal generator power profile
`(γ / (β + γ)) • pL + (β / (β + γ)) • pRated`. -/
noncomputable def interiorPowerSplitG {h : ℕ} (β γ : ℝ)
    (pRated pL : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  (γ / (β + γ)) • pL + (β / (β + γ)) • pRated
theorem interiorPowerSplitG_def {h : ℕ} (β γ : ℝ) (pRated pL : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitG β γ pRated pL = (γ / (β + γ)) • pL + (β / (β + γ)) • pRated := rfl
@[simp, grind =] theorem interiorPowerSplitG_self {h : ℕ} {β γ : ℝ} (hsum : β + γ ≠ 0)
    (pRated : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitG β γ pRated pRated = pRated := by
  rw [interiorPowerSplitG_def, ← add_smul, ← add_div, add_comm γ β, div_self hsum, one_smul]

/-- Exact power balance `interiorPowerSplitG + interiorPowerSplitB = pL` whenever `β + γ ≠ 0`. -/
theorem interiorPowerSplitG_add_interiorPowerSplitB {h : ℕ} {β γ : ℝ} (hsum : β + γ ≠ 0)
    (pRated pL : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitG β γ pRated pL + interiorPowerSplitB β γ pRated pL = pL := by
  rw [interiorPowerSplitG_def, interiorPowerSplitB_def, smul_sub]
  have h1 : (γ / (β + γ)) • pL + (β / (β + γ)) • pRated +
      ((β / (β + γ)) • pL - (β / (β + γ)) • pRated) =
      ((γ + β) / (β + γ)) • pL := by rw [add_div, add_smul]; abel
  rw [h1, add_comm γ β, div_self hsum, one_smul]

/-- Exact `γ = 0` recovery: when battery usage is unpenalized (`γ = 0`, `β ≠ 0`), the interior
optimal generator schedule tracks `pRated` identically. -/
theorem interiorPowerSplitG_zero_gamma {h : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (pRated pL : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitG β 0 pRated pL = pRated := by
  simp [interiorPowerSplitG_def, div_self hβ]

private theorem interiorPowerSplitG_sub_pRated {h : ℕ} {β γ : ℝ} (hsum : β + γ ≠ 0)
    (pRated pL : EuclideanSpace ℝ (Fin h)) :
    interiorPowerSplitG β γ pRated pL - pRated = (γ / (β + γ)) • (pL - pRated) := by
  have hbal := interiorPowerSplitG_add_interiorPowerSplitB hsum pRated pL
  have hsub : interiorPowerSplitG β γ pRated pL - pRated =
      (1 : ℝ) • (pL - pRated) - (β / (β + γ)) • (pL - pRated) := by
    rw [one_smul, ← interiorPowerSplitB_def]; nth_rw 2 [← hbal]; abel
  rw [hsub, ← sub_smul]; congr 1; field_simp; ring

/-- Global unconstrained optimality of `(interiorPowerSplitG, interiorPowerSplitB)` on
`singleNodeFeasibleSet Set.univ Set.univ pL` for `0 ≤ β`, `0 ≤ γ`, `0 < β + γ`. -/
theorem interiorPowerSplit_isMinOn_univ {h : ℕ} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : 0 < β + γ) (pRated pL : EuclideanSpace ℝ (Fin h)) :
    IsMinOn (singleNodeQuadObj β γ pRated) (singleNodeFeasibleSet Set.univ Set.univ pL)
      (interiorPowerSplitG β γ pRated pL, interiorPowerSplitB β γ pRated pL) := by
  intro z hz
  have hne : β + γ ≠ 0 := hsum.ne'
  let pGStar := interiorPowerSplitG β γ pRated pL
  let pBStar := interiorPowerSplitB β γ pRated pL
  have hbalStar : pGStar + pBStar = pL := interiorPowerSplitG_add_interiorPowerSplitB hne pRated pL
  have hgStar : pGStar - pRated = (γ / (β + γ)) • (pL - pRated) :=
    interiorPowerSplitG_sub_pRated hne pRated pL
  have hdiffG : z.1 - pRated = (pGStar - pRated) + (z.1 - pGStar) := by abel
  have hdiffB : z.2 = pBStar + (z.2 - pBStar) := by abel
  have hstep : z.1 - pGStar = -(z.2 - pBStar) := by
    calc z.1 - pGStar = (z.1 + z.2) - (pGStar + pBStar) - (z.2 - pBStar) := by abel
      _ = -(z.2 - pBStar) := by rw [hz.2.2, hbalStar]; abel
  have hcross : β * inner ℝ (pGStar - pRated) (z.1 - pGStar) +
      γ * inner ℝ pBStar (z.2 - pBStar) = 0 := by
    rw [hgStar, hstep, real_inner_smul_left, inner_neg_right]
    dsimp [pBStar]; rw [interiorPowerSplitB_def, real_inner_smul_left]; ring
  have hnonneg : 0 ≤ (β / 2) * ‖z.1 - pGStar‖ ^ 2 + (γ / 2) * ‖z.2 - pBStar‖ ^ 2 :=
    add_nonneg (mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg _))
      (mul_nonneg (div_nonneg hγ zero_le_two) (sq_nonneg _))
  change singleNodeQuadObj β γ pRated (pGStar, pBStar) ≤ singleNodeQuadObj β γ pRated z
  rw [singleNodeQuadObj_apply, singleNodeQuadObj_apply, hdiffG, hdiffB,
    norm_add_sq_real, norm_add_sq_real]
  linarith

/-- Closed-form optimal quadratic cost of `(interiorPowerSplitG, interiorPowerSplitB)` when
`β + γ ≠ 0`. -/
theorem singleNodeQuadObj_interiorPowerSplit {h : ℕ} {β γ : ℝ} (hsum : β + γ ≠ 0)
    (pRated pL : EuclideanSpace ℝ (Fin h)) :
    singleNodeQuadObj β γ pRated
        (interiorPowerSplitG β γ pRated pL, interiorPowerSplitB β γ pRated pL) =
      (β * γ / (2 * (β + γ))) * ‖pL - pRated‖ ^ 2 := by
  rw [singleNodeQuadObj_apply, interiorPowerSplitG_sub_pRated hsum, interiorPowerSplitB_def,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp; ring

private noncomputable def pulsedLoad5 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![5, 5, 9, 9, 5]
private noncomputable def witnessG1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![6, 7, 8, 8, 7]
private noncomputable def witnessB1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, -2, 1, 1, -2]
private noncomputable def witnessG2 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![6, 41 / 6, 47 / 6, 47 / 6, 41 / 6]
private noncomputable def witnessB2 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![-1, -11 / 6, 7 / 6, 7 / 6, -11 / 6]

private theorem pulsedLoad5_coords : pulsedLoad5.ofLp 0 = 5 ∧ pulsedLoad5.ofLp 1 = 5 ∧
    pulsedLoad5.ofLp 2 = 9 ∧ pulsedLoad5.ofLp 3 = 9 ∧ pulsedLoad5.ofLp 4 = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem witnessG1_coords : witnessG1.ofLp 0 = 6 ∧ witnessG1.ofLp 1 = 7 ∧
    witnessG1.ofLp 2 = 8 ∧ witnessG1.ofLp 3 = 8 ∧ witnessG1.ofLp 4 = 7 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem witnessB1_coords : witnessB1.ofLp 0 = -1 ∧ witnessB1.ofLp 1 = -2 ∧
    witnessB1.ofLp 2 = 1 ∧ witnessB1.ofLp 3 = 1 ∧ witnessB1.ofLp 4 = -2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem witnessG2_coords : witnessG2.ofLp 0 = 6 ∧ witnessG2.ofLp 1 = 41 / 6 ∧
    witnessG2.ofLp 2 = 47 / 6 ∧ witnessG2.ofLp 3 = 47 / 6 ∧ witnessG2.ofLp 4 = 41 / 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem witnessB2_coords : witnessB2.ofLp 0 = -1 ∧ witnessB2.ofLp 1 = -11 / 6 ∧
    witnessB2.ofLp 2 = 7 / 6 ∧ witnessB2.ofLp 3 = 7 / 6 ∧ witnessB2.ofLp 4 = -11 / 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma fin5_mem_pgm {p : EuclideanSpace ℝ (Fin 5)} {pMin pMax rampG pPrev : ℝ}
    (h0 : pMin ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ pMax) (h1 : pMin ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ pMax)
    (h2 : pMin ≤ p.ofLp 2 ∧ p.ofLp 2 ≤ pMax) (h3 : pMin ≤ p.ofLp 3 ∧ p.ofLp 3 ≤ pMax)
    (h4 : pMin ≤ p.ofLp 4 ∧ p.ofLp 4 ≤ pMax) (hr0 : |p.ofLp 0 - pPrev| ≤ rampG)
    (hr1 : |p.ofLp 1 - p.ofLp 0| ≤ rampG) (hr2 : |p.ofLp 2 - p.ofLp 1| ≤ rampG)
    (hr3 : |p.ofLp 3 - p.ofLp 2| ≤ rampG) (hr4 : |p.ofLp 4 - p.ofLp 3| ≤ rampG) :
    p ∈ pgmConstraintSet 5 pMin pMax rampG pPrev := by
  rw [mem_pgmConstraintSet_iff]
  refine ⟨fun k ↦ ?_, fun _ ↦ hr0, fun k kPrev hadj ↦ ?_⟩
  · fin_cases k <;> assumption
  · fin_cases k <;> fin_cases kPrev <;> simp at hadj <;> assumption

private theorem witness_mem_constraints :
    (witnessG1, witnessB1) ∈ singleNodeFeasibleSet (pgmConstraintSet 5 0 10 1 5)
      (pcmUnitConstraintSet 5 (-5) 5 5 0 (1 / 2) (1 / 100)) pulsedLoad5 ∧
    (witnessG2, witnessB2) ∈ singleNodeFeasibleSet (pgmConstraintSet 5 0 10 1 5)
      (pcmUnitConstraintSet 5 (-5) 5 5 0 (1 / 2) (1 / 100)) pulsedLoad5 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · apply fin5_mem_pgm <;> simp only [witnessG1_coords] <;> norm_num
  · rw [mem_pcmUnitConstraintSet_iff]
    refine ⟨?_, fun m ↦ ?_⟩
    · apply fin5_mem_pgm <;> simp only [witnessB1_coords] <;> norm_num
    · fin_cases m <;>
        simp [socRollout_def, Finset.sum_filter, Fin.sum_univ_five, witnessB1] <;> norm_num
  · ext k; fin_cases k <;> simp [witnessG1, witnessB1, pulsedLoad5] <;> norm_num
  · apply fin5_mem_pgm <;> simp only [witnessG2_coords] <;> norm_num
  · rw [mem_pcmUnitConstraintSet_iff]
    refine ⟨?_, fun m ↦ ?_⟩
    · apply fin5_mem_pgm <;> simp only [witnessB2_coords] <;> norm_num
    · fin_cases m <;>
        simp [socRollout_def, Finset.sum_filter, Fin.sum_univ_five, witnessB2] <;> norm_num
  · ext k; fin_cases k <;> simp [witnessG2, witnessB2, pulsedLoad5] <;> norm_num

private lemma pulsed5_feasible_ineqs
    {z : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5)}
    (hz : z ∈ singleNodeFeasibleSet (pgmConstraintSet 5 0 10 1 5)
      (pcmUnitConstraintSet 5 (-5) 5 5 0 (1 / 2) (1 / 100)) pulsedLoad5) :
    z.1.ofLp 0 ≤ 6 ∧ z.1.ofLp 2 - z.1.ofLp 1 ≤ 1 ∧ z.1.ofLp 3 - z.1.ofLp 4 ≤ 1 ∧
      ∀ k : Fin 5, z.2.ofLp k = pulsedLoad5.ofLp k - z.1.ofLp k := by
  obtain ⟨hgMem, _, hbal⟩ := hz
  have h0 : |z.1.ofLp 0 - 5| ≤ 1 := (mem_pgmConstraintSet_iff.mp hgMem).2.1 (by omega)
  have h21 : |z.1.ofLp 2 - z.1.ofLp 1| ≤ 1 := (mem_pgmConstraintSet_iff.mp hgMem).2.2 2 1 rfl
  have h34 : |z.1.ofLp 4 - z.1.ofLp 3| ≤ 1 := (mem_pgmConstraintSet_iff.mp hgMem).2.2 4 3 rfl
  refine ⟨by linarith [(abs_le.mp h0).2], (abs_le.mp h21).2,
    by linarith [(abs_le.mp h34).1], fun k ↦ ?_⟩
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp k) hbal
  simp only [WithLp.ofLp_add, Pi.add_apply] at hk; linarith

private theorem witness_isMinOn :
    IsMinOn (singleNodeQuadObj 1 1 (8 • oneVec 5))
      (singleNodeFeasibleSet (pgmConstraintSet 5 0 10 1 5)
        (pcmUnitConstraintSet 5 (-5) 5 5 0 (1 / 2) (1 / 100)) pulsedLoad5)
      (witnessG1, witnessB1) ∧
    IsMinOn (singleNodeQuadObj 1 2 (8 • oneVec 5))
      (singleNodeFeasibleSet (pgmConstraintSet 5 0 10 1 5)
        (pcmUnitConstraintSet 5 (-5) 5 5 0 (1 / 2) (1 / 100)) pulsedLoad5)
      (witnessG2, witnessB2) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hg0, hg21, hg34, hb⟩ := pulsed5_feasible_ineqs hz
    change singleNodeQuadObj 1 1 (8 • oneVec 5) (witnessG1, witnessB1) ≤
      singleNodeQuadObj 1 1 (8 • oneVec 5) z
    rw [singleNodeQuadObj_apply, singleNodeQuadObj_apply]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, PiLp.sub_apply, WithLp.ofLp_smul,
      Pi.smul_apply, oneVec_ofLp, Real.norm_eq_abs, sq_abs, hb, pulsedLoad5_coords,
      witnessG1_coords, witnessB1_coords, nsmul_eq_mul]
    nlinarith [sq_nonneg (z.1.ofLp 0 - 6), sq_nonneg (z.1.ofLp 1 - 7),
      sq_nonneg (z.1.ofLp 2 - 8), sq_nonneg (z.1.ofLp 3 - 8), sq_nonneg (z.1.ofLp 4 - 7)]
  · obtain ⟨_, hg21, hg34, hb⟩ := pulsed5_feasible_ineqs hz
    change singleNodeQuadObj 1 2 (8 • oneVec 5) (witnessG2, witnessB2) ≤
      singleNodeQuadObj 1 2 (8 • oneVec 5) z
    rw [singleNodeQuadObj_apply, singleNodeQuadObj_apply]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, PiLp.sub_apply, WithLp.ofLp_smul,
      Pi.smul_apply, oneVec_ofLp, Real.norm_eq_abs, sq_abs, hb, pulsedLoad5_coords,
      witnessG2_coords, witnessB2_coords, nsmul_eq_mul]
    nlinarith [sq_nonneg (z.1.ofLp 0 - 6), sq_nonneg (z.1.ofLp 1 - 41 / 6),
      sq_nonneg (z.1.ofLp 2 - 47 / 6), sq_nonneg (z.1.ofLp 3 - 47 / 6),
      sq_nonneg (z.1.ofLp 4 - 41 / 6)]

/-- **Concrete `h = 5` pulsed-power-load active-ramp SPS trade-off witness**:
for a five-step pulsed load `[5, 5, 9, 9, 5]` with generator rated point `8 • oneVec 5`,
generator ramp limit `r_g = 1` from `pPrevG = 5`, and battery ramp limit `r_b = 5` from
`pPrevB = 0` (`socInit = 0.5`, `κ = 1 / 100`), no feasible schedule can set `pB = 0`, all
PGM/PCM/bus-balance constraints are jointly satisfied by the exact global minimizers at
`(β, γ) = (1, 1)` and `(1, 2)`, and increasing `γ` from `1` to `2` strictly decreases
`‖pB*‖ ^ 2` (`94 / 9 < 11`) while strictly increasing `‖pG* - pRated‖ ^ 2` (`6 < 61 / 9`). -/
theorem exists_pulsedLoad_activeRamp_tradeoff_witness :
    let pL : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![5, 5, 9, 9, 5]
    let pRated : EuclideanSpace ℝ (Fin 5) := 8 • oneVec 5
    let xG : Set (EuclideanSpace ℝ (Fin 5)) := pgmConstraintSet 5 0 10 1 5
    let xB : Set (EuclideanSpace ℝ (Fin 5)) := pcmUnitConstraintSet 5 (-5) 5 5 0 (1 / 2) (1 / 100)
    (∀ pG, (pG, (0 : EuclideanSpace ℝ (Fin 5))) ∉ singleNodeFeasibleSet xG xB pL) ∧
    ∃ (pG₁ pB₁ pG₂ pB₂ : EuclideanSpace ℝ (Fin 5)),
      (pG₁, pB₁) ∈ singleNodeFeasibleSet xG xB pL ∧
      IsSPSPowerBalanced (fun _ : Fin 1 ↦ pG₁) (fun _ : Fin 1 ↦ pB₁) pL ∧
      IsMinOn (singleNodeQuadObj 1 1 pRated) (singleNodeFeasibleSet xG xB pL) (pG₁, pB₁) ∧
      (pG₂, pB₂) ∈ singleNodeFeasibleSet xG xB pL ∧
      IsSPSPowerBalanced (fun _ : Fin 1 ↦ pG₂) (fun _ : Fin 1 ↦ pB₂) pL ∧
      IsMinOn (singleNodeQuadObj 1 2 pRated) (singleNodeFeasibleSet xG xB pL) (pG₂, pB₂) ∧
      ‖pB₂‖ ^ 2 < ‖pB₁‖ ^ 2 ∧
      ‖pG₁ - pRated‖ ^ 2 < ‖pG₂ - pRated‖ ^ 2 := by
  dsimp only
  refine ⟨fun pG hmem ↦ ?_, witnessG1, witnessB1, witnessG2, witnessB2,
    witness_mem_constraints.1,
    isSPSPowerBalanced_iff_sum_eq.mpr (by simpa [pulsedLoad5] using witness_mem_constraints.1.2.2),
    witness_isMinOn.1,
    witness_mem_constraints.2,
    isSPSPowerBalanced_iff_sum_eq.mpr (by simpa [pulsedLoad5] using witness_mem_constraints.2.2.2),
    witness_isMinOn.2, ?_, ?_⟩
  · obtain ⟨hgMem, _, hbal⟩ := hmem
    have hpG : pG = pulsedLoad5 := by simpa [pulsedLoad5] using hbal
    have hramp := (mem_pgmConstraintSet_iff.mp hgMem).2.2 2 1 rfl
    rw [hpG] at hramp; simp [pulsedLoad5] at hramp; norm_num at hramp
  · simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs,
      witnessB1_coords, witnessB2_coords]
    norm_num
  · simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, PiLp.sub_apply, WithLp.ofLp_smul,
      Pi.smul_apply, oneVec_ofLp, Real.norm_eq_abs, sq_abs, witnessG1_coords, witnessG2_coords,
      nsmul_eq_mul]
    norm_num

/-- Concrete counterexample on genuine positive battery capacity `Q = 100` Ah and loss `Q_L = 10` Ah
showing that `(Q - Q_L) / Q * 100 = 90` (`remainingCapacityPct`) is the remaining capacity
percentage whereas `Q_L / Q * 100 = 10` (`capacityLossPct`) is the capacity loss percentage. -/
theorem remainingCapacityPct_ne_capacityLossPct_example :
    remainingCapacityPct 100 10 = 90 ∧ capacityLossPct 100 10 = 10 ∧
      remainingCapacityPct 100 10 ≠ capacityLossPct 100 10 := by
  rw [remainingCapacityPct_def, capacityLossPct_def]
  norm_num

/-- Concrete two-battery (`nB = 2`, `h = 5`) counterexample showing that at `λ = oneVec 5` and
distinct battery schedules `pB 0 = 0` and `pB 1 = oneVec 5`, the coupling inner products
`inner ℝ λ (pB 0) = 0` and `inner ℝ λ (pB 1) = 5` differ, so the `j`-th battery subproblem must
pair `λ` with `pB j` rather than `pB i`. -/
theorem battery_dual_coupling_index_counterexample :
    let pB : Fin 2 → EuclideanSpace ℝ (Fin 5) := fun j ↦ if j = 0 then 0 else oneVec 5
    inner ℝ (oneVec 5) (pB 0) = 0 ∧ inner ℝ (oneVec 5) (pB 1) = 5 ∧
      inner ℝ (oneVec 5) (pB 0) ≠ inner ℝ (oneVec 5) (pB 1) := by
  dsimp only
  simp only [↓reduceIte, one_ne_zero, inner_zero_right, inner_oneVec_right, oneVec_ofLp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  norm_num

end Papers.arxiv_2407_14917
