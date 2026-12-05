module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Signal Fraction, Conditional Success Probability, and Meta Distribution Basics

Formalizes Section 2.3 (signal power, interference power, SIR, and signal fraction), Section 4.1
(conditional success probability product formula `eq:eq_md2` Steps (a)-(b) and meta distribution
CCDF `eq:eq_md`), and the PLCP/BLCP interfering-vehicle distance formulas of `arXiv:2412.00441v1`.

## Main declarations

- `antennaGainFactor`, `signalPower`, `singleInterfererPower`, `sirRatio`, `signalFraction`,
  `signalFraction_eq_sir_div`, `signalFraction_nonneg`, `signalFraction_le_one`,
  `signalFraction_lt_one`, `signalFraction_gt_iff`, `signalFraction_gt_div_one_add_iff`:
  Section 2.3 channel model, SIR, and signal fraction threshold equivalences.
- `betaSFPrime`, `condSuccessFactor`, `condSuccessProbFinite`,
  `prob_signalFraction_gt_eq_condSuccessProbFinite`, `metaDistCCDF`, `metaDistCCDF_nonneg`,
  `metaDistCCDF_le_one`, `metaDistCCDF_of_nonpos`, `metaDistCCDF_of_gt_one`,
  `metaDistCCDF_antitone`: Section 4.1 conditional success probability and meta distribution CCDF.
- `plcpInterferingDist`, `blcpInterferingDist`, `blcpInterferingDist_zero`: street-coordinate
  interfering-vehicle distance functions for PLCP and BLCP networks.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 2.3: `antennaGainFactor`, `signalPower`, `singleInterfererPower`, `sirRatio`,
    `signalFraction`, `signalFraction_eq_sir_div`, `signalFraction_gt_iff`.
  - Section 4.1 (`eq:eq_md`, `eq:eq_md2` Steps (a)-(b)): `betaSFPrime`, `condSuccessFactor`,
    `condSuccessProbFinite`, `prob_signalFraction_gt_eq_condSuccessProbFinite`, `metaDistCCDF`,
    `metaDistCCDF_of_nonpos`, `metaDistCCDF_of_gt_one`, `metaDistCCDF_antitone`.
  - Section 4.2: `plcpInterferingDist`, `blcpInterferingDist`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-! ### Section 2.3: Signal, Interference, SIR, and Signal Fraction -/

/-- Effective antenna gain factor `γ = (G_t / (4π)^2) A_e` combining transmit gain `G_t` and
effective receiving aperture area `A_e`. -/
def antennaGainFactor (G_t A_e : ℝ) : ℝ := G_t / (4 * Real.pi) ^ 2 * A_e

/-- Defining equation for `antennaGainFactor`. -/
theorem antennaGainFactor_def (G_t A_e : ℝ) :
    antennaGainFactor G_t A_e = G_t / (4 * Real.pi) ^ 2 * A_e := (rfl)

/-- Nonnegativity of `antennaGainFactor` for nonnegative gain and effective area. -/
theorem antennaGainFactor_nonneg {G_t A_e : ℝ} (hG : 0 ≤ G_t) (hA : 0 ≤ A_e) :
    0 ≤ antennaGainFactor G_t A_e := by
  rw [antennaGainFactor_def]; positivity

/-- Positivity of `antennaGainFactor` for positive gain and effective area. -/
theorem antennaGainFactor_pos {G_t A_e : ℝ} (hG : 0 < G_t) (hA : 0 < A_e) :
    0 < antennaGainFactor G_t A_e := by
  rw [antennaGainFactor_def]; positivity

/-- Reflected target signal power `S = γ σ_c P R^{-2α}` at target range `R` with fluctuating
radar cross-section `σ_c`, transmit power `P`, and path-loss exponent `α`. -/
def signalPower (γ σ_c P R α : ℝ) : ℝ := γ * σ_c * P * R ^ (-2 * α)

/-- Defining equation for `signalPower`. -/
theorem signalPower_def (γ σ_c P R α : ℝ) :
    signalPower γ σ_c P R α = γ * σ_c * P * R ^ (-2 * α) := (rfl)

/-- Nonnegativity of `signalPower` under nonnegative physical parameters. -/
theorem signalPower_nonneg {γ σ_c P R α : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ_c) (hP : 0 ≤ P) (hR : 0 ≤ R) :
    0 ≤ signalPower γ σ_c P R α := by
  rw [signalPower_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg hγ hσ) hP) (Real.rpow_nonneg hR _)

/-- Positivity of `signalPower` under strictly positive physical parameters. -/
theorem signalPower_pos {γ σ_c P R α : ℝ}
    (hγ : 0 < γ) (hσ : 0 < σ_c) (hP : 0 < P) (hR : 0 < R) :
    0 < signalPower γ σ_c P R α := by
  rw [signalPower_def]
  exact mul_pos (mul_pos (mul_pos hγ hσ) hP) (Real.rpow_pos_of_pos hR _)

/-- Interference power `4π γ P h w^{-α}` contributed by a single active interferer at distance
`w` with fading power `h`. -/
def singleInterfererPower (P γ h w α : ℝ) : ℝ := 4 * Real.pi * γ * P * h * w ^ (-α)

/-- Defining equation for `singleInterfererPower`. -/
theorem singleInterfererPower_def (P γ h w α : ℝ) :
    singleInterfererPower P γ h w α = 4 * Real.pi * γ * P * h * w ^ (-α) := (rfl)

/-- Nonnegativity of `singleInterfererPower` for nonnegative parameters and distance. -/
theorem singleInterfererPower_nonneg {P γ h w α : ℝ}
    (hP : 0 ≤ P) (hγ : 0 ≤ γ) (hh : 0 ≤ h) (hw : 0 ≤ w) :
    0 ≤ singleInterfererPower P γ h w α := by
  rw [singleInterfererPower_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hP) hh) (Real.rpow_nonneg hw _)

/-- Signal-to-interference ratio `SIR = S / I`. -/
def sirRatio (S I : ℝ) : ℝ := S / I

/-- Defining equation for `sirRatio`. -/
theorem sirRatio_def (S I : ℝ) : sirRatio S I = S / I := (rfl)

/-- Nonnegativity of `sirRatio` for nonnegative signal and interference powers. -/
theorem sirRatio_nonneg {S I : ℝ} (hS : 0 ≤ S) (hI : 0 ≤ I) : 0 ≤ sirRatio S I :=
  div_nonneg hS hI

/-- Signal fraction `SF = S / (S + I)`, the ratio of desired signal power to total received
signal-plus-interference power. -/
def signalFraction (S I : ℝ) : ℝ := S / (S + I)

/-- Defining equation for `signalFraction`. -/
theorem signalFraction_def (S I : ℝ) : signalFraction S I = S / (S + I) := (rfl)

/-- Expressing signal fraction in terms of SIR: `SF = SIR / (SIR + 1)` when `I > 0`. -/
theorem signalFraction_eq_sir_div {S I : ℝ} (hI : 0 < I) :
    signalFraction S I = sirRatio S I / (sirRatio S I + 1) := by
  rw [signalFraction_def, sirRatio_def]; field_simp

/-- Nonnegativity of `signalFraction` for nonnegative signal and interference powers. -/
theorem signalFraction_nonneg {S I : ℝ} (hS : 0 ≤ S) (hI : 0 ≤ I) :
    0 ≤ signalFraction S I :=
  div_nonneg hS (add_nonneg hS hI)

/-- Upper bound `SF ≤ 1` for nonnegative signal and interference powers. -/
theorem signalFraction_le_one {S I : ℝ} (hS : 0 ≤ S) (hI : 0 ≤ I) :
    signalFraction S I ≤ 1 := by
  rw [signalFraction_def]
  rcases eq_or_lt_of_le (add_nonneg hS hI) with h0 | hpos
  · have hS0 : S = 0 := by linarith
    simp [hS0]
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hI)

/-- Strict upper bound `SF < 1` whenever `S ≥ 0` and interference `I > 0`. -/
theorem signalFraction_lt_one {S I : ℝ} (hS : 0 ≤ S) (hI : 0 < I) :
    signalFraction S I < 1 := by
  rw [signalFraction_def]
  exact (div_lt_one (by linarith)).mpr (lt_add_of_pos_right S hI)

/-- Exact equivalence between the signal fraction exceeding threshold `β_SF ∈ [0, 1)` and the
fluctuating radar cross-section `σ_c` exceeding its corresponding threshold. -/
theorem signalFraction_gt_iff {γ σ_c P R α I β_SF : ℝ}
    (hγ : 0 < γ) (hP : 0 < P) (hR : 0 < R) (hσ : 0 ≤ σ_c)
    (hβ_nonneg : 0 ≤ β_SF) (hβ_lt : β_SF < 1) (hI : 0 ≤ I) :
    signalFraction (signalPower γ σ_c P R α) I > β_SF ↔
      σ_c > (β_SF * (I / (γ * P))) / (R ^ (-2 * α) * (1 - β_SF)) := by
  rw [signalFraction_def, signalPower_def]
  set C : ℝ := γ * P * R ^ (-2 * α)
  have hRp : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hC : 0 < C := mul_pos (mul_pos hγ hP) hRp
  have h1β : 0 < 1 - β_SF := sub_pos.mpr hβ_lt
  have hS_eq : γ * σ_c * P * R ^ (-2 * α) = σ_c * C := by simp only [C]; ring
  have hthr_eq : (β_SF * (I / (γ * P))) / (R ^ (-2 * α) * (1 - β_SF)) =
      (β_SF * I) / ((1 - β_SF) * C) := by simp only [C]; field_simp
  rw [gt_iff_lt, gt_iff_lt, hS_eq, hthr_eq]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp only [zero_mul, zero_add]
    rcases eq_or_lt_of_le hI with rfl | hI_pos
    · simp only [zero_div, mul_zero, lt_self_iff_false, iff_false, not_lt]; exact hβ_nonneg
    · exact iff_of_false (by rw [zero_div]; exact not_lt.mpr hβ_nonneg)
        (not_lt.mpr (div_nonneg (mul_nonneg hβ_nonneg hI) (mul_nonneg h1β.le hC.le)))
  · have hden : 0 < σ_c * C + I := add_pos_of_pos_of_nonneg (mul_pos hσ_pos hC) hI
    rw [lt_div_iff₀ hden, div_lt_iff₀ (mul_pos h1β hC)]
    constructor <;> intro h <;> nlinarith

/-- Equivalence between `SF > β / (1 + β)` and the SIR threshold inequality `S > β * I` for
nonnegative `S`, `I`, and `β`. -/
theorem signalFraction_gt_div_one_add_iff {S I β : ℝ}
    (hS : 0 ≤ S) (hI : 0 ≤ I) (hβ : 0 ≤ β) :
    signalFraction S I > β / (1 + β) ↔ S > β * I := by
  rw [signalFraction_def, gt_iff_lt, gt_iff_lt]
  have h1β : 0 < 1 + β := by linarith
  rcases eq_or_lt_of_le (add_nonneg hS hI) with h0 | hpos
  · have hS0 : S = 0 := by linarith
    have hI0 : I = 0 := by linarith
    subst hS0; subst hI0
    simp only [add_zero, zero_div, mul_zero, lt_self_iff_false, iff_false, not_lt]
    exact div_nonneg hβ h1β.le
  · rw [div_lt_div_iff₀ h1β hpos]
    constructor <;> intro h <;> nlinarith

/-! ### Section 4.1: Conditional Success Probability and Meta Distribution -/

/-- Effective scaled SF threshold `β'_SF = 4π β_SF / (σ_bar R^{-2α} (1 - β_SF))`. -/
def betaSFPrime (β_SF σ_bar R α : ℝ) : ℝ :=
  4 * Real.pi * β_SF / (σ_bar * R ^ (-2 * α) * (1 - β_SF))

/-- Defining equation for `betaSFPrime`. -/
theorem betaSFPrime_def (β_SF σ_bar R α : ℝ) :
    betaSFPrime β_SF σ_bar R α =
      4 * Real.pi * β_SF / (σ_bar * R ^ (-2 * α) * (1 - β_SF)) := (rfl)

/-- Nonnegativity of `betaSFPrime` for `β_SF ∈ [0, 1)` and positive `σ_bar`, `R`. -/
theorem betaSFPrime_nonneg {β_SF σ_bar R α : ℝ}
    (hβ0 : 0 ≤ β_SF) (hβ1 : β_SF < 1) (hσ : 0 < σ_bar) (hR : 0 < R) :
    0 ≤ betaSFPrime β_SF σ_bar R α := by
  rw [betaSFPrime_def]
  have h1β : 0 < 1 - β_SF := sub_pos.mpr hβ1
  have hRp : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  positivity

/-- Positivity of `betaSFPrime` for `β_SF ∈ (0, 1)` and positive `σ_bar`, `R`. -/
theorem betaSFPrime_pos {β_SF σ_bar R α : ℝ}
    (hβ0 : 0 < β_SF) (hβ1 : β_SF < 1) (hσ : 0 < σ_bar) (hR : 0 < R) :
    0 < betaSFPrime β_SF σ_bar R α := by
  rw [betaSFPrime_def]
  have h1β : 0 < 1 - β_SF := sub_pos.mpr hβ1
  have hRp : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  positivity

/-- Single-interferer conditional success factor
`p / (1 + β'_SF w^{-α}) + (1 - p)` at interferer distance `w`. -/
def condSuccessFactor (p β_SF' α w : ℝ) : ℝ :=
  p / (1 + β_SF' * w ^ (-α)) + (1 - p)

/-- Defining equation for `condSuccessFactor`. -/
theorem condSuccessFactor_def (p β_SF' α w : ℝ) :
    condSuccessFactor p β_SF' α w = p / (1 + β_SF' * w ^ (-α)) + (1 - p) := (rfl)

/-- Upper bound `condSuccessFactor p β_SF' α w ≤ 1` for `0 ≤ p`, `0 ≤ β_SF'`, and `0 ≤ w`. -/
theorem condSuccessFactor_le_one {p β_SF' α w : ℝ}
    (hp : 0 ≤ p) (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    condSuccessFactor p β_SF' α w ≤ 1 := by
  rw [condSuccessFactor_def]
  have hden : 1 ≤ 1 + β_SF' * w ^ (-α) :=
    le_add_of_nonneg_right (mul_nonneg hβ (Real.rpow_nonneg hw _))
  linarith [div_le_self hp hden]

/-- Lower bound `1 - p ≤ condSuccessFactor p β_SF' α w` for `0 ≤ p`, `0 ≤ β_SF'`, and `0 ≤ w`. -/
theorem sub_le_condSuccessFactor {p β_SF' α w : ℝ}
    (hp : 0 ≤ p) (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    1 - p ≤ condSuccessFactor p β_SF' α w := by
  rw [condSuccessFactor_def]
  have hden : 0 < 1 + β_SF' * w ^ (-α) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ (Real.rpow_nonneg hw _))
  linarith [div_nonneg hp hden.le]

/-- Nonnegativity of `condSuccessFactor` for `p ∈ [0, 1]`, `0 ≤ β_SF'`, and `0 ≤ w`. -/
theorem condSuccessFactor_nonneg {p β_SF' α w : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    0 ≤ condSuccessFactor p β_SF' α w := by
  linarith [sub_le_condSuccessFactor (α := α) hp0 hβ hw]

/-- Strict positivity of `condSuccessFactor` for `p ∈ (0, 1]`, `0 ≤ β_SF'`, and `0 ≤ w`. -/
theorem condSuccessFactor_pos {p β_SF' α w : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    0 < condSuccessFactor p β_SF' α w := by
  rw [condSuccessFactor_def]
  have hden : 0 < 1 + β_SF' * w ^ (-α) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ (Real.rpow_nonneg hw _))
  linarith [div_pos hp0 hden]

/-- Nonpositivity of `Real.log (condSuccessFactor p β_SF' α w)` for `p ∈ (0, 1]`. -/
theorem log_condSuccessFactor_nonpos {p β_SF' α w : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw : 0 ≤ w) :
    Real.log (condSuccessFactor p β_SF' α w) ≤ 0 :=
  Real.log_nonpos (condSuccessFactor_nonneg hp0.le hp1 hβ hw)
    (condSuccessFactor_le_one hp0.le hβ hw)

/-- Finite-network conditional success probability `∏ j, (p / (1 + β'_SF w_j^{-α}) + 1 - p)`
given interferer distances `w : Fin m → ℝ`. -/
def condSuccessProbFinite {m : ℕ} (p β_SF' α : ℝ) (w : Fin m → ℝ) : ℝ :=
  ∏ j : Fin m, condSuccessFactor p β_SF' α (w j)

/-- Defining equation for `condSuccessProbFinite`. -/
theorem condSuccessProbFinite_def {m : ℕ} (p β_SF' α : ℝ) (w : Fin m → ℝ) :
    condSuccessProbFinite p β_SF' α w =
      ∏ j : Fin m, condSuccessFactor p β_SF' α (w j) := (rfl)

/-- Nonnegativity of `condSuccessProbFinite` for `p ∈ [0, 1]`, `0 ≤ β_SF'`, and `0 ≤ w j`. -/
theorem condSuccessProbFinite_nonneg {m : ℕ} {p β_SF' α : ℝ} {w : Fin m → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw : ∀ j, 0 ≤ w j) :
    0 ≤ condSuccessProbFinite p β_SF' α w :=
  Finset.prod_nonneg fun j _ ↦ condSuccessFactor_nonneg hp0 hp1 hβ (hw j)

/-- Upper bound `condSuccessProbFinite p β_SF' α w ≤ 1` for `p ∈ [0, 1]`, `0 ≤ β_SF'`, and
`0 ≤ w j`. -/
theorem condSuccessProbFinite_le_one {m : ℕ} {p β_SF' α : ℝ} {w : Fin m → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw : ∀ j, 0 ≤ w j) :
    condSuccessProbFinite p β_SF' α w ≤ 1 :=
  Finset.prod_le_one₀
    (fun j _ ↦ condSuccessFactor_nonneg hp0 hp1 hβ (hw j))
    (fun j _ ↦ condSuccessFactor_le_one hp0 hβ (hw j))

private lemma iIndep_iSup_of_fibers {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (π : ι → κ) :
    iIndep (fun k ↦ ⨆ i ∈ π ⁻¹' {k}, MeasurableSpace.comap (X i) inferInstance) P := by
  classical
  let m : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (X i) inferInstance
  let P_sys : κ → Set (Set Ω) := fun k ↦
    piiUnionInter (fun i ↦ {s | MeasurableSet[m i] s}) (π ⁻¹' {k})
  refine iIndepSets.iIndep (fun k ↦ iSup₂_le fun i _ ↦ (hX i).comap_le) P_sys
    (fun k ↦ isPiSystem_piiUnionInter _ (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m i))
      _)
    (fun k ↦ (generateFrom_piiUnionInter_measurableSet m (π ⁻¹' {k})).symm) ?_
  intro S f hf
  have hrep : ∀ k : κ, ∃ p : Finset ι, ∃ g : ι → Set Ω,
      k ∈ S → (↑p : Set ι) ⊆ π ⁻¹' {k} ∧ (∀ i ∈ p, MeasurableSet[m i] (g i)) ∧
        f k = ⋂ i ∈ p, g i := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨p, hp, g, hg, hfk⟩ := hf k hk; exact ⟨p, g, fun _ ↦ ⟨hp, hg, hfk⟩⟩
    · exact ⟨∅, fun _ ↦ univ, fun h ↦ False.elim (hk h)⟩
  choose p g hpg using hrep
  have hp_disj : (S : Set κ).PairwiseDisjoint p := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (hpg k₁ hk₁).1 hi₁
    have h2 := (hpg k₂ hk₂).1 hi₂
    simp only [mem_preimage, mem_singleton_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  let T : Finset ι := S.biUnion p
  let G : ι → Set Ω := fun i ↦ if h : ∃ k ∈ S, i ∈ p k then g h.choose i else univ
  have hG_eq : ∀ k ∈ S, ∀ i ∈ p k, G i = g k i := by
    intro k hk i hi
    have hex : ∃ k' ∈ S, i ∈ p k' := ⟨k, hk, hi⟩
    have hk_eq : hex.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hp_disj hex.choose_spec.1 hk hne) hex.choose_spec.2 hi
    simp only [G, dite_eq_left hex, hk_eq]
  have hG_meas : ∀ i ∈ T, MeasurableSet[m i] (G i) := by
    intro i hi; obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hi
    rw [hG_eq k hk i hik]; exact (hpg k hk).2.1 i hik
  have hinter_eq : (⋂ k ∈ S, f k) = ⋂ i ∈ T, G i := by
    ext ω; simp only [mem_iInter, T, Finset.mem_biUnion]
    refine ⟨fun hω i ⟨k, hk, hik⟩ ↦ ?_, fun hω k hk ↦ ?_⟩
    · rw [hG_eq k hk i hik]; have hωk := hω k hk
      rw [(hpg k hk).2.2, mem_iInter₂] at hωk; exact hωk i hik
    · rw [(hpg k hk).2.2, mem_iInter₂]; intro i hik
      rw [← hG_eq k hk i hik]; exact hω i ⟨k, hk, hik⟩
  filter_upwards with _
  simp only [Kernel.const_apply]
  rw [hinter_eq, hind.meas_biInter hG_meas, Finset.prod_biUnion hp_disj]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [(hpg k hk).2.2, hind.meas_biInter (hpg k hk).2.1]
  exact Finset.prod_congr rfl fun i hik ↦ by rw [hG_eq k hk i hik]

private lemma integral_bernoulli_exp_factor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H B : Ω → ℝ} {p c : ℝ}
    (hH_meas : Measurable H) (hH_law : HasLaw H (expMeasure 1) P)
    (hB_meas : Measurable B) (hB_range : ∀ ω, B ω = 0 ∨ B ω = 1)
    (hB_prob : P.real {ω | B ω = 1} = p) (hHB : B ⟂ᵢ[P] H) (hc : 0 ≤ c) :
    ∫ ω, Real.exp (- (c * H ω * B ω)) ∂P = p / (1 + c) + (1 - p) := by
  have hpt : (fun ω ↦ Real.exp (- (c * H ω * B ω))) =
      fun ω ↦ B ω * Real.exp (-c * H ω) + (1 - B ω) := by
    ext ω; rcases hB_range ω with h0 | h1 <;> simp [*]
  have hB_bd : ∀ ω, ‖B ω‖ ≤ 1 := fun ω ↦ by rcases hB_range ω with h0 | h1 <;> simp [*]
  have hB_int : Integrable B P := Integrable.of_bound hB_meas.aestronglyMeasurable 1
    (ae_of_all _ hB_bd)
  have h1B_int : Integrable (fun ω ↦ 1 - B ω) P := (integrable_const 1).sub hB_int
  have hH_pos : ∀ᵐ ω ∂P, 0 < H ω := ae_pos_of_hasLaw_expMeasure hH_law
  have hexp_meas : Measurable fun ω ↦ Real.exp (-c * H ω) :=
    Real.measurable_exp.comp (measurable_const.mul hH_meas)
  have hmul_int : Integrable (fun ω ↦ B ω * Real.exp (-c * H ω)) P := by
    refine Integrable.of_bound (hB_meas.mul hexp_meas).aestronglyMeasurable 1 ?_
    filter_upwards [hH_pos] with ω hω
    have hexp_le : Real.exp (-c * H ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (hB_bd ω) hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  rw [hpt, integral_add hmul_int h1B_int]
  have hind : B ⟂ᵢ[P] (fun ω ↦ Real.exp (-c * H ω)) :=
    hHB.comp measurable_id (ψ := fun x : ℝ ↦ Real.exp (-c * x)) (by fun_prop)
  rw [hind.integral_fun_mul_eq_mul_integral hB_meas.aestronglyMeasurable
    hexp_meas.aestronglyMeasurable]
  have hB_ind : B = (B ⁻¹' {(1 : ℝ)}).indicator (1 : Ω → ℝ) := by
    ext ω; rcases hB_range ω with h0 | h1 <;> simp [*]
  have hEB : ∫ ω, B ω ∂P = p := by
    rw [hB_ind, integral_indicator_one (hB_meas (measurableSet_singleton (1 : ℝ)))]
    simpa [Set.preimage] using hB_prob
  have hE1B : ∫ ω, (1 - B ω) ∂P = 1 - p := by
    rw [integral_sub (integrable_const 1) hB_int, integral_const, probReal_univ,
      smul_eq_mul, mul_one, hEB]
  have hEH : ∫ ω, Real.exp (-c * H ω) ∂P = 1 / (1 + c) := by
    have hcomp := hH_law.integral_comp (f := fun x : ℝ ↦ Real.exp (-c * x)) (by fun_prop)
    have hmgf : ∫ x : ℝ, Real.exp (-c * x) ∂expMeasure 1 = mgf id (expMeasure 1) (-c) := rfl
    change ∫ ω, ((fun x : ℝ ↦ Real.exp (-c * x)) ∘ H) ω ∂P = _
    rw [hcomp, hmgf, mgf_id_expMeasure one_pos (by linarith)]
    ring
  rw [hEB, hEH, hE1B]
  ring

/-- Conditional success probability formula (`eq:eq_md2`, Steps (a) and (b)): given target RCS
`σ_c ~ Exp(1 / σ_bar)`, i.i.d. unit-mean exponential fading powers `h_j ~ Exp(1)`, and i.i.d.
Bernoulli(`p`) ALOHA activity indicators `B_j` mutually independent, the probability that
`SF > β_SF` equals `∏ j, (p / (1 + β'_SF w_j^{-α}) + 1 - p)`. -/
theorem prob_signalFraction_gt_eq_condSuccessProbFinite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (σ_c : Ω → ℝ) (h B : Fin m → Ω → ℝ)
    {γ P_tx R σ_bar β_SF α p : ℝ} {w : Fin m → ℝ}
    (hγ : 0 < γ) (hP_tx : 0 < P_tx) (hR : 0 < R) (hσ_bar : 0 < σ_bar)
    (hβ_nonneg : 0 ≤ β_SF) (hβ_lt : β_SF < 1)
    (_hp_nonneg : 0 ≤ p) (_hp_le : p ≤ 1) (hw : ∀ j, 0 < w j)
    (hσ_law : HasLaw σ_c (expMeasure (1 / σ_bar)) P)
    (hh_law : ∀ j, HasLaw (h j) (expMeasure 1) P)
    (hB_meas : ∀ j, Measurable (B j))
    (hB_range : ∀ j ω, B j ω = 0 ∨ B j ω = 1)
    (hB_prob : ∀ j, P.real {ω | B j ω = 1} = p)
    (hindep : iIndepFun (Sum.elim (fun _ : Unit ↦ σ_c) (Sum.elim h B)) P) :
    P.real {ω | signalFraction (signalPower γ (σ_c ω) P_tx R α)
      (∑ j, singleInterfererPower P_tx γ (h j ω * B j ω) (w j) α) > β_SF} =
      condSuccessProbFinite p (betaSFPrime β_SF σ_bar R α) α w := by
  have hrate : 0 < 1 / σ_bar := one_div_pos.mpr hσ_bar
  have _ : IsProbabilityMeasure (expMeasure (1 / σ_bar)) := isProbabilityMeasure_expMeasure hrate
  have _ : IsProbabilityMeasure P := hσ_law.isProbabilityMeasure
  let σ_c' : Ω → ℝ := hσ_law.aemeasurable.mk σ_c
  let h' : Fin m → Ω → ℝ := fun j ↦ (hh_law j).aemeasurable.mk (h j)
  have hσ_meas : Measurable σ_c' := hσ_law.aemeasurable.measurable_mk
  have hh_meas : ∀ j, Measurable (h' j) := fun j ↦ (hh_law j).aemeasurable.measurable_mk
  have hσ_ae : σ_c =ᵐ[P] σ_c' := hσ_law.aemeasurable.ae_eq_mk
  have hh_ae : ∀ j, h j =ᵐ[P] h' j := fun j ↦ (hh_law j).aemeasurable.ae_eq_mk
  have hσ_law' : HasLaw σ_c' (expMeasure (1 / σ_bar)) P := hσ_law.congr hσ_ae.symm
  have hh_law' : ∀ j, HasLaw (h' j) (expMeasure 1) P := fun j ↦ (hh_law j).congr (hh_ae j).symm
  let X' : Unit ⊕ Fin m ⊕ Fin m → Ω → ℝ := Sum.elim (fun _ ↦ σ_c') (Sum.elim h' B)
  have hX'_meas : ∀ i, Measurable (X' i) := by
    rintro (⟨⟩ | j | j); exacts [hσ_meas, hh_meas j, hB_meas j]
  have hindep' : iIndepFun X' P := by
    refine hindep.congr ?_; rintro (⟨⟩ | j | j); exacts [hσ_ae, hh_ae j, EventuallyEq.rfl]
  let Y : Ω → ℝ := fun ω ↦ ∑ j, singleInterfererPower P_tx γ (h' j ω * B j ω) (w j) α
  let Y_pos : Ω → ℝ := fun ω ↦ max (Y ω) 0
  have hY_pos_meas : Measurable Y_pos := by
    refine Measurable.max ?_ measurable_const
    exact Finset.measurable_sum Finset.univ fun j _ ↦ by
      unfold singleInterfererPower
      exact (measurable_const.mul ((hh_meas j).mul (hB_meas j))).mul measurable_const
  have hY_ae : Y =ᵐ[P] Y_pos := by
    have hall : ∀ᵐ ω ∂P, ∀ j, 0 < h' j ω :=
      ae_all_iff.mpr fun j ↦ ae_pos_of_hasLaw_expMeasure (hh_law' j)
    filter_upwards [hall] with ω hω
    have hnonneg : 0 ≤ Y ω := Finset.sum_nonneg fun j _ ↦ by
      refine singleInterfererPower_nonneg hP_tx.le hγ.le ?_ (hw j).le
      rcases hB_range j ω with h0 | h1 <;> simp [*, (hω j).le]
    exact (max_eq_left hnonneg).symm
  have hσ_pos_ae : ∀ᵐ ω ∂P, 0 < σ_c' ω := ae_pos_of_hasLaw_expMeasure hσ_law'
  let E : Set (ℝ × ℝ) :=
    {z | 0 ≤ z.1 ∧ signalFraction (signalPower γ z.1 P_tx R α) z.2 > β_SF}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_const
      (show Measurable fun z : ℝ × ℝ ↦ signalFraction (signalPower γ z.1 P_tx R α) z.2 by
        unfold signalFraction signalPower; fun_prop))
  have hevent_ae :
      {ω | signalFraction (signalPower γ (σ_c ω) P_tx R α)
        (∑ j, singleInterfererPower P_tx γ (h j ω * B j ω) (w j) α) > β_SF} =ᵐ[P]
        {ω | (σ_c' ω, Y_pos ω) ∈ E} := by
    have hall_h : ∀ᵐ ω ∂P, ∀ j, h j ω = h' j ω := ae_all_iff.mpr hh_ae
    filter_upwards [hσ_ae, hall_h, hY_ae, hσ_pos_ae] with ω hωσ hωh hωY hωpos
    simp only [mem_ofPred_eq, E, gt_iff_lt]
    have hsum_eq :
        (∑ j, singleInterfererPower P_tx γ (h j ω * B j ω) (w j) α) = Y_pos ω := by
      rw [← hωY]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hωh j]
    rw [hωσ, hsum_eq]
    exact ⟨fun hlt ↦ ⟨hωpos.le, hlt⟩, fun hlt ↦ hlt.2⟩
  have hσY_indep : σ_c' ⟂ᵢ[P] Y_pos := by
    let π₁ : Unit ⊕ Fin m ⊕ Fin m → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
    have hi1 := (iIndep_iSup_of_fibers hX'_meas hindep' π₁).indep (by decide : true ≠ false)
    let mT := ⨆ i ∈ π₁ ⁻¹' {true}, MeasurableSpace.comap (X' i) inferInstance
    let mF := ⨆ i ∈ π₁ ⁻¹' {false}, MeasurableSpace.comap (X' i) inferInstance
    have hσ_mT : Measurable[mT] σ_c' := by
      rw [measurable_iff_comap_le]
      exact le_iSup₂ (f := fun i (_ : i ∈ π₁ ⁻¹' {true}) ↦
        MeasurableSpace.comap (X' i) inferInstance) (Sum.inl ()) rfl
    have hY_mF : Measurable[mF] Y_pos := by
      let gF : (Fin m ⊕ Fin m → ℝ) → ℝ := fun z ↦
        max (∑ j : Fin m,
          singleInterfererPower P_tx γ (z (Sum.inl j) * z (Sum.inr j)) (w j) α) 0
      have hgF : Measurable gF := by
        refine Measurable.max ?_ measurable_const
        exact Finset.measurable_sum Finset.univ fun j _ ↦ by
          unfold singleInterfererPower
          exact (measurable_const.mul
            ((measurable_pi_apply (Sum.inl j)).mul
              (measurable_pi_apply (Sum.inr j)))).mul measurable_const
      have hcoord : Measurable[mF] (fun ω (k : Fin m ⊕ Fin m) ↦ X' (Sum.inr k) ω) := by
        rw [measurable_pi_iff]; intro k; rw [measurable_iff_comap_le]
        exact le_iSup₂ (f := fun i (_ : i ∈ π₁ ⁻¹' {false}) ↦
          MeasurableSpace.comap (X' i) inferInstance) (Sum.inr k) rfl
      exact hgF.comp hcoord
    exact indep_of_indep_of_le hi1 hσ_mT.comap_le hY_mF.comap_le
  have h_map_prod : P.map (fun ω ↦ (σ_c' ω, Y_pos ω)) =
      (expMeasure (1 / σ_bar)).prod (P.map Y_pos) := by
    rw [hσY_indep.map_prod_eq_prod_map_map hσ_meas.aemeasurable hY_pos_meas.aemeasurable,
      hσ_law'.map_eq]
  let thr : ℝ → ℝ := fun y ↦ (β_SF * (y / (γ * P_tx))) / (R ^ (-2 * α) * (1 - β_SF))
  have hthr_nonneg : ∀ {y : ℝ}, 0 ≤ y → 0 ≤ thr y := fun {y} hy ↦ by
    have h1β : 0 < 1 - β_SF := sub_pos.mpr hβ_lt
    have hRp : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
    dsimp [thr]; positivity
  have hstep_a : P.real {ω | (σ_c' ω, Y_pos ω) ∈ E} =
      ∫ ω, Real.exp (- (1 / σ_bar) * thr (Y ω)) ∂P := by
    have hmap_real : P.real {ω | (σ_c' ω, Y_pos ω) ∈ E} =
        ((expMeasure (1 / σ_bar)).prod (P.map Y_pos)).real E := by
      rw [← h_map_prod, map_measureReal_apply (hσ_meas.prodMk hY_pos_meas) hE_meas]; rfl
    rw [hmap_real, measureReal_def, Measure.prod_apply_symm hE_meas]
    have hmeas_sec : Measurable fun y : ℝ ↦
        (expMeasure (1 / σ_bar)) ((fun x : ℝ ↦ (x, y)) ⁻¹' E) :=
      measurable_measure_prodMk_right hE_meas
    rw [← integral_toReal hmeas_sec.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _),
      integral_map hY_pos_meas.aemeasurable hmeas_sec.ennreal_toReal.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hY_ae] with ω hωY
    have hy0 : 0 ≤ Y_pos ω := le_max_right _ _
    have hsec_eq : (fun x : ℝ ↦ (x, Y_pos ω)) ⁻¹' E = Ioi (thr (Y_pos ω)) := by
      ext x; simp only [mem_preimage, E, mem_ofPred_eq, mem_Ioi, gt_iff_lt]
      refine ⟨fun ⟨hx0, hsf⟩ ↦
        (signalFraction_gt_iff hγ hP_tx hR hx0 hβ_nonneg hβ_lt hy0).mp hsf, fun hxt ↦ ?_⟩
      have hx0 : 0 ≤ x := (hthr_nonneg hy0).trans hxt.le
      exact ⟨hx0, (signalFraction_gt_iff hγ hP_tx hR hx0 hβ_nonneg hβ_lt hy0).mpr hxt⟩
    change ((expMeasure (1 / σ_bar)) ((fun x : ℝ ↦ (x, Y_pos ω)) ⁻¹' E)).toReal = _
    rw [← measureReal_def, hsec_eq, measureReal_Ioi_expMeasure hrate (thr (Y_pos ω)),
      ite_eq_left (hthr_nonneg hy0), ← hωY, neg_mul]
  rw [measureReal_congr hevent_ae, hstep_a]
  let β' := betaSFPrime β_SF σ_bar R α
  let Z : Fin m → Ω → ℝ := fun j ω ↦ Real.exp (- (β' * (w j) ^ (-α) * h' j ω * B j ω))
  have hexp_eq : ∀ ω, Real.exp (- (1 / σ_bar) * thr (Y ω)) = ∏ j : Fin m, Z j ω := by
    intro ω; rw [← Real.exp_sum]; congr 1
    dsimp [thr, Y, singleInterfererPower, β', betaSFPrime]
    have hRp : R ^ (-2 * α) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have h1β : 1 - β_SF ≠ 0 := (sub_pos.mpr hβ_lt).ne'
    simp only [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  simp_rw [hexp_eq]
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦
    Real.measurable_exp.comp (((measurable_const.mul (hh_meas j)).mul (hB_meas j)).neg)
  have hZ_indep : iIndepFun Z P := by
    let π₂ : Unit ⊕ Fin m ⊕ Fin m → Option (Fin m) :=
      Sum.elim (fun _ ↦ none) (Sum.elim some some)
    have hi2 := (iIndep_iSup_of_fibers hX'_meas hindep' π₂).precomp
      (g := (some : Fin m → Option (Fin m))) (@Option.some_injective (Fin m))
    refine iIndep_of_iIndep_of_le hi2 fun j ↦ ?_
    rw [← measurable_iff_comap_le]
    let mJ := ⨆ i ∈ π₂ ⁻¹' {some j}, MeasurableSpace.comap (X' i) inferInstance
    have hh_mJ : Measurable[mJ] (h' j) := by
      rw [measurable_iff_comap_le]
      exact le_iSup₂ (f := fun i (_ : i ∈ π₂ ⁻¹' {some j}) ↦
        MeasurableSpace.comap (X' i) inferInstance) (Sum.inr (Sum.inl j)) rfl
    have hB_mJ : Measurable[mJ] (B j) := by
      rw [measurable_iff_comap_le]
      exact le_iSup₂ (f := fun i (_ : i ∈ π₂ ⁻¹' {some j}) ↦
        MeasurableSpace.comap (X' i) inferInstance) (Sum.inr (Sum.inr j)) rfl
    exact Real.measurable_exp.comp (((measurable_const.mul hh_mJ).mul hB_mJ).neg)
  rw [hZ_indep.integral_fun_prod_eq_prod_integral fun j ↦ (hZ_meas j).aestronglyMeasurable,
    condSuccessProbFinite_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hHB : B j ⟂ᵢ[P] h' j :=
    hindep'.indepFun (i := Sum.inr (Sum.inr j)) (j := Sum.inr (Sum.inl j)) (by simp)
  have hc_nonneg : 0 ≤ β' * (w j) ^ (-α) :=
    mul_nonneg (betaSFPrime_nonneg hβ_nonneg hβ_lt hσ_bar hR) (Real.rpow_nonneg (hw j).le _)
  have hfac := integral_bernoulli_exp_factor (hh_meas j) (hh_law' j) (hB_meas j)
    (hB_range j) (hB_prob j) hHB hc_nonneg
  simpa [Z, condSuccessFactor, β', mul_assoc] using hfac

/-! ### Meta Distribution CCDF -/

/-- Meta distribution complementary cumulative distribution function (CCDF)
`F_{p_SF}(t_SF) = P(p_SF ≥ t_SF)` (`eq:eq_md`), measuring the fraction of network realizations
whose conditional success probability meets or exceeds reliability threshold `t_SF`. -/
def metaDistCCDF {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (p_SF : Ω₀ → ℝ) (t_SF : ℝ) : ℝ :=
  P.real {ω | t_SF ≤ p_SF ω}

/-- Defining equation for `metaDistCCDF`. -/
theorem metaDistCCDF_def {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (p_SF : Ω₀ → ℝ) (t_SF : ℝ) :
    metaDistCCDF P p_SF t_SF = P.real {ω | t_SF ≤ p_SF ω} := (rfl)

/-- Nonnegativity of `metaDistCCDF`. -/
theorem metaDistCCDF_nonneg {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (p_SF : Ω₀ → ℝ) (t_SF : ℝ) :
    0 ≤ metaDistCCDF P p_SF t_SF :=
  measureReal_nonneg

/-- Upper bound `metaDistCCDF P p_SF t_SF ≤ 1` on any probability space. -/
theorem metaDistCCDF_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] (p_SF : Ω₀ → ℝ) (t_SF : ℝ) :
    metaDistCCDF P p_SF t_SF ≤ 1 :=
  (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ

/-- For a probability-valued conditional success probability (`0 ≤ p_SF` a.e.), `metaDistCCDF`
equals `1` at every nonpositive threshold `t_SF ≤ 0`. -/
theorem metaDistCCDF_of_nonpos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {p_SF : Ω₀ → ℝ}
    (hp0 : ∀ᵐ ω ∂P, 0 ≤ p_SF ω) {t_SF : ℝ} (ht : t_SF ≤ 0) :
    metaDistCCDF P p_SF t_SF = 1 := by
  rw [metaDistCCDF_def]
  have hae : {ω | t_SF ≤ p_SF ω} =ᵐ[P] univ := by
    filter_upwards [hp0] with ω hω; simp [ht.trans hω]
  rw [measureReal_congr hae, probReal_univ]

/-- For a probability-valued conditional success probability (`p_SF ≤ 1` a.e.), `metaDistCCDF`
vanishes at every threshold `t_SF > 1`. -/
theorem metaDistCCDF_of_gt_one {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) {p_SF : Ω₀ → ℝ}
    (hp1 : ∀ᵐ ω ∂P, p_SF ω ≤ 1) {t_SF : ℝ} (ht : 1 < t_SF) :
    metaDistCCDF P p_SF t_SF = 0 := by
  rw [metaDistCCDF_def]
  have hae : {ω | t_SF ≤ p_SF ω} =ᵐ[P] (∅ : Set Ω₀) := by
    filter_upwards [hp1] with ω hω; simp [not_le.mpr (hω.trans_lt ht)]
  rw [measureReal_congr hae, measureReal_empty]

/-- Antitonicity of `metaDistCCDF P p_SF` in the reliability threshold `t_SF`. -/
theorem metaDistCCDF_antitone {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsFiniteMeasure P] (p_SF : Ω₀ → ℝ) :
    Antitone (metaDistCCDF P p_SF) := by
  intro t₁ t₂ ht; rw [metaDistCCDF_def, metaDistCCDF_def]
  exact measureReal_mono (fun ω hω ↦ ht.trans hω) (measure_ne_top P _)

/-! ### Street-Coordinate Interfering Distances -/

/-- Euclidean distance `√((r / sin θ + v |cos θ|)^2 + (v sin θ)^2)` from the ego radar at the
origin to an interfering vehicle at street coordinate `v` along line `(r, θ)`. -/
def plcpInterferingDist (r θ v : ℝ) : ℝ :=
  √((r / Real.sin θ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2)

/-- Defining equation for `plcpInterferingDist`. -/
theorem plcpInterferingDist_def (r θ v : ℝ) :
    plcpInterferingDist r θ v =
      √((r / Real.sin θ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2) := (rfl)

/-- Nonnegativity of `plcpInterferingDist`. -/
theorem plcpInterferingDist_nonneg (r θ v : ℝ) : 0 ≤ plcpInterferingDist r θ v :=
  Real.sqrt_nonneg _

/-- Euclidean distance `√((r / sin θ - r₀ + v |cos θ|)^2 + (v sin θ)^2)` from the ego radar at
`(0, r₀)` to an interfering vehicle at street coordinate `v` along line `(r, θ)` in BLCP. -/
def blcpInterferingDist (r₀ r θ v : ℝ) : ℝ :=
  √((r / Real.sin θ - r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2)

/-- Defining equation for `blcpInterferingDist`. -/
theorem blcpInterferingDist_def (r₀ r θ v : ℝ) :
    blcpInterferingDist r₀ r θ v =
      √((r / Real.sin θ - r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2) := (rfl)

/-- Nonnegativity of `blcpInterferingDist`. -/
theorem blcpInterferingDist_nonneg (r₀ r θ v : ℝ) : 0 ≤ blcpInterferingDist r₀ r θ v :=
  Real.sqrt_nonneg _

/-- Specialization of `blcpInterferingDist` at `r₀ = 0` to `plcpInterferingDist`. -/
@[simp]
theorem blcpInterferingDist_zero (r θ v : ℝ) :
    blcpInterferingDist 0 r θ v = plcpInterferingDist r θ v := by
  simp [blcpInterferingDist_def, plcpInterferingDist_def]

end Papers.arxiv_2412_00441
