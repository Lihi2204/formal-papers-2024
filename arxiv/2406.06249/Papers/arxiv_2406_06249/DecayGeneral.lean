module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v2, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2406_06249.Existence
public import Papers.arxiv_2406_06249.PressureAsymptotics

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# General Exponential Decay of Correlations and Sub-Configuration Mixing

General decay of pair and finite-subconfiguration correlations for infinite-volume GNZ Gibbs
measures on hierarchical dyadic cubes, proved under standard Lean axioms. We bridge the
cube-indexed correlation factor `corrFactor` to the scale-indexed `homCorrFactor`, deduce
logarithmic correlation asymptotics and the general homogeneous pair-decorrelation theorem, derive
gas-phase and stability-threshold exponential decorrelation bounds via `decorrConst`, establish
finite-subconfiguration covariance factorization and exponential mixing, and verify the two
converse examples relating Hausdorff/sup-norm distance and `lsc`.

## Main declarations

* `Papers.arxiv_2406_06249.corrFactor_eq_homCorrFactor_of_isHomogeneous`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.pressure_lt_top_of_isHomogeneous`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.stabilityThreshold_le_pressure_of_isHomogeneous`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.tendsto_scale_mul_pressure_sub_partialPressure`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.limsup_log_homCorrFactor_eq`,
  `Papers.arxiv_2406_06249.decay_hom_general`: homogeneous correlation factor asymptotics and
  general pair decorrelation theorem.
* `Papers.arxiv_2406_06249.decorrConst`,
  `Papers.arxiv_2406_06249.abs_cov_le_decorrConst_mul_exp`,
  `Papers.arxiv_2406_06249.tendsto_decorrConst_zero`,
  `Papers.arxiv_2406_06249.exp_decorrelation_gas_phase`,
  `Papers.arxiv_2406_06249.limsup_log_decorrConst_stabilityThreshold`: gas-phase exponential
  decorrelation and supremal-rate asymptotics at the stability threshold.
* `Papers.arxiv_2406_06249.corrFactorSet`,
  `Papers.arxiv_2406_06249.commonStrictAncestors`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.measure_union_subset`,
  `Papers.arxiv_2406_06249.setLsc`, `Papers.arxiv_2406_06249.setHierDist`,
  `Papers.arxiv_2406_06249.setDecorrConst`,
  `Papers.arxiv_2406_06249.abs_cov_finset_le_setDecorrConst_mul_exp`: sub-configuration
  covariance factorization, ancestor bounds, and exponential mixing.
* `Papers.arxiv_2406_06249.exists_hausdorffDist_eq_one_lsc_ge`,
  `Papers.arxiv_2406_06249.exists_lsc_eq_hausdorffDist_lt`: converse examples between Hausdorff /
  sup-norm distance and lowest common scale `lsc`.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v2`), Sections 2.3 (`\label{thm:decay-hom-general}` and
gas-phase / stability-threshold exponential decorrelation remarks) and 3.3
(`\label{lem:R-asymptotics-general}`, proof of `\ref{thm:decay-hom-general}`, and
sub-configuration covariance factorization and exponential mixing).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

section HomogeneousDecay

variable {d : ℕ} [NeZero d]

private lemma summable_of_isGibbsMeasure_of_isHomogeneous {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))) ∧
      Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ))) :=
  (gibbsMeasures_nonempty_iff_of_isHomogeneous hz).1 ⟨P, mem_gibbsMeasures.2 hP⟩

/-- For a homogeneous activity, `corrFactor z B` depends only on the scale `B.scale`. -/
theorem corrFactor_eq_homCorrFactor_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) (B : HierCube d) :
    corrFactor z B = homCorrFactor z B.scale := by
  rw [corrFactor_def, tprod_blocksAbove_eq_homCorrFactor hz B,
    ENNReal.add_sub_cancel_left ENNReal.one_ne_top]

/-- Under a Gibbs measure for a homogeneous activity, `pressureENNReal z` is finite. -/
theorem IsGibbsMeasure.pressureENNReal_lt_top_of_isHomogeneous {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    pressureENNReal z < ⊤ := by
  obtain ⟨h₁, h₂⟩ := summable_of_isGibbsMeasure_of_isHomogeneous hP hz
  exact pressureENNReal_lt_top_of_summable h₁ h₂

/-- Under a Gibbs measure for a homogeneous activity, `pressure z < ⊤`. -/
theorem IsGibbsMeasure.pressure_lt_top_of_isHomogeneous {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    pressure z < ⊤ := by
  rw [pressure_def]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.2
    (hP.pressureENNReal_lt_top_of_isHomogeneous hz)

/-- Under a Gibbs measure for a homogeneous activity, `stabilityThreshold z ≤ pressure z`. -/
theorem IsGibbsMeasure.stabilityThreshold_le_pressure_of_isHomogeneous {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    stabilityThreshold z ≤ pressure z := by
  exact stabilityThreshold_le_pressure_of_summable hz
    (summable_of_isGibbsMeasure_of_isHomogeneous hP hz).1

/-- Under a Gibbs measure for a homogeneous activity, `2^{d j} (p - p_{j - 1}) → 0`. -/
theorem IsGibbsMeasure.tendsto_scale_mul_pressure_sub_partialPressure {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    Filter.Tendsto
      (fun j : ℤ ↦ (2 : ℝ) ^ ((d : ℤ) * j) *
        ((pressureENNReal z).toReal - partialPressure z (j - 1)))
      Filter.atTop (nhds 0) := by
  obtain ⟨h₁, h₂⟩ := summable_of_isGibbsMeasure_of_isHomogeneous hP hz
  exact Papers.arxiv_2406_06249.tendsto_scale_mul_pressure_sub_partialPressure h₁ h₂

/-- Logarithmic asymptotics of `homCorrFactor z j` and `effActivity z (originCube d j)` under a
homogeneous Gibbs measure. -/
theorem IsGibbsMeasure.limsup_log_homCorrFactor_eq {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (homCorrFactor z j))
        Filter.atTop = stabilityThreshold z - pressure z ∧
      Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (effActivity z (originCube d j) : ℝ≥0∞))
        Filter.atTop = stabilityThreshold z - pressure z ∧
      stabilityThreshold z - pressure z ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := summable_of_isGibbsMeasure_of_isHomogeneous hP hz
  have hzhat := limsup_log_effActivity_eq_sub hz h₁ h₂
  have hR := limsup_log_homCorrFactor_eq_limsup_log_effActivity hz h₂
  exact ⟨hR.trans hzhat, hzhat, stabilityThreshold_sub_pressure_nonpos hz h₁ h₂⟩

/-- Under a Gibbs measure for a homogeneous activity, `homCorrFactor z j` is finite for every
scale `j : ℤ`. -/
theorem IsGibbsMeasure.homCorrFactor_lt_top_of_isHomogeneous {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) (j : ℤ) :
    homCorrFactor z j < ⊤ :=
  homCorrFactor_lt_top_of_summable hz (summable_of_isGibbsMeasure_of_isHomogeneous hP hz).2 j

/-- Under a Gibbs measure for a homogeneous activity, `(homCorrFactor z j).toReal` is antitone in
`j : ℤ`. -/
theorem IsGibbsMeasure.homCorrFactor_toReal_antitone {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    Antitone (fun j : ℤ ↦ (homCorrFactor z j).toReal) := fun i _ hij ↦
  ENNReal.toReal_mono (hP.homCorrFactor_lt_top_of_isHomogeneous hz i).ne
    (homCorrFactor_antitone z hij)

/-- Under a Gibbs measure for a homogeneous activity, `(homCorrFactor z j).toReal → 0` as
`j → ∞`. -/
theorem IsGibbsMeasure.tendsto_homCorrFactor_toReal_zero {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z) :
    Filter.Tendsto (fun j : ℤ ↦ (homCorrFactor z j).toReal) Filter.atTop (nhds 0) := by
  have ht := tendsto_homCorrFactor_zero hz (summable_of_isGibbsMeasure_of_isHomogeneous hP hz).2
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- Exact `ℝ≥0∞` occurrence factorization for disjoint cubes under a homogeneous Gibbs measure. -/
theorem IsGibbsMeasure.measure_pair_eq_mul_one_add_homCorrFactor {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z)
    {B B' : HierCube d} (hdisj : Disjoint B.toSet B'.toSet) :
    P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω} =
      P {ω | B ∈ ω} * P {ω | B' ∈ ω} * (1 + homCorrFactor z (lsc B B')) := by
  have hne : B ≠ B' := fun h ↦ by
    subst h; exact B.toSet_nonempty.ne_empty (disjoint_self.1 hdisj)
  have hno : IsNonOverlap ({B, B'} : Set (HierCube d)) := isNonOverlap_pair.2 (Or.inr hdisj)
  rw [hP.measure_pair_subset hne, ite_eq_left_iff.2 fun h ↦ absurd hno h,
    disjoint_strictJoinCube_eq_sup hdisj, corrFactor_eq_homCorrFactor_of_isHomogeneous hz, lsc_def]

/-- Exact real covariance factorization for disjoint cubes under a homogeneous Gibbs measure. -/
theorem IsGibbsMeasure.cov_eq_mul_homCorrFactor {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (hz : IsHomogeneous z)
    {B B' : HierCube d} (hdisj : Disjoint B.toSet B'.toSet) :
    (P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal =
      (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal *
        (homCorrFactor z (lsc B B')).toReal := by
  have := hP.isProbabilityMeasure
  have hR_ne : homCorrFactor z (lsc B B') ≠ ⊤ :=
    (hP.homCorrFactor_lt_top_of_isHomogeneous hz (lsc B B')).ne
  have heq := congrArg ENNReal.toReal (hP.measure_pair_eq_mul_one_add_homCorrFactor hz hdisj)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top hR_ne, ENNReal.toReal_one] at heq
  rw [heq]; ring

/-- General homogeneous pair-decorrelation theorem: stability threshold vs. pressure, exact pair
covariance factorization via `homCorrFactor z (lsc B B')`, monotone decay of `homCorrFactor`, and
logarithmic asymptotics. -/
theorem decay_hom_general {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) :
    (stabilityThreshold z ≤ pressure z ∧ pressure z < ⊤) ∧
      (∀ B B' : HierCube d, Disjoint B.toSet B'.toSet →
        (P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
          (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal =
          (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal *
            (homCorrFactor z (lsc B B')).toReal) ∧
      Antitone (fun j : ℤ ↦ (homCorrFactor z j).toReal) ∧
      Filter.Tendsto (fun j : ℤ ↦ (homCorrFactor z j).toReal) Filter.atTop (nhds 0) ∧
      Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (homCorrFactor z j))
        Filter.atTop = stabilityThreshold z - pressure z ∧
      Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (effActivity z (originCube d j) : ℝ≥0∞))
        Filter.atTop = stabilityThreshold z - pressure z ∧
      stabilityThreshold z - pressure z ≤ 0 :=
  ⟨⟨hP.stabilityThreshold_le_pressure_of_isHomogeneous hz,
      hP.pressure_lt_top_of_isHomogeneous hz⟩,
    fun _ _ hdisj ↦ hP.cov_eq_mul_homCorrFactor hz hdisj,
    hP.homCorrFactor_toReal_antitone hz,
    hP.tendsto_homCorrFactor_toReal_zero hz,
    hP.limsup_log_homCorrFactor_eq hz⟩

end HomogeneousDecay

section ExponentialDecorrelation

variable {d : ℕ} [NeZero d]

/-- Exponentially rescaled correlation prefactor `C_j(θ) = R_j * exp((p - θ) * 2^{d j})`. -/
noncomputable def decorrConst (z : HierCube d → ℝ≥0) (θ : ℝ) (j : ℤ) : ℝ :=
  (homCorrFactor z j).toReal *
    Real.exp (((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j))

theorem decorrConst_def (z : HierCube d → ℝ≥0) (θ : ℝ) (j : ℤ) :
    decorrConst z θ j =
      (homCorrFactor z j).toReal *
        Real.exp (((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j)) := by
  rw [decorrConst]

theorem decorrConst_nonneg (z : HierCube d → ℝ≥0) (θ : ℝ) (j : ℤ) : 0 ≤ decorrConst z θ j := by
  rw [decorrConst_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-- Exponential decorrelation upper bound for disjoint cubes in terms of `decorrConst` and
`hierDist`. -/
theorem abs_cov_le_decorrConst_mul_exp {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) (θ : ℝ) {B B' : HierCube d}
    (hdisj : Disjoint B.toSet B'.toSet) :
    |(P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal| ≤
      decorrConst z θ (lsc B B') *
        Real.exp (-((pressureENNReal z).toReal - θ) * hierDist B B') := by
  have := hP.isProbabilityMeasure
  have hne : B ≠ B' := fun h ↦ by
    subst h; exact B.toSet_nonempty.ne_empty (disjoint_self.1 hdisj)
  have hD : hierDist B B' = (2 : ℝ) ^ ((d : ℤ) * lsc B B') := by
    rw [hierDist_def, ite_eq_right_iff.2 fun h ↦ absurd h hne]
  have hcancel :
      decorrConst z θ (lsc B B') *
          Real.exp (-((pressureENNReal z).toReal - θ) * hierDist B B') =
        (homCorrFactor z (lsc B B')).toReal := by
    rw [decorrConst_def, hD, mul_assoc, ← Real.exp_add]
    have hzero :
        ((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * lsc B B') +
          -((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * lsc B B') = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  rw [hcancel, hP.cov_eq_mul_homCorrFactor hz hdisj]
  have hp1 : 0 ≤ (P {ω | B ∈ ω}).toReal := ENNReal.toReal_nonneg
  have hp2 : 0 ≤ (P {ω | B' ∈ ω}).toReal := ENNReal.toReal_nonneg
  have hp1_le : (P {ω | B ∈ ω}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := P))
  have hp2_le : (P {ω | B' ∈ ω}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := P))
  have hR0 : 0 ≤ (homCorrFactor z (lsc B B')).toReal := ENNReal.toReal_nonneg
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hR0)]
  exact mul_le_of_le_one_left hR0 ((mul_le_of_le_one_left hp2 hp1_le).trans hp2_le)

private lemma tendsto_two_zpow_mul_atTop :
    Filter.Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ ((d : ℤ) * j)) Filter.atTop Filter.atTop := by
  let b : ℝ := (2 : ℝ) ^ d
  have hb : 1 < b := one_lt_pow₀ one_lt_two (NeZero.ne d)
  have htoNat : Filter.Tendsto Int.toNat Filter.atTop Filter.atTop :=
    tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨(N : ℤ), fun j hj ↦ by omega⟩
  have hb_tend : Filter.Tendsto (fun n : ℕ ↦ b ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb
  refine (hb_tend.comp htoNat).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj0
  dsimp only [Function.comp_def, b]
  rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, Int.toNat_of_nonneg hj0]

/-- Whenever `stabilityThreshold z < θ`, the exponential decorrelation prefactor
`decorrConst z θ j` tends to `0` as `j → ∞`. -/
theorem tendsto_decorrConst_zero {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) {θ : ℝ}
    (hθ_gt : stabilityThreshold z < (θ : EReal)) :
    Filter.Tendsto (decorrConst z θ) Filter.atTop (nhds 0) := by
  set pReal : ℝ := (pressureENNReal z).toReal
  have hp_fin : pressureENNReal z < ⊤ := hP.pressureENNReal_lt_top_of_isHomogeneous hz
  have hp_eq : pressure z = (pReal : EReal) := by
    rw [pressure_def, EReal.coe_ennreal_toReal hp_fin.ne]
  have hlim_sub : Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j))
      Filter.atTop = stabilityThreshold z - (pReal : EReal) := by
    rw [(hP.limsup_log_homCorrFactor_eq hz).1, hp_eq]
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      stabilityThreshold z - (pReal : EReal) < ((θ - pReal - δ : ℝ) : EReal) := by
    rcases eq_or_ne (stabilityThreshold z) ⊥ with hbot | hnbot
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [hbot, EReal.bot_sub]; exact EReal.bot_lt_coe _
    · have hlt_top : stabilityThreshold z < ⊤ :=
        (hP.stabilityThreshold_le_pressure_of_isHomogeneous hz).trans_lt
          (hP.pressure_lt_top_of_isHomogeneous hz)
      set s : ℝ := (stabilityThreshold z).toReal
      have hs_eq : (s : EReal) = stabilityThreshold z := EReal.coe_toReal hlt_top.ne hnbot
      have hsθ : s < θ := EReal.coe_lt_coe_iff.1 (hs_eq.symm ▸ hθ_gt)
      refine ⟨(θ - s) / 2, by linarith, ?_⟩
      rw [← hs_eq, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hex_delta
  have hlim_lt : Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j))
      Filter.atTop < ((θ - pReal - δ : ℝ) : EReal) := hlim_sub ▸ hδ_lt
  have hev : ∀ᶠ j : ℤ in Filter.atTop,
      decorrConst z θ j ≤ Real.exp (-δ * (2 : ℝ) ^ ((d : ℤ) * j)) := by
    filter_upwards [eventually_lt_of_limsup_lt hlim_lt] with j hj
    by_cases hR0 : homCorrFactor z j = 0
    · rw [decorrConst_def, hR0, ENNReal.toReal_zero, zero_mul]
      exact (Real.exp_pos _).le
    · have hR_fin : homCorrFactor z j ≠ ⊤ := (hP.homCorrFactor_lt_top_of_isHomogeneous hz j).ne
      have hR_pos : 0 < (homCorrFactor z j).toReal := ENNReal.toReal_pos hR0 hR_fin
      rw [ENNReal.log_pos_real hR0 hR_fin, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hj
      have hpow_pos : 0 < (2 : ℝ) ^ ((d : ℤ) * j) := by positivity
      have hlog_lt : Real.log (homCorrFactor z j).toReal <
          (θ - pReal - δ) * (2 : ℝ) ^ ((d : ℤ) * j) := by
        have hm := mul_lt_mul_of_pos_left hj hpow_pos
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero] at hm
        have hz0 : (d : ℤ) * j + -(d : ℤ) * j = 0 := by ring
        rw [hz0, zpow_zero, one_mul] at hm
        linarith
      have hR_le : (homCorrFactor z j).toReal ≤
          Real.exp ((θ - pReal - δ) * (2 : ℝ) ^ ((d : ℤ) * j)) :=
        (Real.exp_log hR_pos).symm.le.trans (Real.exp_le_exp.2 hlog_lt.le)
      rw [decorrConst_def]
      calc (homCorrFactor z j).toReal * Real.exp ((pReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j))
          ≤ Real.exp ((θ - pReal - δ) * (2 : ℝ) ^ ((d : ℤ) * j)) *
              Real.exp ((pReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j)) :=
            mul_le_mul_of_nonneg_right hR_le (Real.exp_pos _).le
        _ = Real.exp (-δ * (2 : ℝ) ^ ((d : ℤ) * j)) := by
            rw [← Real.exp_add]; congr 1; ring
  have hbot : Filter.Tendsto (fun j : ℤ ↦ -δ * (2 : ℝ) ^ ((d : ℤ) * j))
      Filter.atTop Filter.atBot := by
    have ht := (tendsto_two_zpow_mul_atTop (d := d)).const_mul_atTop_of_neg (neg_lt_zero.2 hδ_pos)
    simpa only [Function.comp_def, neg_mul] using ht
  have hexp0 : Filter.Tendsto (fun j : ℤ ↦ Real.exp (-δ * (2 : ℝ) ^ ((d : ℤ) * j)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hbot
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (Eventually.of_forall (decorrConst_nonneg z θ)) hev

/-- In the gas phase `θ ∈ (θ*, p)`, correlations decay exponentially in `hierDist` with strictly
positive rate `p - θ > 0` and vanishing prefactor `decorrConst z θ j → 0` (`main.tex` line 497). -/
theorem exp_decorrelation_gas_phase {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) {θ : ℝ}
    (hθ_gt : stabilityThreshold z < (θ : EReal)) (hθ_lt : θ < (pressureENNReal z).toReal) :
    0 < (pressureENNReal z).toReal - θ ∧
      Filter.Tendsto (decorrConst z θ) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun D : ℝ ↦ Real.exp (-((pressureENNReal z).toReal - θ) * D))
        Filter.atTop (nhds 0) ∧
      ∀ B B' : HierCube d, Disjoint B.toSet B'.toSet →
        |(P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
            (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal| ≤
          decorrConst z θ (lsc B B') *
            Real.exp (-((pressureENNReal z).toReal - θ) * hierDist B B') := by
  have hrate : 0 < (pressureENNReal z).toReal - θ := sub_pos.2 hθ_lt
  have hexp : Filter.Tendsto (fun D : ℝ ↦ Real.exp (-((pressureENNReal z).toReal - θ) * D))
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun D : ℝ ↦ -((pressureENNReal z).toReal - θ) * D)
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hrate) tendsto_id
    exact Real.tendsto_exp_atBot.comp hbot
  exact ⟨hrate, tendsto_decorrConst_zero hz hP hθ_gt, hexp,
    fun _ _ hdisj ↦ abs_cov_le_decorrConst_mul_exp hz hP θ hdisj⟩

private lemma ereal_coe_mul_add_coe_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) (u : ℝ) :
    (c : EReal) * (x + (u : EReal)) = (c : EReal) * x + ((c * u : ℝ) : EReal) := by
  induction x with
  | bot => rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]
  | coe r => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]

private lemma ereal_sub_coe_add_coe_sub (x : EReal) (p θ : ℝ) :
    (x - (p : EReal)) + ((p - θ : ℝ) : EReal) = x - (θ : EReal) := by
  induction x with
  | bot => rw [EReal.bot_sub, EReal.bot_add, EReal.bot_sub]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]
    exact congrArg ((↑) : ℝ → EReal) (by ring)
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.top_sub_coe]

/-- Exact logarithmic `limsup` of `decorrConst z θ j` for any `θ : ℝ` under a homogeneous Gibbs
measure: `limsup_{j → ∞} 2^{-d j} log (decorrConst z θ j) = stabilityThreshold z - θ`. -/
theorem limsup_log_decorrConst {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) (θ : ℝ) :
    Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (decorrConst z θ j)))
      Filter.atTop = stabilityThreshold z - (θ : EReal) := by
  set pReal : ℝ := (pressureENNReal z).toReal
  have hp_fin : pressureENNReal z < ⊤ := hP.pressureENNReal_lt_top_of_isHomogeneous hz
  have hp_eq : pressure z = (pReal : EReal) := by
    rw [pressure_def, EReal.coe_ennreal_toReal hp_fin.ne]
  have hpt : ∀ j : ℤ,
      (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (decorrConst z θ j)) =
        (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j) +
          ((pReal - θ : ℝ) : EReal) := fun j ↦ by
    have hR_fin : homCorrFactor z j ≠ ⊤ := (hP.homCorrFactor_lt_top_of_isHomogeneous hz j).ne
    have hofReal : ENNReal.ofReal (decorrConst z θ j) =
        homCorrFactor z j * ENNReal.ofReal (Real.exp ((pReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j))) := by
      rw [decorrConst_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hR_fin]
    rw [hofReal, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
      ereal_coe_mul_add_coe_of_pos (by positivity)]
    refine congrArg (_ + ·) (congrArg ((↑) : ℝ → EReal) ?_)
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero]
    have hz0 : -(d : ℤ) * j + (d : ℤ) * j = 0 := by ring
    rw [hz0, zpow_zero, mul_one]
  simp_rw [hpt]
  let A : ℤ → EReal := fun j ↦
    (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) * ENNReal.log (homCorrFactor z j)
  let B : ℤ → EReal := fun _ ↦ ((pReal - θ : ℝ) : EReal)
  have hle1 : Filter.limsup (fun j ↦ A j + B j) Filter.atTop ≤
      Filter.limsup A Filter.atTop + Filter.limsup B Filter.atTop :=
    EReal.limsup_add_le (Or.inr (by rw [Filter.limsup_const]; exact EReal.coe_ne_top _))
      (Or.inr (by rw [Filter.limsup_const]; exact EReal.coe_ne_bot _))
  have hle2 : Filter.limsup A Filter.atTop + Filter.liminf B Filter.atTop ≤
      Filter.limsup (fun j ↦ A j + B j) Filter.atTop := EReal.le_limsup_add
  rw [Filter.limsup_const] at hle1
  rw [Filter.liminf_const] at hle2
  rw [le_antisymm hle1 hle2, (hP.limsup_log_homCorrFactor_eq hz).1, hp_eq,
    ereal_sub_coe_add_coe_sub]

/-- For `θ ≥ θ*`, the logarithmic `limsup` of `decorrConst z θ j` equals `θ* - θ ≤ 0`. -/
theorem limsup_log_decorrConst_nonpos {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) {θ : ℝ}
    (hθ_ge : stabilityThreshold z ≤ (θ : EReal)) :
    Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (decorrConst z θ j)))
      Filter.atTop ≤ 0 := by
  rw [limsup_log_decorrConst hz hP θ]
  calc stabilityThreshold z - (θ : EReal)
      = stabilityThreshold z + (-(θ : EReal)) := rfl
    _ ≤ (θ : EReal) + (-(θ : EReal)) := by gcongr
    _ = 0 := by rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]

/-- At the supremal rate `θ = θ*` (when `⊥ < stabilityThreshold z`), the logarithmic `limsup` of
`decorrConst z θ_star j` is `0`. -/
theorem limsup_log_decorrConst_stabilityThreshold {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P)
    {θ_star : ℝ} (hθ : stabilityThreshold z = (θ_star : EReal)) :
    Filter.limsup
      (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (decorrConst z θ_star j)))
      Filter.atTop = 0 := by
  rw [limsup_log_decorrConst hz hP θ_star, hθ, ← EReal.coe_sub, sub_self, EReal.coe_zero]

end ExponentialDecorrelation

section SubconfigurationMixing

variable {d : ℕ} [NeZero d]

/-- Set-indexed ancestor correlation factor
`R(S) = (∏_{B ∈ blocksAboveSet S} (1 + effActivity z B)) - 1`. -/
noncomputable def corrFactorSet (z : HierCube d → ℝ≥0) (S : Set (HierCube d)) : ℝ≥0∞ :=
  (∏' B : blocksAboveSet S, (1 + (effActivity z B.1 : ℝ≥0∞))) - 1

theorem corrFactorSet_def (z : HierCube d → ℝ≥0) (S : Set (HierCube d)) :
    corrFactorSet z S = (∏' B : blocksAboveSet S, (1 + (effActivity z B.1 : ℝ≥0∞))) - 1 := by
  rw [corrFactorSet]

/-- Adding `1` to `corrFactorSet z S` recovers the product over `blocksAboveSet S`. -/
@[simp] theorem one_add_corrFactorSet (z : HierCube d → ℝ≥0) (S : Set (HierCube d)) :
    1 + corrFactorSet z S = ∏' B : blocksAboveSet S, (1 + (effActivity z B.1 : ℝ≥0∞)) := by
  rw [corrFactorSet_def]; exact add_tsub_cancel_of_le (one_le_tprod fun _ ↦ le_self_add)

/-- Lower bound on `corrFactorSet z S` by the effective activity sum over `blocksAboveSet S`. -/
theorem tsum_blocksAboveSet_effActivity_le_corrFactorSet (z : HierCube d → ℝ≥0)
    (S : Set (HierCube d)) :
    (∑' B : blocksAboveSet S, (effActivity z B.1 : ℝ≥0∞)) ≤ corrFactorSet z S := by
  rw [← ENNReal.add_le_add_iff_left ENNReal.one_ne_top, one_add_corrFactorSet]
  exact one_add_tsum_le_tprod_one_add _

/-- Submultiplicative upper bound on `corrFactorSet z S` by `(1 + corrFactorSet z S)` times the
effective activity sum over `blocksAboveSet S`. -/
theorem corrFactorSet_le_one_add_mul_tsum (z : HierCube d → ℝ≥0) (S : Set (HierCube d)) :
    corrFactorSet z S ≤
      (1 + corrFactorSet z S) * ∑' B : blocksAboveSet S, (effActivity z B.1 : ℝ≥0∞) := by
  rw [one_add_corrFactorSet]; conv_lhs => rw [corrFactorSet_def]
  exact tprod_one_add_sub_one_le _

/-- The minimal common strict ancestors of two finite cube configurations `ℬ` and `ℬ'`. -/
def commonStrictAncestors (ℬ ℬ' : Finset (HierCube d)) : Set (HierCube d) :=
  minBlocks (blocksStrictAboveSet (ℬ : Set (HierCube d)) ∩
    blocksStrictAboveSet (ℬ' : Set (HierCube d)))

theorem commonStrictAncestors_def (ℬ ℬ' : Finset (HierCube d)) :
    commonStrictAncestors ℬ ℬ' =
      minBlocks (blocksStrictAboveSet (ℬ : Set (HierCube d)) ∩
        blocksStrictAboveSet (ℬ' : Set (HierCube d))) := by
  rw [commonStrictAncestors]

private def strictJoinFinset (ℬ ℬ' : Finset (HierCube d)) : Finset (HierCube d) :=
  (ℬ ×ˢ ℬ').image fun p : HierCube d × HierCube d ↦ strictJoinCube p.1 p.2

private lemma blocksStrictAboveSet_inter_eq_blocksAboveSet_strictJoinFinset
    (ℬ ℬ' : Finset (HierCube d)) :
    blocksStrictAboveSet (ℬ : Set (HierCube d)) ∩ blocksStrictAboveSet (ℬ' : Set (HierCube d)) =
      blocksAboveSet (strictJoinFinset ℬ ℬ' : Set (HierCube d)) := by
  ext C
  simp only [mem_inter_iff, mem_blocksStrictAboveSet, mem_blocksAboveSet, Finset.mem_coe,
    strictJoinFinset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨B, hB, hBC⟩, ⟨B', hB', hB'C⟩⟩
    have hmem : C ∈ blocksStrictAbove B ∩ blocksStrictAbove B' :=
      ⟨mem_blocksStrictAbove.2 hBC, mem_blocksStrictAbove.2 hB'C⟩
    rw [blocksStrictAbove_inter] at hmem
    exact ⟨strictJoinCube B B', ⟨(B, B'), ⟨hB, hB'⟩, rfl⟩, mem_blocksAbove.1 hmem⟩
  · rintro ⟨_, ⟨⟨B, B'⟩, ⟨hB, hB'⟩, rfl⟩, hJC⟩
    have hmem : C ∈ blocksAbove (strictJoinCube B B') := mem_blocksAbove.2 hJC
    rw [← blocksStrictAbove_inter] at hmem
    exact ⟨⟨B, hB, mem_blocksStrictAbove.1 hmem.1⟩, ⟨B', hB', mem_blocksStrictAbove.1 hmem.2⟩⟩

private lemma minBlocks_blocksAboveSet (F : Set (HierCube d)) :
    minBlocks (blocksAboveSet F) = minBlocks F := by
  ext M; simp only [mem_minBlocks, mem_blocksAboveSet]
  constructor
  · rintro ⟨⟨X, hXF, hXM⟩, hmin⟩
    have hX : ∃ Y ∈ F, Y ≤ X := ⟨X, hXF, le_rfl⟩
    obtain rfl : X = M := hmin X hX hXM
    exact ⟨hXF, fun Y hYF hYM ↦ hmin Y ⟨Y, hYF, le_rfl⟩ hYM⟩
  · rintro ⟨hMF, hmin⟩
    refine ⟨⟨M, hMF, le_rfl⟩, fun D ⟨X, hXF, hXD⟩ hDM ↦ ?_⟩
    obtain rfl : X = M := hmin X hXF (hXD.trans hDM)
    exact le_antisymm hDM hXD

private lemma commonStrictAncestors_eq_minBlocks_strictJoinFinset (ℬ ℬ' : Finset (HierCube d)) :
    commonStrictAncestors ℬ ℬ' = minBlocks (strictJoinFinset ℬ ℬ' : Set (HierCube d)) := by
  rw [commonStrictAncestors_def, blocksStrictAboveSet_inter_eq_blocksAboveSet_strictJoinFinset,
    minBlocks_blocksAboveSet]

/-- `commonStrictAncestors ℬ ℬ'` is always finite. -/
theorem commonStrictAncestors_finite (ℬ ℬ' : Finset (HierCube d)) :
    (commonStrictAncestors ℬ ℬ').Finite := by
  rw [commonStrictAncestors_eq_minBlocks_strictJoinFinset]
  exact (strictJoinFinset ℬ ℬ').finite_toSet.subset (minBlocks_subset _)

/-- The ancestor cone above `commonStrictAncestors ℬ ℬ'` equals the intersection of the strict
ancestor cones above `ℬ` and `ℬ'`. -/
theorem blocksAboveSet_commonStrictAncestors (ℬ ℬ' : Finset (HierCube d)) :
    blocksAboveSet (commonStrictAncestors ℬ ℬ') =
      blocksStrictAboveSet (ℬ : Set (HierCube d)) ∩
        blocksStrictAboveSet (ℬ' : Set (HierCube d)) := by
  rw [blocksStrictAboveSet_inter_eq_blocksAboveSet_strictJoinFinset,
    commonStrictAncestors_eq_minBlocks_strictJoinFinset]
  ext C; simp only [mem_blocksAboveSet]
  refine ⟨fun ⟨M, hM, hMC⟩ ↦ ⟨M, minBlocks_subset _ hM, hMC⟩, fun ⟨X, hX, hXC⟩ ↦ ?_⟩
  obtain ⟨M, hM, hMX⟩ := exists_mem_minBlocks_le_of_finite (strictJoinFinset ℬ ℬ') X
    (Finset.mem_coe.1 hX)
  exact ⟨M, hM, hMX.trans hXC⟩

/-- When `ℬ` and `ℬ'` are nonempty, `commonStrictAncestors ℬ ℬ'` has cardinality at least `1`. -/
theorem one_le_ncard_commonStrictAncestors {ℬ ℬ' : Finset (HierCube d)} (hℬ : ℬ.Nonempty)
    (hℬ' : ℬ'.Nonempty) : 1 ≤ (commonStrictAncestors ℬ ℬ').ncard := by
  obtain ⟨B, hB⟩ := hℬ; obtain ⟨B', hB'⟩ := hℬ'
  have hmem : strictJoinCube B B' ∈ strictJoinFinset ℬ ℬ' :=
    Finset.mem_image.2 ⟨(B, B'), Finset.mem_product.2 ⟨hB, hB'⟩, rfl⟩
  obtain ⟨M, hM, _⟩ := exists_mem_minBlocks_le_of_finite (strictJoinFinset ℬ ℬ') _ hmem
  rw [← commonStrictAncestors_eq_minBlocks_strictJoinFinset] at hM
  exact Nat.succ_le_of_lt ((Set.ncard_pos (commonStrictAncestors_finite ℬ ℬ')).2 ⟨M, hM⟩)

/-- The cardinality of `commonStrictAncestors ℬ ℬ'` is bounded above by `min ℬ.card ℬ'.card`. -/
theorem ncard_commonStrictAncestors_le_min (ℬ ℬ' : Finset (HierCube d)) :
    (commonStrictAncestors ℬ ℬ').ncard ≤ min ℬ.card ℬ'.card := by
  have hle_left : ∀ 𝒜 𝒜' : Finset (HierCube d),
      (commonStrictAncestors 𝒜 𝒜').ncard ≤ 𝒜.card := fun 𝒜 𝒜' ↦ by
    classical
    have hmem : ∀ M : commonStrictAncestors 𝒜 𝒜', ∃ B : 𝒜, B.1 < M.1 := fun ⟨M, hM⟩ ↦ by
      rw [commonStrictAncestors_def, mem_minBlocks, mem_inter_iff, mem_blocksStrictAboveSet] at hM
      obtain ⟨B, hB, hBM⟩ := hM.1.1
      exact ⟨⟨B, hB⟩, hBM⟩
    let f : commonStrictAncestors 𝒜 𝒜' → 𝒜 := fun M ↦ Classical.choose (hmem M)
    have hf_inj : Function.Injective f := fun M₁ M₂ heq ↦ by
      have h1 : (f M₁).1 < M₁.1 := Classical.choose_spec (hmem M₁)
      have h2 : (f M₂).1 < M₂.1 := Classical.choose_spec (hmem M₂)
      have hB : (f M₁).1 ≤ M₂.1 := (congrArg Subtype.val heq).symm ▸ h2.le
      have hmin1 := mem_minBlocks.1 M₁.2
      have hmin2 := mem_minBlocks.1 M₂.2
      apply Subtype.ext
      rcases comparable_of_le h1.le hB with h12 | h21
      · exact hmin2.2 M₁.1 hmin1.1 h12
      · exact (hmin1.2 M₂.1 hmin2.1 h21).symm
    rw [← Nat.card_coe_set_eq, ← Set.ncard_coe_finset 𝒜, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f hf_inj
  exact le_min (hle_left ℬ ℬ')
    (by simpa only [commonStrictAncestors_def, inter_comm] using hle_left ℬ' ℬ)

private lemma one_add_corrFactorSet_le_prod_blocksAbove (z : HierCube d → ℝ≥0)
    (F : Finset (HierCube d)) :
    1 + corrFactorSet z (F : Set (HierCube d)) ≤ ∏ M ∈ F, (1 + corrFactor z M) := by
  classical
  rw [one_add_corrFactorSet]
  let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z B : ℝ≥0∞)
  have hf1 : ∀ B, 1 ≤ f B := fun _ ↦ le_self_add
  induction F using Finset.induction with
  | empty => simp [blocksAboveSet_def]
  | @insert M F hM ih =>
    have hunion : blocksAboveSet ((insert M F : Finset (HierCube d)) : Set (HierCube d)) =
        blocksAbove M ∪ (blocksAboveSet (F : Set (HierCube d)) \ blocksAbove M) := by
      ext C; simp only [Finset.coe_insert, mem_blocksAboveSet, Set.mem_insert_iff,
        mem_union, Set.mem_sdiff, mem_blocksAbove]
      refine ⟨?_, ?_⟩
      · rintro ⟨B, rfl | hBF, hBC⟩
        · exact Or.inl hBC
        · exact if hMC : M ≤ C then Or.inl hMC else Or.inr ⟨⟨B, hBF, hBC⟩, hMC⟩
      · rintro (hMC | ⟨⟨B, hBF, hBC⟩, _⟩)
        · exact ⟨M, Or.inl rfl, hMC⟩
        · exact ⟨B, Or.inr hBF, hBC⟩
    rw [tprod_congr_set_coe f hunion,
      ennreal_tprod_union_of_disjoint_of_one_le hf1 disjoint_sdiff_self_right,
      Finset.prod_insert hM, ← one_add_corrFactor]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ih) zero_le
    exact (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
      (Set.inclusion Set.sdiff_subset) (Set.inclusion_injective Set.sdiff_subset)
      (fun _ _ ↦ le_self_add) (fun _ ↦ le_rfl)
      (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)

/-- Finite-product upper bound on `1 + corrFactorSet z S` for any finite set `S`. -/
theorem one_add_corrFactorSet_le_prod (z : HierCube d → ℝ≥0) {S : Set (HierCube d)}
    (hS : S.Finite) :
    1 + corrFactorSet z S ≤ ∏ M ∈ hS.toFinset, (1 + corrFactor z M) := by
  have h := one_add_corrFactorSet_le_prod_blocksAbove z hS.toFinset
  rwa [hS.coe_toFinset] at h

/-- Maximum-power upper bound on `1 + corrFactorSet z S` for finite nonempty `S`. -/
theorem one_add_corrFactorSet_le_sup'_pow (z : HierCube d → ℝ≥0) {S : Set (HierCube d)}
    (hS : S.Finite) (hne : S.Nonempty) :
    1 + corrFactorSet z S ≤
      (hS.toFinset.sup' (hS.toFinset_nonempty.2 hne) fun M ↦ 1 + corrFactor z M) ^ S.ncard := by
  have hle := one_add_corrFactorSet_le_prod z hS
  have hsup : ∏ M ∈ hS.toFinset, (1 + corrFactor z M) ≤
      ∏ _M ∈ hS.toFinset,
        hS.toFinset.sup' (hS.toFinset_nonempty.2 hne) fun M ↦ 1 + corrFactor z M :=
    Finset.prod_le_prod fun M hM ↦ Finset.le_sup' (fun N ↦ 1 + corrFactor z N) hM
  rw [Finset.prod_const, ← Set.ncard_eq_toFinset_card S hS] at hsup
  exact hle.trans hsup

/-- Under `SatisfiesCondCond z`, `corrFactorSet z S` is finite for every finite set `S`. -/
theorem corrFactorSet_lt_top_of_finite {z : HierCube d → ℝ≥0} (h₂ : SatisfiesCondCond z)
    {S : Set (HierCube d)} (hS : S.Finite) : corrFactorSet z S < ⊤ := by
  have hprod : ∏ M ∈ hS.toFinset, (1 + corrFactor z M) < ⊤ :=
    ENNReal.prod_lt_top fun M _ ↦ ENNReal.add_lt_top.2
      ⟨ENNReal.one_lt_top, corrFactor_lt_top_of_satisfiesCondCond h₂ M⟩
  exact le_add_self.trans_lt ((one_add_corrFactorSet_le_prod z hS).trans_lt hprod)

/-- Sum upper bound on `∑' B : blocksAboveSet S, effActivity z B` over a finite set `S`. -/
theorem tsum_blocksAboveSet_effActivity_le_sum (z : HierCube d → ℝ≥0) {S : Set (HierCube d)}
    (hS : S.Finite) :
    ∑' B : blocksAboveSet S, (effActivity z B.1 : ℝ≥0∞) ≤
      ∑ M ∈ hS.toFinset, ∑' B : blocksAbove M, (effActivity z B.1 : ℝ≥0∞) := by
  classical
  have hunion : blocksAboveSet S = ⋃ M ∈ hS.toFinset, blocksAbove M := by
    ext B; simp [mem_blocksAboveSet, hS.mem_toFinset]
  let g : HierCube d → ℝ≥0∞ := fun B ↦ (effActivity z B : ℝ≥0∞)
  rw [tsum_congr_set_coe g hunion]
  have aux : ∀ F : Finset (HierCube d),
      ∑' B : ↥(⋃ M ∈ F, blocksAbove M), g B.1 ≤ ∑ M ∈ F, ∑' B : blocksAbove M, g B.1 :=
    fun F ↦ by
      induction F using Finset.induction with
      | empty => simp
      | @insert M F hM ih =>
        have hu : (⋃ N ∈ insert M F, blocksAbove N) =
            blocksAbove M ∪ ((⋃ N ∈ F, blocksAbove N) \ blocksAbove M) := by
          ext B
          simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop, mem_union, Set.mem_sdiff]
          exact ⟨fun ⟨N, hN, hBN⟩ ↦ hN.elim (fun hNM ↦ Or.inl (hNM ▸ hBN)) fun hNF ↦
              if hBM : B ∈ blocksAbove M then Or.inl hBM else Or.inr ⟨⟨N, hNF, hBN⟩, hBM⟩,
            fun h ↦ h.elim (fun hBM ↦ ⟨M, Or.inl rfl, hBM⟩)
              fun ⟨⟨N, hNF, hBN⟩, _⟩ ↦ ⟨N, Or.inr hNF, hBN⟩⟩
        rw [tsum_congr_set_coe g hu, tsum_subtype,
          Set.indicator_union_of_disjoint disjoint_sdiff_self_right, tsum_add,
          ← tsum_subtype, ← tsum_subtype, Finset.sum_insert hM]
        exact add_le_add le_rfl
          ((tsum_comp_le_tsum_of_injective (Set.inclusion_injective Set.sdiff_subset) _).trans ih)
  exact aux hS.toFinset

/-- Maximum-card upper bound on `∑' B : blocksAboveSet S, effActivity z B` for finite nonempty
`S`. -/
theorem tsum_blocksAboveSet_effActivity_le_ncard_mul_sup' (z : HierCube d → ℝ≥0)
    {S : Set (HierCube d)} (hS : S.Finite) (hne : S.Nonempty) :
    ∑' B : blocksAboveSet S, (effActivity z B.1 : ℝ≥0∞) ≤
      (S.ncard : ℝ≥0∞) *
        hS.toFinset.sup' (hS.toFinset_nonempty.2 hne)
          fun M ↦ ∑' B : blocksAbove M, (effActivity z B.1 : ℝ≥0∞) := by
  refine (tsum_blocksAboveSet_effActivity_le_sum z hS).trans ?_
  have hsum := Finset.sum_le_card_nsmul hS.toFinset
    (fun M ↦ ∑' B : blocksAbove M, (effActivity z B.1 : ℝ≥0∞))
    (hS.toFinset.sup' (hS.toFinset_nonempty.2 hne)
      fun M ↦ ∑' B : blocksAbove M, (effActivity z B.1 : ℝ≥0∞))
    fun M hM ↦ Finset.le_sup' (fun N ↦ ∑' B : blocksAbove N, (effActivity z B.1 : ℝ≥0∞)) hM
  rwa [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hS] at hsum

private lemma hierMeasure_subset_finset_eq {rho : HierCube d → unitInterval}
    (ℬ : Finset (HierCube d)) :
    hierMeasure rho {ω | (ℬ : Set (HierCube d)) ⊆ ω} =
      if IsNonOverlap (ℬ : Set (HierCube d)) then
        (∏ B ∈ ℬ, (toNNReal (rho B) : ℝ≥0∞)) *
          ∏' B' : blocksStrictAboveSet (ℬ : Set (HierCube d)), (toNNReal (σ (rho B'.1)) : ℝ≥0∞)
      else 0 :=
  hierMeasure_subset_finset rho ℬ

/-- Exact sub-configuration covariance factorization for any GNZ Gibbs measure `P` and disjoint
finite configurations `ℬ` and `ℬ'`. -/
theorem IsGibbsMeasure.measure_union_subset {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) {ℬ ℬ' : Finset (HierCube d)}
    (hdisj : Disjoint ℬ ℬ') :
    P {ω | ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω} =
      if IsNonOverlap ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d)) then
        P {ω | (ℬ : Set (HierCube d)) ⊆ ω} * P {ω | (ℬ' : Set (HierCube d)) ⊆ ω} *
          (1 + corrFactorSet z (commonStrictAncestors ℬ ℬ'))
      else 0 := by
  classical
  have h₂ : SatisfiesCondCond z := hP.satisfiesCondCond
  rw [hP.eq_hierMeasure, hierMeasure_subset_finset_eq (ℬ ∪ ℬ')]
  split_ifs with hno
  · have hno₁ : IsNonOverlap (ℬ : Set (HierCube d)) := isNonOverlap_subset (by simp) hno
    have hno₂ : IsNonOverlap (ℬ' : Set (HierCube d)) := isNonOverlap_subset (by simp) hno
    rw [hierMeasure_subset_finset_eq ℬ, hierMeasure_subset_finset_eq ℬ',
      ite_eq_left_iff.2 fun h ↦ absurd hno₁ h, ite_eq_left_iff.2 fun h ↦ absurd hno₂ h,
      Finset.prod_union hdisj]
    let φ : HierCube d → ℝ≥0∞ := fun C ↦ (toNNReal (σ (topDownProb z C)) : ℝ≥0∞)
    have hφ1 : ∀ C, φ C ≤ 1 :=
      fun C ↦ ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (σ (topDownProb z C)).2.2)
    let S₁ := blocksStrictAboveSet (ℬ : Set (HierCube d))
    let S₂ := blocksStrictAboveSet (ℬ' : Set (HierCube d))
    let K := blocksAboveSet (commonStrictAncestors ℬ ℬ')
    have hinter : S₁ ∩ S₂ = K := (blocksAboveSet_commonStrictAncestors ℬ ℬ').symm
    have hA₁ : S₁ = (S₁ \ K) ∪ K :=
      (Set.sdiff_union_of_subset (hinter ▸ Set.inter_subset_left)).symm
    have hA₂ : S₂ = (S₂ \ K) ∪ K :=
      (Set.sdiff_union_of_subset (hinter ▸ Set.inter_subset_right)).symm
    have hUnion : blocksStrictAboveSet ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d)) =
        S₁ ∪ S₂ := by
      ext C; simp only [S₁, S₂, Finset.coe_union, mem_blocksStrictAboveSet, mem_union]
      exact ⟨fun ⟨B, hB, hBC⟩ ↦ hB.elim (fun h₁ ↦ Or.inl ⟨B, h₁, hBC⟩)
          (fun h₂ ↦ Or.inr ⟨B, h₂, hBC⟩),
        fun h ↦ h.elim (fun ⟨B, h₁, hBC⟩ ↦ ⟨B, Or.inl h₁, hBC⟩)
          (fun ⟨B, h₂, hBC⟩ ↦ ⟨B, Or.inr h₂, hBC⟩)⟩
    have hA₁₂ : S₁ ∪ S₂ = (S₁ \ K) ∪ ((S₂ \ K) ∪ K) := by
      rw [← hA₂]
      ext C; simp only [mem_union, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h₁ ↦ if hK : C ∈ K then Or.inr (hinter ▸ hK).2
          else Or.inl ⟨h₁, hK⟩) Or.inr, fun h ↦ h.elim (fun h₁ ↦ Or.inl h₁.1) Or.inr⟩
    have hd_cross : Disjoint (S₁ \ K) S₂ :=
      Set.disjoint_left.2 fun C ⟨hCS₁, hCK⟩ hCS₂ ↦ hCK (hinter ▸ ⟨hCS₁, hCS₂⟩)
    have hPK_inv : (∏' C : K, φ C.1) * (1 + corrFactorSet z (commonStrictAncestors ℬ ℬ')) = 1 := by
      have h1_ne_zero : 1 + corrFactorSet z (commonStrictAncestors ℬ ℬ') ≠ 0 := by positivity
      have h1_ne_top : 1 + corrFactorSet z (commonStrictAncestors ℬ ℬ') ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
          (corrFactorSet_lt_top_of_finite h₂ (commonStrictAncestors_finite ℬ ℬ')).ne⟩
      have hPK_eq : (∏' C : K, φ C.1) = (1 + corrFactorSet z (commonStrictAncestors ℬ ℬ'))⁻¹ := by
        simp_rw [φ, coe_toNNReal_symm_topDownProb, one_add_corrFactorSet]
        exact (ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add).symm
      rw [hPK_eq, ENNReal.inv_mul_cancel h1_ne_zero h1_ne_top]
    rw [tprod_congr_set_coe φ (hUnion.trans hA₁₂),
      ennreal_tprod_union_of_disjoint hφ1 (by rwa [← hA₂]),
      ennreal_tprod_union_of_disjoint hφ1 disjoint_sdiff_self_left,
      tprod_congr_set_coe φ hA₁, ennreal_tprod_union_of_disjoint hφ1 disjoint_sdiff_self_left,
      tprod_congr_set_coe φ hA₂, ennreal_tprod_union_of_disjoint hφ1 disjoint_sdiff_self_left]
    change (∏ B ∈ ℬ, (toNNReal (topDownProb z B) : ℝ≥0∞)) *
        (∏ B ∈ ℬ', (toNNReal (topDownProb z B) : ℝ≥0∞)) *
        ((∏' a : ↑(S₁ \ K), φ a.1) * ((∏' a : ↑(S₂ \ K), φ a.1) * ∏' a : K, φ a.1)) =
      ((∏ B ∈ ℬ, (toNNReal (topDownProb z B) : ℝ≥0∞)) *
          ((∏' a : ↑(S₁ \ K), φ a.1) * ∏' a : K, φ a.1)) *
        ((∏ B ∈ ℬ', (toNNReal (topDownProb z B) : ℝ≥0∞)) *
          ((∏' a : ↑(S₂ \ K), φ a.1) * ∏' a : K, φ a.1)) *
        (1 + corrFactorSet z (commonStrictAncestors ℬ ℬ'))
    calc (∏ B ∈ ℬ, (toNNReal (topDownProb z B) : ℝ≥0∞)) *
          (∏ B ∈ ℬ', (toNNReal (topDownProb z B) : ℝ≥0∞)) *
          ((∏' a : ↑(S₁ \ K), φ a.1) * ((∏' a : ↑(S₂ \ K), φ a.1) * ∏' a : K, φ a.1))
        = (∏ B ∈ ℬ, (toNNReal (topDownProb z B) : ℝ≥0∞)) *
            (∏ B ∈ ℬ', (toNNReal (topDownProb z B) : ℝ≥0∞)) *
            ((∏' a : ↑(S₁ \ K), φ a.1) * ((∏' a : ↑(S₂ \ K), φ a.1) * ∏' a : K, φ a.1)) *
            ((∏' a : K, φ a.1) * (1 + corrFactorSet z (commonStrictAncestors ℬ ℬ'))) := by
          rw [hPK_inv, mul_one]
      _ = _ := by ring
  · rfl

/-- Minimum lowest common scale `min_{(B, B') ∈ ℬ × ℬ'} lsc B B'` between two finite
configurations (returning `0` when either finset is empty). -/
def setLsc (ℬ ℬ' : Finset (HierCube d)) : ℤ :=
  if h : (ℬ ×ˢ ℬ').Nonempty then
    ((ℬ ×ˢ ℬ').image fun p : HierCube d × HierCube d ↦ lsc p.1 p.2).min' (h.image _)
  else 0

theorem setLsc_def (ℬ ℬ' : Finset (HierCube d)) :
    setLsc ℬ ℬ' = if h : (ℬ ×ˢ ℬ').Nonempty then
      ((ℬ ×ˢ ℬ').image fun p : HierCube d × HierCube d ↦ lsc p.1 p.2).min' (h.image _)
    else 0 := by rw [setLsc]

/-- `setLsc ℬ ℬ'` is symmetric. -/
theorem setLsc_comm (ℬ ℬ' : Finset (HierCube d)) : setLsc ℬ ℬ' = setLsc ℬ' ℬ := by
  classical
  rw [setLsc_def, setLsc_def]
  by_cases h : (ℬ ×ˢ ℬ').Nonempty
  · have h' : (ℬ' ×ˢ ℬ).Nonempty := ⟨(h.choose.2, h.choose.1),
      Finset.mem_product.2 (Finset.mem_product.1 h.choose_spec).symm⟩
    rw [dite_eq_left h, dite_eq_left h']
    refine le_antisymm ?_ ?_
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.1 hy with ⟨⟨B', B⟩, hmem, rfl⟩
      rw [lsc_comm]
      exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨(B, B'),
        Finset.mem_product.2 (Finset.mem_product.1 hmem).symm, rfl⟩)
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.1 hy with ⟨⟨B, B'⟩, hmem, rfl⟩
      rw [lsc_comm]
      exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨(B', B),
        Finset.mem_product.2 (Finset.mem_product.1 hmem).symm, rfl⟩)
  · have h' : ¬(ℬ' ×ˢ ℬ).Nonempty := fun ⟨p, hp⟩ ↦
      h ⟨(p.2, p.1), Finset.mem_product.2 (Finset.mem_product.1 hp).symm⟩
    rw [dite_eq_right h, dite_eq_right h']

/-- `setLsc ℬ ℬ' ≤ lsc B B'` for all `B ∈ ℬ` and `B' ∈ ℬ'`. -/
theorem setLsc_le_lsc {ℬ ℬ' : Finset (HierCube d)} {B B' : HierCube d} (hB : B ∈ ℬ)
    (hB' : B' ∈ ℬ') : setLsc ℬ ℬ' ≤ lsc B B' := by
  have h : (ℬ ×ˢ ℬ').Nonempty := ⟨(B, B'), Finset.mem_product.2 ⟨hB, hB'⟩⟩
  rw [setLsc_def, dite_eq_left h]
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨(B, B'), Finset.mem_product.2 ⟨hB, hB'⟩, rfl⟩)

/-- `setLsc ℬ ℬ'` is attained by some pair `(B, B') ∈ ℬ × ℬ'` when both finsets are nonempty. -/
theorem exists_mem_setLsc_eq {ℬ ℬ' : Finset (HierCube d)} (hℬ : ℬ.Nonempty) (hℬ' : ℬ'.Nonempty) :
    ∃ B ∈ ℬ, ∃ B' ∈ ℬ', lsc B B' = setLsc ℬ ℬ' := by
  have h : (ℬ ×ˢ ℬ').Nonempty := hℬ.product hℬ'
  have hmem := Finset.min'_mem
    ((ℬ ×ˢ ℬ').image fun p : HierCube d × HierCube d ↦ lsc p.1 p.2) (h.image _)
  rcases Finset.mem_image.1 hmem with ⟨⟨B, B'⟩, hp, hEq⟩
  rw [Finset.mem_product] at hp
  exact ⟨B, hp.1, B', hp.2, by rw [setLsc_def, dite_eq_left h, hEq]⟩

/-- Every element `M ∈ commonStrictAncestors ℬ ℬ'` has scale at least `setLsc ℬ ℬ'`. -/
theorem setLsc_le_scale_of_mem_commonStrictAncestors {ℬ ℬ' : Finset (HierCube d)}
    {M : HierCube d} (hM : M ∈ commonStrictAncestors ℬ ℬ') : setLsc ℬ ℬ' ≤ M.scale := by
  rw [commonStrictAncestors_def, mem_minBlocks, mem_inter_iff, mem_blocksStrictAboveSet,
    mem_blocksStrictAboveSet] at hM
  obtain ⟨B, hB, hBM⟩ := hM.1.1
  obtain ⟨B', hB', hB'M⟩ := hM.1.2
  exact (setLsc_le_lsc hB hB').trans (lsc_def B B' ▸ scale_le_of_le (sup_le hBM.le hB'M.le))

/-- Hierarchical ultrametric distance between finite configurations `ℬ` and `ℬ'`:
`D(ℬ, ℬ') = 2^{d * setLsc ℬ ℬ'} * 1_{Disjoint ℬ ℬ'}`. -/
noncomputable def setHierDist (ℬ ℬ' : Finset (HierCube d)) : ℝ :=
  if Disjoint ℬ ℬ' then (2 : ℝ) ^ ((d : ℤ) * setLsc ℬ ℬ') else 0

theorem setHierDist_def (ℬ ℬ' : Finset (HierCube d)) :
    setHierDist ℬ ℬ' = if Disjoint ℬ ℬ' then (2 : ℝ) ^ ((d : ℤ) * setLsc ℬ ℬ') else 0 := by
  rw [setHierDist]

/-- `setHierDist ℬ ℬ'` equals `min_{(B, B') ∈ ℬ × ℬ'} hierDist B B'` for nonempty finsets. -/
theorem setHierDist_eq_min' {ℬ ℬ' : Finset (HierCube d)} (hℬ : ℬ.Nonempty)
    (hℬ' : ℬ'.Nonempty) :
    setHierDist ℬ ℬ' =
      ((ℬ ×ˢ ℬ').image fun p : HierCube d × HierCube d ↦ hierDist p.1 p.2).min'
        ((hℬ.product hℬ').image _) := by
  rw [setHierDist_def]
  split_ifs with hdisj
  · obtain ⟨B₀, hB₀, B₀', hB₀', hlsc₀⟩ := exists_mem_setLsc_eq hℬ hℬ'
    have hne₀ : B₀ ≠ B₀' := fun heq ↦ Finset.disjoint_left.1 hdisj hB₀ (heq ▸ hB₀')
    refine le_antisymm ?_ ?_
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.1 hy with ⟨⟨B, B'⟩, hp, rfl⟩
      rw [Finset.mem_product] at hp
      have hne : B ≠ B' := fun heq ↦ Finset.disjoint_left.1 hdisj hp.1 (heq ▸ hp.2)
      rw [hierDist_def, ite_eq_right_iff.2 fun h ↦ absurd h hne]
      exact zpow_le_zpow_right₀ one_le_two
        (mul_le_mul_of_nonneg_left (setLsc_le_lsc hp.1 hp.2) (Int.natCast_nonneg d))
    · have hmem : (2 : ℝ) ^ ((d : ℤ) * setLsc ℬ ℬ') ∈
          (ℬ ×ˢ ℬ').image fun p : HierCube d × HierCube d ↦ hierDist p.1 p.2 :=
        Finset.mem_image.2 ⟨(B₀, B₀'), Finset.mem_product.2 ⟨hB₀, hB₀'⟩, by
          rw [hierDist_def, ite_eq_right_iff.2 fun h ↦ absurd h hne₀, hlsc₀]⟩
      exact Finset.min'_le _ _ hmem
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨B, hB, hB'⟩ := hdisj
    refine le_antisymm ?_ ?_
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.1 hy with ⟨⟨C, C'⟩, _, rfl⟩
      exact hierDist_nonneg C C'
    · exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨(B, B), Finset.mem_product.2 ⟨hB, hB'⟩,
        hierDist_self B⟩)

private lemma prod_one_add_sub_one_le_card_mul_pow {α : Type*} (s : Finset α)
    (f : α → ℝ≥0∞) (x : ℝ≥0∞) (hfx : ∀ a ∈ s, f a ≤ x) :
    (∏ a ∈ s, (1 + f a)) - 1 ≤ (s.card : ℝ≥0∞) * (1 + x) ^ (s.card - 1) * x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfx' : ∀ b ∈ s, f b ≤ x := fun b hb ↦ hfx b (Finset.mem_insert_of_mem hb)
    have hfa : f a ≤ x := hfx a (Finset.mem_insert_self a s)
    set P : ℝ≥0∞ := ∏ b ∈ s, (1 + f b)
    have hP1 : 1 ≤ P := Finset.one_le_prod fun _ _ ↦ le_self_add
    have hP_le : P ≤ (1 + x) ^ s.card := by
      calc P ≤ ∏ _b ∈ s, (1 + x) := Finset.prod_le_prod fun b hb ↦ add_le_add le_rfl (hfx' b hb)
        _ = (1 + x) ^ s.card := Finset.prod_const (1 + x)
    have hsplit : (∏ b ∈ insert a s, (1 + f b)) - 1 = (P - 1) + f a * P := by
      rw [Finset.prod_insert ha, add_mul, one_mul,
        show P + f a * P = 1 + ((P - 1) + f a * P) by
          rw [← add_assoc, add_tsub_cancel_of_le hP1],
        ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
    rw [hsplit, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
    have h1 : P - 1 ≤ (s.card : ℝ≥0∞) * (1 + x) ^ s.card * x := by
      rcases eq_or_ne s.card 0 with hc0 | hcne
      · simp [Finset.card_eq_zero.1 hc0, P]
      · refine (ih hfx').trans ?_
        have hpow : (1 + x) ^ (s.card - 1) ≤ (1 + x) ^ s.card :=
          pow_le_pow_right₀ le_self_add (Nat.sub_le s.card 1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le) zero_le
    have h2 : f a * P ≤ (1 + x) ^ s.card * x := by
      rw [mul_comm ((1 + x) ^ s.card) x]
      exact mul_le_mul' hfa hP_le
    calc (P - 1) + f a * P
        ≤ (s.card : ℝ≥0∞) * (1 + x) ^ s.card * x + (1 + x) ^ s.card * x := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : ℝ≥0∞) * (1 + x) ^ s.card * x := by
          push_cast; ring

/-- Exponentially rescaled sub-configuration correlation prefactor `c_{ℬ, ℬ'}(θ)`. -/
noncomputable def setDecorrConst (z : HierCube d → ℝ≥0) (θ : ℝ)
    (ℬ ℬ' : Finset (HierCube d)) : ℝ :=
  ((corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal / ((min ℬ.card ℬ'.card : ℕ) : ℝ)) *
    Real.exp (((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ')

theorem setDecorrConst_def (z : HierCube d → ℝ≥0) (θ : ℝ) (ℬ ℬ' : Finset (HierCube d)) :
    setDecorrConst z θ ℬ ℬ' =
      ((corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal / ((min ℬ.card ℬ'.card : ℕ) : ℝ)) *
        Real.exp (((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') := by
  rw [setDecorrConst]

theorem setDecorrConst_nonneg (z : HierCube d → ℝ≥0) (θ : ℝ) (ℬ ℬ' : Finset (HierCube d)) :
    0 ≤ setDecorrConst z θ ℬ ℬ' := by
  rw [setDecorrConst_def]
  exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Real.exp_pos _).le

private lemma corrFactorSet_commonStrictAncestors_le_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) (ℬ ℬ' : Finset (HierCube d)) :
    corrFactorSet z (commonStrictAncestors ℬ ℬ') ≤
      ((min ℬ.card ℬ'.card : ℕ) : ℝ≥0∞) *
        (1 + homCorrFactor z (setLsc ℬ ℬ')) ^ (min ℬ.card ℬ'.card - 1) *
        homCorrFactor z (setLsc ℬ ℬ') := by
  have hfin := commonStrictAncestors_finite ℬ ℬ'
  set F := hfin.toFinset
  have hR_le : ∀ M ∈ F, corrFactor z M ≤ homCorrFactor z (setLsc ℬ ℬ') := fun M hM ↦ by
    rw [corrFactor_eq_homCorrFactor_of_isHomogeneous hz]
    exact homCorrFactor_antitone z
      (setLsc_le_scale_of_mem_commonStrictAncestors (hfin.mem_toFinset.1 hM))
  have h1 : corrFactorSet z (commonStrictAncestors ℬ ℬ') ≤ (∏ M ∈ F, (1 + corrFactor z M)) - 1 := by
    rw [← ENNReal.add_le_add_iff_left ENNReal.one_ne_top,
      add_tsub_cancel_of_le (Finset.one_le_prod fun _ _ ↦ le_self_add)]
    exact one_add_corrFactorSet_le_prod z hfin
  have h2 := prod_one_add_sub_one_le_card_mul_pow F (corrFactor z)
    (homCorrFactor z (setLsc ℬ ℬ')) hR_le
  have hcard : F.card ≤ min ℬ.card ℬ'.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact ncard_commonStrictAncestors_le_min ℬ ℬ'
  have hpow : (1 + homCorrFactor z (setLsc ℬ ℬ')) ^ (F.card - 1) ≤
      (1 + homCorrFactor z (setLsc ℬ ℬ')) ^ (min ℬ.card ℬ'.card - 1) :=
    pow_le_pow_right₀ le_self_add (Nat.sub_le_sub_right hcard 1)
  refine h1.trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul' (Nat.cast_le.2 hcard) hpow) zero_le

/-- Upper bound on `setDecorrConst z θ ℬ ℬ'` in terms of `homCorrFactor z (setLsc ℬ ℬ')` and
`decorrConst z θ (setLsc ℬ ℬ')`. -/
theorem setDecorrConst_le {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) (θ : ℝ)
    {ℬ ℬ' : Finset (HierCube d)} (hℬ : ℬ.Nonempty) (hℬ' : ℬ'.Nonempty)
    (hdisj : Disjoint ℬ ℬ') :
    setDecorrConst z θ ℬ ℬ' ≤
      (1 + (homCorrFactor z (setLsc ℬ ℬ')).toReal) ^ (min ℬ.card ℬ'.card - 1) *
        decorrConst z θ (setLsc ℬ ℬ') := by
  set j₀ := setLsc ℬ ℬ'
  set m : ℕ := min ℬ.card ℬ'.card
  have hm_pos : 0 < m := lt_min hℬ.card_pos hℬ'.card_pos
  have hR_ne : homCorrFactor z j₀ ≠ ⊤ :=
    (hP.homCorrFactor_lt_top_of_isHomogeneous hz j₀).ne
  have hrhs_ne : (m : ℝ≥0∞) * (1 + homCorrFactor z j₀) ^ (m - 1) * homCorrFactor z j₀ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hR_ne⟩))) hR_ne
  have hto := ENNReal.toReal_mono hrhs_ne
    (corrFactorSet_commonStrictAncestors_le_of_isHomogeneous hz ℬ ℬ')
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_add ENNReal.one_ne_top hR_ne, ENNReal.toReal_one] at hto
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hdiv : (corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal / (m : ℝ) ≤
      (1 + (homCorrFactor z j₀).toReal) ^ (m - 1) * (homCorrFactor z j₀).toReal :=
    (div_le_iff₀' hm_real).2 (hto.trans_eq (mul_assoc _ _ _))
  have hD : setHierDist ℬ ℬ' = (2 : ℝ) ^ ((d : ℤ) * j₀) := by
    rw [setHierDist_def, ite_eq_left_iff.2 fun h ↦ absurd hdisj h]
  rw [setDecorrConst_def, hD, decorrConst_def]
  calc ((corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal / (m : ℝ)) *
          Real.exp (((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j₀))
      ≤ ((1 + (homCorrFactor z j₀).toReal) ^ (m - 1) * (homCorrFactor z j₀).toReal) *
          Real.exp (((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j₀)) :=
        mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    _ = (1 + (homCorrFactor z j₀).toReal) ^ (m - 1) *
          ((homCorrFactor z j₀).toReal *
            Real.exp (((pressureENNReal z).toReal - θ) * (2 : ℝ) ^ ((d : ℤ) * j₀))) := by ring

/-- Sub-configuration exponential decorrelation bound in terms of `setDecorrConst` and
`setHierDist`. -/
theorem abs_cov_finset_le_setDecorrConst_mul_exp {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (θ : ℝ)
    {ℬ ℬ' : Finset (HierCube d)} (hℬ : ℬ.Nonempty) (hℬ' : ℬ'.Nonempty)
    (hdisj : Disjoint ℬ ℬ')
    (hno : IsNonOverlap ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d))) :
    |(P {ω | ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
          (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal| ≤
      (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
          (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal *
        ((min ℬ.card ℬ'.card : ℕ) : ℝ) * setDecorrConst z θ ℬ ℬ' *
        Real.exp (-((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') := by
  have := hP.isProbabilityMeasure
  have h₂ := hP.satisfiesCondCond
  have hR_ne : corrFactorSet z (commonStrictAncestors ℬ ℬ') ≠ ⊤ :=
    (corrFactorSet_lt_top_of_finite h₂ (commonStrictAncestors_finite ℬ ℬ')).ne
  have heq := hP.measure_union_subset hdisj
  rw [ite_eq_left_iff.2 fun h ↦ absurd hno h] at heq
  have hto := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hR_ne,
    ENNReal.toReal_one] at hto
  have hcov : (P {ω | ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
          (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal =
      (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
          (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal *
        (corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal := by
    rw [hto]; ring
  have hm_ne : ((min ℬ.card ℬ'.card : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (lt_min hℬ.card_pos hℬ'.card_pos)).ne'
  rw [hcov, abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg)]
  have hrhs : (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
        (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal *
        ((min ℬ.card ℬ'.card : ℕ) : ℝ) * setDecorrConst z θ ℬ ℬ' *
        Real.exp (-((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') =
      (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
        (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal *
        (corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal := by
    rw [setDecorrConst_def]
    have hexp : Real.exp (((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') *
        Real.exp (-((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc _ = (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
            (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal *
            (((min ℬ.card ℬ'.card : ℕ) : ℝ) *
              ((corrFactorSet z (commonStrictAncestors ℬ ℬ')).toReal /
                ((min ℬ.card ℬ'.card : ℕ) : ℝ))) *
            (Real.exp (((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') *
              Real.exp (-((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ')) := by ring
      _ = _ := by rw [hexp, mul_one, mul_div_cancel₀ _ hm_ne]
  exact le_of_eq hrhs.symm

/-- Homogeneous sub-configuration exponential mixing bound with explicit prefactor
`(1 + (homCorrFactor z (setLsc ℬ ℬ')).toReal) ^ (min ℬ.card ℬ'.card - 1) * decorrConst`. -/
theorem abs_cov_finset_le_mul_decorrConst_exp {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hz : IsHomogeneous z) (hP : IsGibbsMeasure z P) (θ : ℝ)
    {ℬ ℬ' : Finset (HierCube d)} (hℬ : ℬ.Nonempty) (hℬ' : ℬ'.Nonempty)
    (hdisj : Disjoint ℬ ℬ')
    (hno : IsNonOverlap ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d))) :
    |(P {ω | ((ℬ ∪ ℬ' : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
          (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal| ≤
      (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
          (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal *
        ((min ℬ.card ℬ'.card : ℕ) : ℝ) *
        ((1 + (homCorrFactor z (setLsc ℬ ℬ')).toReal) ^ (min ℬ.card ℬ'.card - 1) *
          decorrConst z θ (setLsc ℬ ℬ')) *
        Real.exp (-((pressureENNReal z).toReal - θ) * setHierDist ℬ ℬ') := by
  refine (abs_cov_finset_le_setDecorrConst_mul_exp hP θ hℬ hℬ' hdisj hno).trans ?_
  have hc := setDecorrConst_le hz hP θ hℬ hℬ' hdisj
  have hnonneg1 : 0 ≤ (P {ω | (ℬ : Set (HierCube d)) ⊆ ω}).toReal *
      (P {ω | (ℬ' : Set (HierCube d)) ⊆ ω}).toReal * ((min ℬ.card ℬ'.card : ℕ) : ℝ) := by
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hnonneg1) (Real.exp_pos _).le

end SubconfigurationMixing

section MetricVsHierarchicalConverse

variable {d : ℕ} [NeZero d]

private lemma adjacent_cube_disjoint (s : ℤ) (c : ℕ) :
    Disjoint (⟨s, fun _ ↦ c⟩ : HierCube d).toSet (⟨s, fun _ ↦ c + 1⟩ : HierCube d).toSet := by
  refine HierCube.disjoint_of_scale_eq_ne rfl fun h ↦ ?_
  have i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hc := congrFun (congrArg HierCube.coord h) i₀
  dsimp only at hc
  omega

private lemma hausdorffDist_adjacent_scale (s : ℤ) (c : ℕ) :
    Metric.hausdorffDist (⟨s, fun _ ↦ c⟩ : HierCube d).toSet
        (⟨s, fun _ ↦ c + 1⟩ : HierCube d).toSet =
      (2 : ℝ) ^ s := by
  let B : HierCube d := ⟨s, fun _ ↦ c⟩
  let B' : HierCube d := ⟨s, fun _ ↦ c + 1⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hle : Metric.hausdorffDist B.toSet B'.toSet ≤ (2 : ℝ) ^ s := by
    refine Metric.hausdorffDist_le_of_mem_dist hpow_pos.le (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · refine ⟨fun i ↦ x i + (2 : ℝ) ^ s, HierCube.mem_toSet.2 fun i ↦ ?_, ?_⟩
      · have hxi := HierCube.mem_toSet.1 hx i
        dsimp only [B] at hxi
        dsimp only [B']
        rw [Nat.cast_add, Nat.cast_one]
        constructor <;> linarith
      · refine (dist_pi_le_iff hpow_pos.le).2 fun i ↦ ?_
        rw [Real.dist_eq, show x i - (x i + (2 : ℝ) ^ s) = -((2 : ℝ) ^ s) by ring,
          abs_neg, abs_of_pos hpow_pos]
    · refine ⟨fun i ↦ y i - (2 : ℝ) ^ s, HierCube.mem_toSet.2 fun i ↦ ?_, ?_⟩
      · have hyi := HierCube.mem_toSet.1 hy i
        dsimp only [B'] at hyi
        dsimp only [B]
        rw [Nat.cast_add, Nat.cast_one] at hyi
        constructor <;> linarith
      · refine (dist_pi_le_iff hpow_pos.le).2 fun i ↦ ?_
        rw [Real.dist_eq, show y i - (y i - (2 : ℝ) ^ s) = (2 : ℝ) ^ s by ring,
          abs_of_pos hpow_pos]
  have hge : (2 : ℝ) ^ s ≤ Metric.hausdorffDist B.toSet B'.toSet := by
    let x₀ : Fin d → ℝ := fun _ ↦ (c : ℝ) * (2 : ℝ) ^ s
    have hx₀ : x₀ ∈ B.toSet := HierCube.mem_toSet.2 fun i ↦ by
      dsimp only [B, x₀]
      exact ⟨le_rfl, by linarith⟩
    have hbdB : Bornology.IsBounded B.toSet :=
      Metric.isBounded_iff.2 ⟨(2 : ℝ) ^ lsc B B, fun x hx y hy ↦
        (dist_lt_two_zpow_lsc hx hy).le⟩
    have hbdB' : Bornology.IsBounded B'.toSet :=
      Metric.isBounded_iff.2 ⟨(2 : ℝ) ^ lsc B' B', fun x hx y hy ↦
        (dist_lt_two_zpow_lsc hx hy).le⟩
    have hfin : Metric.hausdorffEDist B.toSet B'.toSet ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded B.toSet_nonempty B'.toSet_nonempty
        hbdB hbdB'
    refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hx₀ hfin)
    refine (Metric.le_infDist B'.toSet_nonempty).2 fun y hy ↦ ?_
    have i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hy0 := (HierCube.mem_toSet.1 hy i₀).1
    dsimp only [B'] at hy0
    rw [Nat.cast_add, Nat.cast_one] at hy0
    have hcomp : (2 : ℝ) ^ s ≤ dist (x₀ i₀) (y i₀) := by
      rw [Real.dist_eq]
      dsimp only [x₀]
      have hsub : (2 : ℝ) ^ s ≤ y i₀ - (c : ℝ) * (2 : ℝ) ^ s := by linarith
      exact hsub.trans (le_trans (le_abs_self _) (by rw [abs_sub_comm]))
    exact hcomp.trans (dist_le_pi_dist x₀ y i₀)
  exact le_antisymm hle hge

omit [NeZero d] in
private lemma dist_lt_two_mul_zpow_adjacent (s : ℤ) (c : ℕ) :
    ∀ x ∈ (⟨s, fun _ ↦ c⟩ : HierCube d).toSet,
      ∀ x' ∈ (⟨s, fun _ ↦ c + 1⟩ : HierCube d).toSet,
      dist x x' ≤ 2 * (2 : ℝ) ^ s := by
  intro x hx x' hx'
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  have hxi := HierCube.mem_toSet.1 hx i
  have hx'i := HierCube.mem_toSet.1 hx' i
  dsimp only at hxi hx'i
  rw [Nat.cast_add, Nat.cast_one] at hx'i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private lemma lsc_adjacent_pow_two (s : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    lsc (⟨s, fun _ ↦ 2 ^ (n - 1) - 1⟩ : HierCube d)
        (⟨s, fun _ ↦ 2 ^ (n - 1)⟩ : HierCube d) =
      s + (n : ℤ) := by
  let B : HierCube d := ⟨s, fun _ ↦ 2 ^ (n - 1) - 1⟩
  let B' : HierCube d := ⟨s, fun _ ↦ 2 ^ (n - 1)⟩
  let C : HierCube d := ⟨s + (n : ℤ), fun _ ↦ 0⟩
  have hpow_le : 2 ^ (n - 1) < 2 ^ n :=
    Nat.pow_lt_pow_right one_lt_two (by omega)
  have hpow_pos : 0 < 2 ^ (n - 1) := Nat.pow_pos two_pos
  have hBC : B ≤ C := le_iff_scale_div.2 ⟨by dsimp only [B, C]; omega, fun _ ↦ by
    dsimp only [B, C]
    rw [show ((s + (n : ℤ) - s).toNat) = n by omega]
    exact Nat.div_eq_of_lt (by omega)⟩
  have hB'C : B' ≤ C := le_iff_scale_div.2 ⟨by dsimp only [B', C]; omega, fun _ ↦ by
    dsimp only [B', C]
    rw [show ((s + (n : ℤ) - s).toNat) = n by omega]
    exact Nat.div_eq_of_lt hpow_le⟩
  have hle : lsc B B' ≤ s + (n : ℤ) := by
    rw [lsc_def]
    exact scale_le_of_le (sup_le hBC hB'C)
  have hge : s + (n : ℤ) ≤ lsc B B' := by
    let M : HierCube d := B ⊔ B'
    have hBM : B ≤ M := le_sup_left
    have hB'M : B' ≤ M := le_sup_right
    have hsM : s ≤ M.scale := scale_le_of_le hBM
    let k : ℕ := (M.scale - s).toNat
    have hk_eq : M.scale = s + (k : ℤ) := by omega
    have hkn : n ≤ k := by
      by_contra hlt
      have hk_le : k ≤ n - 1 := by omega
      have hdvd : 2 ^ k ∣ 2 ^ (n - 1) := Nat.pow_dvd_pow 2 hk_le
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hkpos : 0 < 2 ^ k := Nat.pow_pos two_pos
      have i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      have hdiv₁ := (le_iff_scale_div.1 hBM).2 i₀
      have hdiv₂ := (le_iff_scale_div.1 hB'M).2 i₀
      dsimp only [B, B'] at hdiv₁ hdiv₂
      change (2 ^ (n - 1) - 1) / 2 ^ k = M.coord i₀ at hdiv₁
      change 2 ^ (n - 1) / 2 ^ k = M.coord i₀ at hdiv₂
      have heq_div : (2 ^ (n - 1) - 1) / 2 ^ k = 2 ^ (n - 1) / 2 ^ k := hdiv₁.trans hdiv₂.symm
      have hle_mul : 2 ^ k ≤ 2 ^ k * q := Nat.le_mul_of_pos_right (2 ^ k) hq_pos
      have hsub_eq : 2 ^ k * q - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
        have hmul_sub := Nat.mul_sub_left_distrib (2 ^ k) q 1
        rw [mul_one] at hmul_sub
        omega
      rw [hq, Nat.mul_div_cancel_left q hkpos, hsub_eq, Nat.mul_add_div hkpos,
        Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), add_zero] at heq_div
      omega
    rw [lsc_def]; change M.scale ≥ s + (n : ℤ)
    rw [hk_eq]; omega
  exact le_antisymm hle hge

/-- First converse of `main.tex` line 511: at fixed positive Hausdorff distance
`Metric.hausdorffDist B.toSet B'.toSet = (2 : ℝ) ^ s`, `lsc B B'` (and hence `hierDist B B'`) can be
made arbitrarily large, even while all pairwise sup-norm distances stay at most `2 * 2 ^ s`. -/
theorem exists_hausdorffDist_eq_zpow_lsc_ge (s N : ℤ) :
    ∃ B B' : HierCube d, Disjoint B.toSet B'.toSet ∧
      Metric.hausdorffDist B.toSet B'.toSet = (2 : ℝ) ^ s ∧
      (∀ x ∈ B.toSet, ∀ x' ∈ B'.toSet, dist x x' ≤ 2 * (2 : ℝ) ^ s) ∧
      N ≤ lsc B B' := by
  let n : ℕ := max 1 (N - s).toNat
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hns : N ≤ s + (n : ℤ) := by
    have : (N - s).toNat ≤ n := le_max_right _ _
    omega
  have hpow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 two_pos
  let c : ℕ := 2 ^ (n - 1) - 1
  have hc1 : c + 1 = 2 ^ (n - 1) := by omega
  refine ⟨⟨s, fun _ ↦ c⟩, ⟨s, fun _ ↦ c + 1⟩, adjacent_cube_disjoint s c,
    hausdorffDist_adjacent_scale s c, dist_lt_two_mul_zpow_adjacent s c, ?_⟩
  simpa only [c, hc1, lsc_adjacent_pow_two s hn1] using hns

/-- Unit-distance specialization of `exists_hausdorffDist_eq_zpow_lsc_ge` (`main.tex` line 511):
at fixed Hausdorff distance `1`, `lsc B B'` can be arbitrarily large. -/
theorem exists_hausdorffDist_eq_one_lsc_ge (N : ℤ) :
    ∃ B B' : HierCube d, Disjoint B.toSet B'.toSet ∧
      Metric.hausdorffDist B.toSet B'.toSet = 1 ∧
      (∀ x ∈ B.toSet, ∀ x' ∈ B'.toSet, dist x x' ≤ 2) ∧
      N ≤ lsc B B' := by
  simpa only [zpow_zero, mul_one] using exists_hausdorffDist_eq_zpow_lsc_ge (d := d) 0 N

/-- Second converse of `main.tex` line 511: for any prescribed lowest common scale `j : ℤ`, there
exist disjoint cubes `B, B'` with `lsc B B' = j` whose Hausdorff distance and pairwise sup-norm
distances are strictly less than `ε`. -/
theorem exists_lsc_eq_hausdorffDist_lt (j : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B B' : HierCube d, Disjoint B.toSet B'.toSet ∧
      lsc B B' = j ∧
      0 < Metric.hausdorffDist B.toSet B'.toSet ∧
      Metric.hausdorffDist B.toSet B'.toSet < ε ∧
      ∀ x ∈ B.toSet, ∀ x' ∈ B'.toSet, dist x x' < ε := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ) * (2 : ℝ) ^ j)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨m, hm⟩ := (Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds hε)))
  let n : ℕ := max 1 m
  have hn1 : 1 ≤ n := le_max_left 1 m
  have hnm : m ≤ n := le_max_right 1 m
  have hlt : 2 * (2 : ℝ) ^ (j - (n : ℤ)) < ε := by
    have hpow_eq : (2 : ℝ) * (2 : ℝ) ^ (j - (n : ℤ)) =
        (2 : ℝ) * (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n := by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, one_div, inv_pow,
        mul_assoc]
    rw [hpow_eq]
    exact hm n hnm
  have hpow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 two_pos
  let s : ℤ := j - (n : ℤ)
  let c : ℕ := 2 ^ (n - 1) - 1
  have hc1 : c + 1 = 2 ^ (n - 1) := by omega
  refine ⟨⟨s, fun _ ↦ c⟩, ⟨s, fun _ ↦ c + 1⟩, adjacent_cube_disjoint s c, ?_, ?_, ?_, ?_⟩
  · simpa only [c, hc1, lsc_adjacent_pow_two s hn1] using (by omega : s + (n : ℤ) = j)
  · rw [hausdorffDist_adjacent_scale]; positivity
  · rw [hausdorffDist_adjacent_scale]
    exact lt_trans (by linarith [show (0 : ℝ) < (2 : ℝ) ^ s by positivity]) hlt
  · intro x hx x' hx'
    exact (dist_lt_two_mul_zpow_adjacent s c x hx x' hx').trans_lt hlt

end MetricVsHierarchicalConverse

end Papers.arxiv_2406_06249
