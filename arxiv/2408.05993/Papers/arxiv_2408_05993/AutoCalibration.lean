module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, "Auto-Calibration Tests
   for Discrete Finite Regression Functions", arXiv:2408.05993 (v1),
   https://arxiv.org/abs/2408.05993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05993.Defs
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.StrongLaw

/-!
# Auto-Calibration Equivalences, Score Moments, and Strong Law

Formalizes the structural and moment properties of auto-calibration in the discrete finite
partition setting from Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression
Functions* (`arXiv:2408.05993v1`), Sections 1–2 and Supplementary Proofs:
1. Equivalence of `condExpEvent` / `condVarEvent` with Mathlib's conditional probability measure
   `P[| A]` and `ProbabilityTheory.variance`, and finite-partition characterization
   `π` auto-calibrated iff `π_k = 𝔼[Y | π(X) = π_k]` (`Manuscript.tex`, lines 214–218).
2. Tower-property identity (`Manuscript.tex`, eq. (2.2)) and vanishing of `S^{(k)}`, `T^{(k)}`,
   `T̃^{(k)}`, and unbiasedness `𝔼[π(X)] = 𝔼[Y]`.
3. Single-observation score vector `W`: square-integrability (`MemLp W 2 P`), zero mean
   (`𝔼[W] = 0`), diagonal covariance matrix `diag(p_1 τ_1^2, …, p_K τ_K^2)`, and partition
   characteristic-function expansions (`Manuscript.tex`, lines 534–539).
4. Strong Law of Large Numbers (`Manuscript.tex`, line 231): `S_n^{(k)} → 0`, `T_n^{(k)} → 0`,
   and `T̃_n^{(k)} → 0` `ℙ`-almost surely.

## Main declarations
- `Papers.arxiv_2408_05993.condExpEvent_eq_integral_cond`,
  `Papers.arxiv_2408_05993.condVarEvent_eq_variance_cond`
- `Papers.arxiv_2408_05993.isAutoCalibrated_iff_forall_condExpEvent_eq`,
  `Papers.arxiv_2408_05993.isAutoCalibrated_iff_forall_popScore_eq_zero`
- `Papers.arxiv_2408_05993.integral_pi_comp_eq_integral_of_isAutoCalibrated`,
  `Papers.arxiv_2408_05993.popScore_eq_integral_condExp`,
  `Papers.arxiv_2408_05993.popScore_eq_zero_of_isAutoCalibrated`,
  `Papers.arxiv_2408_05993.popAggScore_eq_zero_of_isAutoCalibrated`,
  `Papers.arxiv_2408_05993.popMirrorScore_eq_zero_of_isAutoCalibrated`
- `Papers.arxiv_2408_05993.memLp_singleScoreVec`,
  `Papers.arxiv_2408_05993.integral_singleScoreVec_eq_zero`,
  `Papers.arxiv_2408_05993.covMatrix_singleScoreVec_eq`,
  `Papers.arxiv_2408_05993.charFun_singleScoreVec_eq_sum`,
  `Papers.arxiv_2408_05993.charFun_singleScoreVec_eq_sum_cond`
- `Papers.arxiv_2408_05993.tendsto_empScore_ae_zero`,
  `Papers.arxiv_2408_05993.tendsto_empAggScore_ae_zero`,
  `Papers.arxiv_2408_05993.tendsto_empMirrorScore_ae_zero`

## Source correspondence
- `Manuscript.tex` (`arXiv:2408.05993v1`), Section 2 (lines
  207–232) and Supplementary Proofs (lines 527–540).

## Formalization Notes
- None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05993

public section

section PartitionLemmas

variable {Ω 𝒳 : Type*}

/-- Distinct levels have disjoint level events. -/
theorem pairwiseDisjoint_levelEvent {K : ℕ} (X : Ω → 𝒳) (π : 𝒳 → ℝ) {levels : Fin K → ℝ}
    (hMono : StrictMono levels) :
    Pairwise
      (fun j k : Fin K ↦ Disjoint (levelEvent X π (levels j)) (levelEvent X π (levels k))) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro ω hj hk
  exact hjk (hMono.injective (hj.symm.trans hk))

/-- Level probabilities sum to `1` when `π(X)` takes values in `Set.range levels` almost surely. -/
theorem sum_levelProb_eq_one {K : ℕ} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) :
    ∑ k : Fin K, levelProb P X π levels k = 1 := by
  have hmeas : ∀ k : Fin K, MeasurableSet (levelEvent X π (levels k)) :=
    fun k ↦ measurableSet_levelEvent hπ hX (levels k)
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun k ↦ levelEvent X π (levels k)) :=
    fun j _ k _ hjk ↦ pairwiseDisjoint_levelEvent X π hMono hjk
  have hunion_meas : MeasurableSet (⋃ k : Fin K, levelEvent X π (levels k)) :=
    MeasurableSet.iUnion hmeas
  have hcompl_null : P (⋃ k : Fin K, levelEvent X π (levels k))ᶜ = 0 := by
    rw [ae_iff] at hRange
    refine measure_mono_null (fun ω hω ↦ ?_) hRange
    simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_levelEvent, not_exists,
      Set.mem_range] at hω ⊢
    exact fun k hk ↦ hω k hk.symm
  have hunion : P (⋃ k : Fin K, levelEvent X π (levels k)) = 1 :=
    (prob_compl_eq_zero_iff (μ := P) hunion_meas).mp hcompl_null
  simp_rw [levelProb_def, measureReal_def]
  rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P _),
    ← measure_biUnion_finset hdisj (fun k _ ↦ hmeas k)]
  have hbi : (⋃ k ∈ (Finset.univ : Finset (Fin K)), levelEvent X π (levels k)) =
      ⋃ k : Fin K, levelEvent X π (levels k) := by ext ω; simp
  rw [hbi, hunion, ENNReal.toReal_one]

/-- The sub-level event `{π(X) ≤ π_k}` decomposes into the disjoint union of level events
`{π(X) = π_j}` for `j ≤ k` almost surely. -/
theorem subLevelEvent_ae_eq_biUnion {K : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) (k : Fin K) :
    subLevelEvent X π (levels k) =ᵐ[P]
      ⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), levelEvent X π (levels j) := by
  filter_upwards [hRange] with ω hω
  simp only [mem_subLevelEvent, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_levelEvent]
  constructor
  · intro hle
    rcases hω with ⟨j, hj⟩
    refine ⟨j, ?_, hj.symm⟩
    rw [← hj] at hle
    exact hMono.le_iff_le.mp hle
  · rintro ⟨j, hjk, hj⟩
    rw [hj]
    exact hMono.monotone hjk

/-- The super-level event `{π_k ≤ π(X)}` decomposes into the disjoint union of level events
`{π(X) = π_j}` for `k ≤ j` almost surely. -/
theorem superLevelEvent_ae_eq_biUnion {K : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) (k : Fin K) :
    superLevelEvent X π (levels k) =ᵐ[P]
      ⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), levelEvent X π (levels j) := by
  filter_upwards [hRange] with ω hω
  simp only [mem_superLevelEvent, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_levelEvent]
  constructor
  · intro hge
    rcases hω with ⟨j, hj⟩
    refine ⟨j, ?_, hj.symm⟩
    rw [← hj] at hge
    exact hMono.le_iff_le.mp hge
  · rintro ⟨j, hkj, hj⟩
    rw [hj]
    exact hMono.monotone hkj

end PartitionLemmas

section ConditionalEventFormulas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expectation on event `A` equals the Bochner integral under `P[| A]`. -/
theorem condExpEvent_eq_integral_cond (P : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) :
    condExpEvent P Y A = ∫ ω, Y ω ∂(P[| A]) := by
  rw [condExpEvent_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def]

/-- Conditional variance on a positive-probability event `A` equals `variance Y (P[| A])`. -/
theorem condVarEvent_eq_variance_cond {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y P) (A : Set Ω) :
    condVarEvent P Y A = variance Y (P[| A]) := by
  have hm : AEMeasurable Y (P[| A]) := hY.aemeasurable.mono_ac cond_absolutelyContinuous
  have hce : (∫ ω, Y ω ∂(P[| A])) = condExpEvent P Y A := (condExpEvent_eq_integral_cond P Y A).symm
  rw [variance_eq_integral hm, hce,
    ← condExpEvent_eq_integral_cond P (fun ω ↦ (Y ω - condExpEvent P Y A) ^ 2) A,
    condExpEvent_def, condVarEvent_def]

end ConditionalEventFormulas

section AutoCalibrationEquivalence

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
private lemma integrable_pi_comp_of_isAutoCalibrated {P : Measure Ω}
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hcal : IsAutoCalibrated P Y X π) : Integrable (fun ω ↦ π (X ω)) P :=
  integrable_condExp.congr hcal.symm

private lemma setIntegral_condExp_preimage {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω in (fun ω' ↦ π (X ω')) ⁻¹' s,
      P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
      ∫ ω in (fun ω' ↦ π (X ω')) ⁻¹' s, Y ω ∂P :=
  setIntegral_condExp (hπ.comp hX).comap_le hY ⟨s, hs, rfl⟩

private lemma integral_indicator_sub_pi_eq_zero_of_isAutoCalibrated {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : Integrable Y P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ ω, ((fun ω' ↦ π (X ω')) ⁻¹' s).indicator
      (fun ω' ↦ Y ω' - π (X ω')) ω ∂P = 0 := by
  have hmeas : MeasurableSet ((fun ω' ↦ π (X ω')) ⁻¹' s) := (hπ.comp hX) hs
  have hpi_int : Integrable (fun ω ↦ π (X ω)) P := integrable_pi_comp_of_isAutoCalibrated hcal
  rw [integral_indicator hmeas, integral_sub hY.integrableOn hpi_int.integrableOn,
    ← setIntegral_condExp_preimage hY hπ hX hs]
  have hcongr : ∫ ω in (fun ω' ↦ π (X ω')) ⁻¹' s,
      P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
      ∫ ω in (fun ω' ↦ π (X ω')) ⁻¹' s, π (X ω) ∂P :=
    setIntegral_congr_ae hmeas (by filter_upwards [hcal] with ω hω _; exact hω.symm)
  rw [hcongr, sub_self]

/-- **Finite-partition characterization of auto-calibration** (`Manuscript.tex`, lines 214–218):
when `π(X)` takes finitely many ordered values `π_1 < ⋯ < π_K` with positive probabilities
`p_k > 0`, `π` is auto-calibrated for `(Y, X)` if and only if `π_k = 𝔼[Y | π(X) = π_k]` for
every `k`. -/
theorem isAutoCalibrated_iff_forall_condExpEvent_eq {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : Integrable Y P) (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ}
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) :
    IsAutoCalibrated P Y X π ↔
      ∀ k : Fin K, levels k = condExpEvent P Y (levelEvent X π (levels k)) := by
  constructor
  · intro hcal k
    have hmeas : MeasurableSet (levelEvent X π (levels k)) :=
      measurableSet_levelEvent hπ hX (levels k)
    have hset : ∫ ω in levelEvent X π (levels k),
        P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
        ∫ ω in levelEvent X π (levels k), Y ω ∂P :=
      setIntegral_condExp_preimage hY hπ hX (measurableSet_singleton (levels k))
    have hset_pi : ∫ ω in levelEvent X π (levels k),
        P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
        ∫ ω in levelEvent X π (levels k), π (X ω) ∂P :=
      setIntegral_congr_ae hmeas (by filter_upwards [hcal] with ω hω _; exact hω.symm)
    have hconst : ∫ ω in levelEvent X π (levels k), π (X ω) ∂P =
        levels k * P.real (levelEvent X π (levels k)) := by
      have hcongr : ∫ ω in levelEvent X π (levels k), π (X ω) ∂P =
          ∫ _ in levelEvent X π (levels k), levels k ∂P :=
        setIntegral_congr_fun hmeas (fun ω hω ↦ hω)
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    rw [condExpEvent_def, ← hset, hset_pi, hconst]
    have hpk : P.real (levelEvent X π (levels k)) ≠ 0 := (hp k).ne'
    field_simp [hpk]
  · intro hcond
    have hsm : StronglyMeasurable[MeasurableSpace.comap (π ∘ X) inferInstance]
        (P[Y | MeasurableSpace.comap (π ∘ X) inferInstance]) := stronglyMeasurable_condExp
    obtain ⟨g, _, hg_eq⟩ := hsm.exists_eq_measurable_comp
    have hg_level : ∀ k : Fin K, g (levels k) = levels k := by
      intro k
      have hmeas : MeasurableSet (levelEvent X π (levels k)) :=
        measurableSet_levelEvent hπ hX (levels k)
      have hset : ∫ ω in levelEvent X π (levels k),
          P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
          ∫ ω in levelEvent X π (levels k), Y ω ∂P :=
        setIntegral_condExp_preimage hY hπ hX (measurableSet_singleton (levels k))
      have hlhs : ∫ ω in levelEvent X π (levels k),
          P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
          g (levels k) * P.real (levelEvent X π (levels k)) := by
        have hcongr : ∫ ω in levelEvent X π (levels k),
            P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
            ∫ _ in levelEvent X π (levels k), g (levels k) ∂P := by
          refine setIntegral_congr_fun hmeas fun ω hω ↦ ?_
          have h1 : P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω = g (π (X ω)) :=
            congrFun hg_eq ω
          rw [h1, hω]
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
      have hrhs : ∫ ω in levelEvent X π (levels k), Y ω ∂P =
          levels k * P.real (levelEvent X π (levels k)) := by
        have hk := hcond k
        rw [condExpEvent_def] at hk
        have hpk : P.real (levelEvent X π (levels k)) ≠ 0 := (hp k).ne'
        calc
          ∫ ω in levelEvent X π (levels k), Y ω ∂P
              = P.real (levelEvent X π (levels k)) *
                  ((P.real (levelEvent X π (levels k)))⁻¹ *
                    ∫ ω in levelEvent X π (levels k), Y ω ∂P) := by
                rw [mul_inv_cancel_left₀ hpk]
          _ = P.real (levelEvent X π (levels k)) * levels k := by rw [← hk]
          _ = levels k * P.real (levelEvent X π (levels k)) := mul_comm _ _
      have hmul : g (levels k) * P.real (levelEvent X π (levels k)) =
          levels k * P.real (levelEvent X π (levels k)) := by
        rw [← hlhs, hset, hrhs]
      exact mul_right_cancel₀ (hp k).ne' hmul
    rw [isAutoCalibrated_def]
    filter_upwards [hRange] with ω hω
    rcases hω with ⟨k, hk⟩
    have h1 : P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω = g (π (X ω)) :=
      congrFun hg_eq ω
    rw [h1, ← hk, hg_level k]

/-- Under auto-calibration, `π(X)` is unbiased: `𝔼[π(X)] = 𝔼[Y]`. -/
theorem integral_pi_comp_eq_integral_of_isAutoCalibrated {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π) :
    ∫ ω, π (X ω) ∂P = ∫ ω, Y ω ∂P := by
  rw [integral_congr_ae hcal]
  exact integral_condExp (hπ.comp hX).comap_le

/-- **Tower-property identity for `S^{(k)}`** (`Manuscript.tex`, eq. (2.2)):
`𝔼[(Y - π(X)) 𝟏_{π(X) = π_k}] = 𝔼[(𝔼[Y | π(X)] - π(X)) 𝟏_{π(X) = π_k}]`. -/
theorem popScore_eq_integral_condExp {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hpi : Integrable (fun ω ↦ π (X ω)) P)
    (levels : Fin K → ℝ) (k : Fin K) :
    popScore P Y X π levels k =
      ∫ ω, (levelEvent X π (levels k)).indicator
        (fun ω' ↦ P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω' - π (X ω')) ω ∂P := by
  have hmeas : MeasurableSet (levelEvent X π (levels k)) :=
    measurableSet_levelEvent hπ hX (levels k)
  have hset : ∫ ω in levelEvent X π (levels k),
      P[Y | MeasurableSpace.comap (π ∘ X) inferInstance] ω ∂P =
      ∫ ω in levelEvent X π (levels k), Y ω ∂P :=
    setIntegral_condExp_preimage hY hπ hX (measurableSet_singleton (levels k))
  simp only [popScore_def, singleScore_def, integral_indicator hmeas]
  rw [integral_sub hY.integrableOn hpi.integrableOn, ← hset,
    ← integral_sub integrable_condExp.integrableOn hpi.integrableOn]

/-- Population score identity `S^{(k)} = ∫_{π(X) = π_k} (Y - π_k) dℙ`. -/
theorem popScore_eq_setIntegral {K : ℕ} {P : Measure Ω}
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π)
    (hX : Measurable X) (levels : Fin K → ℝ) (k : Fin K) :
    popScore P Y X π levels k =
      ∫ ω in levelEvent X π (levels k), (Y ω - levels k) ∂P := by
  have hmeas : MeasurableSet (levelEvent X π (levels k)) :=
    measurableSet_levelEvent hπ hX (levels k)
  simp only [popScore_def, singleScore_def, integral_indicator hmeas]
  refine setIntegral_congr_fun hmeas fun ω hω ↦ ?_
  rw [mem_levelEvent] at hω
  rw [hω]

/-- Under auto-calibration, `S^{(k)} = 0` for all `1 ≤ k ≤ K` (`Manuscript.tex`, eq. (2.2)). -/
theorem popScore_eq_zero_of_isAutoCalibrated {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π) (levels : Fin K → ℝ) (k : Fin K) :
    popScore P Y X π levels k = 0 := by
  rw [popScore_def]
  exact integral_indicator_sub_pi_eq_zero_of_isAutoCalibrated hY hπ hX hcal
    (measurableSet_singleton (levels k))

/-- In the finite partition case with `p_k > 0`, auto-calibration is equivalent to `S^{(k)} = 0`
for all `k`. -/
theorem isAutoCalibrated_iff_forall_popScore_eq_zero {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : Integrable Y P) (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ}
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) :
    IsAutoCalibrated P Y X π ↔ ∀ k : Fin K, popScore P Y X π levels k = 0 := by
  rw [isAutoCalibrated_iff_forall_condExpEvent_eq hY hπ hX hRange hp]
  refine forall_congr' fun k ↦ ?_
  rw [popScore_eq_setIntegral hπ hX levels k,
    integral_sub hY.integrableOn (integrableOn_const (hs := measure_ne_top P _)),
    setIntegral_const, smul_eq_mul, mul_comm, sub_eq_zero, condExpEvent_def]
  have hpk : P.real (levelEvent X π (levels k)) ≠ 0 := (hp k).ne'
  constructor
  · intro hk
    calc
      ∫ ω in levelEvent X π (levels k), Y ω ∂P
          = P.real (levelEvent X π (levels k)) *
              ((P.real (levelEvent X π (levels k)))⁻¹ *
                ∫ ω in levelEvent X π (levels k), Y ω ∂P) := by
            rw [mul_inv_cancel_left₀ hpk]
      _ = P.real (levelEvent X π (levels k)) * levels k := by rw [← hk]
      _ = levels k * P.real (levelEvent X π (levels k)) := mul_comm _ _
  · intro heq
    rw [heq]
    field_simp [hpk]

/-- Under auto-calibration, `T^{(k)} = 0` for all `1 ≤ k ≤ K` (`Manuscript.tex`, eq. (2.4)). -/
theorem popAggScore_eq_zero_of_isAutoCalibrated {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π) (levels : Fin K → ℝ) (k : Fin K) :
    popAggScore P Y X π levels k = 0 := by
  rw [popAggScore_def]
  exact integral_indicator_sub_pi_eq_zero_of_isAutoCalibrated hY hπ hX hcal measurableSet_Iic

/-- Under auto-calibration, the mirrored population score `T̃^{(k)} = 0` for all `1 ≤ k ≤ K`
(`Manuscript.tex`, eq. (A.3)). -/
theorem popMirrorScore_eq_zero_of_isAutoCalibrated {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : Integrable Y P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) (levels : Fin K → ℝ) (k : Fin K) :
    popMirrorScore P Y X π levels k = 0 := by
  rw [popMirrorScore_def]
  exact integral_indicator_sub_pi_eq_zero_of_isAutoCalibrated hY hπ hX hcal measurableSet_Ici

end AutoCalibrationEquivalence

section SingleScoreMoments

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Measurability of the single-observation partition score. -/
theorem measurable_singleScore {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : Measurable Y) (hπ : Measurable π) (hX : Measurable X) (c : ℝ) :
    Measurable (singleScore Y X π c) :=
  (hY.sub (hπ.comp hX)).indicator (measurableSet_levelEvent hπ hX c)

/-- Square-integrability of `singleScore Y X π c` when `Y ∈ L²(P)`. -/
theorem memLp_singleScore {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : MemLp Y 2 P) (hπ : Measurable π)
    (hX : Measurable X) (c : ℝ) : MemLp (singleScore Y X π c) 2 P := by
  have hmeas : MeasurableSet (levelEvent X π c) := measurableSet_levelEvent hπ hX c
  have hconst : MemLp (fun _ : Ω ↦ c) 2 P := memLp_const c
  have hdiff : MemLp (fun ω ↦ Y ω - c) 2 P := hY.sub hconst
  have hind : MemLp ((levelEvent X π c).indicator (fun ω ↦ Y ω - c)) 2 P :=
    MemLp.indicator hmeas.nullMeasurableSet hdiff
  refine hind.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ levelEvent X π c
  · have hπx : π (X ω) = c := hω
    simp [singleScore_def, hω, hπx]
  · simp [singleScore_def, hω]

/-- Square-integrability of the single-observation score vector `W ∈ EuclideanSpace ℝ (Fin K)`. -/
theorem memLp_singleScoreVec {K : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : MemLp Y 2 P) (hπ : Measurable π)
    (hX : Measurable X) (levels : Fin K → ℝ) :
    MemLp (singleScoreVec Y X π levels) 2 P := by
  rw [memLp_piLp_iff]
  intro k
  exact memLp_singleScore hY hπ hX (levels k)

/-- Under auto-calibration, the mean vector `𝔼[W]` vanishes. -/
theorem integral_singleScoreVec_eq_zero {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : MemLp Y 2 P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π) (levels : Fin K → ℝ) :
    ∫ ω, singleScoreVec Y X π levels ω ∂P = 0 := by
  have hLp : MemLp (singleScoreVec Y X π levels) 2 P := memLp_singleScoreVec hY hπ hX levels
  have hint : Integrable (singleScoreVec Y X π levels) P := hLp.integrable one_le_two
  ext k
  let proj : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ :=
    { toFun := fun z ↦ z k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k) }
  have hcomm := proj.integral_comp_comm hint
  change proj (∫ ω, singleScoreVec Y X π levels ω ∂P) = 0
  rw [← hcomm]
  exact popScore_eq_zero_of_isAutoCalibrated (hY.integrable one_le_two) hπ hX hcal levels k

/-- Under auto-calibration, `p_k τ_k^2 = ∫_{π(X) = π_k} (Y - π_k)^2 dℙ = 𝔼[(singleScore_k)^2]`. -/
theorem levelProb_mul_condVarLevel_eq_integral_sq {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : MemLp Y 2 P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π)
    {levels : Fin K → ℝ}
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) (k : Fin K) :
    levelProb P X π levels k * condVarLevel P Y X π levels k =
      ∫ ω, singleScore Y X π (levels k) ω ^ 2 ∂P := by
  have hcond : levels k = condExpEvent P Y (levelEvent X π (levels k)) :=
    (isAutoCalibrated_iff_forall_condExpEvent_eq
      (hY.integrable one_le_two) hπ hX hRange hp).mp hcal k
  have hmeas : MeasurableSet (levelEvent X π (levels k)) :=
    measurableSet_levelEvent hπ hX (levels k)
  have hpk : P.real (levelEvent X π (levels k)) ≠ 0 := (hp k).ne'
  rw [levelProb_def, condVarLevel_def, condVarEvent_def, ← hcond,
    mul_inv_cancel_left₀ hpk]
  have hsq : (fun ω ↦ singleScore Y X π (levels k) ω ^ 2) =
      (levelEvent X π (levels k)).indicator (fun ω ↦ (Y ω - levels k) ^ 2) := by
    ext ω
    by_cases hω : ω ∈ levelEvent X π (levels k)
    · have hπx : π (X ω) = levels k := hω
      simp [singleScore_def, hω, hπx]
    · simp [singleScore_def, hω]
  rw [hsq, integral_indicator hmeas]

/-- Under auto-calibration, the covariance matrix `TauCeti.covMatrix (P.map W)` of the
single-observation score vector `W` equals `diag(p_1 τ_1^2, …, p_K τ_K^2)`. -/
theorem covMatrix_singleScoreVec_eq {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : MemLp Y 2 P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) :
    TauCeti.covMatrix (P.map (singleScoreVec Y X π levels)) =
      scoreCovMatrix P Y X π levels := by
  have hLp : MemLp (singleScoreVec Y X π levels) 2 P := memLp_singleScoreVec hY hπ hX levels
  have hXm : AEMeasurable (singleScoreVec Y X π levels) P :=
    hLp.aestronglyMeasurable.aemeasurable
  ext j k
  rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hXm,
    scoreCovMatrix_def]
  simp only [singleScoreVec_apply]
  have hYj : MemLp (singleScore Y X π (levels j)) 2 P := memLp_singleScore hY hπ hX (levels j)
  have hYk : MemLp (singleScore Y X π (levels k)) 2 P := memLp_singleScore hY hπ hX (levels k)
  have hmean_j : ∫ ω, singleScore Y X π (levels j) ω ∂P = 0 :=
    popScore_eq_zero_of_isAutoCalibrated (hY.integrable one_le_two) hπ hX hcal levels j
  have hmean_k : ∫ ω, singleScore Y X π (levels k) ω ∂P = 0 :=
    popScore_eq_zero_of_isAutoCalibrated (hY.integrable one_le_two) hπ hX hcal levels k
  rw [covariance_eq_sub hYj hYk, hmean_j, hmean_k, mul_zero, sub_zero]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq]
    simp only [Pi.mul_apply, ← sq]
    rw [← levelProb_mul_condVarLevel_eq_integral_sq hY hπ hX hcal hRange hp j]
  · rw [Matrix.diagonal_apply_ne _ hjk]
    have hzero (ω : Ω) :
        singleScore Y X π (levels j) ω * singleScore Y X π (levels k) ω = 0 := by
      by_cases hωj : ω ∈ levelEvent X π (levels j)
      · have hdisj := pairwiseDisjoint_levelEvent X π hMono hjk
        have hωk : ω ∉ levelEvent X π (levels k) := Set.disjoint_left.mp hdisj hωj
        simp [singleScore_def, hωk]
      · simp [singleScore_def, hωj]
    simp only [Pi.mul_apply, hzero, integral_zero]

/-- **Partition characteristic-function identity** (`Manuscript.tex`, lines 534–539):
for `r ∈ EuclideanSpace ℝ (Fin K)`,
`charFun (P.map W) r = ∑_{k=1}^K ∫_{π(X) = π_k} exp(i r_k (Y - π_k)) dℙ`. -/
theorem charFun_singleScoreVec_eq_sum {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Measurable Y) (hπ : Measurable π)
    (hX : Measurable X) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) (r : EuclideanSpace ℝ (Fin K)) :
    charFun (P.map (singleScoreVec Y X π levels)) r =
      ∑ k : Fin K, ∫ ω in levelEvent X π (levels k),
        Complex.exp (Complex.I * (r k : ℂ) * ((Y ω - levels k : ℝ) : ℂ)) ∂P := by
  have hW_meas : Measurable (singleScoreVec Y X π levels) := by
    refine (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp (Measurable.of_eval fun k ↦ ?_)
    exact measurable_singleScore hY hπ hX (levels k)
  rw [charFun_apply, integral_map hW_meas.aemeasurable (by fun_prop)]
  have hmeas : ∀ k : Fin K, MeasurableSet (levelEvent X π (levels k)) :=
    fun k ↦ measurableSet_levelEvent hπ hX (levels k)
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun k ↦ levelEvent X π (levels k)) :=
    fun j _ k _ hjk ↦ pairwiseDisjoint_levelEvent X π hMono hjk
  have hunion : (Set.univ : Set Ω) =ᵐ[P]
      ⋃ k ∈ (Finset.univ : Finset (Fin K)), levelEvent X π (levels k) := by
    filter_upwards [hRange] with ω hω
    rcases hω with ⟨k, hk⟩
    simp [hk.symm]
  have hint_all : Integrable
      (fun ω ↦ Complex.exp ((inner ℝ (singleScoreVec Y X π levels ω) r : ℂ) * Complex.I)) P :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← setIntegral_univ, setIntegral_congr_set hunion,
    integral_biUnion_finset Finset.univ (fun k _ ↦ hmeas k) hdisj (fun _ _ ↦ hint_all.integrableOn)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine setIntegral_congr_fun (hmeas k) fun ω hω ↦ ?_
  rw [mem_levelEvent] at hω
  have hinner : inner ℝ (singleScoreVec Y X π levels ω) r = r k * (Y ω - levels k) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k]
    · simp [singleScoreVec_apply, singleScore_def, hω, mul_comm]
    · intro j _ hjk
      have hnot : ω ∉ levelEvent X π (levels j) :=
        Set.disjoint_left.mp (pairwiseDisjoint_levelEvent X π hMono hjk.symm) hω
      simp [singleScoreVec_apply, singleScore_def, hnot]
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem
  rw [hinner]
  push_cast
  ring_nf

/-- **Conditional partition characteristic-function expansion** (`Manuscript.tex`, lines 538–539):
`charFun (P.map W) r = ∑_{k=1}^K p_k 𝔼[exp(i r_k (Y - π_k)) | π(X) = π_k]`. -/
theorem charFun_singleScoreVec_eq_sum_cond {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Measurable Y) (hπ : Measurable π)
    (hX : Measurable X) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) (r : EuclideanSpace ℝ (Fin K)) :
    charFun (P.map (singleScoreVec Y X π levels)) r =
      ∑ k : Fin K, (levelProb P X π levels k : ℂ) *
        ∫ ω, Complex.exp (Complex.I * (r k : ℂ) * ((Y ω - levels k : ℝ) : ℂ))
          ∂(P[| levelEvent X π (levels k)]) := by
  rw [charFun_singleScoreVec_eq_sum hY hπ hX hMono hRange r]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    ← levelProb_def, Complex.real_smul, Complex.ofReal_inv]
  have hpk : (levelProb P X π levels k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp k).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hpk, one_mul]

end SingleScoreMoments

section StrongLaw

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma tendsto_empSetScore_ae_zero {P : Measure Ω}
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hpop : ∫ ω, ((fun ω' ↦ π (X ω')) ⁻¹' s).indicator (fun ω' ↦ Y ω' - π (X ω')) ω ∂P = 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ((fun ω' ↦ π (X_seq i ω')) ⁻¹' s).indicator
        (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω) Filter.atTop (nhds 0) := by
  classical
  let f : ℝ × 𝒳 → ℝ := fun p ↦ if π p.2 ∈ s then p.1 - π p.2 else 0
  have hf_meas : Measurable f :=
    Measurable.ite ((hπ.comp measurable_snd) hs)
      (measurable_fst.sub (hπ.comp measurable_snd)) measurable_const
  let Z : ℕ → Ω → ℝ := fun i ω ↦ f (Y_seq i ω, X_seq i ω)
  have hZ_eq (i : ℕ) (ω : Ω) : Z i ω =
      ((fun ω' ↦ π (X_seq i ω')) ⁻¹' s).indicator
        (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω := by
    by_cases h : π (X_seq i ω) ∈ s
    · simp [Z, f, h]
    · simp [Z, f, h]
  have hZ0_eq (ω : Ω) : f (Y ω, X ω) =
      ((fun ω' ↦ π (X ω')) ⁻¹' s).indicator (fun ω' ↦ Y ω' - π (X ω')) ω := by
    by_cases h : π (X ω) ∈ s
    · simp [f, h]
    · simp [f, h]
  have hZ0_ident : IdentDistrib (Z 0)
      (((fun ω' ↦ π (X ω')) ⁻¹' s).indicator (fun ω' ↦ Y ω' - π (X ω'))) P P := by
    have h0 : IdentDistrib (Z 0) (fun ω ↦ f (Y ω, X ω)) P P := (hident 0).comp hf_meas
    have heq : (fun ω ↦ f (Y ω, X ω)) =
        ((fun ω' ↦ π (X ω')) ⁻¹' s).indicator (fun ω' ↦ Y ω' - π (X ω')) := funext hZ0_eq
    rwa [heq] at h0
  have hZ0_int : Integrable (Z 0) P := by
    refine hZ0_ident.integrable_iff.mpr ?_
    exact (hY.sub (integrable_pi_comp_of_isAutoCalibrated hcal)).indicator
      ((hπ.comp hX) hs)
  have hZ_indep : Pairwise (fun i j : ℕ ↦ IndepFun (Z i) (Z j) P) := by
    intro i j hij
    exact (hindep.indepFun hij).comp hf_meas hf_meas
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    ((hident i).comp hf_meas).trans ((hident 0).comp hf_meas).symm
  have hslln := ProbabilityTheory.strong_law_ae_real Z hZ0_int hZ_indep hZ_ident
  have hmean : ∫ ω, Z 0 ω ∂P = 0 := by rw [hZ0_ident.integral_eq]; exact hpop
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have hemp_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ((fun ω' ↦ π (X_seq i ω')) ⁻¹' s).indicator
        (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω) =
      fun n : ℕ ↦ (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) := by
    ext n
    rw [div_eq_inv_mul]
    simp_rw [hZ_eq]
  rw [hemp_eq]
  exact hω

/-- **Strong Law of Large Numbers for partition scores** (`Manuscript.tex`, line 231):
under auto-calibration and i.i.d. sampling `(Y_i, X_i)_{i ≥ 0}` with law `(Y, X)`,
`S_n^{(k)} → 0` `ℙ`-almost surely as `n → ∞`. -/
theorem tendsto_empScore_ae_zero {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    (levels : Fin K → ℝ) (k : Fin K) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ empScore Y_seq X_seq π levels k n ω)
      Filter.atTop (nhds 0) := by
  have h := tendsto_empSetScore_ae_zero hY hπ hX hcal hindep hident
    (measurableSet_singleton (levels k))
    (popScore_eq_zero_of_isAutoCalibrated hY hπ hX hcal levels k)
  have hev (i : ℕ) : (fun ω' ↦ π (X_seq i ω')) ⁻¹' {levels k} =
      levelEvent (X_seq i) π (levels k) := by
    ext ω; simp [mem_levelEvent]
  simpa only [empScore_def, singleScore_def, hev] using h

/-- **Strong Law of Large Numbers for aggregated scores**: under auto-calibration,
`T_n^{(k)} → 0` `ℙ`-almost surely as `n → ∞`. -/
theorem tendsto_empAggScore_ae_zero {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    (levels : Fin K → ℝ) (k : Fin K) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ empAggScore Y_seq X_seq π levels k n ω)
      Filter.atTop (nhds 0) := by
  have h := tendsto_empSetScore_ae_zero hY hπ hX hcal hindep hident
    (measurableSet_Iic (a := levels k))
    (popAggScore_eq_zero_of_isAutoCalibrated hY hπ hX hcal levels k)
  have hev (i : ℕ) : (fun ω' ↦ π (X_seq i ω')) ⁻¹' Set.Iic (levels k) =
      subLevelEvent (X_seq i) π (levels k) := by
    ext ω; simp [mem_subLevelEvent]
  simpa only [empAggScore_def, hev] using h

/-- **Strong Law of Large Numbers for mirrored aggregated scores**: under auto-calibration,
`T̃_n^{(k)} → 0` `ℙ`-almost surely as `n → ∞`. -/
theorem tendsto_empMirrorScore_ae_zero {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    (levels : Fin K → ℝ) (k : Fin K) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ empMirrorScore Y_seq X_seq π levels k n ω)
      Filter.atTop (nhds 0) := by
  have h := tendsto_empSetScore_ae_zero hY hπ hX hcal hindep hident
    (measurableSet_Ici (a := levels k))
    (popMirrorScore_eq_zero_of_isAutoCalibrated hY hπ hX hcal levels k)
  have hev (i : ℕ) : (fun ω' ↦ π (X_seq i ω')) ⁻¹' Set.Ici (levels k) =
      superLevelEvent (X_seq i) π (levels k) := by
    ext ω; simp [mem_superLevelEvent]
  simpa only [empMirrorScore_def, hev] using h

end StrongLaw

end

end Papers.arxiv_2408_05993
