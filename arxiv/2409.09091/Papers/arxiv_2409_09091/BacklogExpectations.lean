module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.Graphoid
public import Papers.arxiv_2409_09091.FiltrationConditional

import Mathlib.Probability.Independence.Conditional
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional Independence, Unconditional Backlog Means, and One-Step Conditional Expectations

This module formalizes the first half of Section 5 of Lindskog and Wüthrich (`arXiv:2409.09091v1`):
conditional independence of cell history and future system evolution given the aggregate filtration
(Lemma 5.5), unconditional expected cell backlogs and processed claims (Theorem 5.3 and Corollary
5.4), the equivalence between conditioning on $\mathcal{G}_\tau$ and $\mathcal{E}_\tau$, the
unconditional lag $k = 0$ conditional expectation formula, and Remark 5.8 / Corollary 5.9 at $k = 0$
under constant capacity.

## Main declarations

- `Papers.«arxiv-2409.09091».subsigmaCondIndep_calH_futureSystemSigma`,
  `Papers.«arxiv-2409.09091».condIndep_calH_futureSystemSigma`,
  `Papers.«arxiv-2409.09091».condExp_mul_futureSystemSigma_calF`:
  conditional independence of $\mathcal{H}_t$ and future system evolution given $\mathcal{F}_t$.
- `Papers.«arxiv-2409.09091».thm_uncond_backlog_exp`,
  `Papers.«arxiv-2409.09091».cor_uncond_processed_exp`:
  unconditional expectations $\mathbb{E}[B_{i,j}]$ and $\mathbb{E}[P_{i,j}]$ for $i \ge i_0 + J$.
- `Papers.«arxiv-2409.09091».condExp_calG_eq_calE_of_measurable_sup`,
  `Papers.«arxiv-2409.09091».thm_cond_backlog_exp_zero`,
  `Papers.«arxiv-2409.09091».rem_constant_capacity_futureSystemSigma`,
  `Papers.«arxiv-2409.09091».cor_cond_backlog_exp_zero`:
  $\mathcal{G}_\tau$–$\mathcal{E}_\tau$ conditioning equivalence, lag-$0$ conditional backlog
  expectation, and deterministic-capacity simplification.

## Source correspondence

- `Backlog_v5.tex:503-510` (`\label{thm:uncond_backlog_exp}`): `thm_uncond_backlog_exp`.
- `Backlog_v5.tex:514-522` (`\label{expected processing corollary}`): `cor_uncond_processed_exp`.
- `Backlog_v5.tex:537-549` (`\label{lem:cond_independence}`):
  `subsigmaCondIndep_calH_futureSystemSigma`, `condIndep_calH_futureSystemSigma`,
  `condExp_mul_futureSystemSigma_calF`.
- `Backlog_v5.tex:616-661` (`\label{thm:cond_backlog_exp}`, `\label{rem:constant_capacity}`,
  `\label{cor:cond_backlog_exp}`): `thm_cond_backlog_exp_zero`, `rem_constant_capacity_*`,
  `cor_cond_backlog_exp_zero`. General lag $k \ge 0$ results appear in `ConditionalBacklog`.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

section ConditionalIndependence

private lemma subsigmaCondIndep_of_indep_of_le {Ω : Type*} {m' m₁ m₃ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₃ : m₃ ≤ mΩ) (hm' : m' ≤ m₁) (hInd : Indep m₁ m₃ μ) :
    SubsigmaCondIndep m' m₁ m₃ μ := by
  refine SubsigmaCondIndep.symm ?_
  rw [subsigmaCondIndep_iff_condExp_indicator_eq (hm'.trans hm₁) hm₃ hm₁]
  intro t₃ ht₃
  have hsup : m₁ ⊔ m' = m₁ := sup_eq_left.mpr hm'
  rw [hsup]
  have hf : StronglyMeasurable[m' ⊔ m₃] (t₃.indicator fun _ ↦ (1 : ℝ)) :=
    (stronglyMeasurable_const.indicator ht₃).mono le_sup_right
  have hint : Integrable (t₃.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm₃ _ ht₃)
  exact hInd.condExp_eq_of_le_of_stronglyMeasurable_sup hm' hm₁ hm₃ hf hint

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, `calH_t` and `futureSystemSigma_t` are
conditionally independent given `calF_t` for `t ≥ i₀ + J`, without any standard Borel hypothesis. -/
theorem subsigmaCondIndep_calH_futureSystemSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    SubsigmaCondIndep (calF i₀ J B R P t) (calH B R P t)
      (futureSystemSigma i₀ J B R C t) μ := by
  rw [futureSystemSigma_eq_sup hAx (t := t) (by omega)]
  have hmF : calF i₀ J B R P t ≤ mΩ := calF_le hAx t
  have hmH : calH B R P t ≤ mΩ := calH_le hAx t
  have hmB : MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ≤ mΩ :=
    (measurable_iff_comap_le.mp (measurable_backlogAgg_add_one_calF hAx t)).trans hmF
  have hmFut : futureAggSigma J R C t ≤ mΩ := futureAggSigma_le hAx t
  refine SubsigmaCondIndep.sup_right hmF hmH hmB hmFut ?_ ?_
  · exact subsigmaCondIndep_of_le_right hmF hmH
      (measurable_iff_comap_le.mp (measurable_backlogAgg_add_one_calF hAx t))
  · have hsup :
        MeasurableSpace.comap (backlogAgg i₀ B (t + 1)) inferInstance ⊔ calF i₀ J B R P t =
          calF i₀ J B R P t :=
      sup_eq_right.mpr (measurable_iff_comap_le.mp (measurable_backlogAgg_add_one_calF hAx t))
    rw [hsup]
    exact subsigmaCondIndep_of_indep_of_le hmH hmFut (calF_le_calH i₀ J B R P t)
      (hStat.indep_calH_futureAgg t ht)

/-- Standard-Borel specialization of `subsigmaCondIndep_calH_futureSystemSigma` to Mathlib's
`ProbabilityTheory.CondIndep`. -/
theorem condIndep_calH_futureSystemSigma {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    CondIndep (calF i₀ J B R P t) (calH B R P t)
      (futureSystemSigma i₀ J B R C t) (calF_le hAx t) μ :=
  (subsigmaCondIndep_iff_condIndep (calF_le hAx t) (calH_le hAx t)
    (futureSystemSigma_le hAx t)).mp (subsigmaCondIndep_calH_futureSystemSigma hAx hStat ht)

/-- Conditional expectation factorization for `calH_t`-measurable `X` and `futureSystemSigma_t`-
measurable `Y` given any intermediate $\sigma$-algebra `m` with `calF_t ≤ m ≤ calH_t`. -/
theorem condExp_mul_futureSystemSigma_eq_of_calF_le_le_calH {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t)
    (hmF : calF i₀ J B R P t ≤ m) (hmH : m ≤ calH B R P t)
    {X Y : Ω → ℝ} (hXm : Measurable[calH B R P t] X)
    (hYm : Measurable[futureSystemSigma i₀ J B R C t] Y)
    (hXint : Integrable X μ) (hYint : Integrable Y μ)
    (hXYint : Integrable (X * Y) μ) (hXceYint : Integrable (X * μ[Y | m]) μ) :
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] := by
  have hmH_le : calH B R P t ≤ mΩ := calH_le hAx t
  have htower : μ[X * Y | m] =ᵐ[μ] μ[μ[X * Y | calH B R P t] | m] :=
    (condExp_condExp_of_le hmH hmH_le).symm
  have hpull_H : μ[X * Y | calH B R P t] =ᵐ[μ] X * μ[Y | calH B R P t] :=
    condExp_mul_of_stronglyMeasurable_left hXm.stronglyMeasurable hXYint hYint
  have hfut_le : futureSystemSigma i₀ J B R C t ≤ m ⊔ futureAggSigma J R C t := by
    rw [futureSystemSigma_eq_sup hAx (t := t) (by omega)]
    exact sup_le
      ((measurable_iff_comap_le.mp (measurable_backlogAgg_add_one_calF hAx t)).trans
        (hmF.trans le_sup_left))
      le_sup_right
  have hdrop : μ[Y | calH B R P t] =ᵐ[μ] μ[Y | m] :=
    (hStat.indep_calH_futureAgg t ht).condExp_eq_of_le_of_stronglyMeasurable_sup
      hmH hmH_le (futureAggSigma_le hAx t) (hYm.stronglyMeasurable.mono hfut_le) hYint
  have hmid : μ[μ[X * Y | calH B R P t] | m] =ᵐ[μ] μ[X * μ[Y | m] | m] :=
    condExp_congr_ae (hpull_H.trans (Filter.EventuallyEq.mul .rfl hdrop))
  have hpull_m : μ[X * μ[Y | m] | m] =ᵐ[μ] μ[X | m] * μ[Y | m] :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hXceYint hXint
  exact htower.trans (hmid.trans hpull_m)

/-- Conditional expectation factorization for `calH_t`-measurable `X` and `futureSystemSigma_t`-
measurable `Y` given `calF_t` for `t ≥ i₀ + J`. -/
theorem condExp_mul_futureSystemSigma_calF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) {X Y : Ω → ℝ}
    (hXm : Measurable[calH B R P t] X)
    (hYm : Measurable[futureSystemSigma i₀ J B R C t] Y)
    (hXint : Integrable X μ) (hYint : Integrable Y μ)
    (hXYint : Integrable (X * Y) μ)
    (hXceYint : Integrable (X * μ[Y | calF i₀ J B R P t]) μ) :
    μ[X * Y | calF i₀ J B R P t] =ᵐ[μ] μ[X | calF i₀ J B R P t] * μ[Y | calF i₀ J B R P t] :=
  condExp_mul_futureSystemSigma_eq_of_calF_le_le_calH hAx hStat ht le_rfl
    (calF_le_calH i₀ J B R P t) hXm hYm hXint hYint hXYint hXceYint

/-- Product of an integrable function with a measurable `[0, 1]`-valued function is integrable. -/
theorem integrable_mul_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXint : Integrable X μ) (hYm : Measurable Y)
    (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) : Integrable (X * Y) μ := by
  refine hXint.norm.mono' (hXint.aestronglyMeasurable.mul hYm.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hYb ω).1, ← Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (hYb ω).2

/-- Any measurable `[0, 1]`-valued function on a finite measure space is integrable. -/
theorem integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hYm : Measurable Y)
    (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) : Integrable Y μ :=
  (integrable_const (1 : ℝ)).mono' hYm.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hYb ω).1]; exact (hYb ω).2

private lemma ae_mem_Icc_condExp {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, μ[Y | m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hYint : Integrable Y μ := integrable_of_mem_Icc hYm hYb
  have h0 : 0 ≤ᵐ[μ] μ[Y | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ (hYb ω).1)
  have hle : μ[Y | m] ≤ᵐ[μ] (1 : Ω → ℝ) := by
    have h1 : μ[Y | m] ≤ᵐ[μ] μ[(1 : Ω → ℝ) | m] :=
      condExp_mono hYint (integrable_const (1 : ℝ))
        (Filter.Eventually.of_forall fun ω ↦ (hYb ω).2)
    have hconst : μ[(1 : Ω → ℝ) | m] = 1 :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_const (integrable_const (1 : ℝ))
    rwa [hconst] at h1
  filter_upwards [h0, hle] with ω hω0 hω1
  exact ⟨hω0, hω1⟩

/-- Product of an integrable function with the conditional expectation of a measurable
`[0, 1]`-valued function is integrable on a probability space. -/
theorem integrable_mul_condExp_of_mem_Icc {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (hXint : Integrable X μ) (hYm : Measurable Y)
    (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) : Integrable (X * μ[Y | m]) μ := by
  refine hXint.norm.mono'
    (hXint.aestronglyMeasurable.mul (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) ?_
  filter_upwards [ae_mem_Icc_condExp hm hYm hYb] with ω hω
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hω.1, ← Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) hω.2

/-- A finite product of `backlogRetention` factors strictly after `t` is
`futureSystemSigma_t`-measurable. -/
theorem measurable_prod_backlogRetention_futureSystemSigma {Ω : Type*} (i₀ : ℤ) (J : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) {t a : ℤ} (S : Finset ℕ)
    (hS : ∀ l ∈ S, t < a + (l : ℤ)) :
    Measurable[futureSystemSigma i₀ J B R C t]
      (fun ω ↦ ∏ l ∈ S, backlogRetention i₀ B C (a + (l : ℤ)) ω) :=
  Finset.measurable_prod S fun l hl ↦
    measurable_backlogRetention_futureSystemSigma i₀ J B R C (hS l hl)

/-- Any finite product of `backlogRetention` factors at periods `a + l ≥ i₀` lies in `[0, 1]`. -/
theorem prod_backlogRetention_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    {a : ℤ} (S : Finset ℕ) (ha : ∀ l ∈ S, i₀ ≤ a + (l : ℤ)) (ω : Ω) :
    (∏ l ∈ S, backlogRetention i₀ B C (a + (l : ℤ)) ω) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun l hl ↦ backlogRetention_nonneg hAx (ha l hl) ω,
    Finset.prod_le_one₀ (fun l hl ↦ backlogRetention_nonneg hAx (ha l hl) ω)
      (fun l hl ↦ backlogRetention_le_one hAx (ha l hl) ω)⟩

/-- Conditional expectation factorization for `calH_t`-measurable integrable `X` and
`futureSystemSigma_t`-measurable `[0, 1]`-valued `Y` given `calF_t ≤ m ≤ calH_t`. -/
theorem condExp_mul_futureSystemSigma_of_bdd {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t)
    (hmF : calF i₀ J B R P t ≤ m) (hmH : m ≤ calH B R P t)
    {X Y : Ω → ℝ} (hXm : Measurable[calH B R P t] X)
    (hYm : Measurable[futureSystemSigma i₀ J B R C t] Y)
    (hXint : Integrable X μ) (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] := by
  have hm : m ≤ mΩ := hmH.trans (calH_le hAx t)
  have hYa : Measurable Y := hYm.mono (futureSystemSigma_le hAx t) le_rfl
  exact condExp_mul_futureSystemSigma_eq_of_calF_le_le_calH hAx hStat ht hmF hmH hXm hYm hXint
    (integrable_of_mem_Icc hYa hYb) (integrable_mul_of_mem_Icc hXint hYa hYb)
    (integrable_mul_condExp_of_mem_Icc hm hXint hYa hYb)

end ConditionalIndependence

section UnconditionalExpectations

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}

private lemma integral_B_succ_mul_future_eq [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i : ℤ} (hi : i₀ + (J : ℤ) ≤ i) (j : ℕ) {Y : Ω → ℝ}
    (hYm : Measurable[futureSystemSigma i₀ J B R C (i + (j : ℤ))] Y)
    (hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, B i (j + 1) ω * Y ω ∂μ =
      ∫ ω, B i j ω * (backlogRetention i₀ B C (i + (j : ℤ)) ω * Y ω) ∂μ +
        if j ≤ J then
          (μ_dev j / totalExpectedReported J μ_dev) *
            ∫ ω, unprocessedReported i₀ J B R C (i + (j : ℤ)) ω * Y ω ∂μ
        else 0 := by
  let t : ℤ := i + (j : ℤ)
  have hti₀ : i₀ ≤ t := by omega
  have ht : i₀ + (J : ℤ) ≤ t := by omega
  have hi₀i : i₀ ≤ i := by omega
  have hBm1 : Measurable[calH B R P t] (B i (j + 1)) := measurable_B_succ_calH hAx i j
  have hBint1 : Integrable (B i (j + 1)) μ := hStat.integrable_B hAx i (j + 1)
  have hYa : Measurable Y := hYm.mono (futureSystemSigma_le hAx t) le_rfl
  have hYint : Integrable Y μ := integrable_of_mem_Icc hYa hYb
  have hsplit : μ[B i (j + 1) * Y | calF i₀ J B R P t] =ᵐ[μ]
      μ[B i (j + 1) | calF i₀ J B R P t] * μ[Y | calF i₀ J B R P t] :=
    condExp_mul_futureSystemSigma_of_bdd hAx hStat ht le_rfl (calF_le_calH i₀ J B R P t)
      hBm1 hYm hBint1 hYb
  have hGmeas : Measurable[calF i₀ J B R P t] (backlogRetention i₀ B C t) :=
    measurable_backlogRetention_calF hAx hti₀
  have hGb : ∀ ω, backlogRetention i₀ B C t ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨backlogRetention_nonneg hAx hti₀ ω, backlogRetention_le_one hAx hti₀ ω⟩
  have hUmeas : Measurable[calF i₀ J B R P t] (reportedUnprocProb i₀ J B R C t) :=
    measurable_reportedUnprocProb_calF hAx hti₀
  have hUb : ∀ ω, reportedUnprocProb i₀ J B R C t ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨reportedUnprocProb_nonneg hAx t ω, reportedUnprocProb_le_one hAx t ω⟩
  have hFmeas : Measurable[calF i₀ J B R P t] (unprocessedReported i₀ J B R C t) :=
    measurable_unprocessedReported_calF hAx hti₀
  have hFint : Integrable (unprocessedReported i₀ J B R C t) μ :=
    integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all
      hti₀
  have hBint0 : Integrable (B i j) μ := hStat.integrable_B hAx i j
  have hRint0 : Integrable (R i j) μ := hStat.integrable_R hAx i j
  have hPint0 : Integrable (P i j) μ := hStat.integrable_P hAx i j
  have hnat : (t - i).toNat = j := by simp [t]
  have hce1 : μ[B i (j + 1) | calF i₀ J B R P t] =ᵐ[μ]
      μ[μ[B i (j + 1) | calF i₀ J B R P t ⊔ calG B R t] | calF i₀ J B R P t] :=
    (condExp_condExp_of_le le_sup_left (sup_le (calF_le hAx t) (calG_le hAx t))).symm
  have hstep := condExp_backlog_succ_eq hAx hProc hi₀i (by omega : i ≤ t)
    (hnat ▸ hBint0) (hnat ▸ hRint0) (hnat ▸ hPint0)
  simp only [hnat] at hstep
  have hBGint : Integrable (B i j * backlogRetention i₀ B C t) μ :=
    integrable_mul_of_mem_Icc hBint0 (hGmeas.mono (calF_le hAx t) le_rfl) hGb
  have hRUint : Integrable (R i j * reportedUnprocProb i₀ J B R C t) μ :=
    integrable_mul_of_mem_Icc hRint0 (hUmeas.mono (calF_le hAx t) le_rfl) hUb
  have hce2 : μ[B i (j + 1) | calF i₀ J B R P t] =ᵐ[μ]
      μ[B i j * backlogRetention i₀ B C t | calF i₀ J B R P t] +
        μ[R i j * reportedUnprocProb i₀ J B R C t | calF i₀ J B R P t] :=
    hce1.trans ((condExp_congr_ae hstep).trans
      (condExp_add hBGint hRUint (calF i₀ J B R P t)))
  have hBGpull : μ[B i j * backlogRetention i₀ B C t | calF i₀ J B R P t] =ᵐ[μ]
      μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t :=
    condExp_mul_of_stronglyMeasurable_right hGmeas.stronglyMeasurable hBGint hBint0
  have hRUpull : μ[R i j * reportedUnprocProb i₀ J B R C t | calF i₀ J B R P t] =ᵐ[μ]
      μ[R i j | calF i₀ J B R P t] * reportedUnprocProb i₀ J B R C t :=
    condExp_mul_of_stronglyMeasurable_right hUmeas.stronglyMeasurable hRUint hRint0
  have hBG_H : Measurable[calH B R P t] (B i j * backlogRetention i₀ B C t) :=
    (measurable_B_calH B R P (by omega : i + (j : ℤ) ≤ t)).mul
      (hGmeas.mono (calF_le_calH i₀ J B R P t) le_rfl)
  have hsplit_BG := condExp_mul_futureSystemSigma_of_bdd hAx hStat ht le_rfl
    (calF_le_calH i₀ J B R P t) hBG_H hYm hBGint hYb
  have hBG_eq : μ[(B i j * backlogRetention i₀ B C t) * Y | calF i₀ J B R P t] =ᵐ[μ]
      (μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t) *
        μ[Y | calF i₀ J B R P t] :=
    hsplit_BG.trans (Filter.EventuallyEq.mul hBGpull .rfl)
  have hFY_pull : μ[unprocessedReported i₀ J B R C t * Y | calF i₀ J B R P t] =ᵐ[μ]
      unprocessedReported i₀ J B R C t * μ[Y | calF i₀ J B R P t] :=
    condExp_mul_of_stronglyMeasurable_left hFmeas.stronglyMeasurable
      (integrable_mul_of_mem_Icc hFint hYa hYb) hYint
  have hI1 : ∫ ω, (B i j ω * backlogRetention i₀ B C t ω) * Y ω ∂μ =
      ∫ ω, (μ[B i j | calF i₀ J B R P t] ω * backlogRetention i₀ B C t ω) *
        μ[Y | calF i₀ J B R P t] ω ∂μ :=
    calc ∫ ω, (B i j ω * backlogRetention i₀ B C t ω) * Y ω ∂μ
        = ∫ ω, ((B i j * backlogRetention i₀ B C t) * Y) ω ∂μ := rfl
      _ = ∫ ω, μ[(B i j * backlogRetention i₀ B C t) * Y | calF i₀ J B R P t] ω ∂μ :=
          (integral_condExp (calF_le hAx t)).symm
      _ = ∫ ω, (μ[B i j | calF i₀ J B R P t] ω * backlogRetention i₀ B C t ω) *
            μ[Y | calF i₀ J B R P t] ω ∂μ := integral_congr_ae hBG_eq
  have hI2 : ∫ ω, unprocessedReported i₀ J B R C t ω * Y ω ∂μ =
      ∫ ω, unprocessedReported i₀ J B R C t ω * μ[Y | calF i₀ J B R P t] ω ∂μ :=
    calc ∫ ω, unprocessedReported i₀ J B R C t ω * Y ω ∂μ
        = ∫ ω, (unprocessedReported i₀ J B R C t * Y) ω ∂μ := rfl
      _ = ∫ ω, μ[unprocessedReported i₀ J B R C t * Y | calF i₀ J B R P t] ω ∂μ :=
          (integral_condExp (calF_le hAx t)).symm
      _ = ∫ ω, unprocessedReported i₀ J B R C t ω * μ[Y | calF i₀ J B R P t] ω ∂μ :=
          integral_congr_ae hFY_pull
  have hLHS : ∫ ω, B i (j + 1) ω * Y ω ∂μ =
      ∫ ω, ((μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t +
        μ[R i j | calF i₀ J B R P t] * reportedUnprocProb i₀ J B R C t) *
          μ[Y | calF i₀ J B R P t]) ω ∂μ :=
    calc ∫ ω, B i (j + 1) ω * Y ω ∂μ
        = ∫ ω, (B i (j + 1) * Y) ω ∂μ := rfl
      _ = ∫ ω, μ[B i (j + 1) * Y | calF i₀ J B R P t] ω ∂μ :=
          (integral_condExp (calF_le hAx t)).symm
      _ = _ := integral_congr_ae
          (hsplit.trans (Filter.EventuallyEq.mul (hce2.trans (hBGpull.add hRUpull)) .rfl))
  rw [hLHS]
  have hintA : Integrable
      ((μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t) *
        μ[Y | calF i₀ J B R P t]) μ := by
    have h1 : Integrable (μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t) μ :=
      integrable_mul_of_mem_Icc integrable_condExp (hGmeas.mono (calF_le hAx t) le_rfl) hGb
    exact integrable_mul_condExp_of_mem_Icc (calF_le hAx t) h1 hYa hYb
  have hintB : Integrable
      ((μ[R i j | calF i₀ J B R P t] * reportedUnprocProb i₀ J B R C t) *
        μ[Y | calF i₀ J B R P t]) μ := by
    have h1 : Integrable (μ[R i j | calF i₀ J B R P t] * reportedUnprocProb i₀ J B R C t) μ :=
      integrable_mul_of_mem_Icc integrable_condExp (hUmeas.mono (calF_le hAx t) le_rfl) hUb
    exact integrable_mul_condExp_of_mem_Icc (calF_le hAx t) h1 hYa hYb
  have hsum :
      ∫ ω, ((μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t +
        μ[R i j | calF i₀ J B R P t] * reportedUnprocProb i₀ J B R C t) *
          μ[Y | calF i₀ J B R P t]) ω ∂μ =
        ∫ ω, ((μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t) *
          μ[Y | calF i₀ J B R P t]) ω ∂μ +
        ∫ ω, ((μ[R i j | calF i₀ J B R P t] * reportedUnprocProb i₀ J B R C t) *
          μ[Y | calF i₀ J B R P t]) ω ∂μ := by
    simp_rw [Pi.mul_apply, Pi.add_apply, add_mul]
    exact integral_add hintA hintB
  rw [hsum]
  have hterm1 :
      ∫ ω, ((μ[B i j | calF i₀ J B R P t] * backlogRetention i₀ B C t) *
          μ[Y | calF i₀ J B R P t]) ω ∂μ =
        ∫ ω, B i j ω * (backlogRetention i₀ B C t ω * Y ω) ∂μ := by
    simp only [Pi.mul_apply]
    rw [← hI1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [hterm1]
  congr 1
  by_cases hj : j ≤ J
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hI2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hStat.condExp_reported_calF i hi₀i j hj ht] with ω hω
    simp only [Pi.mul_apply, t] at hω ⊢
    rw [hω, unprocessedReported_apply]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hR0 : R i j = 0 := funext fun ω ↦ hAx.reported_zero_gt_J i j (by omega) ω
    have hce0 : μ[R i j | calF i₀ J B R P t] = 0 := by rw [hR0]; exact condExp_zero
    simp [hce0]

/-- Stronger inductive form of Theorem 5.3 with a future product tail of `backlogRetention`
factors over `Finset.Ico j m`. -/
theorem integral_B_mul_prod_retention_eq [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i : ℤ} (hi : i₀ + (J : ℤ) ≤ i) (j m : ℕ) (hjm : j ≤ m) :
    ∫ ω, B i j ω * (∏ l ∈ Finset.Ico j m, backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ =
      ∑ k ∈ Finset.Icc 1 (min j (J + 1)),
        (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
            (∏ l ∈ Finset.Ico k m, backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ := by
  induction j with
  | zero =>
    have hB0 : (fun ω ↦ B i 0 ω) = 0 := funext (hAx.backlog_zero i)
    simp [hB0]
  | succ j ih =>
    let Y : Ω → ℝ := fun ω ↦
      ∏ l ∈ Finset.Ico (j + 1) m, backlogRetention i₀ B C (i + (l : ℤ)) ω
    have hYm : Measurable[futureSystemSigma i₀ J B R C (i + (j : ℤ))] Y :=
      measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Ico (j + 1) m)
        fun l hl ↦ by rw [Finset.mem_Ico] at hl; omega
    have hYb : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1 :=
      prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
    have hstep := integral_B_succ_mul_future_eq hAx hProc hStat hi j hYm hYb
    have hprod_eq : ∀ ω,
        backlogRetention i₀ B C (i + (j : ℤ)) ω * Y ω =
          ∏ l ∈ Finset.Ico j m, backlogRetention i₀ B C (i + (l : ℤ)) ω := fun ω ↦ by
      dsimp only [Y]
      symm
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
      omega
    simp_rw [hprod_eq] at hstep
    rw [hstep, ih (by omega)]
    by_cases hj : j ≤ J
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      have hmin1 : min (j + 1) (J + 1) = j + 1 := by omega
      have hmin0 : min j (J + 1) = j := by omega
      rw [hmin1, hmin0, show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hidx : i + ((j + 1 : ℕ) : ℤ) - 1 = i + (j : ℤ) := by omega
      simp only [Nat.add_sub_cancel, hidx]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero]
      have hmin : min (j + 1) (J + 1) = min j (J + 1) := by omega
      rw [hmin]

/-- **Theorem 5.3 (`thm:uncond_backlog_exp`)**: unconditional expected cell backlog `𝔼[B_{i,j}]`
for all `j ≥ 0` and `i ≥ i₀ + J`. -/
theorem thm_uncond_backlog_exp [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i : ℤ} (hi : i₀ + (J : ℤ) ≤ i) (j : ℕ) :
    ∫ ω, B i j ω ∂μ =
      ∑ k ∈ Finset.Icc 1 (min j (J + 1)),
        (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
            (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ := by
  simpa using integral_B_mul_prod_retention_eq hAx hProc hStat hi j j le_rfl

/-- **Corollary 5.4 (`expected processing corollary`)**: unconditional expected processed cell
claims `𝔼[P_{i,j}]` for all `j ≥ 0` and `i ≥ i₀ + J`. -/
theorem cor_uncond_processed_exp [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i : ℤ} (hi : i₀ + (J : ℤ) ≤ i) (j : ℕ) :
    ∫ ω, P i j ω ∂μ =
      (∑ k ∈ Finset.Icc 1 (min j (J + 1)),
        (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
            (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) *
            (1 - backlogRetention i₀ B C (i + (j : ℤ)) ω) ∂μ) +
        (if j ≤ J then
          (μ_dev j / totalExpectedReported J μ_dev) *
            (totalExpectedReported J μ_dev -
              ∫ ω, unprocessedReported i₀ J B R C (i + (j : ℤ)) ω ∂μ)
        else 0) := by
  have hi₀ : i₀ ≤ i := by omega
  have hPeq : ∀ ω, P i j ω = (B i j + R i j) ω - B i (j + 1) ω := fun ω ↦ by
    simp only [Pi.add_apply]
    linarith [hAx.backlog_dynamics i hi₀ j ω]
  simp_rw [hPeq]
  rw [integral_sub ((hStat.integrable_B hAx i j).add (hStat.integrable_R hAx i j))
    (hStat.integrable_B hAx i (j + 1))]
  simp only [Pi.add_apply]
  rw [integral_add (hStat.integrable_B hAx i j) (hStat.integrable_R hAx i j),
    thm_uncond_backlog_exp hAx hProc hStat hi j,
    thm_uncond_backlog_exp hAx hProc hStat hi (j + 1),
    hStat.integral_R_eq hAx hi₀ (by omega)]
  have hterm : ∀ k ∈ Finset.Icc 1 (min j (J + 1)),
      ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
        (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ -
      ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
        (∏ l ∈ Finset.Ico k (j + 1), backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ =
      ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
        (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) *
        (1 - backlogRetention i₀ B C (i + (j : ℤ)) ω) ∂μ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hFint : Integrable (unprocessedReported i₀ J B R C (i + (k : ℤ) - 1)) μ :=
      integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all
        (by omega)
    have hP1m : Measurable (fun ω ↦
        ∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) :=
      (measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Ico k j) (t := i - 1)
        fun l hl ↦ by rw [Finset.mem_Ico] at hl; omega).mono
        (futureSystemSigma_le hAx (i - 1)) le_rfl
    have hP1b : ∀ ω, (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) ∈
        Set.Icc (0 : ℝ) 1 := prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
    have hP2m : Measurable (fun ω ↦
        ∏ l ∈ Finset.Ico k (j + 1), backlogRetention i₀ B C (i + (l : ℤ)) ω) :=
      (measurable_prod_backlogRetention_futureSystemSigma i₀ J B R C (Finset.Ico k (j + 1))
        (t := i - 1) fun l hl ↦ by rw [Finset.mem_Ico] at hl; omega).mono
        (futureSystemSigma_le hAx (i - 1)) le_rfl
    have hP2b : ∀ ω, (∏ l ∈ Finset.Ico k (j + 1), backlogRetention i₀ B C (i + (l : ℤ)) ω) ∈
        Set.Icc (0 : ℝ) 1 := prod_backlogRetention_mem_Icc hAx _ fun l _ ↦ by omega
    have hIsub := integral_sub (integrable_mul_of_mem_Icc hFint hP1m hP1b)
      (integrable_mul_of_mem_Icc hFint hP2m hP2b)
    simp only [Pi.mul_apply] at hIsub
    rw [← hIsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hprod : ∏ l ∈ Finset.Ico k (j + 1), backlogRetention i₀ B C (i + (l : ℤ)) ω =
        (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) *
          backlogRetention i₀ B C (i + (j : ℤ)) ω := by
      rw [Finset.prod_Ico_succ_top (by omega : k ≤ j)]
    rw [hprod]
    ring
  by_cases hj : j ≤ J
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have hmin1 : min (j + 1) (J + 1) = j + 1 := by omega
    have hmin0 : min j (J + 1) = j := by omega
    rw [hmin1, hmin0, show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hidx : i + ((j + 1 : ℕ) : ℤ) - 1 = i + (j : ℤ) := by omega
    simp only [Nat.add_sub_cancel, hidx, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hmu : totalExpectedReported J μ_dev ≠ 0 := ne_of_gt hStat.totalExpectedReported_pos
    have hsum_sub :
        (∑ k ∈ Finset.Icc 1 j, (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
            (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ) -
        (∑ k ∈ Finset.Icc 1 j, (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
            (∏ l ∈ Finset.Ico k (j + 1), backlogRetention i₀ B C (i + (l : ℤ)) ω) ∂μ) =
        ∑ k ∈ Finset.Icc 1 j, (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (k : ℤ) - 1) ω *
            (∏ l ∈ Finset.Ico k j, backlogRetention i₀ B C (i + (l : ℤ)) ω) *
            (1 - backlogRetention i₀ B C (i + (j : ℤ)) ω) ∂μ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_sub, hterm k (by simpa [hmin0] using hk)]
    linarith [show (μ_dev j / totalExpectedReported J μ_dev) *
        (totalExpectedReported J μ_dev -
          ∫ ω, unprocessedReported i₀ J B R C (i + (j : ℤ)) ω ∂μ) =
        μ_dev j - (μ_dev j / totalExpectedReported J μ_dev) *
          ∫ ω, unprocessedReported i₀ J B R C (i + (j : ℤ)) ω ∂μ by field_simp [hmu]]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero, hStat.mu_dev_zero_gt_J j (by omega),
      add_zero]
    have hmin : min (j + 1) (J + 1) = min j (J + 1) := by omega
    rw [hmin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_sub, hterm k hk]

end UnconditionalExpectations

section CalGEquivAndOneStep

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {i₀ : ℤ} {J : ℕ}
  {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}

/-- Conditioning any `(calE_τ ⊔ presentCapFutureAggSigma_τ)`-measurable integrable observable on
`calG_τ` coincides almost surely with conditioning on `calE_τ`. -/
theorem condExp_calG_eq_calE_of_measurable_sup [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) {Y : Ω → ℝ}
    (hYm : Measurable[calE i₀ J B R τ ⊔ presentCapFutureAggSigma J R C τ] Y)
    (hYint : Integrable Y μ) :
    μ[Y | calG B R τ] =ᵐ[μ] μ[Y | calE i₀ J B R τ] :=
  (hStat.indep_calG_presentCapFutureAgg τ hτ).condExp_eq_of_le_of_stronglyMeasurable_sup
    (calE_le_calG i₀ J B R τ) (calG_le hAx τ) (presentCapFutureAggSigma_le hAx τ)
    hYm.stronglyMeasurable hYint

/-- Equivalence of conditioning `unprocessedReported τ` on `calG_τ` versus `calE_τ`. -/
theorem condExp_calG_eq_calE_unprocessedReported [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) :
    μ[unprocessedReported i₀ J B R C τ | calG B R τ] =ᵐ[μ]
      μ[unprocessedReported i₀ J B R C τ | calE i₀ J B R τ] :=
  condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ
    (measurable_unprocessedReported_calE_sup_presentCap i₀ J B R C τ)
    (integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all
      (by omega))

/-- Equivalence of conditioning `backlogRetention τ` on `calG_τ` versus `calE_τ`. -/
theorem condExp_calG_eq_calE_backlogRetention [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) :
    μ[backlogRetention i₀ B C τ | calG B R τ] =ᵐ[μ]
      μ[backlogRetention i₀ B C τ | calE i₀ J B R τ] :=
  condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ
    (measurable_backlogRetention_calE_sup_presentCap i₀ J B R C τ)
    (integrable_backlogRetention hAx (by omega))

/-- Equivalence of conditioning any integrable `futureSystemSigma_τ`-measurable observable on
`calG_τ` versus `calE_τ`. -/
theorem condExp_calG_eq_calE_futureSystemSigma [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) {Y : Ω → ℝ}
    (hYm : Measurable[futureSystemSigma i₀ J B R C τ] Y) (hYint : Integrable Y μ) :
    μ[Y | calG B R τ] =ᵐ[μ] μ[Y | calE i₀ J B R τ] :=
  condExp_calG_eq_calE_of_measurable_sup hAx hStat hτ
    (hYm.mono (futureSystemSigma_le_calE_sup_presentCap hAx (by omega)) le_rfl) hYint

/-- Unconditional `k = 0` specialization of Theorem 5.6: requires no constant capacity and no
past-cell proportionality condition beyond `IsStationaryClaimsRunoff`. -/
theorem thm_cond_backlog_exp_zero [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ) (hiτ : i ≤ τ) :
    μ[B i ((τ - i).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
          μ[unprocessedReported i₀ J B R C τ | calE i₀ J B R τ] ω
       else 0) +
        B i (τ - i).toNat ω * μ[backlogRetention i₀ B C τ | calE i₀ J B R τ] ω := by
  have hti₀ : i₀ ≤ τ := by omega
  have hmG : calG B R τ ≤ mΩ := calG_le hAx τ
  have hmFG : calF i₀ J B R P τ ⊔ calG B R τ ≤ mΩ := sup_le (calF_le hAx τ) hmG
  have hBint : Integrable (B i (τ - i).toNat) μ := hStat.integrable_B hAx i (τ - i).toNat
  have hRint : Integrable (R i (τ - i).toNat) μ := hStat.integrable_R hAx i (τ - i).toNat
  have hPint : Integrable (P i (τ - i).toNat) μ := hStat.integrable_P hAx i (τ - i).toNat
  have hGmeas : Measurable (backlogRetention i₀ B C τ) := measurable_backlogRetention hAx hti₀
  have hGb : ∀ ω, backlogRetention i₀ B C τ ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨backlogRetention_nonneg hAx hti₀ ω, backlogRetention_le_one hAx hti₀ ω⟩
  have hGint : Integrable (backlogRetention i₀ B C τ) μ := integrable_backlogRetention hAx hti₀
  have hFmeas : Measurable (unprocessedReported i₀ J B R C τ) :=
    measurable_unprocessedReported hAx hti₀
  have hFint : Integrable (unprocessedReported i₀ J B R C τ) μ :=
    integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all hti₀
  have htower : μ[B i ((τ - i).toNat + 1) | calG B R τ] =ᵐ[μ]
      μ[μ[B i ((τ - i).toNat + 1) | calF i₀ J B R P τ ⊔ calG B R τ] | calG B R τ] :=
    (condExp_condExp_of_le le_sup_right hmFG).symm
  have hstep : μ[B i ((τ - i).toNat + 1) | calF i₀ J B R P τ ⊔ calG B R τ] =ᵐ[μ] fun ω ↦
      (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω +
        B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω := by
    filter_upwards [condExp_backlog_succ_eq_unprocessed hAx hProc hi hiτ hBint hRint hPint] with
      ω hω
    rw [hω, add_comm]
  have hBG_int : Integrable (B i (τ - i).toNat * backlogRetention i₀ B C τ) μ :=
    integrable_mul_of_mem_Icc hBint hGmeas hGb
  have hBmeasG : Measurable[calG B R τ] (B i (τ - i).toNat) :=
    measurable_B_calG B R (by omega : i + ((τ - i).toNat : ℤ) ≤ τ)
  have hBG_pull : μ[B i (τ - i).toNat * backlogRetention i₀ B C τ | calG B R τ] =ᵐ[μ]
      B i (τ - i).toNat * μ[backlogRetention i₀ B C τ | calG B R τ] :=
    condExp_mul_of_stronglyMeasurable_left hBmeasG.stronglyMeasurable hBG_int hGint
  have hRdiv_meas : Measurable[calG B R τ] (fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) :=
    (measurable_R_calG B R (by omega : i + ((τ - i).toNat : ℤ) ≤ τ)).div
      ((measurable_reportedAgg_calE i₀ J B R le_rfl).mono (calE_le_calG i₀ J B R τ) le_rfl)
  have hRdiv_int : Integrable (fun ω ↦
      (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω) μ := by
    refine hFint.mono' ((hRdiv_meas.mono hmG le_rfl).aestronglyMeasurable.mul
      hFmeas.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_mul, Real.norm_of_nonneg (unprocessedReported_nonneg hAx τ ω),
      Real.norm_of_nonneg (div_nonneg (hAx.nonneg_R i (τ - i).toNat ω)
        (reportedAgg_nonneg hAx τ ω))]
    by_cases hR0 : reportedAgg J R τ ω = 0
    · rw [hR0, div_zero, zero_mul]
      exact unprocessedReported_nonneg hAx τ ω
    · have hle : R i (τ - i).toNat ω ≤ reportedAgg J R τ ω := by
        by_cases hj : (τ - i).toNat ≤ J
        · have h' := R_le_reportedAgg hAx (i := i) hj ω
          rwa [show i + ((τ - i).toNat : ℤ) = τ by omega] at h'
        · rw [hAx.reported_zero_gt_J i (τ - i).toNat (by omega) ω]
          exact reportedAgg_nonneg hAx τ ω
      exact mul_le_of_le_one_left (unprocessedReported_nonneg hAx τ ω)
        (div_le_one_of_le₀ hle (reportedAgg_nonneg hAx τ ω))
  have hRF_pull : μ[fun ω ↦
      (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω |
        calG B R τ] =ᵐ[μ]
      (fun ω ↦ R i (τ - i).toNat ω / reportedAgg J R τ ω) *
        μ[unprocessedReported i₀ J B R C τ | calG B R τ] :=
    condExp_mul_of_stronglyMeasurable_left hRdiv_meas.stronglyMeasurable hRdiv_int hFint
  have hadd := condExp_add hRdiv_int hBG_int (calG B R τ)
  have hGeq := condExp_calG_eq_calE_backlogRetention hAx hStat hτ
  have hFeq := condExp_calG_eq_calE_unprocessedReported hAx hStat hτ
  have hcomb := htower.trans ((condExp_congr_ae hstep).trans hadd)
  filter_upwards [hcomb, hBG_pull, hRF_pull, hGeq, hFeq] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 h3
  rw [h1, h2, h3, h4, h5]
  by_cases hj : i ≤ τ ∧ τ ≤ i + (J : ℤ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hR0 : R i (τ - i).toNat ω = 0 := hAx.reported_zero_gt_J i (τ - i).toNat (by omega) ω
    simp [hR0]

/-- Remark 5.8 (`rem:constant_capacity`), part 1: when period-`τ` capacity is deterministic,
`F_τ` is `calE_τ`-measurable so `𝔼[F_τ | calE_τ] = F_τ` almost surely. -/
theorem rem_constant_capacity_unprocessedReported [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) {c : ℝ} (hC : ∀ ω, C τ ω = c) :
    μ[unprocessedReported i₀ J B R C τ | calE i₀ J B R τ] =ᵐ[μ]
      unprocessedReported i₀ J B R C τ :=
  Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (calE_le hAx τ)
    (measurable_unprocessedReported_calE_of_const i₀ J B R C hC).stronglyMeasurable
    (integrable_unprocessedReported_of_integrable_reportedAgg hAx hStat.integrable_reported_all
      (by omega))

/-- Remark 5.8 (`rem:constant_capacity`), part 2: when period-`τ` capacity is deterministic,
`G_τ` is `calE_τ`-measurable so `𝔼[G_τ | calE_τ] = G_τ` almost surely. -/
theorem rem_constant_capacity_backlogRetention [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    {τ : ℤ} (hτ : i₀ ≤ τ) {c : ℝ} (hC : ∀ ω, C τ ω = c) :
    μ[backlogRetention i₀ B C τ | calE i₀ J B R τ] =ᵐ[μ] backlogRetention i₀ B C τ :=
  Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (calE_le hAx τ)
    (measurable_backlogRetention_calE_of_const i₀ J B R C hC).stronglyMeasurable
    (integrable_backlogRetention hAx hτ)

/-- Remark 5.8 (`rem:constant_capacity`), part 3: when period-`τ` capacity is deterministic,
conditioning any integrable `futureSystemSigma_τ`-measurable observable on `calE_τ` reduces to
conditioning on `B_{τ+1}`. -/
theorem rem_constant_capacity_futureSystemSigma [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) {c : ℝ} (hC : ∀ ω, C τ ω = c)
    {Y : Ω → ℝ} (hYm : Measurable[futureSystemSigma i₀ J B R C τ] Y)
    (hYint : Integrable Y μ) :
    μ[Y | calE i₀ J B R τ] =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] := by
  have hmB : MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance ≤ calE i₀ J B R τ :=
    measurable_iff_comap_le.mp (measurable_backlogAgg_add_one_calE_of_const hAx (by omega) hC)
  have hmE : calE i₀ J B R τ ≤ mΩ := calE_le hAx τ
  have hInd : Indep (calE i₀ J B R τ) (futureAggSigma J R C τ) μ :=
    indep_of_indep_of_le_left (hStat.indep_calH_futureAgg τ hτ)
      ((calE_le_calG i₀ J B R τ).trans (calG_le_calH B R P τ))
  have hYsm : StronglyMeasurable[MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance ⊔
      futureAggSigma J R C τ] Y :=
    (hYm.mono (le_of_eq (futureSystemSigma_eq_sup hAx (t := τ) (by omega)))
      le_rfl).stronglyMeasurable
  exact hInd.condExp_eq_of_le_of_stronglyMeasurable_sup hmB hmE (futureAggSigma_le hAx τ)
    hYsm hYint

/-- Unconditional `k = 0` specialization of Corollary 5.9 under deterministic capacity `C_t = c`
(positivity `0 < c` holds automatically from `IsClaimsRunoff.capacity_pos`). -/
theorem cor_cond_backlog_exp_zero [IsProbabilityMeasure μ]
    (hAx : IsClaimsRunoff i₀ J B R P C) (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {c : ℝ} (hC : ∀ t ω, C t ω = c)
    {i τ : ℤ} (hi : i₀ ≤ i) (hτ : i₀ + (J : ℤ) ≤ τ) (hiτ : i ≤ τ) :
    μ[B i ((τ - i).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
      (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω
       else 0) +
        B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω := by
  filter_upwards [thm_cond_backlog_exp_zero hAx hProc hStat hi hτ hiτ,
    rem_constant_capacity_unprocessedReported hAx hStat hτ (hC τ),
    rem_constant_capacity_backlogRetention hAx (by omega) (hC τ)] with ω h0 hF hG
  rw [h0, hF, hG]

end CalGEquivAndOneStep

end Papers.arxiv_2409_09091
