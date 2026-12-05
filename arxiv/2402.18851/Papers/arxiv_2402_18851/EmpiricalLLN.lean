module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.StochasticEpiConvergence
public import Papers.arxiv_2402_18851.CausalPrescription
public import Papers.arxiv_2402_18851.ConsistencyLSC
public import Papers.arxiv_2402_18851.NetworkMIP
public import Papers.arxiv_2402_18851.UnitFeasibility
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Topology.Semicontinuity.BergeMaximum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nuisance Consistency, Local Infimum Measurability, and Pointwise LLN (Proposition 5)

This module formalizes Assumption 4, Borel measurability of
local open-ball MIP infima, Proposition 5, and counterexamples
for Appendix B.5 of Vrishabh Patil, Kara Hoppe, and Yonatan Mintz, *"Applications of 0-1 Neural
Networks in Prescription and Prediction"* (`arXiv:2402.18851v1`), under standard Lean axioms:

1. **Nuisance and score consistency (Assumption 4)**:
   `IsConsistentNuisanceSeq`, `IsConsistentUniformScoreSeq`, `IsConsistentScoreSeq` (sample-$L^1$
   score consistency in probability), uniform-to-sample implication
   (`IsConsistentUniformScoreSeq.isConsistentScoreSeq`), and Lipschitz derivation of doubly robust
   score consistency (`isConsistentScoreSeq_drScore`).
2. **Borel measurability of local infima**: proves `measurable_indicator_of_lowerSemicontinuousOn`
   for lower semicontinuous functions on measurable sets, `measurableOn_mipUnitLoss` for fixed
   `θ ∈ Θ₀`, and `measurableOn_localInf_mipUnitLoss` for open-ball infima over `Θ₀ ∩ B(θ, r)`
   by exhausting the open ball with countably many closed balls and invoking Berge's
   `lowerSemicontinuousOn_correspondenceInf` together with `Measurable.isGLB_of_mem`.
3. **Proposition 5 and Appendix B.5 counterexamples**: defines
   `localEmpInf` ($H_n^r(\theta)$) and `localPopInf` ($H^r(\theta)$), proves finite lower
   boundedness (`localPopInf_ge_neg`, `abs_localPopInf_le`), proves pointwise convergence in
   measure and lower approximation in probability (`prop_pointwise_lln`) by decomposing around
   the population-score empirical average (`ProbabilityTheory.strong_law_ae_real` plus
   `abs_mipUnitLoss_sub_le`), and commits counterexamples showing `|ψ| ≤ diam(𝒴)` (`line 837`)
   fails (`exists_drScore_abs_gt_diam`, `exists_shift_drScore_abs_gt_diam`) and that convergence
   in probability alone need not preserve expectations (`exists_tendstoInMeasure_integral_ne_zero`).

## Main declarations

- `Papers.arxiv_2402_18851.IsConsistentNuisanceSeq`,
  `Papers.arxiv_2402_18851.IsConsistentUniformScoreSeq`,
  `Papers.arxiv_2402_18851.IsConsistentScoreSeq`,
  `Papers.arxiv_2402_18851.isConsistentScoreSeq_drScore`
- `Papers.arxiv_2402_18851.measurable_indicator_of_lowerSemicontinuousOn`,
  `Papers.arxiv_2402_18851.measurableOn_mipUnitLoss`,
  `Papers.arxiv_2402_18851.measurableOn_localInf_mipUnitLoss`
- `Papers.arxiv_2402_18851.localEmpInf`, `Papers.arxiv_2402_18851.localPopInf`,
  `Papers.arxiv_2402_18851.localPopInf_ge_neg`, `Papers.arxiv_2402_18851.prop_pointwise_lln`,
  `Papers.arxiv_2402_18851.exists_drScore_abs_gt_diam`,
  `Papers.arxiv_2402_18851.exists_shift_drScore_abs_gt_diam`,
  `Papers.arxiv_2402_18851.exists_tendstoInMeasure_integral_ne_zero`,
  `Papers.arxiv_2402_18851.exists_pos_propensity_drScore_unbounded`,
  `Papers.arxiv_2402_18851.exists_unbounded_mu_eHat_unif_drScore_not_consistent`

## Source correspondence

- Section 3.3 (`lines 397–400`, Assumption 4):
  `IsConsistentNuisanceSeq`, `IsConsistentUniformScoreSeq`, `IsConsistentScoreSeq`,
  `isConsistentScoreSeq_drScore`.
- Section 3.3 (`lines 423–432`) and Appendix B.5 (`lines 821–838`):
  `localEmpInf`, `localPopInf`, `prop_pointwise_lln`.

## Formalization Notes

- Appendix B.5 (`lines 833–837`) in `arXiv:2402.18851v1`: (1) the claim
  $|\inf_{\theta' \in U_\varepsilon(\theta)} \varphi_n(\theta', z)| \le \mathrm{diam}(\mathcal{Y})$
  is false for the doubly robust score even when $\hat{\mu} = \mu$ and $\hat{e} = e$ are exact on
  $\mathcal{Y} = [0, 1]$ (`exists_drScore_abs_gt_diam`) or on $\mathcal{Y} = \{10\}$
  (`exists_shift_drScore_abs_gt_diam`), and is replaced by the uniform score bound $B_\psi$;
  (2) convergence in probability alone need not preserve expectations
  (`exists_tendstoInMeasure_integral_ne_zero`), so `prop_pointwise_lln` decomposes around the
  population-score empirical average (`strong_law_ae_real`) and sample-$L^1$ nuisance stability
  (`IsConsistentScoreSeq`);
  (3) pointwise positivity `0 < e t x` alone leaves `drScore` unbounded
  (`exists_pos_propensity_drScore_unbounded`), and unbounded outcome regression `μ` breaks
  uniform score convergence even under uniform propensity consistency
  (`exists_unbounded_mu_eHat_unif_drScore_not_consistent`), explaining why
  `isConsistentScoreSeq_drScore` and `thm_main_consistent_dr` strengthen Assumptions 2 and 4 to
  uniform positivity `δe ≤ |e t x|`, bounded regression `|μ t x| ≤ Bμ`, and uniform nuisance
  convergence `IsConsistentNuisanceSeq`.
-/

public section

namespace Papers.arxiv_2402_18851

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-! ### 1. Assumption 4: Consistency of Nuisance and Score Estimators -/

section NuisanceConsistency

/-- Uniform consistency in probability of nuisance regression estimators `μHat` and propensity
estimators `eHat` toward `(μ, e)` on covariate domain `𝒳₀`. -/
def IsConsistentNuisanceSeq {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒳₀ : Set 𝒳) (μHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ) (μ : 𝒯 → 𝒳 → ℝ)
    (eHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ) (e : 𝒯 → 𝒳 → ℝ) : Prop :=
  (∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n ↦ P {ω | ∃ x ∈ 𝒳₀, δ ≤ |μHat n ω t x - μ t x|}) atTop (𝓝 0)) ∧
  (∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n ↦ P {ω | ∃ x ∈ 𝒳₀, δ ≤ |eHat n ω t x - e t x|}) atTop (𝓝 0))

theorem isConsistentNuisanceSeq_def {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒳₀ : Set 𝒳) (μHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ) (μ : 𝒯 → 𝒳 → ℝ)
    (eHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ) (e : 𝒯 → 𝒳 → ℝ) :
    IsConsistentNuisanceSeq P 𝒳₀ μHat μ eHat e =
      ((∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ P {ω | ∃ x ∈ 𝒳₀, δ ≤ |μHat n ω t x - μ t x|}) atTop (𝓝 0)) ∧
      (∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ P {ω | ∃ x ∈ 𝒳₀, δ ≤ |eHat n ω t x - e t x|}) atTop (𝓝 0))) := by rfl

@[simp, grind =]
theorem isConsistentNuisanceSeq_iff {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒳₀ : Set 𝒳} {μHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ} {μ : 𝒯 → 𝒳 → ℝ}
    {eHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ} {e : 𝒯 → 𝒳 → ℝ} :
    IsConsistentNuisanceSeq P 𝒳₀ μHat μ eHat e ↔
      (∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ P {ω | ∃ x ∈ 𝒳₀, δ ≤ |μHat n ω t x - μ t x|}) atTop (𝓝 0)) ∧
      (∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ P {ω | ∃ x ∈ 𝒳₀, δ ≤ |eHat n ω t x - e t x|}) atTop (𝓝 0)) := Iff.rfl

/-- Uniform consistency in probability of empirical counterfactual scores `ψHat n ω z t` toward
the population score `ψ z t` on observation domain `Z₀`. -/
def IsConsistentUniformScoreSeq {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z₀ : Set (𝒳 × 𝒯 × ℝ)) (ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ)
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) : Prop :=
  ∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n ↦ P {ω | ∃ z ∈ Z₀, δ ≤ |ψHat n ω z t - ψ z t|}) atTop (𝓝 0)

theorem isConsistentUniformScoreSeq_def {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z₀ : Set (𝒳 × 𝒯 × ℝ)) (ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ)
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) :
    IsConsistentUniformScoreSeq P Z₀ ψHat ψ =
      (∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ P {ω | ∃ z ∈ Z₀, δ ≤ |ψHat n ω z t - ψ z t|}) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isConsistentUniformScoreSeq_iff {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₀ : Set (𝒳 × 𝒯 × ℝ)} {ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ}
    {ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ} :
    IsConsistentUniformScoreSeq P Z₀ ψHat ψ ↔
      ∀ t : 𝒯, ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n ↦ P {ω | ∃ z ∈ Z₀, δ ≤ |ψHat n ω z t - ψ z t|}) atTop (𝓝 0) := Iff.rfl

/-- Sample-$L^1$ score consistency in probability (Assumption 4): along sample observations `Z`,
$\frac{1}{n} \sum_{i=0}^{n-1} \sum_{t \in \mathcal{T}} |\hat{\psi}_n(\omega, Z_i(\omega), t) -
\psi(Z_i(\omega), t)| \overset{p}{\to} 0$. -/
def IsConsistentScoreSeq {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [Fintype 𝒯] (P : Measure Ω)
    (Z : ℕ → Ω → 𝒳 × 𝒯 × ℝ) (ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ)
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ ↦
      P {ω | δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ t : 𝒯,
        |ψHat n ω (Z i ω) t - ψ (Z i ω) t|}) atTop (𝓝 0)

theorem isConsistentScoreSeq_def {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [Fintype 𝒯]
    (P : Measure Ω) (Z : ℕ → Ω → 𝒳 × 𝒯 × ℝ) (ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ)
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) :
    IsConsistentScoreSeq P Z ψHat ψ =
      (∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦
          P {ω | δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ t : 𝒯,
            |ψHat n ω (Z i ω) t - ψ (Z i ω) t|}) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isConsistentScoreSeq_iff {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [Fintype 𝒯]
    {P : Measure Ω} {Z : ℕ → Ω → 𝒳 × 𝒯 × ℝ} {ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ}
    {ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ} :
    IsConsistentScoreSeq P Z ψHat ψ ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦
          P {ω | δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ t : 𝒯,
            |ψHat n ω (Z i ω) t - ψ (Z i ω) t|}) atTop (𝓝 0) := Iff.rfl

private lemma tendsto_measure_zero_of_ae_subset_local {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {A B : ι → Set Ω}
    (hsub : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ω ∈ A i → ω ∈ B i)
    (hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ (A i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ ↦ bot_le) (hsub.mono fun _ h ↦ measure_mono_ae h)

private lemma tendsto_finset_sum_zero_local {α ι : Type*} {s : Finset α} {l : Filter ι}
    {f : α → ι → ℝ≥0∞} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Uniform score consistency on `Z₀` implies sample-$L^1$ consistency `IsConsistentScoreSeq` for
any sample sequence taking values almost surely in `Z₀`. -/
theorem IsConsistentUniformScoreSeq.isConsistentScoreSeq {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒯] {P : Measure Ω} {Z₀ : Set (𝒳 × 𝒯 × ℝ)} {Z : ℕ → Ω → 𝒳 × 𝒯 × ℝ}
    {ψHat : ℕ → Ω → 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ} {ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ}
    (hUnif : IsConsistentUniformScoreSeq P Z₀ ψHat ψ)
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀) :
    IsConsistentScoreSeq P Z ψHat ψ := by
  intro δ hδ
  by_cases hT : IsEmpty 𝒯
  · have hempty : ∀ n : ℕ, {ω : Ω | δ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ t : 𝒯,
        |ψHat n ω (Z i ω) t - ψ (Z i ω) t|} = ∅ := fun n ↦
      Set.eq_empty_of_forall_notMem fun ω h ↦ by
        simp only [Set.mem_ofPred_eq] at h
        have hzero : (∑ i ∈ Finset.range n, ∑ t : 𝒯,
            |ψHat n ω (Z i ω) t - ψ (Z i ω) t|) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun t _ ↦ (hT.false t).elim
        rw [hzero, mul_zero] at h
        linarith
    simp_rw [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hT_ne : Nonempty 𝒯 := not_isEmpty_iff.mp hT
    have hcard_pos : (0 : ℝ) < Fintype.card 𝒯 := Nat.cast_pos.mpr Fintype.card_pos
    set δ' : ℝ := δ / (Fintype.card 𝒯 : ℝ)
    have hδ' : 0 < δ' := div_pos hδ hcard_pos
    have hZ_all : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Z₀ := ae_all_iff.mpr hZ_mem
    refine tendsto_measure_zero_of_ae_subset_local (l := (atTop : Filter ℕ))
      (B := fun n : ℕ ↦ ⋃ t : 𝒯, {ω | ∃ z ∈ Z₀, δ' ≤ |ψHat n ω z t - ψ z t|}) ?_ ?_
    · refine Eventually.of_forall fun n : ℕ ↦ ?_
      filter_upwards [hZ_all] with ω hωZ havg
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
      have hterm : ∀ i ∈ Finset.range n, ∑ t : 𝒯, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| < δ := by
        intro i _
        have hlt : ∑ t : 𝒯, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| < ∑ _t : 𝒯, δ' :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hnot t (Z i ω) (hωZ i)
        simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ',
          mul_div_cancel₀ _ hcard_pos.ne'] using hlt
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at havg; linarith
      · have hsum_lt : ∑ i ∈ Finset.range n,
            ∑ t : 𝒯, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| < ∑ _i ∈ Finset.range n, δ :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne') hterm
        have hsum_lt' : ∑ i ∈ Finset.range n,
            ∑ t : 𝒯, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| < (n : ℝ) * δ := by
          simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_lt
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have havg_lt := mul_lt_mul_of_pos_left hsum_lt' (inv_pos.mpr hn_pos)
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at havg_lt
        exact not_le.mpr havg_lt havg
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_finset_sum_zero_local (s := Finset.univ)
          (f := fun t n ↦ P {ω | ∃ z ∈ Z₀, δ' ≤ |ψHat n ω z t - ψ z t|})
          fun t _ ↦ (isConsistentUniformScoreSeq_iff.mp hUnif) t δ' hδ')
        (fun _ ↦ bot_le) fun n ↦ ?_
      simpa using measure_biUnion_finset_le (Finset.univ : Finset 𝒯)
        fun t ↦ {ω | ∃ z ∈ Z₀, δ' ≤ |ψHat n ω z t - ψ z t|}

/-- Derivation of uniform and sample-$L^1$ doubly robust score consistency (`drScore`) from uniform
nuisance consistency (`IsConsistentNuisanceSeq`), uniform positivity (`δe ≤ |e t x|`), and bounded
outcomes and conditional regressions on `(𝒳₀, Z₀)`. -/
theorem isConsistentScoreSeq_drScore {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω]
    [Fintype 𝒯] [DecidableEq 𝒯] {P : Measure Ω}
    {𝒳₀ : Set 𝒳} {Z₀ : Set (𝒳 × 𝒯 × ℝ)} {Z : ℕ → Ω → 𝒳 × 𝒯 × ℝ}
    {μHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ} {μ : 𝒯 → 𝒳 → ℝ}
    {eHat : ℕ → Ω → 𝒯 → 𝒳 → ℝ} {e : 𝒯 → 𝒳 → ℝ}
    (hNuis : IsConsistentNuisanceSeq P 𝒳₀ μHat μ eHat e)
    (hZ₀ : Set.MapsTo Prod.fst Z₀ 𝒳₀)
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    {δe BY Bμ : ℝ} (hδe : 0 < δe)
    (he_bd : ∀ t, ∀ x ∈ 𝒳₀, δe ≤ |e t x|)
    (hY_bd : ∀ z ∈ Z₀, |z.2.2| ≤ BY)
    (hμ_bd : ∀ t, ∀ x ∈ 𝒳₀, |μ t x| ≤ Bμ) :
    IsConsistentUniformScoreSeq P Z₀
        (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) (drScore μ e) ∧
      IsConsistentScoreSeq P Z
        (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) (drScore μ e) := by
  have hUnif : IsConsistentUniformScoreSeq P Z₀
      (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) (drScore μ e) := by
    intro t δ hδ
    have hBY0 : 0 ≤ max BY 0 := le_max_right _ _
    have hBμ0 : 0 ≤ max Bμ 0 := le_max_right _ _
    set M_res : ℝ := max BY 0 + max Bμ 0
    have hM_res0 : 0 ≤ M_res := add_nonneg hBY0 hBμ0
    set C₁ : ℝ := 1 + 2 / δe
    have hC₁ : 0 < C₁ := by positivity
    set C₂ : ℝ := 2 * M_res / (δe * δe) + 1
    have hC₂ : 0 < C₂ := by positivity
    set η₁ : ℝ := (δ / 2) / C₁
    have hη₁ : 0 < η₁ := div_pos (half_pos hδ) hC₁
    set η₂ : ℝ := min (δe / 2) ((δ / 2) / C₂)
    have hη₂ : 0 < η₂ := lt_min (half_pos hδe) (div_pos (half_pos hδ) hC₂)
    have hμLim := (isConsistentNuisanceSeq_iff.mp hNuis).1 t η₁ hη₁
    have heLim := (isConsistentNuisanceSeq_iff.mp hNuis).2 t η₂ hη₂
    refine tendsto_measure_zero_of_ae_subset_local
      (B := fun n ↦ {ω | ∃ x ∈ 𝒳₀, η₁ ≤ |μHat n ω t x - μ t x|} ∪
        {ω | ∃ x ∈ 𝒳₀, η₂ ≤ |eHat n ω t x - e t x|}) ?_ ?_
    · refine Eventually.of_forall fun n ↦ ae_of_all P fun ω ⟨z, hz, hdiff⟩ ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
      have hμ_lt : |μHat n ω t z.1 - μ t z.1| < η₁ := hnot.1 z.1 (hZ₀ hz)
      have he_lt : |eHat n ω t z.1 - e t z.1| < η₂ := hnot.2 z.1 (hZ₀ hz)
      have he_true : δe ≤ |e t z.1| := he_bd t z.1 (hZ₀ hz)
      have he_hat : δe / 2 ≤ |eHat n ω t z.1| := by
        have htri := abs_sub_abs_le_abs_sub (e t z.1) (eHat n ω t z.1)
        rw [abs_sub_comm] at htri
        have he2 : |eHat n ω t z.1 - e t z.1| < δe / 2 := he_lt.trans_le (min_le_left _ _)
        linarith
      have he_true_ne : e t z.1 ≠ 0 := abs_pos.mp (hδe.trans_le he_true)
      have he_hat_ne : eHat n ω t z.1 ≠ 0 := abs_pos.mp ((half_pos hδe).trans_le he_hat)
      set ind : ℝ := if z.2.1 = t then 1 else 0
      have hind_bd : |ind| ≤ 1 := by by_cases h : z.2.1 = t <;> simp [ind, h]
      have hid : drScore (μHat n ω) (eHat n ω) z t - drScore μ e z t =
          (μHat n ω t z.1 - μ t z.1) * (1 - ind / eHat n ω t z.1) +
            ind * (z.2.2 - μ t z.1) * ((eHat n ω t z.1)⁻¹ - (e t z.1)⁻¹) := by
        simp only [drScore_apply, ind, div_eq_inv_mul]; ring
      have hres_bd : |z.2.2 - μ t z.1| ≤ M_res := by
        calc |z.2.2 - μ t z.1| ≤ |z.2.2| + |μ t z.1| := abs_sub _ _
          _ ≤ max BY 0 + max Bμ 0 := add_le_add
              ((hY_bd z hz).trans (le_max_left _ _))
              ((hμ_bd t z.1 (hZ₀ hz)).trans (le_max_left _ _))
      have hinv_diff : |(eHat n ω t z.1)⁻¹ - (e t z.1)⁻¹| ≤
          (2 / (δe * δe)) * |eHat n ω t z.1 - e t z.1| := by
        have heq_inv : (eHat n ω t z.1)⁻¹ - (e t z.1)⁻¹ =
            (e t z.1 - eHat n ω t z.1) / (eHat n ω t z.1 * e t z.1) := by
          field_simp [he_hat_ne, he_true_ne]
        rw [heq_inv, abs_div, abs_sub_comm, abs_mul]
        have hden_ge : (δe / 2) * δe ≤ |eHat n ω t z.1| * |e t z.1| :=
          mul_le_mul he_hat he_true hδe.le (by positivity)
        have hden_pos : 0 < (δe / 2) * δe := by positivity
        calc |eHat n ω t z.1 - e t z.1| / (|eHat n ω t z.1| * |e t z.1|)
            ≤ |eHat n ω t z.1 - e t z.1| / ((δe / 2) * δe) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_ge
          _ = (2 / (δe * δe)) * |eHat n ω t z.1 - e t z.1| := by ring
      have hterm2 : |ind * (z.2.2 - μ t z.1) * ((eHat n ω t z.1)⁻¹ - (e t z.1)⁻¹)| ≤
          η₂ * C₂ := by
        have hprod1 : |ind * (z.2.2 - μ t z.1)| ≤ M_res := by
          rw [abs_mul]
          calc |ind| * |z.2.2 - μ t z.1| ≤ 1 * M_res :=
                mul_le_mul hind_bd hres_bd (abs_nonneg _) zero_le_one
            _ = M_res := one_mul _
        have hterm2_mid : |ind * (z.2.2 - μ t z.1) * ((eHat n ω t z.1)⁻¹ - (e t z.1)⁻¹)| ≤
            M_res * ((2 / (δe * δe)) * |eHat n ω t z.1 - e t z.1|) := by
          rw [abs_mul]
          exact mul_le_mul hprod1 hinv_diff (abs_nonneg _) hM_res0
        have h1 : M_res * ((2 / (δe * δe)) * |eHat n ω t z.1 - e t z.1|) ≤
            |eHat n ω t z.1 - e t z.1| * C₂ := by
          have hcoeff : M_res * (2 / (δe * δe)) ≤ C₂ := by
            simp only [C₂]; linarith [show M_res * (2 / (δe * δe)) =
              2 * M_res / (δe * δe) by ring]
          calc M_res * ((2 / (δe * δe)) * |eHat n ω t z.1 - e t z.1|)
              = |eHat n ω t z.1 - e t z.1| * (M_res * (2 / (δe * δe))) := by ring
            _ ≤ |eHat n ω t z.1 - e t z.1| * C₂ :=
                mul_le_mul_of_nonneg_left hcoeff (abs_nonneg _)
        exact hterm2_mid.trans (h1.trans (mul_le_mul_of_nonneg_right he_lt.le hC₂.le))
      have htot : |drScore (μHat n ω) (eHat n ω) z t - drScore μ e z t| < δ := by
        have hη₁_eq : η₁ * C₁ = δ / 2 := div_mul_cancel₀ _ hC₁.ne'
        have hη₂_eq : η₂ * C₂ ≤ δ / 2 := by
          calc η₂ * C₂ ≤ ((δ / 2) / C₂) * C₂ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hC₂.le
            _ = δ / 2 := div_mul_cancel₀ _ hC₂.ne'
        have hstep1 : |(μHat n ω t z.1 - μ t z.1) * (1 - ind / eHat n ω t z.1)| < δ / 2 := by
          have hfac_bd : |1 - ind / eHat n ω t z.1| ≤ C₁ := by
            calc |1 - ind / eHat n ω t z.1|
                ≤ |(1 : ℝ)| + |ind / eHat n ω t z.1| := abs_sub _ _
              _ = 1 + |ind| / |eHat n ω t z.1| := by rw [abs_one, abs_div]
              _ ≤ 1 + 1 / (δe / 2) := by gcongr
              _ = C₁ := by simp only [C₁]; ring
          rw [abs_mul]
          have hm1 := mul_le_mul_of_nonneg_left hfac_bd (abs_nonneg (μHat n ω t z.1 - μ t z.1))
          exact (hm1.trans_lt (mul_lt_mul_of_pos_right hμ_lt hC₁)).trans_eq hη₁_eq
        calc |drScore (μHat n ω) (eHat n ω) z t - drScore μ e z t|
            ≤ |(μHat n ω t z.1 - μ t z.1) * (1 - ind / eHat n ω t z.1)| +
              |ind * (z.2.2 - μ t z.1) * ((eHat n ω t z.1)⁻¹ - (e t z.1)⁻¹)| := by
                rw [hid]; exact abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hstep1 (hterm2.trans hη₂_eq)
          _ = δ := add_halves δ
      exact not_le.mpr htot hdiff
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hμLim.add heLim) (fun _ ↦ bot_le) fun n ↦
        measure_union_le _ _
  exact ⟨hUnif, hUnif.isConsistentScoreSeq hZ_mem⟩

end NuisanceConsistency

/-! ### 2. Borel Measurability of Fixed-Parameter and Local-Infimum MIP Losses -/

section LocalInfMeasurability

/-- Extending a lower semicontinuous function on a Borel measurable subset `S` by `0` outside `S`
produces a globally Borel measurable function. -/
theorem measurable_indicator_of_lowerSemicontinuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : MeasurableSet S)
    {f : X → ℝ} (hf : LowerSemicontinuousOn f S) :
    Measurable (S.indicator f) := by
  refine measurable_of_Iic fun b ↦ ?_
  obtain ⟨v, hvClosed, hvEq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf b
  have hS_inter : MeasurableSet (S ∩ f ⁻¹' Set.Iic b) := by
    rw [hvEq]; exact hS.inter hvClosed.measurableSet
  by_cases hb0 : (0 : ℝ) ≤ b
  · have hpre : S.indicator f ⁻¹' Set.Iic b = (S ∩ f ⁻¹' Set.Iic b) ∪ Sᶜ := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, hb0]
    rw [hpre]
    exact hS_inter.union hS.compl
  · have hpre : S.indicator f ⁻¹' Set.Iic b = S ∩ f ⁻¹' Set.Iic b := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, hb0]
    rw [hpre]
    exact hS_inter

/-- Borel measurability on `Z₀` of `z ↦ mipUnitLoss A M ε_mip ψ θ z` for fixed `θ ∈ Θ₀`. -/
theorem measurableOn_mipUnitLoss {F T : Type*} {K m : ℕ}
    [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T]
    {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)}
    (hZ₀ : MeasurableSet Z₀) {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) :
    Measurable (Z₀.indicator fun z : (F → ℝ) × T × ℝ ↦ mipUnitLoss A M ε_mip ψ θ z) := by
  have hlsc : LowerSemicontinuousOn (fun z ↦ mipUnitLoss A M ε_mip ψ θ z) Z₀ :=
    (prop_lsc_mipUnitLoss hM hψ hne).comp (Continuous.prodMk_right θ).continuousOn
      fun z hz ↦ ⟨hθ, hz⟩
  exact measurable_indicator_of_lowerSemicontinuousOn hZ₀ hlsc

/-- Borel measurability on `Z₀` of the open-ball infimum
`z ↦ sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ r))`, proved by
decomposing `Θ₀ ∩ Metric.ball θ r` into countably many compact closed balls, applying Berge's
`lowerSemicontinuousOn_correspondenceInf`, and taking a countable `IsGLB` via
`Measurable.isGLB_of_mem`. -/
theorem measurableOn_localInf_mipUnitLoss {F T : Type*} {K m : ℕ}
    [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T]
    {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) {r : ℝ} (hr : 0 < r) :
    Measurable (Z₀.indicator fun z : (F → ℝ) × T × ℝ ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ r))) := by
  let rad : ℕ → ℝ := fun k ↦ r * (1 - 1 / ((k : ℝ) + 2))
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ by
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    exact mul_pos hr (sub_pos.mpr h1)
  have hrad_lt : ∀ k : ℕ, rad k < r := fun k ↦ by
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    calc rad k = r * (1 - 1 / ((k : ℝ) + 2)) := rfl
      _ < r * 1 := mul_lt_mul_of_pos_left (sub_lt_self _ h1) hr
      _ = r := mul_one r
  let Kset : ℕ → Set (NetworkParams F T K m) := fun k ↦ Θ₀ ∩ Metric.closedBall θ (rad k)
  have hK_sub : ∀ k, Kset k ⊆ Θ₀ := fun _ ↦ Set.inter_subset_left
  have hK_sub_ball : ∀ k, Kset k ⊆ Θ₀ ∩ Metric.ball θ r := fun k θ' ⟨h1, h2⟩ ↦
    ⟨h1, Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h2).trans_lt (hrad_lt k))⟩
  have hK_comp : ∀ k, IsCompact (Kset k) := fun k ↦ hΘ₀.inter_right Metric.isClosed_closedBall
  have hK_ne : ∀ k, (Kset k).Nonempty := fun k ↦
    ⟨θ, hθ, Metric.mem_closedBall_self (hrad_pos k).le⟩
  let fk : ℕ → (F → ℝ) × T × ℝ → ℝ := fun k ↦
    Z₀.indicator fun z ↦ sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' Kset k)
  have hfk_meas : ∀ k, Measurable (fk k) := by
    intro k
    have hlsc_joint : LowerSemicontinuousOn
        (Function.uncurry fun (z : (F → ℝ) × T × ℝ) (θ' : NetworkParams F T K m) ↦
          mipUnitLoss A M ε_mip ψ θ' z) (Z₀ ×ˢ Kset k) :=
      (prop_lsc_mipUnitLoss hM hψ hne).comp continuous_swap.continuousOn fun p hp ↦
        ⟨hK_sub k hp.2, hp.1⟩
    have hlsc_cor : LowerSemicontinuousOn
        (correspondenceInf (fun _ ↦ Kset k) fun z θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) Z₀ :=
      lowerSemicontinuousOn_correspondenceInf UpperHemicontinuousOn.const
        (fun _ _ ↦ hK_comp k) (fun _ _ ↦ hK_ne k) (fun _ _ ↦ Set.Subset.rfl) hlsc_joint
    have hlsc_fk : LowerSemicontinuousOn
        (fun z ↦ sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' Kset k)) Z₀ :=
      hlsc_cor
    exact measurable_indicator_of_lowerSemicontinuousOn hZ₀ hlsc_fk
  let g : (F → ℝ) × T × ℝ → ℝ :=
    Z₀.indicator fun z ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ r))
  refine Measurable.isGLB_of_mem hfk_meas hZ₀ ?_ (fun _ hz ↦ Set.indicator_of_notMem hz _)
    measurable_const
  intro z hz
  have hB : ∀ t, |ψ z t| ≤ ∑ t' : T, |ψ z t'| := fun t ↦
    Finset.single_le_sum (f := fun t' ↦ |ψ z t'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
  have hbdd_ball : BddBelow
      ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ r)) := by
    refine ⟨-(∑ t' : T, |ψ z t'|), ?_⟩
    rintro _ ⟨θ', hθ', rfl⟩
    exact (abs_le.mp (abs_mipUnitLoss_le (hne θ' hθ'.1 z hz) hB)).1
  have h_exhaust : ∀ θ' ∈ Θ₀ ∩ Metric.ball θ r, ∃ k : ℕ, θ' ∈ Kset k := by
    rintro θ' ⟨hθ', hball⟩
    have hgap : 0 < (r - dist θ' θ) / r := div_pos (sub_pos.mpr (Metric.mem_ball.mp hball)) hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
    refine ⟨k, hθ', Metric.mem_closedBall.mpr ?_⟩
    have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hle : 1 / ((k : ℝ) + 2) ≤ (r - dist θ' θ) / r := hinv.trans hk.le
    calc dist θ' θ = r * (1 - (r - dist θ' θ) / r) := by field_simp [hr.ne']; ring
      _ ≤ r * (1 - 1 / ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) hr.le
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    simp only [fk, Set.indicator_of_mem hz]
    exact csInf_le_csInf hbdd_ball ((hK_ne k).image _) (Set.image_mono (hK_sub_ball k))
  · intro b hb
    simp only [Set.indicator_of_mem hz]
    have hball_ne : (Θ₀ ∩ Metric.ball θ r).Nonempty := ⟨θ, hθ, Metric.mem_ball_self hr⟩
    refine le_csInf (hball_ne.image _) ?_
    rintro _ ⟨θ', hθ', rfl⟩
    obtain ⟨k, hk⟩ := h_exhaust θ' hθ'
    have hbk : b ≤ fk k z := hb ⟨k, rfl⟩
    simp only [fk, Set.indicator_of_mem hz] at hbk
    have hbdd_k : BddBelow ((fun θ'' ↦ mipUnitLoss A M ε_mip ψ θ'' z) '' Kset k) :=
      hbdd_ball.mono (Set.image_mono (hK_sub_ball k))
    exact hbk.trans (csInf_le hbdd_k (Set.mem_image_of_mem _ hk))

end LocalInfMeasurability

/-! ### 3. Proposition 5 (Pointwise LLN) and Appendix B.5 Counterexamples -/

section Prop5PointwiseLLN

variable {F T Ω : Type*} {K m : ℕ}

/-- Empirical local open-ball infimum $H_n^r(\theta, \omega) = \frac{1}{n} \sum_{i=0}^{n-1}
\inf_{\theta' \in \Theta_0 \cap B(\theta, r)} \varphi(\theta', Z_i(\omega); \hat{\psi}_n(\omega))$.
-/
noncomputable def localEmpInf [Fintype F] [Fintype T] (A : Finset ℝ) (M ε_mip : ℝ)
    (Θ₀ : Set (NetworkParams F T K m)) (Z : ℕ → Ω → (F → ℝ) × T × ℝ)
    (ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ)
    (θ : NetworkParams F T K m) (r : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) '' (Θ₀ ∩ Metric.ball θ r))

theorem localEmpInf_def [Fintype F] [Fintype T] (A : Finset ℝ) (M ε_mip : ℝ)
    (Θ₀ : Set (NetworkParams F T K m)) (Z : ℕ → Ω → (F → ℝ) × T × ℝ)
    (ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ)
    (θ : NetworkParams F T K m) (r : ℝ) (n : ℕ) (ω : Ω) :
    localEmpInf A M ε_mip Θ₀ Z ψHat θ r n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) ''
          (Θ₀ ∩ Metric.ball θ r)) := by rfl

/-- Population local open-ball infimum $H^r(\theta) = \mathbb{E}_P\bigl[\inf_{\theta' \in
\Theta_0 \cap B(\theta, r)} \varphi(\theta', Z_0; \psi)\bigr]$. -/
noncomputable def localPopInf [Fintype F] [Fintype T] [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset ℝ) (M ε_mip : ℝ) (Θ₀ : Set (NetworkParams F T K m))
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (Z₀_rv : Ω → (F → ℝ) × T × ℝ)
    (θ : NetworkParams F T K m) (r : ℝ) : ℝ :=
  ∫ ω, sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) '' (Θ₀ ∩ Metric.ball θ r)) ∂P

theorem localPopInf_def [Fintype F] [Fintype T] [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset ℝ) (M ε_mip : ℝ) (Θ₀ : Set (NetworkParams F T K m))
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (Z₀_rv : Ω → (F → ℝ) × T × ℝ)
    (θ : NetworkParams F T K m) (r : ℝ) :
    localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ r =
      ∫ ω, sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ r)) ∂P := by rfl

private lemma abs_sInf_image_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} {B : ℝ} (hB : ∀ x ∈ S, |f x| ≤ B) : |sInf (f '' S)| ≤ B := by
  have hlo : -B ≤ sInf (f '' S) := by
    refine le_csInf (hS.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.mp (hB x hx)).1
  have hhi : sInf (f '' S) ≤ B := by
    rcases hS with ⟨x, hx⟩
    exact (csInf_le ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hB y hy)).1⟩
      (Set.mem_image_of_mem f hx)).trans (abs_le.mp (hB x hx)).2
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma abs_sInf_image_sub_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f g : α → ℝ} {Bf Bg c : ℝ} (hBf : ∀ x ∈ S, |f x| ≤ Bf) (hBg : ∀ x ∈ S, |g x| ≤ Bg)
    (hc : ∀ x ∈ S, |f x - g x| ≤ c) :
    |sInf (f '' S) - sInf (g '' S)| ≤ c := by
  have hbf : BddBelow (f '' S) := ⟨-Bf, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hBf x hx)).1⟩
  have hbg : BddBelow (g '' S) := ⟨-Bg, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hBg x hx)).1⟩
  have h1 : sInf (f '' S) ≤ sInf (g '' S) + c := by
    have hle : sInf (f '' S) - c ≤ sInf (g '' S) := by
      refine le_csInf (hS.image g) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hfx := csInf_le hbf (Set.mem_image_of_mem f hx)
      have hdiff := (abs_le.mp (hc x hx)).2
      linarith
    linarith
  have h2 : sInf (g '' S) ≤ sInf (f '' S) + c := by
    have hle : sInf (g '' S) - c ≤ sInf (f '' S) := by
      refine le_csInf (hS.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hgx := csInf_le hbg (Set.mem_image_of_mem g hx)
      have hdiff := (abs_le.mp (hc x hx)).1
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform magnitude and finite lower bound on `localPopInf`: when `θ ∈ Θ₀`, `0 < r`,
`Z₀_rv ∈ Z₀` a.e., and `∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ`, we have `|localPopInf| ≤ B_ψ` and
`-B_ψ ≤ localPopInf`. -/
theorem abs_localPopInf_le [Fintype F] [Fintype T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ}
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)}
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} {Z₀_rv : Ω → (F → ℝ) × T × ℝ}
    (hZ_mem : ∀ᵐ ω ∂P, Z₀_rv ω ∈ Z₀) {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ r))) P) :
    |localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ r| ≤ B_ψ := by
  have hS : (Θ₀ ∩ Metric.ball θ r).Nonempty := ⟨θ, hθ, Metric.mem_ball_self hr⟩
  have hae_bd : ∀ᵐ ω ∂P,
      ‖sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ r))‖ ≤ B_ψ := by
    filter_upwards [hZ_mem] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_sInf_image_le hS fun θ' hθ' ↦
      abs_mipUnitLoss_le (hne θ' hθ'.1 (Z₀_rv ω) hω) (hψ_bd (Z₀_rv ω) hω)
  calc |localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ r|
      = ‖∫ ω, sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
          (Θ₀ ∩ Metric.ball θ r)) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
          (Θ₀ ∩ Metric.ball θ r))‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω, B_ψ ∂P :=
        integral_mono_ae hint.norm (integrable_const B_ψ) hae_bd
    _ = B_ψ := by simp

/-- Finite lower bound `-B_ψ ≤ localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ r`. -/
theorem localPopInf_ge_neg [Fintype F] [Fintype T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ}
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)}
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} {Z₀_rv : Ω → (F → ℝ) × T × ℝ}
    (hZ_mem : ∀ᵐ ω ∂P, Z₀_rv ω ∈ Z₀) {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ r))) P) :
    -B_ψ ≤ localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ r :=
  (abs_le.mp (abs_localPopInf_le hZ_mem hψ_bd hne hθ hr hint)).1

/-- **Proposition 5**: under Assumption 3, Assumption 4
(`IsConsistentScoreSeq`), i.i.d. observations `Z i` taking values a.s. in `Z₀`, feasibility
on `Θ₀ ×ˢ Z₀`, and continuous bounded population scores `ψ` on `Z₀`, for every `θ ∈ Θ₀` and
`r > 0`:
1. the local population infimum integrand is `P`-integrable (`localPopInf > -∞`);
2. `localEmpInf` converges in probability (`TendstoInMeasure`) to `localPopInf`; and
3. `localEmpInf` is a pointwise scalar lower approximation in probability
   (`VariationalAnalysis.TendstoLowerInProb`) to `localPopInf`. -/
theorem prop_pointwise_lln [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀)
    {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ} {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    (hCons : IsConsistentScoreSeq P Z ψHat ψ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z 0 ω)) '' (Θ₀ ∩ Metric.ball θ r))) P ∧
    -B_ψ ≤ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r ∧
    TendstoInMeasure P (localEmpInf A M ε_mip Θ₀ Z ψHat θ r) atTop
      (fun _ ↦ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r) ∧
    VariationalAnalysis.TendstoLowerInProb P (localEmpInf A M ε_mip Θ₀ Z ψHat θ r) atTop
      (fun _ ↦ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r) := by
  let g_cut : (F → ℝ) × T × ℝ → ℝ :=
    Z₀.indicator fun z ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ r))
  have hg_meas : Measurable g_cut :=
    measurableOn_localInf_mipUnitLoss hM hΘ₀ hZ₀ hψ_cont hne hθ hr
  let X : ℕ → Ω → ℝ := fun i ω ↦ g_cut (Z i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hg_meas.comp (hZ_meas i)
  have hS : (Θ₀ ∩ Metric.ball θ r).Nonempty := ⟨θ, hθ, Metric.mem_ball_self hr⟩
  have hX_ae : ∀ i, ∀ᵐ ω ∂P,
      X i ω = sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z i ω)) ''
        (Θ₀ ∩ Metric.ball θ r)) := fun i ↦
    (hZ_mem i).mono fun ω hω ↦ Set.indicator_of_mem hω _
  have hX0_bd : ∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ B_ψ := by
    filter_upwards [hZ_mem 0] with ω hω
    simp only [X, g_cut, Set.indicator_of_mem hω, Real.norm_eq_abs]
    exact abs_sInf_image_le hS fun θ' hθ' ↦
      abs_mipUnitLoss_le (hne θ' hθ'.1 (Z 0 ω) hω) (hψ_bd (Z 0 ω) hω)
  have hX0_int : Integrable (X 0) P :=
    Integrable.mono' (integrable_const B_ψ) (hX_meas 0).aestronglyMeasurable hX0_bd
  have hraw0_int : Integrable (fun ω ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z 0 ω)) ''
        (Θ₀ ∩ Metric.ball θ r))) P :=
    hX0_int.congr (hX_ae 0)
  have hge : -B_ψ ≤ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r :=
    localPopInf_ge_neg (hZ_mem 0) hψ_bd hne hθ hr hraw0_int
  have hpop_eq : P[X 0] = localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r :=
    integral_congr_ae (hX_ae 0)
  have hindep_X : Pairwise (fun i j ↦ IndepFun (X i) (X j) P) := fun i j hij ↦
    (hZ_indep.indepFun hij).comp hg_meas hg_meas
  have hident_X : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    (hZ_ident i).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae_real X hX0_int hindep_X hident_X
  have h_tilde_ae : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop
      (𝓝 (localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r)) := by
    filter_upwards [hslln] with ω hω
    simpa [hpop_eq, div_eq_inv_mul, mul_comm] using hω
  have h_tilde_meas : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop
      (fun _ ↦ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) h_tilde_ae
    exact (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ hX_meas i)
      _).aestronglyMeasurable
  have hZ_all : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Z₀ := ae_all_iff.mpr hZ_mem
  have h_in_meas : TendstoInMeasure P (localEmpInf A M ε_mip Θ₀ Z ψHat θ r) atTop
      (fun _ ↦ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r) := by
    rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    have h1 := (isConsistentScoreSeq_iff.mp hCons) (δ / 2) (half_pos hδ)
    have h2 := tendstoInMeasure_iff_dist.mp h_tilde_meas (δ / 2) (half_pos hδ)
    refine tendsto_measure_zero_of_ae_subset_local (l := (atTop : Filter ℕ))
      (B := fun n : ℕ ↦
        {ω | δ / 2 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ t : T,
          |ψHat n ω (Z i ω) t - ψ (Z i ω) t|} ∪
        {ω | δ / 2 ≤ dist ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
          (localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r)}) ?_ ?_
    · refine Eventually.of_forall fun n : ℕ ↦ ?_
      filter_upwards [hZ_all] with ω hωZ hdist
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hterm_diff : ∀ i ∈ Finset.range n,
          |sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) ''
              (Θ₀ ∩ Metric.ball θ r)) - X i ω| ≤
            ∑ t : T, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| := by
        intro i _
        have hXi : X i ω =
            sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z i ω)) '' (Θ₀ ∩ Metric.ball θ r)) :=
          Set.indicator_of_mem (hωZ i) _
        rw [hXi]
        let Bf : ℝ := ∑ t : T, |ψHat n ω (Z i ω) t|
        refine abs_sInf_image_sub_le hS (Bf := Bf) (Bg := B_ψ)
          (fun θ' hθ' ↦ abs_mipUnitLoss_le (hne θ' hθ'.1 (Z i ω) (hωZ i)) fun t ↦
            Finset.single_le_sum (f := fun t' ↦ |ψHat n ω (Z i ω) t'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t))
          (fun θ' hθ' ↦ abs_mipUnitLoss_le (hne θ' hθ'.1 (Z i ω) (hωZ i))
            (hψ_bd (Z i ω) (hωZ i)))
          fun θ' hθ' ↦ abs_mipUnitLoss_sub_le (hne θ' hθ'.1 (Z i ω) (hωZ i)) fun t ↦
            Finset.single_le_sum (f := fun t' ↦ |ψHat n ω (Z i ω) t' - ψ (Z i ω) t'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
      have hdiff_emp : dist (localEmpInf A M ε_mip Θ₀ Z ψHat θ r n ω)
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) < δ / 2 := by
        rw [Real.dist_eq, localEmpInf_def]
        have heq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) ''
                (Θ₀ ∩ Metric.ball θ r)) -
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω =
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) ''
                (Θ₀ ∩ Metric.ball θ r)) - X i ω) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
              (sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) ''
                (Θ₀ ∩ Metric.ball θ r)) - X i ω)|
            ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              |sInf ((fun θ' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ' (Z i ω)) ''
                (Θ₀ ∩ Metric.ball θ r)) - X i ω| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              ∑ t : T, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_diff)
                (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ < δ / 2 := hnot.1
      have htri := dist_triangle (localEmpInf A M ε_mip Θ₀ Z ψHat θ r n ω)
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
        (localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r)
      linarith [hnot.2]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using h1.add h2) (fun _ ↦ bot_le) fun n ↦
        measure_union_le _ _
  exact ⟨hraw0_int, hge, h_in_meas,
    VariationalAnalysis.tendstoLowerInProb_of_tendstoInMeasure h_in_meas⟩

/-- Counterexample refuting $|\inf_{\theta'} \varphi_n(\theta', z)| \le \mathrm{diam}(\mathcal{Y})$
(Appendix B.5, `line 837`): even on $\mathcal{Y}_0 = [0, 1]$ (`diam = 1`) with exact nuisance
models $\hat{\mu} = \mu$, $\hat{e} = e$, and strict positivity $1/4 \le e$, the doubly robust
score and `mipUnitLoss` can have magnitude $4 > 1 = \mathrm{diam}([0, 1])$. -/
theorem exists_drScore_abs_gt_diam :
    let A : Finset ℝ := {0}
    let M : ℝ := 2
    let 𝒴₀ : Set ℝ := Set.Icc 0 1
    let μ : Bool → Unit → ℝ := fun _ _ ↦ 0
    let e : Bool → Unit → ℝ := fun t _ ↦ if t then 1 / 4 else 3 / 4
    let z : (Fin 1 → ℝ) × Bool × ℝ := (fun _ ↦ 0, true, 1)
    let ψ : (Fin 1 → ℝ) × Bool × ℝ → Bool → ℝ := fun z' ↦ drScore μ e ((), z'.2)
    let θ : NetworkParams (Fin 1) Bool 1 0 :=
      mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ 1) Fin.elim0 Fin.elim0
        (fun _ _ ↦ 0) (fun t ↦ if t then 1 else -1)
    z.2.2 ∈ 𝒴₀ ∧
    (∀ t u, 1 / 4 ≤ e t u) ∧
    (∀ y₁ ∈ 𝒴₀, ∀ y₂ ∈ 𝒴₀, |y₁ - y₂| ≤ 1) ∧
    1 < |ψ z true| ∧
    1 < |mipUnitLoss A M 0 ψ θ z| := by
  intro A M 𝒴₀ μ e z ψ θ
  refine ⟨⟨zero_le_one, le_rfl⟩, fun t _ ↦ by cases t <;> norm_num [e],
    fun y₁ hy₁ y₂ hy₂ ↦ abs_le.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩,
    ?_, ?_⟩
  · simp [ψ, drScore_apply, μ, e, z]
  · have hm : mipUnitLoss A M 0 ψ θ z = forwardUnitLoss θ ψ z := by
      refine mipUnitLoss_eq_forwardUnitLoss_of_ne_zero le_rfl
        (hwA := (hasFiniteInputAlphabet_iff A θ).mpr fun _ _ ↦ by simp [A, θ])
        (hBound := fun _ a ha ↦ by
          simp only [A, Finset.mem_singleton] at ha; subst ha; norm_num [M])
        (hwH := fun ℓ ↦ ℓ.elim0)
        (hwOut := fun _ _ ↦ by norm_num [θ, M])
        (hb0 := fun _ ↦ by norm_num [θ, inputPreactivation_def, M])
        (hbH := fun ℓ ↦ ℓ.elim0)
        (hbOut := fun t ↦ by cases t <;> norm_num [θ, outputPreactivation_def, M])
        (hz0 := fun _ ↦ by norm_num [θ, inputPreactivation_def])
        (hzH := fun ℓ ↦ ℓ.elim0)
        (hzOut := fun t ↦ by cases t <;> simp [θ, outputPreactivation_def])
        (hsosOut := by
          rw [Optimization.isSos1_iff]
          refine ⟨fun _ ↦ isBinary_outputStepEval _ _ _, ?_⟩
          rw [Fintype.sum_bool]
          simp [θ, outputStepEval_apply, outputPreactivation_def])
        (hSep := Or.inl rfl)
    rw [hm, forwardUnitLoss_def, Fintype.sum_bool]
    have hT : outputStepEval θ z.1 true = 1 := by
      simp [θ, outputStepEval_apply, outputPreactivation_def]
    have hF : outputStepEval θ z.1 false = 0 := by
      simp [θ, outputStepEval_apply, outputPreactivation_def]
    rw [hT, hF]
    simp only [ψ, drScore_apply, z, μ, e]
    norm_num

/-- Counterexample showing `|ψ| ≤ diam(𝒴)` fails even under direct shift invariance on singleton
outcomes $\mathcal{Y}_0 = \{10\}$ where $\mathrm{diam}(\mathcal{Y}_0) = 0 < 10 = |drScore|$. -/
theorem exists_shift_drScore_abs_gt_diam :
    let 𝒴₀ : Set ℝ := {10}
    let μ : Bool → Unit → ℝ := fun _ _ ↦ 10
    let e : Bool → Unit → ℝ := fun _ _ ↦ 1 / 2
    let z : Unit × Bool × ℝ := ((), true, 10)
    z.2.2 ∈ 𝒴₀ ∧ (∀ y₁ ∈ 𝒴₀, ∀ y₂ ∈ 𝒴₀, |y₁ - y₂| ≤ 0) ∧
      0 < |drScore μ e z true| := by
  intro 𝒴₀ μ e z
  refine ⟨rfl, fun y₁ hy₁ y₂ hy₂ ↦ ?_, by simp [drScore_apply, μ, e, z]⟩
  simp only [𝒴₀, Set.mem_singleton_iff] at hy₁ hy₂
  rw [hy₁, hy₂]
  simp

/-- Counterexample showing convergence in probability alone (`TendstoInMeasure`) does not imply
convergence of expectations (`line 835`): on `([0, 1], volume.restrict [0, 1])`, the sequence
`ψ_n(x) = (n + 1) * 1_{[0, 1/(n+1))}(x)` satisfies `TendstoInMeasure → 0` while `∫ ψ_n = 1`
for every `n`. -/
theorem exists_tendstoInMeasure_integral_ne_zero :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let fSeq : ℕ → ℝ → ℝ := fun n x ↦
      if x ∈ Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) then (n : ℝ) + 1 else 0
    IsProbabilityMeasure P ∧
    TendstoInMeasure P fSeq atTop (fun _ ↦ 0) ∧
    (∀ n : ℕ, ∫ x, fSeq n x ∂P = 1) ∧
    ¬ Tendsto (fun n : ℕ ↦ ∫ x, fSeq n x ∂P) atTop (𝓝 0) := by
  intro P fSeq
  have hP : IsProbabilityMeasure P := by
    constructor
    simp [P]
  have hint_eq : ∀ n : ℕ, ∫ x, fSeq n x ∂P = 1 := fun n ↦ by
    have hIco_sub : Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x ⟨hx0, hx1⟩
      exact ⟨hx0, hx1.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))⟩
    have hind : fSeq n = Set.indicator (Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)))
        (fun _ ↦ (n : ℝ) + 1) := by
      ext x; simp [fSeq, Set.indicator_apply]
    rw [hind, integral_indicator measurableSet_Ico, setIntegral_const,
      measureReal_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr hIco_sub, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  refine ⟨hP, ?_, hint_eq, ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    have hsub : ∀ n : ℕ,
        {x : ℝ | δ ≤ dist (fSeq n x) 0} ⊆ Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
      intro n x hx
      by_contra hnot
      simp only [Set.mem_ofPred_eq, fSeq, hnot, ↓reduceIte, dist_zero_right, norm_zero] at hx
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ P (Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have hmeas_eq : ∀ n : ℕ,
          P (Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1))) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        intro n
        have hIco_sub : Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
          intro x ⟨hx0, hx1⟩
          exact ⟨hx0, hx1.le.trans (div_le_one_of_le₀ (by linarith) (by positivity))⟩
        rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hIco_sub,
          Real.volume_Ico, sub_zero]
      simp_rw [hmeas_eq]
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) fun n ↦ measure_mono (hsub n)
  · intro hlim
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hlim.congr hint_eq
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Counterexample showing why `thm_main_consistent_dr` requires uniform positivity
`δe ≤ |e t x|` on `𝒳₀`: even when `e` is continuous and strictly positive everywhere on
`𝒳₀ = Set.Ioc 0 1` (`0 < e t x` for all `x ∈ 𝒳₀`), `μ = 0` (`|μ| ≤ 1`), and outcomes are
bounded (`|z.2.2| ≤ 1`), `drScore μ e` is unbounded on `Z₀`. -/
theorem exists_pos_propensity_drScore_unbounded :
    let 𝒳₀ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioc (0 : ℝ) 1}
    let Z₀ : Set ((Fin 1 → ℝ) × Bool × ℝ) := {z | z.1 ∈ 𝒳₀ ∧ z.2.2 ∈ Set.Icc (-1 : ℝ) 1}
    let μ : Bool → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let e : Bool → (Fin 1 → ℝ) → ℝ := fun _ x ↦ x 0
    Set.MapsTo Prod.fst Z₀ 𝒳₀ ∧
    (∀ t, ContinuousOn (μ t) 𝒳₀) ∧ (∀ t, ContinuousOn (e t) 𝒳₀) ∧
    (∀ t, ∀ x ∈ 𝒳₀, 0 < e t x) ∧
    (∀ z ∈ Z₀, |z.2.2| ≤ 1) ∧ (∀ t, ∀ x ∈ 𝒳₀, |μ t x| ≤ 1) ∧
    ∀ B : ℝ, ∃ z ∈ Z₀, B < |drScore μ e z true| := by
  intro 𝒳₀ Z₀ μ e
  refine ⟨fun _ hz ↦ hz.1, fun _ ↦ continuousOn_const, fun _ ↦ (continuous_apply 0).continuousOn,
    fun _ _ hx ↦ hx.1, fun _ hz ↦ abs_le.mpr hz.2, fun _ _ _ ↦ by norm_num [μ], ?_⟩
  intro B
  let c : ℝ := min (1 / 2) (1 / (|B| + 2))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hc_lt : c ≤ 1 / (|B| + 2) := min_le_right _ _
  refine ⟨(fun _ ↦ c, true, 1), ⟨⟨hc_pos, hc_le⟩, ⟨by norm_num, le_rfl⟩⟩, ?_⟩
  simp only [drScore_apply, μ, e, ↓reduceIte, zero_add, sub_zero, mul_one, one_div]
  have hc_inv : |B| + 2 ≤ c⁻¹ :=
    (le_inv_comm₀ hc_pos (by positivity)).mp (by simpa only [one_div] using hc_lt)
  rw [abs_inv, abs_of_pos hc_pos]
  linarith [le_abs_self B]

/-- Counterexample showing why `isConsistentScoreSeq_drScore` and `thm_main_consistent_dr`
assume bounded outcome regression `|μ t x| ≤ Bμ`: on `𝒳₀ = Set.univ` with bounded outcomes `Y = 0`,
constant bounded true propensity `e = 1`, exact regression `μHat = μ` (`μ _ x = x 0`), and
uniformly consistent propensities `eHat n _ _ _ = 1 + 1 / (n + 1)` (`|eHat - e| = 1 / (n + 1) → 0`
uniformly on `𝒳₀`), uniform doubly robust score convergence fails for every `n`. -/
theorem exists_unbounded_mu_eHat_unif_drScore_not_consistent :
    let 𝒳₀ : Set (Fin 1 → ℝ) := Set.univ
    let Z₀ : Set ((Fin 1 → ℝ) × Bool × ℝ) := {z | z.2.2 = 0}
    let μ : Bool → (Fin 1 → ℝ) → ℝ := fun _ x ↦ x 0
    let e : Bool → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    let μHat : ℕ → Unit → Bool → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ μ
    let eHat : ℕ → Unit → Bool → (Fin 1 → ℝ) → ℝ := fun n _ _ _ ↦ 1 + 1 / ((n : ℝ) + 1)
    Set.MapsTo Prod.fst Z₀ 𝒳₀ ∧
    (∀ t, ∀ x ∈ 𝒳₀, 1 ≤ |e t x|) ∧ (∀ z ∈ Z₀, |z.2.2| ≤ 0) ∧
    IsConsistentNuisanceSeq (Measure.dirac ()) 𝒳₀ μHat μ eHat e ∧
    ¬ IsConsistentUniformScoreSeq (Measure.dirac ()) Z₀
      (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) (drScore μ e) := by
  intro 𝒳₀ Z₀ μ e μHat eHat
  have hNuis : IsConsistentNuisanceSeq (Measure.dirac ()) 𝒳₀ μHat μ eHat e := by
    rw [isConsistentNuisanceSeq_iff]
    refine ⟨fun _ δ hδ ↦ ?_, fun t δ hδ ↦ ?_⟩
    · have hempty' : ∀ t (n : ℕ), {ω : Unit | ∃ x ∈ 𝒳₀, δ ≤ |μHat n ω t x - μ t x|} = ∅ :=
        fun _ n ↦ Set.eq_empty_of_forall_notMem fun _ ⟨x, _, hx⟩ ↦ by simp [μHat] at hx; linarith
      simp [hempty']
    · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hlt : 1 / ((n : ℝ) + 1) < δ := by
        have h := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
        exact h
      have hempty : {ω : Unit | ∃ x ∈ 𝒳₀, δ ≤ |eHat n ω t x - e t x|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hx⟩ ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          simp only [eHat, e, add_sub_cancel_left, abs_of_pos hpos] at hx
          linarith
      rw [hempty, measure_empty]
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ by norm_num [e],
    fun _ hz ↦ by simp only [Z₀, Set.mem_ofPred_eq] at hz; simp [hz], hNuis, fun hUnif ↦ ?_⟩
  have hlim := hUnif true 1 zero_lt_one
  have huniv : ∀ n : ℕ,
      {ω : Unit | ∃ z ∈ Z₀, (1 : ℝ) ≤
        |drScore (μHat n ω) (eHat n ω) z true - drScore μ e z true|} = Set.univ := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    let z : (Fin 1 → ℝ) × Bool × ℝ := (fun _ ↦ (n : ℝ) + 2, true, 0)
    refine ⟨z, rfl, ?_⟩
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hval : drScore (μHat n ω) (eHat n ω) z true - drScore μ e z true = 1 := by
      simp only [drScore_apply, μHat, eHat, μ, e, z, ↓reduceIte, zero_sub, div_one, one_div]
      field_simp [hn1, hn2]
      ring
    rw [hval, abs_one]
  simp_rw [huniv, measure_univ] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Prop5PointwiseLLN

end Papers.arxiv_2402_18851

end
