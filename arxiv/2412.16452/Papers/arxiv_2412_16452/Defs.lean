module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Principal-Agent Hypothesis Testing: Model, Priors, Utilities, and Bayes FDR

This module formalizes Section 2 and the core Bayesian false discovery rate
definitions of Section 3 of Shi, Bates, and Wainwright, *Sharp Results for
Hypothesis Testing with Risk-Sensitive Agents* (`arXiv:2412.16452v1`).

We model the latent parameter space `(Θ : Type u) [MeasurableSpace Θ]` partitioned into null and
alternative measurable sets (`HypothesisPartition`), private agent priors `Q : Measure Θ` and
two-component mixture priors (`mixturePrior`), conditional evidence-and-reward laws given by a
Markov kernel `P : Kernel Θ Ω` with joint distribution `Q ⊗ₘ P`, constant relative risk aversion
(CRRA) utilities (`crraUtility`), utility-maximizing opt-in decisions (`OptsIn`), and the Bayes
false discovery rate (`bayesFDR`).

## Main declarations

* `Papers.arxiv_2412_16452.HypothesisPartition`: measurable disjoint partition `Θ = Θ₀ ∪ Θ₁`.
* `Papers.arxiv_2412_16452.mixturePrior`: two-component mixture prior `q₀ Q₀ + (1 - q₀) Q₁`.
* `Papers.arxiv_2412_16452.IsSuperUniformNull`, `HasNonDominatingCost`,
  `IsStochasticallyMonotoneReward`, `HasCondIndepEvidenceReward`: standing statistical and reward
  regularity conditions.
* `Papers.arxiv_2412_16452.crraUtility`: constant relative risk aversion utility family
  `w^{1 - γ} / (1 - γ)` (`γ < 1`) and `log w` (`γ = 1`).
* `Papers.arxiv_2412_16452.expectedOptInUtility`, `OptsIn`, `bayesFDR`, `posteriorAltProb`:
  expected opt-in utility, rational participation predicate, and posterior null/alternative
  probabilities given approval.

## Source correspondence

* `main.tex:317-327`: `HypothesisPartition`,
  `HypothesisPartition.priorNullProb`, `HypothesisPartition.priorAltProb`.
* `main.tex:350-353`: `approvalSet`, `approvalProb`,
  `IsSuperUniformNull`.
* `main.tex:400-426`: `HasNonDominatingCost`, `IsStochasticallyMonotoneReward`,
  `HasCondIndepEvidenceReward`.
* `main.tex:450-491`: `crraUtility`,
  `postTrialWealth`, `expectedOptInUtility`, `OptsIn`.
* `main.tex:514-516`: `bayesFDR`, `posteriorAltProb`.
* `main.tex:858-861`: `mixturePrior`, `eq_mixturePrior_cond`,
  `eq_mixturePrior_dirac_of_singletons`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for theorem-level discrepancies.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2412_16452

universe u v

/-! ### Hypothesis space partition and prior distributions -/

/-- A measurable binary hypothesis partition `Θ = Θ₀ ∪ Θ₁` into a null set `nullSet` (`Θ₀`) and a
disjoint alternative set `altSet` (`Θ₁`). -/
@[ext]
structure HypothesisPartition (Θ : Type u) [MeasurableSpace Θ] where
  /-- Null parameter set `Θ₀` representing ineffective proposals. -/
  nullSet : Set Θ
  /-- Alternative parameter set `Θ₁` representing effective proposals. -/
  altSet : Set Θ
  /-- Measurability of the null set `Θ₀`. -/
  measurableSet_nullSet : MeasurableSet nullSet
  /-- Measurability of the alternative set `Θ₁`. -/
  measurableSet_altSet : MeasurableSet altSet
  /-- Disjointness of `Θ₀` and `Θ₁`. -/
  disjoint : Disjoint nullSet altSet
  /-- Exhaustiveness `Θ₀ ∪ Θ₁ = Θ`. -/
  union_eq_univ : nullSet ∪ altSet = univ

namespace HypothesisPartition

variable {Θ : Type u} [MeasurableSpace Θ] (H : HypothesisPartition Θ)

/-- The null and alternative sets are set-theoretic complements. -/
theorem isCompl : IsCompl H.nullSet H.altSet :=
  ⟨H.disjoint, codisjoint_iff.mpr H.union_eq_univ⟩

theorem altSet_eq_compl : H.altSet = H.nullSetᶜ :=
  H.isCompl.symm.eq_compl

theorem nullSet_eq_compl : H.nullSet = H.altSetᶜ :=
  H.isCompl.eq_compl

@[simp]
theorem mem_altSet_iff {θ : Θ} : θ ∈ H.altSet ↔ θ ∉ H.nullSet := by
  rw [H.altSet_eq_compl, mem_compl_iff]

/-- Canonical binary partition on `Bool` with null `{false}` and alternative `{true}`. -/
def twoPoint : HypothesisPartition Bool where
  nullSet := {false}
  altSet := {true}
  measurableSet_nullSet := MeasurableSet.singleton false
  measurableSet_altSet := MeasurableSet.singleton true
  disjoint := by simp
  union_eq_univ := by ext b; cases b <;> simp

@[simp]
theorem twoPoint_nullSet : (twoPoint : HypothesisPartition Bool).nullSet = {false} := by rfl

@[simp]
theorem twoPoint_altSet : (twoPoint : HypothesisPartition Bool).altSet = {true} := by rfl

/-- In a simple-versus-simple partition `Θ₀ = {θ₀}`, `Θ₁ = {θ₁}`, every singleton in `Θ` is
measurable. -/
theorem measurableSingletonClass_of_singletons {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀})
    (h₁ : H.altSet = {θ₁}) : MeasurableSingletonClass Θ := by
  refine ⟨fun θ ↦ ?_⟩
  have huniv : θ ∈ ({θ₀} : Set Θ) ∪ {θ₁} := by
    have h := H.union_eq_univ
    rw [h₀, h₁] at h
    simp [h]
  rcases huniv with rfl | rfl
  · exact h₀ ▸ H.measurableSet_nullSet
  · exact h₁ ▸ H.measurableSet_altSet

/-- Prior null probability `q₀ = Q(θ ∈ Θ₀)` under a prior `Q` on `Θ`. -/
def priorNullProb (Q : Measure Θ) : ℝ :=
  Q.real H.nullSet

theorem priorNullProb_def (Q : Measure Θ) : H.priorNullProb Q = Q.real H.nullSet := by rfl

/-- Prior alternative probability `Q(θ ∈ Θ₁)` under a prior `Q` on `Θ`. -/
def priorAltProb (Q : Measure Θ) : ℝ :=
  Q.real H.altSet

theorem priorAltProb_def (Q : Measure Θ) : H.priorAltProb Q = Q.real H.altSet := by rfl

theorem priorNullProb_nonneg (Q : Measure Θ) : 0 ≤ H.priorNullProb Q := by
  rw [priorNullProb_def]
  exact measureReal_nonneg

theorem priorNullProb_le_one (Q : Measure Θ) [IsProbabilityMeasure Q] :
    H.priorNullProb Q ≤ 1 := by
  rw [priorNullProb_def]
  exact measureReal_le_one

theorem priorNullProb_mem_Icc (Q : Measure Θ) [IsProbabilityMeasure Q] :
    H.priorNullProb Q ∈ Icc 0 1 :=
  ⟨H.priorNullProb_nonneg Q, H.priorNullProb_le_one Q⟩

theorem priorAltProb_eq_one_sub (Q : Measure Θ) [IsProbabilityMeasure Q] :
    H.priorAltProb Q = 1 - H.priorNullProb Q := by
  rw [priorAltProb_def, priorNullProb_def, H.altSet_eq_compl, Measure.real, Measure.real,
    prob_compl_eq_one_sub H.measurableSet_nullSet,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

end HypothesisPartition

/-- Two-component mixture prior `q₀ • Q₀ + (1 - q₀) • Q₁` over `Θ`. -/
def mixturePrior {Θ : Type u} [MeasurableSpace Θ] (q₀ : ℝ) (Q₀ Q₁ : Measure Θ) : Measure Θ :=
  ENNReal.ofReal q₀ • Q₀ + ENNReal.ofReal (1 - q₀) • Q₁

theorem mixturePrior_def {Θ : Type u} [MeasurableSpace Θ] (q₀ : ℝ) (Q₀ Q₁ : Measure Θ) :
    mixturePrior q₀ Q₀ Q₁ = ENNReal.ofReal q₀ • Q₀ + ENNReal.ofReal (1 - q₀) • Q₁ := by rfl

@[simp]
theorem mixturePrior_zero {Θ : Type u} [MeasurableSpace Θ] (Q₀ Q₁ : Measure Θ) :
    mixturePrior 0 Q₀ Q₁ = Q₁ := by
  simp [mixturePrior]

@[simp]
theorem mixturePrior_one {Θ : Type u} [MeasurableSpace Θ] (Q₀ Q₁ : Measure Θ) :
    mixturePrior 1 Q₀ Q₁ = Q₀ := by
  simp [mixturePrior]

@[simp]
theorem mixturePrior_apply {Θ : Type u} [MeasurableSpace Θ] (q₀ : ℝ) (Q₀ Q₁ : Measure Θ)
    (s : Set Θ) :
    mixturePrior q₀ Q₀ Q₁ s = ENNReal.ofReal q₀ * Q₀ s + ENNReal.ofReal (1 - q₀) * Q₁ s := by
  simp [mixturePrior]

/-- A mixture of two probability measures with mixing weight `q₀ ∈ [0, 1]` is a probability
measure. -/
theorem isProbabilityMeasure_mixturePrior {Θ : Type u} [MeasurableSpace Θ] {q₀ : ℝ}
    (hq₀ : q₀ ∈ Icc 0 1) (Q₀ Q₁ : Measure Θ) [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure Q₁] :
    IsProbabilityMeasure (mixturePrior q₀ Q₀ Q₁) := by
  constructor
  rw [mixturePrior_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hq₀.1 (sub_nonneg.mpr hq₀.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Real measure of a set under `mixturePrior q₀ Q₀ Q₁` when `q₀ ∈ [0, 1]` and `Q₀, Q₁` are finite
measures. -/
theorem mixturePrior_real_apply {Θ : Type u} [MeasurableSpace Θ] {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1)
    (Q₀ Q₁ : Measure Θ) [IsFiniteMeasure Q₀] [IsFiniteMeasure Q₁] (s : Set Θ) :
    (mixturePrior q₀ Q₀ Q₁).real s = q₀ * Q₀.real s + (1 - q₀) * Q₁.real s := by
  have h1 : ENNReal.ofReal q₀ * Q₀ s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₀ s)
  have h2 : ENNReal.ofReal (1 - q₀) * Q₁ s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₁ s)
  rw [Measure.real, mixturePrior_apply, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hq₀.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq₀.2), Measure.real, Measure.real]

/-- Bochner expectation under `mixturePrior q₀ Q₀ Q₁`. -/
theorem integral_mixturePrior {Θ : Type u} [MeasurableSpace Θ] {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1)
    {Q₀ Q₁ : Measure Θ} {f : Θ → ℝ} (hf₀ : Integrable f Q₀) (hf₁ : Integrable f Q₁) :
    ∫ θ, f θ ∂(mixturePrior q₀ Q₀ Q₁) =
      q₀ * (∫ θ, f θ ∂Q₀) + (1 - q₀) * (∫ θ, f θ ∂Q₁) := by
  rw [mixturePrior_def,
    integral_add_measure (hf₀.smul_measure ENNReal.ofReal_ne_top)
      (hf₁.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hq₀.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq₀.2),
    smul_eq_mul, smul_eq_mul]

/-- Joint law `(mixturePrior q₀ Q₀ Q₁) ⊗ₘ P` expands as `q₀ • (Q₀ ⊗ₘ P) + (1 - q₀) • (Q₁ ⊗ₘ P)`. -/
theorem compProd_mixturePrior {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (q₀ : ℝ) (Q₀ Q₁ : Measure Θ) [SFinite Q₀] [SFinite Q₁] (P : Kernel Θ Ω) [IsSFiniteKernel P] :
    mixturePrior q₀ Q₀ Q₁ ⊗ₘ P =
      ENNReal.ofReal q₀ • (Q₀ ⊗ₘ P) + ENNReal.ofReal (1 - q₀) • (Q₁ ⊗ₘ P) := by
  rw [mixturePrior_def, Measure.compProd_add_left, Measure.compProd_smul_left,
    Measure.compProd_smul_left]

/-- If `Q₀` is supported on `Θ₀` and `Q₁` is supported on `Θ₁`, the prior null probability of
`mixturePrior q₀ Q₀ Q₁` equals `q₀`. -/
theorem priorNullProb_mixturePrior {Θ : Type u} [MeasurableSpace Θ] (H : HypothesisPartition Θ)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (Q₀ Q₁ : Measure Θ) [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure Q₁] (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1) :
    H.priorNullProb (mixturePrior q₀ Q₀ Q₁) = q₀ := by
  have hQ₁_null : Q₁ H.nullSet = 0 := by
    have h_le : Q₁ H.nullSet + Q₁ H.altSet ≤ 1 := by
      rw [← measure_union H.disjoint H.measurableSet_altSet, H.union_eq_univ, measure_univ]
    rw [hQ₁] at h_le
    exact nonpos_iff_eq_zero.mp <|
      (ENNReal.add_le_add_iff_right (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp (by simpa using h_le)
  rw [HypothesisPartition.priorNullProb_def, mixturePrior_real_apply hq₀ Q₀ Q₁ H.nullSet]
  simp [Measure.real, hQ₀, hQ₁_null]

/-- Canonical mixture decomposition `Q = q₀ • Q[|Θ₀] + (1 - q₀) • Q[|Θ₁]` of any probability
measure on `Θ`. -/
theorem eq_mixturePrior_cond {Θ : Type u} [MeasurableSpace Θ] (H : HypothesisPartition Θ)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    Q = mixturePrior (H.priorNullProb Q) (Q[|H.nullSet]) (Q[|H.altSet]) := by
  ext s hs
  rw [mixturePrior_apply, H.altSet_eq_compl]
  have hq₀ : ENNReal.ofReal (H.priorNullProb Q) = Q H.nullSet := by
    rw [HypothesisPartition.priorNullProb_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top Q H.nullSet)]
  have hq₁ : ENNReal.ofReal (1 - H.priorNullProb Q) = Q H.nullSetᶜ := by
    rw [← H.altSet_eq_compl, ← H.priorAltProb_eq_one_sub Q, HypothesisPartition.priorAltProb_def,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q H.altSet)]
  rw [hq₀, hq₁, mul_comm (Q H.nullSet), mul_comm (Q H.nullSetᶜ),
    cond_mul_eq_inter H.measurableSet_nullSet s Q,
    cond_mul_eq_inter H.measurableSet_nullSet.compl s Q,
    inter_comm H.nullSet s, inter_comm H.nullSetᶜ s, ← sdiff_eq,
    measure_inter_add_sdiff s H.measurableSet_nullSet]

/-- In a simple-versus-simple partition `Θ₀ = {θ₀}`, `Θ₁ = {θ₁}`, every probability measure `Q` on
`Θ` decomposes as `mixturePrior (H.priorNullProb Q) (Measure.dirac θ₀) (Measure.dirac θ₁)`. -/
theorem eq_mixturePrior_dirac_of_singletons {Θ : Type u} [MeasurableSpace Θ]
    (H : HypothesisPartition Θ) {θ₀ θ₁ : Θ} (h₀ : H.nullSet = {θ₀}) (h₁ : H.altSet = {θ₁})
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    Q = mixturePrior (H.priorNullProb Q) (Measure.dirac θ₀) (Measure.dirac θ₁) := by
  ext s hs
  rw [mixturePrior_apply, Measure.dirac_apply' θ₀ hs, Measure.dirac_apply' θ₁ hs]
  have hq₀ : ENNReal.ofReal (H.priorNullProb Q) = Q {θ₀} := by
    rw [HypothesisPartition.priorNullProb_def, h₀, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top Q {θ₀})]
  have hq₁ : ENNReal.ofReal (1 - H.priorNullProb Q) = Q {θ₁} := by
    rw [← H.priorAltProb_eq_one_sub Q, HypothesisPartition.priorAltProb_def, h₁, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top Q {θ₁})]
  have huniv : ({θ₀} : Set Θ) ∪ {θ₁} = univ := by
    simpa [h₀, h₁] using H.union_eq_univ
  have hdisj : Disjoint (s ∩ {θ₀}) (s ∩ {θ₁}) := by
    refine H.disjoint.mono ?_ ?_ <;> simp [h₀, h₁]
  have hm₁ : MeasurableSet ({θ₁} : Set Θ) := h₁ ▸ H.measurableSet_altSet
  have hs_union : s = (s ∩ {θ₀}) ∪ (s ∩ {θ₁}) := by
    rw [← inter_union_distrib_left, huniv, inter_univ]
  conv_lhs => rw [hs_union]
  rw [measure_union hdisj (hs.inter hm₁), hq₀, hq₁]
  congr 1
  · by_cases hmem₀ : θ₀ ∈ s
    · have hsub : s ∩ {θ₀} = {θ₀} := inter_eq_right.mpr (singleton_subset_iff.mpr hmem₀)
      rw [hsub]
      simp [hmem₀]
    · have hsub : s ∩ {θ₀} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro hxs rfl
        exact hmem₀ hxs
      rw [hsub]
      simp [hmem₀]
  · by_cases hmem₁ : θ₁ ∈ s
    · have hsub : s ∩ {θ₁} = {θ₁} := inter_eq_right.mpr (singleton_subset_iff.mpr hmem₁)
      rw [hsub]
      simp [hmem₁]
    · have hsub : s ∩ {θ₁} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro hxs rfl
        exact hmem₁ hxs
      rw [hsub]
      simp [hmem₁]

/-! ### Evidence, approval sets, and reward regularity conditions -/

/-- Sample-space event `{ω | X ω ≤ τ}` where the principal approves at threshold `τ`. -/
def approvalSet {Ω : Type v} (X : Ω → ℝ) (τ : ℝ) : Set Ω :=
  {ω | X ω ≤ τ}

theorem approvalSet_def {Ω : Type v} (X : Ω → ℝ) (τ : ℝ) :
    approvalSet X τ = {ω | X ω ≤ τ} := by rfl

@[simp]
theorem mem_approvalSet_iff {Ω : Type v} {X : Ω → ℝ} {τ : ℝ} {ω : Ω} :
    ω ∈ approvalSet X τ ↔ X ω ≤ τ := by rfl

theorem approvalSet_eq_preimage {Ω : Type v} (X : Ω → ℝ) (τ : ℝ) :
    approvalSet X τ = X ⁻¹' Iic τ := by rfl

theorem measurableSet_approvalSet {Ω : Type v} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) (τ : ℝ) : MeasurableSet (approvalSet X τ) :=
  hX measurableSet_Iic

theorem approvalSet_mono {Ω : Type v} (X : Ω → ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    approvalSet X τ₁ ⊆ approvalSet X τ₂ :=
  fun _ hω ↦ le_trans hω hτ

/-- Joint event `univ ×ˢ approvalSet X τ` on `Θ × Ω` representing approval by the principal. -/
def jointApprovalSet (Θ : Type u) {Ω : Type v} (X : Ω → ℝ) (τ : ℝ) : Set (Θ × Ω) :=
  univ ×ˢ approvalSet X τ

theorem jointApprovalSet_def (Θ : Type u) {Ω : Type v} (X : Ω → ℝ) (τ : ℝ) :
    jointApprovalSet Θ X τ = univ ×ˢ approvalSet X τ := by rfl

@[simp]
theorem mem_jointApprovalSet_iff {Θ : Type u} {Ω : Type v} {X : Ω → ℝ} {τ : ℝ} {z : Θ × Ω} :
    z ∈ jointApprovalSet Θ X τ ↔ X z.2 ≤ τ := by
  simp [jointApprovalSet]

theorem measurableSet_jointApprovalSet {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    MeasurableSet (jointApprovalSet Θ X τ) :=
  MeasurableSet.univ.prod (measurableSet_approvalSet hX τ)

/-- Joint null event `Θ₀ ×ˢ univ` on `Θ × Ω`. -/
def jointNullSet {Θ : Type u} [MeasurableSpace Θ] (Ω : Type v) (H : HypothesisPartition Θ) :
    Set (Θ × Ω) :=
  H.nullSet ×ˢ univ

theorem jointNullSet_def {Θ : Type u} [MeasurableSpace Θ] (Ω : Type v)
    (H : HypothesisPartition Θ) :
    jointNullSet Ω H = H.nullSet ×ˢ univ := by rfl

@[simp]
theorem mem_jointNullSet_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    {H : HypothesisPartition Θ} {z : Θ × Ω} :
    z ∈ jointNullSet Ω H ↔ z.1 ∈ H.nullSet := by
  simp [jointNullSet]

theorem measurableSet_jointNullSet {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) :
    MeasurableSet (jointNullSet Ω H) :=
  H.measurableSet_nullSet.prod MeasurableSet.univ

/-- Joint alternative event `Θ₁ ×ˢ univ` on `Θ × Ω`. -/
def jointAltSet {Θ : Type u} [MeasurableSpace Θ] (Ω : Type v) (H : HypothesisPartition Θ) :
    Set (Θ × Ω) :=
  H.altSet ×ˢ univ

theorem jointAltSet_def {Θ : Type u} [MeasurableSpace Θ] (Ω : Type v)
    (H : HypothesisPartition Θ) :
    jointAltSet Ω H = H.altSet ×ˢ univ := by rfl

@[simp]
theorem mem_jointAltSet_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    {H : HypothesisPartition Θ} {z : Θ × Ω} :
    z ∈ jointAltSet Ω H ↔ z.1 ∈ H.altSet := by
  simp [jointAltSet]

theorem measurableSet_jointAltSet {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) :
    MeasurableSet (jointAltSet Ω H) :=
  H.measurableSet_altSet.prod MeasurableSet.univ

theorem jointAltSet_eq_compl {Θ : Type u} [MeasurableSpace Θ] (Ω : Type v)
    (H : HypothesisPartition Θ) :
    jointAltSet Ω H = (jointNullSet Ω H)ᶜ := by
  ext z
  simp [H.mem_altSet_iff]

/-- Pointwise approval probability `β_θ(τ) = P_θ(X ≤ τ)` at parameter `θ` and threshold `τ`. -/
def approvalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (X : Ω → ℝ) (θ : Θ) (τ : ℝ) : ℝ :=
  (P θ).real (approvalSet X τ)

theorem approvalProb_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (X : Ω → ℝ) (θ : Θ) (τ : ℝ) :
    approvalProb P X θ τ = (P θ).real (approvalSet X τ) := by rfl

theorem approvalProb_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (X : Ω → ℝ) (θ : Θ) (τ : ℝ) :
    0 ≤ approvalProb P X θ τ := by
  rw [approvalProb_def]
  exact measureReal_nonneg

theorem approvalProb_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] (X : Ω → ℝ) (θ : Θ) (τ : ℝ) :
    approvalProb P X θ τ ≤ 1 := by
  rw [approvalProb_def]
  exact measureReal_le_one

theorem approvalProb_mono {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) [IsMarkovKernel P] (X : Ω → ℝ) (θ : Θ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    approvalProb P X θ τ₁ ≤ approvalProb P X θ τ₂ := by
  rw [approvalProb_def, approvalProb_def]
  exact measureReal_mono (approvalSet_mono X hτ)

theorem measurable_approvalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    Measurable fun θ ↦ approvalProb P X θ τ :=
  (Kernel.measurable_coe P (measurableSet_approvalSet hX τ)).ennreal_toReal

theorem integrable_approvalProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) [IsMarkovKernel P] (Q : Measure Θ) [IsFiniteMeasure Q]
    {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    Integrable (fun θ ↦ approvalProb P X θ τ) Q := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_approvalProb P hX τ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (approvalProb_nonneg P X θ τ)]
    exact approvalProb_le_one P X θ τ

/-- Super-uniformity of the evidence variable `X` under the null hypothesis:
`P_θ(X ≤ τ) ≤ τ` for all `θ ∈ Θ₀` and `τ ∈ [0, 1]`. -/
def IsSuperUniformNull {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (X : Ω → ℝ) : Prop :=
  ∀ θ ∈ H.nullSet, ∀ τ ∈ Icc (0 : ℝ) 1, approvalProb P X θ τ ≤ τ

@[simp]
theorem isSuperUniformNull_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} {X : Ω → ℝ} :
    IsSuperUniformNull H P X ↔
      ∀ θ ∈ H.nullSet, ∀ τ ∈ Icc (0 : ℝ) 1, approvalProb P X θ τ ≤ τ := by rfl

theorem IsSuperUniformNull.approvalProb_zero {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} {X : Ω → ℝ}
    (h : IsSuperUniformNull H P X) {θ : Θ} (hθ : θ ∈ H.nullSet) :
    approvalProb P X θ 0 = 0 :=
  le_antisymm (h θ hθ 0 ⟨le_rfl, zero_le_one⟩) (approvalProb_nonneg P X θ 0)

/-- Non-dominating cost condition: `R` is integrable under every `P_θ` and `E_θ[R] ≥ C` for all
`θ ∈ Θ`. -/
def HasNonDominatingCost {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (R : Ω → ℝ) (C : ℝ) : Prop :=
  (∀ θ : Θ, Integrable R (P θ)) ∧ ∀ θ : Θ, C ≤ ∫ ω, R ω ∂(P θ)

@[simp]
theorem hasNonDominatingCost_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} {R : Ω → ℝ} {C : ℝ} :
    HasNonDominatingCost P R C ↔
      (∀ θ : Θ, Integrable R (P θ)) ∧ ∀ θ : Θ, C ≤ ∫ ω, R ω ∂(P θ) := by rfl

/-- Stochastic monotonicity of rewards between null and alternative parameters:
`P_{θ₀}(R ≥ r) ≤ P_{θ₁}(R ≥ r)` for all `θ₀ ∈ Θ₀`, `θ₁ ∈ Θ₁`, and `r ∈ ℝ`. -/
def IsStochasticallyMonotoneReward {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (R : Ω → ℝ) : Prop :=
  ∀ θ₀ ∈ H.nullSet, ∀ θ₁ ∈ H.altSet, ∀ r : ℝ,
    (P θ₀) {ω | r ≤ R ω} ≤ (P θ₁) {ω | r ≤ R ω}

@[simp]
theorem isStochasticallyMonotoneReward_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} {R : Ω → ℝ} :
    IsStochasticallyMonotoneReward H P R ↔
      ∀ θ₀ ∈ H.nullSet, ∀ θ₁ ∈ H.altSet, ∀ r : ℝ,
        (P θ₀) {ω | r ≤ R ω} ≤ (P θ₁) {ω | r ≤ R ω} := by rfl

/-- Conditional independence `X ⟂ R | θ` of evidence `X` and reward `R` under `P_θ` for every
parameter `θ ∈ Θ`. -/
def HasCondIndepEvidenceReward {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (X R : Ω → ℝ) : Prop :=
  ∀ θ : Θ, IndepFun X R (P θ)

@[simp]
theorem hasCondIndepEvidenceReward_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {P : Kernel Θ Ω} {X R : Ω → ℝ} :
    HasCondIndepEvidenceReward P X R ↔ ∀ θ : Θ, IndepFun X R (P θ) := by rfl

/-- Conditional independence `X ⟂ R | θ` implies conditional independence of the principal's
binary approval decision `I(X ≤ τ)` and the reward `R` given `θ`. -/
theorem HasCondIndepEvidenceReward.indepFun_approvalIndicator {Θ : Type u} [MeasurableSpace Θ]
    {Ω : Type v} [MeasurableSpace Ω] {P : Kernel Θ Ω} {X R : Ω → ℝ}
    (hIndep : HasCondIndepEvidenceReward P X R) (τ : ℝ) (θ : Θ) :
    IndepFun ((approvalSet X τ).indicator (1 : Ω → ℝ)) R (P θ) := by
  have heq : (approvalSet X τ).indicator (1 : Ω → ℝ) = ((Iic τ).indicator (1 : ℝ → ℝ)) ∘ X := by
    ext ω
    by_cases h : X ω ≤ τ <;> simp [approvalSet, h]
  rw [heq]
  exact (hIndep θ).comp (measurable_one.indicator measurableSet_Iic) measurable_id

/-! ### Constant relative risk aversion (CRRA) utility family -/

/-- Constant relative risk aversion (CRRA) utility family `U_γ(w)`:
`log w` when `γ = 1`, and `w^{1 - γ} / (1 - γ)` otherwise. -/
def crraUtility (γ w : ℝ) : ℝ :=
  if γ = 1 then Real.log w else w ^ (1 - γ) / (1 - γ)

theorem crraUtility_def (γ w : ℝ) :
    crraUtility γ w = if γ = 1 then Real.log w else w ^ (1 - γ) / (1 - γ) := by rfl

@[simp]
theorem crraUtility_one (w : ℝ) : crraUtility 1 w = Real.log w := by
  simp [crraUtility]

theorem crraUtility_of_ne_one {γ : ℝ} (hγ : γ ≠ 1) (w : ℝ) :
    crraUtility γ w = w ^ (1 - γ) / (1 - γ) := by
  simp [crraUtility, hγ]

@[simp]
theorem crraUtility_zero (w : ℝ) : crraUtility 0 w = w := by
  simp [crraUtility, Real.rpow_one]

/-- For every risk parameter `γ ≤ 1`, `crraUtility γ` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_crraUtility {γ : ℝ} (hγ : γ ≤ 1) :
    MonotoneOn (crraUtility γ) (Ioi 0) := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · intro x hx y _ hxy
    simp only [crraUtility_one]
    exact Real.log_le_log hx hxy
  · intro x hx y _ hxy
    rw [crraUtility_of_ne_one (ne_of_lt hlt), crraUtility_of_ne_one (ne_of_lt hlt)]
    have hpos : 0 < 1 - γ := sub_pos.mpr hlt
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (le_of_lt hx) hxy (le_of_lt hpos)) (le_of_lt hpos)

/-- For every risk-aversion parameter `γ ∈ [0, 1]`, `crraUtility γ` is concave on `(0, ∞)`. -/
theorem concaveOn_crraUtility {γ : ℝ} (hγ : γ ∈ Icc 0 1) :
    ConcaveOn ℝ (Ioi 0) (crraUtility γ) := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · exact (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).congr
      fun w _ ↦ (crraUtility_one w).symm
  · have hpos : 0 < 1 - γ := sub_pos.mpr hlt
    have hle1 : 1 - γ ≤ 1 := by linarith [hγ.1]
    have hconc_Ici : ConcaveOn ℝ (Ici 0) (fun w : ℝ ↦ w ^ (1 - γ)) :=
      Real.concaveOn_rpow (le_of_lt hpos) hle1
    have hconc_Ioi : ConcaveOn ℝ (Ioi 0) (fun w : ℝ ↦ w ^ (1 - γ)) :=
      hconc_Ici.subset Ioi_subset_Ici_self (convex_Ioi 0)
    have hsmul : ConcaveOn ℝ (Ioi 0) (fun w : ℝ ↦ (1 - γ)⁻¹ • w ^ (1 - γ)) :=
      hconc_Ioi.smul (inv_nonneg.mpr (le_of_lt hpos))
    refine hsmul.congr ?_
    intro w _
    dsimp
    rw [crraUtility_of_ne_one (ne_of_lt hlt), div_eq_inv_mul]

/-! ### Agent wealth, opt-in expected utility, and Bayes FDR -/

/-- Final wealth `W₀ + R ω · I(X ω ≤ τ) - C` of an agent who opts in at threshold `τ`. -/
def postTrialWealth {Ω : Type v} (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ) (ω : Ω) : ℝ :=
  W₀ + R ω * (approvalSet X τ).indicator 1 ω - C

theorem postTrialWealth_def {Ω : Type v} (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ) (ω : Ω) :
    postTrialWealth W₀ C X R τ ω = W₀ + R ω * (approvalSet X τ).indicator 1 ω - C := by rfl

theorem postTrialWealth_of_le {Ω : Type v} (W₀ C : ℝ) (X R : Ω → ℝ) {τ : ℝ} {ω : Ω}
    (h : X ω ≤ τ) :
    postTrialWealth W₀ C X R τ ω = W₀ + R ω - C := by
  simp [postTrialWealth, approvalSet, h]

theorem postTrialWealth_of_gt {Ω : Type v} (W₀ C : ℝ) (X R : Ω → ℝ) {τ : ℝ} {ω : Ω}
    (h : τ < X ω) :
    postTrialWealth W₀ C X R τ ω = W₀ - C := by
  have hnle : ¬ X ω ≤ τ := not_le.mpr h
  simp [postTrialWealth, approvalSet, hnle]

/-- Pointwise decomposition of utility after opting in:
`U(W₀ + R I(X ≤ τ) - C) = U(W₀ - C) + I(X ≤ τ) · (U(W₀ + R - C) - U(W₀ - C))`. -/
theorem util_postTrialWealth_eq {Ω : Type v} (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ)
    (ω : Ω) :
    U (postTrialWealth W₀ C X R τ ω) =
      U (W₀ - C) + (approvalSet X τ).indicator 1 ω * (U (W₀ + R ω - C) - U (W₀ - C)) := by
  by_cases h : X ω ≤ τ
  · simp [postTrialWealth_of_le W₀ C X R h, approvalSet, h]
  · simp [postTrialWealth, approvalSet, h]

/-- Agent's expected utility `E_{Q ⊗ₘ P}[U(W₀ + R I(X ≤ τ) - C)]` from opting in at threshold
`τ`. -/
def expectedOptInUtility {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ) : ℝ :=
  ∫ z, U (postTrialWealth W₀ C X R τ z.2) ∂(Q ⊗ₘ P)

theorem expectedOptInUtility_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (P : Kernel Θ Ω) (Q : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ)
    (X R : Ω → ℝ) (τ : ℝ) :
    expectedOptInUtility P Q U W₀ C X R τ =
      ∫ z, U (postTrialWealth W₀ C X R τ z.2) ∂(Q ⊗ₘ P) := by rfl

/-- Utility-maximizing participation predicate: an agent with prior `Q` opts in at threshold `τ`
iff `E[U(W₀ + R I(X ≤ τ) - C)] ≥ U(W₀)`. -/
def OptsIn {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (P : Kernel Θ Ω) (Q : Measure Θ) (U : ℝ → ℝ) (W₀ C : ℝ) (X R : Ω → ℝ) (τ : ℝ) : Prop :=
  U W₀ ≤ expectedOptInUtility P Q U W₀ C X R τ

@[simp]
theorem optsIn_iff {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {P : Kernel Θ Ω} {Q : Measure Θ} {U : ℝ → ℝ} {W₀ C : ℝ} {X R : Ω → ℝ} {τ : ℝ} :
    OptsIn P Q U W₀ C X R τ ↔ U W₀ ≤ expectedOptInUtility P Q U W₀ C X R τ := by rfl

/-- Bayes false discovery rate (posterior null probability given approval):
`P_{Q ⊗ₘ P}(θ ∈ Θ₀ | X ≤ τ)`. -/
def bayesFDR {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (X : Ω → ℝ) (τ : ℝ) : ℝ :=
  ((Q ⊗ₘ P)[|jointApprovalSet Θ X τ]).real (jointNullSet Ω H)

theorem bayesFDR_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (X : Ω → ℝ) (τ : ℝ) :
    bayesFDR H P Q X τ = ((Q ⊗ₘ P)[|jointApprovalSet Θ X τ]).real (jointNullSet Ω H) := by rfl

/-- Posterior alternative probability given approval: `P_{Q ⊗ₘ P}(θ ∈ Θ₁ | X ≤ τ)`. -/
def posteriorAltProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (X : Ω → ℝ) (τ : ℝ) : ℝ :=
  ((Q ⊗ₘ P)[|jointApprovalSet Θ X τ]).real (jointAltSet Ω H)

theorem posteriorAltProb_def {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (X : Ω → ℝ) (τ : ℝ) :
    posteriorAltProb H P Q X τ =
      ((Q ⊗ₘ P)[|jointApprovalSet Θ X τ]).real (jointAltSet Ω H) := by rfl

theorem bayesFDR_nonneg {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (X : Ω → ℝ) (τ : ℝ) :
    0 ≤ bayesFDR H P Q X τ := by
  rw [bayesFDR_def H P Q X τ]
  exact measureReal_nonneg

theorem bayesFDR_le_one {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ) (X : Ω → ℝ) (τ : ℝ) :
    bayesFDR H P Q X τ ≤ 1 := by
  rw [bayesFDR_def H P Q X τ]
  exact measureReal_le_one

/-- When the approval event has positive joint probability, posterior null and posterior
alternative probabilities sum to `1`. -/
theorem bayesFDR_add_posteriorAltProb {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] (H : HypothesisPartition Θ) (P : Kernel Θ Ω) [IsMarkovKernel P]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (X : Ω → ℝ) (τ : ℝ)
    (happ : (Q ⊗ₘ P) (jointApprovalSet Θ X τ) ≠ 0) :
    bayesFDR H P Q X τ + posteriorAltProb H P Q X τ = 1 := by
  have : IsProbabilityMeasure ((Q ⊗ₘ P)[|jointApprovalSet Θ X τ]) :=
    cond_isProbabilityMeasure happ
  rw [bayesFDR_def, posteriorAltProb_def, jointAltSet_eq_compl, Measure.real, Measure.real,
    prob_compl_eq_one_sub (measurableSet_jointNullSet H),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, add_sub_cancel]

/-- Bayes' rule expression for `bayesFDR`:
`(Q ⊗ₘ P).real (Θ₀ ×ˢ {X ≤ τ}) / (Q ⊗ₘ P).real (univ ×ˢ {X ≤ τ})`. -/
theorem bayesFDR_eq_div {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    (H : HypothesisPartition Θ) (P : Kernel Θ Ω) (Q : Measure Θ)
    {X : Ω → ℝ} (hX : Measurable X) (τ : ℝ) :
    bayesFDR H P Q X τ =
      (Q ⊗ₘ P).real (H.nullSet ×ˢ approvalSet X τ) /
        (Q ⊗ₘ P).real (jointApprovalSet Θ X τ) := by
  rw [bayesFDR_def, Measure.real, cond_apply (measurableSet_jointApprovalSet hX τ)]
  have hinter : jointApprovalSet Θ X τ ∩ jointNullSet Ω H = H.nullSet ×ˢ approvalSet X τ := by
    ext z; simp [jointApprovalSet, jointNullSet, and_comm]
  rw [hinter, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, Measure.real, Measure.real]

end Papers.arxiv_2412_16452
