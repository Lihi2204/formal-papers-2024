module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Bernoulli
import TauCeti.Probability.Quantile

/-!
# Risk Measures and the Standard Risk Coefficient (`arXiv:2412.17257`, Section 2)

This module formalizes the finite-second-moment probability domain `M₂` on `ℝ^{Nd}`, law-invariant
families of risk measures, the four risk-measure axioms (translation invariance, positive
homogeneity, monotonicity, and `L²`-closedness), the standard risk coefficient `α`, and
Assumption 1, together with the Baire-category proof that the defining supremum set of `α` is
bounded above, risk-measure calculus lemmas, two-point Bernoulli estimates, and Gallego's (1992)
upper bound on the expected positive part — all proved under standard Lean axioms.

## Main declarations

* `DemandVec`, `nonnegDemandSet`, `IsFiniteSecondMomentProb`: the Euclidean demand space
  `ℝ^{Nd}`, the nonnegative orthant, and the class `M₂` of finite-second-moment laws.
* `RiskFamily`, `IsLawInvariantRisk`, `IsTranslationInvariantOnL2`, `IsPosHomogeneousOnL2`,
  `IsMonotonicOnL2`, `IsL2Closed`: risk-measure family properties (Definitions 1 and 2).
* `standardRiskCoeffSet`, `standardRiskCoeff`, `RiskMeasureAssumption`: the standard risk
  coefficient `α` (Definition 3) and Assumption 1.
* `bddAbove_standardRiskCoeffSet`: proof via the Baire Category Theorem on `Lp ℝ 2 P₀` and
  inverse transform sampling (`Measure.map_quantile_volume_Ioo`) that `standardRiskCoeffSet ρ` is
  bounded above.
* `rho_le_mean_add_alpha_mul_std`, `rho_le_mean_add_alpha_mul_bound`: mean–standard-deviation
  upper bounds for any risk measure satisfying Assumption 1.
* `gallego_posPart_integral_le`, `gallego_posPart_integral_le_of_var_le`: Gallego's (1992) upper
  bound on `𝔼[max 0 Z]`.
* `expectationRisk`, `riskMeasureAssumption_expectationRisk`, `standardRiskCoeff_expectationRisk`:
  non-vacuity sanity witness via expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2412_17257

/-! ### Demand space and finite-second-moment probability laws (`M₂`) -/

/-- The `Nd`-dimensional Euclidean demand space `ℝ^{Nd}`. -/
abbrev DemandVec (Nd : ℕ) := EuclideanSpace ℝ (Fin Nd)

/-- The nonnegative demand orthant `ℝ_+^{Nd}`. -/
def nonnegDemandSet (Nd : ℕ) : Set (DemandVec Nd) := {d | ∀ i, 0 ≤ d i}

theorem nonnegDemandSet_def (Nd : ℕ) : nonnegDemandSet Nd = {d | ∀ i, 0 ≤ d i} := rfl

@[simp, grind =]
theorem mem_nonnegDemandSet_iff {Nd : ℕ} {d : DemandVec Nd} :
    d ∈ nonnegDemandSet Nd ↔ ∀ i, 0 ≤ d i := Iff.rfl

theorem measurableSet_nonnegDemandSet (Nd : ℕ) : MeasurableSet (nonnegDemandSet Nd) := by
  have hset : nonnegDemandSet Nd = ⋂ i : Fin Nd, {d : DemandVec Nd | 0 ≤ d i} := by
    ext d; simp
  rw [hset]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).measurableSet

theorem nonnegDemandSet_zero (Nd : ℕ) : (0 : DemandVec Nd) ∈ nonnegDemandSet Nd :=
  fun _ ↦ le_rfl

/-- A probability distribution on `DemandVec Nd` belongs to `M₂` when it is a probability measure
with finite second moment. -/
def IsFiniteSecondMomentProb {Nd : ℕ} (P : Measure (DemandVec Nd)) : Prop :=
  IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P

theorem isFiniteSecondMomentProb_def {Nd : ℕ} (P : Measure (DemandVec Nd)) :
    IsFiniteSecondMomentProb P = (IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P) := rfl

theorem isFiniteSecondMomentProb_iff {Nd : ℕ} (P : Measure (DemandVec Nd)) :
    IsFiniteSecondMomentProb P ↔ IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P := Iff.rfl

theorem isFiniteSecondMomentProb_iff_memLp_id {Nd : ℕ} (P : Measure (DemandVec Nd)) :
    IsFiniteSecondMomentProb P ↔ IsProbabilityMeasure P ∧ MemLp id 2 P := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.memLp_id⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, TauCeti.hasFiniteMoment_def.mpr
    ⟨0, (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable h2.aestronglyMeasurable
      (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).mpr h2⟩⟩⟩

namespace IsFiniteSecondMomentProb

theorem isProbabilityMeasure {Nd : ℕ} {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) : IsProbabilityMeasure P := hP.1

theorem hasFiniteMoment {Nd : ℕ} {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) : TauCeti.HasFiniteMoment 2 P := hP.2

theorem memLp_id {Nd : ℕ} {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) : MemLp id 2 P :=
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  hP.hasFiniteMoment.memLp_id

theorem memLp_coord {Nd : ℕ} {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) (i : Fin Nd) : MemLp (fun d ↦ d i) 2 P := by
  refine hP.memLp_id.of_le_mul (c := 1) (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    (.of_forall fun d ↦ ?_)
  simpa only [one_mul, id_eq] using PiLp.norm_apply_le d i

theorem integrable_coord {Nd : ℕ} {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) (i : Fin Nd) : Integrable (fun d ↦ d i) P :=
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  (hP.memLp_coord i).integrable one_le_two

theorem integrable_sq_coord {Nd : ℕ} {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) (i : Fin Nd) : Integrable (fun d ↦ d i ^ 2) P :=
  (hP.memLp_coord i).integrable_sq

end IsFiniteSecondMomentProb

theorem isFiniteSecondMomentProb_dirac {Nd : ℕ} (d₀ : DemandVec Nd) :
    IsFiniteSecondMomentProb (Measure.dirac d₀) :=
  ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 2 d₀⟩

theorem isFiniteSecondMomentProb_bernoulliMeasure {Nd : ℕ}
    (d₁ d₂ : DemandVec Nd) (t : unitInterval) :
    IsFiniteSecondMomentProb (ProbabilityTheory.bernoulliMeasure d₁ d₂ t) :=
  ⟨inferInstance, TauCeti.hasFiniteMoment_bernoulliMeasure 2 d₁ d₂ t⟩

/-! ### Risk measure families, properties, and standard risk coefficient -/

/-- A family of risk measures `{ρ_P}` indexed by probability distributions on `DemandVec Nd`. -/
abbrev RiskFamily (Nd : ℕ) := Measure (DemandVec Nd) → (DemandVec Nd → ℝ) → ℝ

/-- Definition 1: a family of risk measures is law-invariant if `ρ P₁ ℓ₁ = ρ P₂ ℓ₂` whenever
`ℓ₁` under `P₁` and `ℓ₂` under `P₂` induce the same pushforward law on `ℝ`. -/
def IsLawInvariantRisk {Nd : ℕ} (ρ : RiskFamily Nd) : Prop :=
  ∀ ⦃P₁ P₂ : Measure (DemandVec Nd)⦄,
    IsFiniteSecondMomentProb P₁ → IsFiniteSecondMomentProb P₂ →
    ∀ ⦃ℓ₁ ℓ₂ : DemandVec Nd → ℝ⦄, Measurable ℓ₁ → MemLp ℓ₁ 2 P₁ →
      Measurable ℓ₂ → MemLp ℓ₂ 2 P₂ → P₁.map ℓ₁ = P₂.map ℓ₂ → ρ P₁ ℓ₁ = ρ P₂ ℓ₂

theorem isLawInvariantRisk_def {Nd : ℕ} (ρ : RiskFamily Nd) :
    IsLawInvariantRisk ρ = (∀ ⦃P₁ P₂ : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P₁ → IsFiniteSecondMomentProb P₂ →
      ∀ ⦃ℓ₁ ℓ₂ : DemandVec Nd → ℝ⦄, Measurable ℓ₁ → MemLp ℓ₁ 2 P₁ →
        Measurable ℓ₂ → MemLp ℓ₂ 2 P₂ → P₁.map ℓ₁ = P₂.map ℓ₂ → ρ P₁ ℓ₁ = ρ P₂ ℓ₂) := rfl

theorem isLawInvariantRisk_iff {Nd : ℕ} (ρ : RiskFamily Nd) :
    IsLawInvariantRisk ρ ↔ ∀ ⦃P₁ P₂ : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P₁ → IsFiniteSecondMomentProb P₂ →
      ∀ ⦃ℓ₁ ℓ₂ : DemandVec Nd → ℝ⦄, Measurable ℓ₁ → MemLp ℓ₁ 2 P₁ →
        Measurable ℓ₂ → MemLp ℓ₂ 2 P₂ → P₁.map ℓ₁ = P₂.map ℓ₂ → ρ P₁ ℓ₁ = ρ P₂ ℓ₂ := Iff.rfl

/-- Definition 2(i): translation invariance on measurable `L²(P)` random variables. -/
def IsTranslationInvariantOnL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : Prop :=
  ∀ ⦃Z : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P → ∀ t : ℝ, ρP (fun ω ↦ Z ω + t) = ρP Z + t

theorem isTranslationInvariantOnL2_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsTranslationInvariantOnL2 P ρP =
      (∀ ⦃Z : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P → ∀ t : ℝ, ρP (fun ω ↦ Z ω + t) = ρP Z + t) :=
  rfl

theorem isTranslationInvariantOnL2_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsTranslationInvariantOnL2 P ρP ↔
      ∀ ⦃Z : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P → ∀ t : ℝ, ρP (fun ω ↦ Z ω + t) = ρP Z + t :=
  Iff.rfl

/-- Definition 2(ii): positive homogeneity on measurable `L²(P)` random variables. -/
def IsPosHomogeneousOnL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : Prop :=
  ∀ ⦃Z : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P →
    ∀ lam : ℝ, 0 ≤ lam → ρP (fun ω ↦ lam * Z ω) = lam * ρP Z

theorem isPosHomogeneousOnL2_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsPosHomogeneousOnL2 P ρP =
      (∀ ⦃Z : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P →
        ∀ lam : ℝ, 0 ≤ lam → ρP (fun ω ↦ lam * Z ω) = lam * ρP Z) := rfl

theorem isPosHomogeneousOnL2_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsPosHomogeneousOnL2 P ρP ↔
      ∀ ⦃Z : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P →
        ∀ lam : ℝ, 0 ≤ lam → ρP (fun ω ↦ lam * Z ω) = lam * ρP Z := Iff.rfl

/-- Definition 2(iii): monotonicity with respect to `P`-almost-sure ordering on `L²(P)`. -/
def IsMonotonicOnL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : Prop :=
  ∀ ⦃Z Z' : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P →
    Measurable Z' → MemLp Z' 2 P → Z ≤ᵐ[P] Z' → ρP Z ≤ ρP Z'

theorem isMonotonicOnL2_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsMonotonicOnL2 P ρP =
      (∀ ⦃Z Z' : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P →
        Measurable Z' → MemLp Z' 2 P → Z ≤ᵐ[P] Z' → ρP Z ≤ ρP Z') := rfl

theorem isMonotonicOnL2_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsMonotonicOnL2 P ρP ↔
      ∀ ⦃Z Z' : Ω → ℝ⦄, Measurable Z → MemLp Z 2 P →
        Measurable Z' → MemLp Z' 2 P → Z ≤ᵐ[P] Z' → ρP Z ≤ ρP Z' := Iff.rfl

/-- Definition 2(iv): `L²(P)`-closedness of acceptance sublevel sets `{Z | ρP Z ≤ t}`. -/
def IsL2Closed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (Zseq : ℕ → Ω → ℝ) (Z : Ω → ℝ),
    (∀ k, Measurable (Zseq k)) → (∀ k, MemLp (Zseq k) 2 P) →
    Measurable Z → MemLp Z 2 P → (∀ k, ρP (Zseq k) ≤ t) →
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ Zseq k ω - Z ω) 2 P) atTop (nhds 0) → ρP Z ≤ t

theorem isL2Closed_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsL2Closed P ρP =
      (∀ (t : ℝ) (Zseq : ℕ → Ω → ℝ) (Z : Ω → ℝ),
        (∀ k, Measurable (Zseq k)) → (∀ k, MemLp (Zseq k) 2 P) →
        Measurable Z → MemLp Z 2 P → (∀ k, ρP (Zseq k) ≤ t) →
        Tendsto (fun k ↦ eLpNorm (fun ω ↦ Zseq k ω - Z ω) 2 P) atTop (nhds 0) → ρP Z ≤ t) := rfl

theorem isL2Closed_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρP : (Ω → ℝ) → ℝ) : IsL2Closed P ρP ↔
      ∀ (t : ℝ) (Zseq : ℕ → Ω → ℝ) (Z : Ω → ℝ),
        (∀ k, Measurable (Zseq k)) → (∀ k, MemLp (Zseq k) 2 P) →
        Measurable Z → MemLp Z 2 P → (∀ k, ρP (Zseq k) ≤ t) →
        Tendsto (fun k ↦ eLpNorm (fun ω ↦ Zseq k ω - Z ω) 2 P) atTop (nhds 0) → ρP Z ≤ t := Iff.rfl

/-- Set of standardized risk values `ρ P Z` over all `P ∈ M₂` and centered, unit-variance `Z`. -/
def standardRiskCoeffSet {Nd : ℕ} (ρ : RiskFamily Nd) : Set ℝ :=
  {r : ℝ | ∃ (P : Measure (DemandVec Nd)) (Z : DemandVec Nd → ℝ),
    IsFiniteSecondMomentProb P ∧ Measurable Z ∧ MemLp Z 2 P ∧
      (∫ d, Z d ∂P = 0) ∧ (∫ d, Z d ^ 2 ∂P = 1) ∧ ρ P Z = r}

theorem standardRiskCoeffSet_def {Nd : ℕ} (ρ : RiskFamily Nd) :
    standardRiskCoeffSet ρ = {r : ℝ | ∃ (P : Measure (DemandVec Nd)) (Z : DemandVec Nd → ℝ),
      IsFiniteSecondMomentProb P ∧ Measurable Z ∧ MemLp Z 2 P ∧
        (∫ d, Z d ∂P = 0) ∧ (∫ d, Z d ^ 2 ∂P = 1) ∧ ρ P Z = r} := rfl

theorem mem_standardRiskCoeffSet_iff {Nd : ℕ} {ρ : RiskFamily Nd} {r : ℝ} :
    r ∈ standardRiskCoeffSet ρ ↔ ∃ (P : Measure (DemandVec Nd)) (Z : DemandVec Nd → ℝ),
      IsFiniteSecondMomentProb P ∧ Measurable Z ∧ MemLp Z 2 P ∧
        (∫ d, Z d ∂P = 0) ∧ (∫ d, Z d ^ 2 ∂P = 1) ∧ ρ P Z = r := Iff.rfl

/-- Definition 3: the standard risk coefficient `α` of a family of risk measures. -/
noncomputable def standardRiskCoeff {Nd : ℕ} (ρ : RiskFamily Nd) : ℝ :=
  sSup (standardRiskCoeffSet ρ)

theorem standardRiskCoeff_def {Nd : ℕ} (ρ : RiskFamily Nd) :
    standardRiskCoeff ρ = sSup (standardRiskCoeffSet ρ) := rfl

/-- Assumption 1: the family of risk measures is law-invariant, translation-invariant,
positive homogeneous, monotonic, `L²`-closed, and has nonnegative standard risk coefficient. -/
structure RiskMeasureAssumption {Nd : ℕ} (ρ : RiskFamily Nd) : Prop where
  lawInvariant : IsLawInvariantRisk ρ
  transInvariant : ∀ ⦃P : Measure (DemandVec Nd)⦄,
    IsFiniteSecondMomentProb P → IsTranslationInvariantOnL2 P (ρ P)
  posHom : ∀ ⦃P : Measure (DemandVec Nd)⦄,
    IsFiniteSecondMomentProb P → IsPosHomogeneousOnL2 P (ρ P)
  monotonic : ∀ ⦃P : Measure (DemandVec Nd)⦄,
    IsFiniteSecondMomentProb P → IsMonotonicOnL2 P (ρ P)
  closed : ∀ ⦃P : Measure (DemandVec Nd)⦄,
    IsFiniteSecondMomentProb P → IsL2Closed P (ρ P)
  alphaNonneg : 0 ≤ standardRiskCoeff ρ

/-! ### Boundedness of `standardRiskCoeffSet` via the Baire Category Theorem -/

private theorem standardRiskCoeffSet_eq_empty_zero (ρ : RiskFamily 0) :
    standardRiskCoeffSet ρ = ∅ := by
  ext r
  simp only [mem_standardRiskCoeffSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro P Z hP _ _ hmean hsq _
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hZconst : ∀ d : DemandVec 0, Z d = Z 0 := fun d ↦ by
    have hd : d = 0 := by ext i; exact Fin.elim0 i
    rw [hd]
  have hZ0 : Z 0 = 0 := by rw [← hmean]; simp [hZconst]
  have hsq0 : ∫ d, Z d ^ 2 ∂P = 0 := by simp [hZconst, hZ0]
  linarith

private theorem isFiniteSecondMomentProb_uniformLine {Nd : ℕ} (hNd : 0 < Nd) :
    let i₀ : Fin Nd := ⟨0, hNd⟩
    let φ : ℝ → DemandVec Nd := fun t ↦ EuclideanSpace.single i₀ t
    IsFiniteSecondMomentProb ((volume.restrict (Ioo (0 : ℝ) 1)).map φ) := by
  intro i₀ φ
  have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hφ : Continuous φ := by
    have heq : φ = fun t ↦ t • EuclideanSpace.single i₀ (1 : ℝ) := by
      ext t j; simp [φ, PiLp.single_apply]
    rw [heq]; exact continuous_id.smul continuous_const
  have hprob : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).mpr hunif
  refine ⟨hprob, TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : DemandVec Nd)
    (Metric.isBounded_closedBall (x := (0 : DemandVec Nd)) (r := 1)) ?_⟩
  have hs : MeasurableSet {y : DemandVec Nd | y ∈ Metric.closedBall (0 : DemandVec Nd) 1} :=
    Metric.isClosed_closedBall.measurableSet
  rw [ae_map_iff hφ.measurable.aemeasurable hs]
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
  simp only [Metric.mem_closedBall, dist_zero_right, φ, PiLp.norm_single, Real.norm_eq_abs]
  exact (abs_of_pos ht.1).symm ▸ ht.2.le

private theorem exists_trunc_dist_lt {Nd : ℕ} {P₀ : Measure (DemandVec Nd)}
    [IsProbabilityMeasure P₀] (u₀ : Lp ℝ 2 P₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (Z_b : DemandVec Nd → ℝ),
      Measurable Z_b ∧ (∀ d, -(M : ℝ) ≤ Z_b d) ∧
      ∃ hZb : MemLp Z_b 2 P₀, dist (hZb.toLp Z_b) u₀ < δ := by
  let f : DemandVec Nd → ℝ := u₀
  have hf_meas : Measurable f := (Lp.stronglyMeasurable u₀).measurable
  have hf_lp : MemLp f 2 P₀ := Lp.memLp u₀
  let ftrunc : ℕ → DemandVec Nd → ℝ := fun M d ↦ max (-(M : ℝ)) (min (M : ℝ) (f d))
  have htrunc_meas (M : ℕ) : Measurable (ftrunc M) :=
    measurable_const.max (measurable_const.min hf_meas)
  have htrunc_bound (M : ℕ) (d : DemandVec Nd) :
      -(M : ℝ) ≤ ftrunc M d ∧ ftrunc M d ≤ (M : ℝ) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htrunc_lp (M : ℕ) : MemLp (ftrunc M) 2 P₀ := by
    refine MemLp.of_bound (htrunc_meas M).aestronglyMeasurable (M : ℝ) (.of_forall fun d ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; exact htrunc_bound M d
  have hdom (M : ℕ) (d : DemandVec Nd) : (ftrunc M d - f d) ^ 2 ≤ f d ^ 2 := by
    have habs : |ftrunc M d - f d| ≤ |f d| := by
      dsimp only [ftrunc]
      rcases le_total (f d) (-(M : ℝ)) with h1 | h1
      · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1,
          abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rcases le_total (f d) (M : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonneg (by linarith)]; linarith
    exact sq_le_sq.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have htend_pt (d : DemandVec Nd) :
      Tendsto (fun M : ℕ ↦ (ftrunc M d - f d) ^ 2) atTop (nhds 0) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge |f d|
    have hev : ∀ᶠ M in atTop, (ftrunc M d - f d) ^ 2 = 0 :=
      eventually_atTop.mpr ⟨M₀, fun M hM ↦ by
        have hfd := abs_le.mp (hM₀.trans (Nat.cast_le.mpr hM))
        simp [ftrunc, min_eq_right hfd.2, max_eq_right hfd.1]⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_int : Tendsto (fun M : ℕ ↦ ∫ d, (ftrunc M d - f d) ^ 2 ∂P₀) atTop (nhds 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun d ↦ f d ^ 2)
      (fun M ↦ (((htrunc_meas M).sub hf_meas).pow_const 2).aestronglyMeasurable)
      hf_lp.integrable_sq
      (fun M ↦ .of_forall fun d ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom M d)
      (.of_forall htend_pt)
  obtain ⟨M, hM⟩ := (htend_int.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists
  refine ⟨M, ftrunc M, htrunc_meas M, fun d ↦ (htrunc_bound M d).1, htrunc_lp M, ?_⟩
  have hdist_sq : dist ((htrunc_lp M).toLp (ftrunc M)) u₀ ^ 2 < δ ^ 2 := by
    have hsub : ((htrunc_lp M).toLp (ftrunc M) - u₀) =
        ((htrunc_lp M).sub hf_lp).toLp (ftrunc M - f) := by
      conv_lhs => rw [← Lp.toLp_coeFn u₀ hf_lp]
      rw [← MemLp.toLp_sub (htrunc_lp M) hf_lp]
    rw [dist_eq_norm, hsub, MemLp.norm_toLp_sq]
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hM
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hdist_sq

/-- `standardRiskCoeffSet ρ` is bounded above whenever `ρ` satisfies law-invariance, translation
invariance, positive homogeneity, monotonicity, and `L²`-closedness (no `BddAbove` field needed).
The proof proceeds via the Baire Category Theorem on `Lp ℝ 2 P₀` for a canonical uniform law `P₀`
combined with inverse transform sampling (`Measure.map_quantile_volume_Ioo`). -/
theorem bddAbove_standardRiskCoeffSet {Nd : ℕ} {ρ : RiskFamily Nd}
    (hLaw : IsLawInvariantRisk ρ)
    (hTrans : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsTranslationInvariantOnL2 P (ρ P))
    (hPos : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsPosHomogeneousOnL2 P (ρ P))
    (hMono : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsMonotonicOnL2 P (ρ P))
    (hClosed : ∀ ⦃P : Measure (DemandVec Nd)⦄,
      IsFiniteSecondMomentProb P → IsL2Closed P (ρ P)) :
    BddAbove (standardRiskCoeffSet ρ) := by
  by_cases hNd : Nd = 0
  · subst hNd; rw [standardRiskCoeffSet_eq_empty_zero]; exact bddAbove_empty
  have hNd_pos : 0 < Nd := Nat.pos_of_ne_zero hNd
  let i₀ : Fin Nd := ⟨0, hNd_pos⟩
  let φ : ℝ → DemandVec Nd := fun t ↦ EuclideanSpace.single i₀ t
  let P₀ : Measure (DemandVec Nd) := (volume.restrict (Ioo (0 : ℝ) 1)).map φ
  have hP₀ : IsFiniteSecondMomentProb P₀ := isFiniteSecondMomentProb_uniformLine hNd_pos
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  let R : Lp ℝ 2 P₀ → ℝ := fun u ↦ ρ P₀ u
  have hR_congr : ∀ {Z₁ Z₂ : DemandVec Nd → ℝ} (h₁ : Measurable Z₁) (h₁Lp : MemLp Z₁ 2 P₀)
      (h₂ : Measurable Z₂) (h₂Lp : MemLp Z₂ 2 P₀), Z₁ =ᵐ[P₀] Z₂ → ρ P₀ Z₁ = ρ P₀ Z₂ :=
    fun h₁ h₁Lp h₂ h₂Lp hae ↦
      le_antisymm (hMono hP₀ h₁ h₁Lp h₂ h₂Lp hae.le) (hMono hP₀ h₂ h₂Lp h₁ h₁Lp hae.symm.le)
  let F : ℕ → Set (Lp ℝ 2 P₀) := fun n ↦ {u | R u ≤ (n : ℝ)}
  have hF_closed (n : ℕ) : IsClosed (F n) := by
    refine isSeqClosed_iff_isClosed.mp fun u v hu huv ↦ ?_
    have htend : Tendsto (fun k ↦ eLpNorm (fun d ↦ u k d - v d) 2 P₀) atTop (nhds 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp huv
    exact hClosed hP₀ (n : ℝ) (fun k ↦ u k) v
      (fun k ↦ (Lp.stronglyMeasurable (u k)).measurable) (fun k ↦ Lp.memLp (u k))
      (Lp.stronglyMeasurable v).measurable (Lp.memLp v) hu htend
  have hF_cover : ⋃ n : ℕ, F n = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, F]
    exact exists_nat_ge (R u)
  obtain ⟨N, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀
  have hball_FN : Metric.ball u₀ δ ⊆ F N := hball.trans interior_subset
  obtain ⟨M, Z_b, hZb_meas, hZb_ge, hZb_lp, hb_dist⟩ :=
    exists_trunc_dist_lt u₀ (half_pos hδ_pos)
  let b : Lp ℝ 2 P₀ := hZb_lp.toLp Z_b
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  refine ⟨((N : ℝ) + (M : ℝ)) / ε, fun r hr ↦ ?_⟩
  rcases hr with ⟨P, Z, hP, hZm, hZlp, _, hZsq, hZval⟩
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let μ : Measure ℝ := P.map Z
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr hP.isProbabilityMeasure
  let proj₀ : DemandVec Nd → ℝ := fun d ↦ d i₀
  have hproj_meas : Measurable proj₀ := (EuclideanSpace.proj i₀).continuous.measurable
  let Z₀ : DemandVec Nd → ℝ := fun d ↦ μ.quantile (proj₀ d)
  have hZ₀_meas : Measurable Z₀ := (Measure.measurable_quantile μ).comp hproj_meas
  have hproj_φ : proj₀ ∘ φ = id := by ext t; simp [proj₀, φ]
  have hP₀_proj : P₀.map proj₀ = volume.restrict (Ioo (0 : ℝ) 1) := by
    have hφ_meas : Measurable φ := by
      have heq : φ = fun t ↦ t • EuclideanSpace.single i₀ (1 : ℝ) := by
        ext t j; simp [φ, PiLp.single_apply]
      rw [heq]; exact (continuous_id.smul continuous_const).measurable
    rw [Measure.map_map hproj_meas hφ_meas, hproj_φ, Measure.map_id]
  have hmap_eq : P₀.map Z₀ = P.map Z := by
    change P₀.map (μ.quantile ∘ proj₀) = P.map Z
    rw [← Measure.map_map (Measure.measurable_quantile μ) hproj_meas, hP₀_proj,
      Measure.map_quantile_volume_Ioo μ]
  have hZ₀_lp : MemLp Z₀ 2 P₀ := by
    have hid : MemLp id 2 (P.map Z) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hZm.aemeasurable).mpr hZlp
    rw [← hmap_eq] at hid
    exact (memLp_map_measure_iff aestronglyMeasurable_id hZ₀_meas.aemeasurable).mp hid
  have hρ₀ : ρ P₀ Z₀ = r := by
    rw [← hZval]; exact (hLaw hP hP₀ hZm hZlp hZ₀_meas hZ₀_lp hmap_eq.symm).symm
  have hZ₀_sq : ∫ d, Z₀ d ^ 2 ∂P₀ = 1 := by
    have hid_sq : ∫ x : ℝ, x ^ 2 ∂(P₀.map Z₀) = ∫ d, Z₀ d ^ 2 ∂P₀ :=
      integral_map hZ₀_meas.aemeasurable (by fun_prop)
    have hid_sq' : ∫ x : ℝ, x ^ 2 ∂(P.map Z) = ∫ d, Z d ^ 2 ∂P :=
      integral_map hZm.aemeasurable (by fun_prop)
    rw [← hid_sq, hmap_eq, hid_sq', hZsq]
  let u : Lp ℝ 2 P₀ := hZ₀_lp.toLp Z₀
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [MemLp.norm_toLp_sq]
      simpa only [Real.norm_eq_abs, sq_abs] using hZ₀_sq
    nlinarith [norm_nonneg u]
  let Z_w : DemandVec Nd → ℝ := fun d ↦ Z_b d + ε * Z₀ d
  have hZw_meas : Measurable Z_w := hZb_meas.add (measurable_const.mul hZ₀_meas)
  have hZw_lp : MemLp Z_w 2 P₀ :=
    hZb_lp.add (by simpa only [Pi.mul_apply] using hZ₀_lp.const_mul ε)
  let w : Lp ℝ 2 P₀ := b + ε • u
  have hw_ae : (w : DemandVec Nd → ℝ) =ᵐ[P₀] Z_w := by
    filter_upwards [Lp.coeFn_add b (ε • u), Lp.coeFn_smul ε u,
      hZb_lp.coeFn_toLp, hZ₀_lp.coeFn_toLp] with d hadd hsmul hbd hZ₀d
    simp only [Z_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢
    rw [hadd, hsmul, hbd, hZ₀d]
  have hw_ball : w ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball]
    calc
      dist w u₀ ≤ dist w b + dist b u₀ := dist_triangle w b u₀
      _ = ‖ε • u‖ + dist b u₀ := by simp [w, dist_eq_norm]
      _ = ε * ‖u‖ + dist b u₀ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      _ = (δ / 4) * 1 + dist b u₀ := by rw [hu_norm]
      _ < δ := by linarith
  have hw_FN : R w ≤ (N : ℝ) := hball_FN hw_ball
  have hZw_le_N : ρ P₀ Z_w ≤ (N : ℝ) := by
    have hcongr : ρ P₀ (w : DemandVec Nd → ℝ) = ρ P₀ Z_w :=
      hR_congr (Lp.stronglyMeasurable w).measurable (Lp.memLp w) hZw_meas hZw_lp hw_ae
    rwa [← hcongr]
  have hmul_meas : Measurable (fun d ↦ ε * Z₀ d) := hZ₀_meas.const_mul ε
  have hmul_lp : MemLp (fun d ↦ ε * Z₀ d) 2 P₀ := by
    simpa only [Pi.mul_apply] using hZ₀_lp.const_mul ε
  have hlower_le : ρ P₀ (fun d ↦ ε * Z₀ d + (-(M : ℝ))) ≤ ρ P₀ Z_w := by
    refine hMono hP₀ (hmul_meas.add measurable_const)
      (hmul_lp.add (memLp_const _)) hZw_meas hZw_lp (.of_forall fun d ↦ ?_)
    have := hZb_ge d; dsimp only [Z_w]; linarith
  have hlower_eq : ρ P₀ (fun d ↦ ε * Z₀ d + (-(M : ℝ))) = ε * r - (M : ℝ) := by
    rw [hTrans hP₀ hmul_meas hmul_lp (-(M : ℝ)),
      hPos hP₀ hZ₀_meas hZ₀_lp ε hε_pos.le, hρ₀]; ring
  have hεr : ε * r ≤ (N : ℝ) + (M : ℝ) := by linarith
  exact (le_div_iff₀' hε_pos).mpr hεr

theorem RiskMeasureAssumption.bddAbove_standardRiskCoeffSet {Nd : ℕ} {ρ : RiskFamily Nd}
    (hρ : RiskMeasureAssumption ρ) : BddAbove (standardRiskCoeffSet ρ) :=
  Papers.arxiv_2412_17257.bddAbove_standardRiskCoeffSet
    hρ.lawInvariant hρ.transInvariant hρ.posHom hρ.monotonic hρ.closed

/-! ### Calculus, Dirac, and two-point Bernoulli helpers -/

theorem rho_congr_ae {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z₁ Z₂ : DemandVec Nd → ℝ} (hZ₁ : Measurable Z₁) (hZ₁Lp : MemLp Z₁ 2 P)
    (hZ₂ : Measurable Z₂) (hZ₂Lp : MemLp Z₂ 2 P) (hae : Z₁ =ᵐ[P] Z₂) :
    ρ P Z₁ = ρ P Z₂ :=
  le_antisymm (hρ.monotonic hP hZ₁ hZ₁Lp hZ₂ hZ₂Lp hae.le)
    (hρ.monotonic hP hZ₂ hZ₂Lp hZ₁ hZ₁Lp hae.symm.le)

theorem rho_mono_ae {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z₁ Z₂ : DemandVec Nd → ℝ} (hZ₁ : Measurable Z₁) (hZ₁Lp : MemLp Z₁ 2 P)
    (hZ₂ : Measurable Z₂) (hZ₂Lp : MemLp Z₂ 2 P) (hae : Z₁ ≤ᵐ[P] Z₂) :
    ρ P Z₁ ≤ ρ P Z₂ :=
  hρ.monotonic hP hZ₁ hZ₁Lp hZ₂ hZ₂Lp hae

theorem rho_zero {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P) :
    ρ P 0 = 0 := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have h := hρ.posHom hP measurable_zero MemLp.zero 0 le_rfl
  simp only [Pi.zero_apply, mul_zero, zero_mul] at h
  exact h

theorem rho_const {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P) (c : ℝ) :
    ρ P (fun _ ↦ c) = c := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have h := hρ.transInvariant hP measurable_zero MemLp.zero c
  simp only [Pi.zero_apply, zero_add] at h
  rw [h, rho_zero hρ hP, zero_add]

theorem rho_add_const {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P) (t : ℝ) :
    ρ P (fun d ↦ Z d + t) = ρ P Z + t :=
  hρ.transInvariant hP hZ hZLp t

theorem rho_sub_const {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P) (t : ℝ) :
    ρ P (fun d ↦ Z d - t) = ρ P Z - t := by
  simp_rw [sub_eq_add_neg]; exact hρ.transInvariant hP hZ hZLp (-t)

theorem rho_smul_nonneg {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ρ P (fun d ↦ lam * Z d) = lam * ρ P Z :=
  hρ.posHom hP hZ hZLp lam hlam

theorem rho_le_of_forall {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P)
    {c : ℝ} (hc : ∀ d, Z d ≤ c) : ρ P Z ≤ c := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  exact (hρ.monotonic hP hZ hZLp measurable_const (memLp_const c) (.of_forall hc)).trans_eq
    (rho_const hρ hP c)

theorem le_rho_of_forall {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P)
    {c : ℝ} (hc : ∀ d, c ≤ Z d) : c ≤ ρ P Z := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  exact (rho_const hρ hP c).symm.trans_le
    (hρ.monotonic hP measurable_const (memLp_const c) hZ hZLp (.of_forall hc))

theorem rho_dirac {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (d₀ : DemandVec Nd) {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) :
    ρ (Measure.dirac d₀) Z = Z d₀ := by
  have hP := isFiniteSecondMomentProb_dirac d₀
  have hae : Z =ᵐ[Measure.dirac d₀] fun _ ↦ Z d₀ := by
    change ∀ᵐ d ∂Measure.dirac d₀, Z d = Z d₀
    rw [ae_iff, show {d | ¬ Z d = Z d₀} = (Z ⁻¹' {Z d₀})ᶜ from rfl,
      Measure.dirac_apply' _ (hZ (measurableSet_singleton (Z d₀))).compl]
    simp
  have hZLp : MemLp Z 2 (Measure.dirac d₀) := (memLp_const (Z d₀)).ae_eq hae.symm
  exact (rho_congr_ae hρ hP hZ hZLp measurable_const (memLp_const _) hae).trans
    (rho_const hρ hP (Z d₀))

private theorem memLp_bernoulliMeasure {Nd : ℕ} (d_l d_h : DemandVec Nd) (t : unitInterval)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) :
    MemLp Z 2 (ProbabilityTheory.bernoulliMeasure d_l d_h t) := by
  let M : ℝ := max |Z d_l| |Z d_h|
  refine MemLp.of_bound hZ.aestronglyMeasurable M ?_
  rw [ae_iff]
  have hs : MeasurableSet {d : DemandVec Nd | ¬ ‖Z d‖ ≤ M} :=
    (measurableSet_le hZ.norm measurable_const).compl
  refine bernoulliMeasure_apply_of_notMem_of_notMem t hs ?_ ?_ <;> simp [M, Real.norm_eq_abs]

theorem rho_bernoulliMeasure_le_const {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (d_l d_h : DemandVec Nd) (t : unitInterval) {Z : DemandVec Nd → ℝ} (hZ : Measurable Z)
    {c : ℝ} (hl : Z d_l ≤ c) (hh : Z d_h ≤ c) :
    ρ (ProbabilityTheory.bernoulliMeasure d_l d_h t) Z ≤ c := by
  have hP := isFiniteSecondMomentProb_bernoulliMeasure d_l d_h t
  have hae : Z ≤ᵐ[ProbabilityTheory.bernoulliMeasure d_l d_h t] fun _ ↦ c := by
    change ∀ᵐ d ∂ProbabilityTheory.bernoulliMeasure d_l d_h t, Z d ≤ c
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem t
      (measurableSet_le hZ measurable_const).compl (not_not.mpr hl) (not_not.mpr hh)
  exact (rho_mono_ae hρ hP hZ (memLp_bernoulliMeasure d_l d_h t hZ)
    measurable_const (memLp_const c) hae).trans_eq (rho_const hρ hP c)

theorem const_le_rho_bernoulliMeasure {Nd : ℕ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (d_l d_h : DemandVec Nd) (t : unitInterval) {Z : DemandVec Nd → ℝ} (hZ : Measurable Z)
    {c : ℝ} (hl : c ≤ Z d_l) (hh : c ≤ Z d_h) :
    c ≤ ρ (ProbabilityTheory.bernoulliMeasure d_l d_h t) Z := by
  have hP := isFiniteSecondMomentProb_bernoulliMeasure d_l d_h t
  have hae : (fun _ ↦ c) ≤ᵐ[ProbabilityTheory.bernoulliMeasure d_l d_h t] Z := by
    change ∀ᵐ d ∂ProbabilityTheory.bernoulliMeasure d_l d_h t, c ≤ Z d
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem t
      (measurableSet_le measurable_const hZ).compl (not_not.mpr hl) (not_not.mpr hh)
  exact (rho_const hρ hP c).symm.trans_le
    (rho_mono_ae hρ hP measurable_const (memLp_const c) hZ
      (memLp_bernoulliMeasure d_l d_h t hZ) hae)

theorem tendsto_eLpNorm_two_bernoulliMeasure {Nd : ℕ} (d_l d_h : DemandVec Nd) (t : unitInterval)
    {Zseq : ℕ → DemandVec Nd → ℝ} {Z : DemandVec Nd → ℝ}
    (hl : Tendsto (fun k ↦ Zseq k d_l) atTop (nhds (Z d_l)))
    (hh : Tendsto (fun k ↦ Zseq k d_h) atTop (nhds (Z d_h))) :
    Tendsto (fun k ↦ eLpNorm (fun d ↦ Zseq k d - Z d) 2
      (ProbabilityTheory.bernoulliMeasure d_l d_h t)) atTop (nhds 0) := by
  let P := ProbabilityTheory.bernoulliMeasure d_l d_h t
  have hnull : P ({d_l, d_h}ᶜ) = 0 := bernoulliMeasure_apply_of_notMem_of_notMem t
    ((measurableSet_singleton d_h).insert d_l).compl (by simp) (by simp)
  let g : ℕ → DemandVec Nd → ℝ := fun k d ↦
    if d = d_l then Zseq k d_l - Z d_l else Zseq k d_h - Z d_h
  have hg_meas (k : ℕ) : Measurable (g k) :=
    Measurable.ite (measurableSet_singleton d_l) measurable_const measurable_const
  have hae (k : ℕ) : (fun d ↦ Zseq k d - Z d) =ᵐ[P] g k := by
    change ∀ᵐ d ∂P, Zseq k d - Z d = g k d
    rw [ae_iff]
    refine measure_mono_null (fun d hd ↦ ?_) hnull
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_⟩
    · rintro rfl; exact hd (by simp [g])
    · rintro rfl; by_cases h : d = d_l <;> exact hd (by simp [g, h])
  have heLp (k : ℕ) :
      eLpNorm (fun d ↦ Zseq k d - Z d) 2 P =
        ENNReal.ofReal ((t : ℝ) * (Zseq k d_l - Z d_l) ^ 2 +
          (1 - (t : ℝ)) * (Zseq k d_h - Z d_h) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae (hae k),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hg_meas k).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    congr 1
    simp only [P, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ ((hg_meas k).eNorm.pow_const 2)]
    have he1 : ‖g k d_l‖ₑ ^ 2 = ENNReal.ofReal ((Zseq k d_l - Z d_l) ^ 2) := by
      simp [g, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have he2 : ‖g k d_h‖ₑ ^ 2 = ENNReal.ofReal ((Zseq k d_h - Z d_h) ^ 2) := by
      by_cases h : d_h = d_l <;>
        simp [g, h, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [he1, he2]
    simp only [ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, smul_eq_mul]
    rw [← ENNReal.ofReal_mul t.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr t.2.2),
      ← ENNReal.ofReal_add (mul_nonneg t.2.1 (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr t.2.2) (sq_nonneg _))]
  change Tendsto (fun k ↦ eLpNorm (fun d ↦ Zseq k d - Z d) 2 P) atTop (nhds 0)
  simp_rw [heLp]
  have hreal : Tendsto (fun k ↦ (t : ℝ) * (Zseq k d_l - Z d_l) ^ 2 +
      (1 - (t : ℝ)) * (Zseq k d_h - Z d_h) ^ 2) atTop (nhds 0) := by
    have h1 := ((hl.sub (tendsto_const_nhds (x := Z d_l))).pow 2).const_mul (t : ℝ)
    have h2 := ((hh.sub (tendsto_const_nhds (x := Z d_h))).pow 2).const_mul (1 - (t : ℝ))
    simpa using h1.add h2
  have h0 : (0 : ℝ≥0∞) = (ENNReal.ofReal 0) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [h0]
  exact ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp
    (ENNReal.tendsto_ofReal hreal))

/-! ### Standard-risk-coefficient bound and Gallego (1992) bound -/

theorem rho_le_mean_add_alpha_mul_std {Nd : ℕ} {ρ : RiskFamily Nd}
    (hρ : RiskMeasureAssumption ρ) {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P) :
    ρ P Z ≤ (∫ d, Z d ∂P) + standardRiskCoeff ρ * Real.sqrt (variance Z P) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  by_cases hv : variance Z P = 0
  · have hae := ae_eq_integral_of_variance_eq_zero hZLp hv
    rw [rho_congr_ae hρ hP hZ hZLp measurable_const (memLp_const _) hae, rho_const hρ hP,
      hv, Real.sqrt_zero, mul_zero, add_zero]
  · have hv_pos : 0 < variance Z P := lt_of_le_of_ne (variance_nonneg Z P) (Ne.symm hv)
    set m := ∫ d, Z d ∂P
    set s := Real.sqrt (variance Z P)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    let Zstd : DemandVec Nd → ℝ := fun d ↦ (Z d - m) / s
    have hZstd_meas : Measurable Zstd := (hZ.sub measurable_const).div_const s
    have hZstd_lp : MemLp Zstd 2 P := by
      convert (hZLp.sub (memLp_const m)).const_mul s⁻¹ using 1
      ext d; simp [Zstd, div_eq_inv_mul]
    have hZint : Integrable Z P := hZLp.integrable one_le_two
    have hZstd_mean : ∫ d, Zstd d ∂P = 0 := by
      simp only [Zstd, integral_div]
      rw [integral_sub hZint (integrable_const m), integral_const]
      simp [m]
    have hZstd_sq : ∫ d, Zstd d ^ 2 ∂P = 1 := by
      simp only [Zstd, div_pow, integral_div]
      rw [← variance_eq_integral hZ.aemeasurable, Real.sq_sqrt hv_pos.le,
        div_self hv_pos.ne']
    have hmem : ρ P Zstd ∈ standardRiskCoeffSet ρ :=
      ⟨P, Zstd, hP, hZstd_meas, hZstd_lp, hZstd_mean, hZstd_sq, rfl⟩
    have hle_alpha : ρ P Zstd ≤ standardRiskCoeff ρ :=
      le_csSup hρ.bddAbove_standardRiskCoeffSet hmem
    have hdecomp : Z = fun d ↦ s * Zstd d + m := by
      ext d; dsimp only [Zstd]; field_simp; ring
    have hmul_meas : Measurable (fun d ↦ s * Zstd d) := hZstd_meas.const_mul s
    have hmul_lp : MemLp (fun d ↦ s * Zstd d) 2 P := hZstd_lp.const_mul s
    calc
      ρ P Z = ρ P (fun d ↦ s * Zstd d + m) := by rw [← hdecomp]
      _ = s * ρ P Zstd + m := by
        rw [rho_add_const hρ hP hmul_meas hmul_lp m,
          rho_smul_nonneg hρ hP hZstd_meas hZstd_lp hs_pos.le]
      _ ≤ m + standardRiskCoeff ρ * s := by nlinarith

theorem rho_le_mean_add_alpha_mul_bound {Nd : ℕ} {ρ : RiskFamily Nd}
    (hρ : RiskMeasureAssumption ρ) {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z : DemandVec Nd → ℝ} (hZ : Measurable Z) (hZLp : MemLp Z 2 P)
    {s : ℝ} (hs : 0 ≤ s) (hvar : variance Z P ≤ s ^ 2) :
    ρ P Z ≤ (∫ d, Z d ∂P) + standardRiskCoeff ρ * s := by
  have hsqrt : Real.sqrt (variance Z P) ≤ s :=
    (Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq hs)
  have hmul : standardRiskCoeff ρ * Real.sqrt (variance Z P) ≤ standardRiskCoeff ρ * s :=
    mul_le_mul_of_nonneg_left hsqrt hρ.alphaNonneg
  exact (rho_le_mean_add_alpha_mul_std hρ hP hZ hZLp).trans (add_le_add_right hmul _)

/-- Gallego (1992), Proposition 1: for any square-integrable random variable `Z`,
`𝔼[max 0 Z] ≤ (√(Var(Z) + (𝔼 Z)²) + 𝔼 Z) / 2`. -/
theorem gallego_posPart_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, max 0 (Z ω) ∂P ≤
      (Real.sqrt (variance Z P + (∫ ω, Z ω ∂P) ^ 2) + ∫ ω, Z ω ∂P) / 2 := by
  have hZint : Integrable Z P := hZ.integrable one_le_two
  have hZabs_lp : MemLp (fun ω ↦ |Z ω|) 2 P := by
    simpa only [Real.norm_eq_abs] using hZ.norm
  have hZabs_int : Integrable (fun ω ↦ |Z ω|) P := hZabs_lp.integrable one_le_two
  have hvar_nonneg : 0 ≤ variance (fun ω ↦ |Z ω|) P := variance_nonneg _ P
  rw [variance_eq_sub hZabs_lp] at hvar_nonneg
  have hsq_le : (∫ ω, |Z ω| ∂P) ^ 2 ≤ variance Z P + (∫ ω, Z ω ∂P) ^ 2 := by
    rw [variance_eq_sub hZ]
    simp only [Pi.pow_apply, sq_abs] at hvar_nonneg ⊢
    linarith
  have habs_le : ∫ ω, |Z ω| ∂P ≤ Real.sqrt (variance Z P + (∫ ω, Z ω ∂P) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hmax_eq : (fun ω ↦ max 0 (Z ω)) = fun ω ↦ (Z ω + |Z ω|) / 2 := by
    ext ω
    rcases le_total 0 (Z ω) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  rw [hmax_eq, integral_div, integral_add hZint hZabs_int]
  linarith

theorem gallego_posPart_integral_le_max_of_var_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {s : ℝ} (hs : 0 ≤ s) (hvar : variance Z P ≤ s ^ 2) :
    ∫ ω, max 0 (Z ω) ∂P ≤ s / 2 + max (∫ ω, Z ω ∂P) 0 := by
  set m := ∫ ω, Z ω ∂P
  have hsq : variance Z P + m ^ 2 ≤ (s + |m|) ^ 2 := by
    have hmul : 0 ≤ 2 * s * |m| := by positivity
    nlinarith [sq_abs m]
  have hsqrt : Real.sqrt (variance Z P + m ^ 2) ≤ s + |m| :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hmax : (|m| + m) / 2 = max m 0 := by
    rcases le_total 0 m with hm | hm
    · rw [abs_of_nonneg hm, max_eq_left hm]; ring
    · rw [abs_of_nonpos hm, max_eq_right hm]; ring
  have hgal := gallego_posPart_integral_le hZ
  linarith

theorem gallego_posPart_integral_le_of_var_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {s : ℝ} (hs : 0 ≤ s) (hvar : variance Z P ≤ s ^ 2) :
    ∫ ω, max 0 (Z ω) ∂P ≤ s / 2 + if 0 < ∫ ω, Z ω ∂P then ∫ ω, Z ω ∂P else 0 := by
  refine (gallego_posPart_integral_le_max_of_var_le hZ hs hvar).trans_eq ?_
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]

/-! ### Non-vacuity witness: expectation risk measure (`α = 0`) -/

/-- The expectation risk measure `ρ_P(Z) = 𝔼_P[Z]`. -/
noncomputable def expectationRisk {Nd : ℕ} : RiskFamily Nd := fun P Z ↦ ∫ d, Z d ∂P

theorem expectationRisk_def {Nd : ℕ} (P : Measure (DemandVec Nd)) (Z : DemandVec Nd → ℝ) :
    expectationRisk P Z = ∫ d, Z d ∂P := rfl

theorem standardRiskCoeff_expectationRisk (Nd : ℕ) :
    standardRiskCoeff (expectationRisk (Nd := Nd)) = 0 := by
  rw [standardRiskCoeff_def]
  have hsub : standardRiskCoeffSet (expectationRisk (Nd := Nd)) ⊆ {0} := by
    rintro r ⟨P, Z, _, _, _, hmean, _, rfl⟩
    simpa [expectationRisk_def] using hmean
  rcases eq_empty_or_nonempty (standardRiskCoeffSet (expectationRisk (Nd := Nd))) with h | hne
  · rw [h, Real.sSup_empty]
  · refine le_antisymm (csSup_le hne fun r hr ↦ (hsub hr).le) ?_
    obtain ⟨r₀, hr₀⟩ := hne
    have h0 : r₀ = 0 := hsub hr₀
    exact h0 ▸ le_csSup (bddAbove_singleton.mono hsub) hr₀

theorem zero_mem_standardRiskCoeffSet_expectationRisk {Nd : ℕ} (hNd : 0 < Nd) :
    0 ∈ standardRiskCoeffSet (expectationRisk (Nd := Nd)) := by
  let i₀ : Fin Nd := ⟨0, hNd⟩
  let e : DemandVec Nd := EuclideanSpace.single i₀ (1 : ℝ)
  let t : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let P : Measure (DemandVec Nd) := ProbabilityTheory.bernoulliMeasure (-e) e t
  let Z : DemandVec Nd → ℝ := fun d ↦ d i₀
  have hP := isFiniteSecondMomentProb_bernoulliMeasure (-e) e t
  have hZ : Measurable Z := (EuclideanSpace.proj i₀).continuous.measurable
  have hZLp : MemLp Z 2 P := hP.memLp_coord i₀
  have he : Z e = 1 := by simp [Z, e]
  have hne : Z (-e) = -1 := by simp [Z, e]
  have hmean : ∫ d, Z d ∂P = 0 := by
    rw [integral_bernoulliMeasure, hne, he]
    simp [t]
    ring
  have hsq : ∫ d, Z d ^ 2 ∂P = 1 := by
    rw [integral_bernoulliMeasure (-e) e t (fun d ↦ Z d ^ 2), hne, he]
    simp [t]
  exact ⟨P, Z, hP, hZ, hZLp, hmean, hsq, hmean⟩

theorem riskMeasureAssumption_expectationRisk (Nd : ℕ) :
    RiskMeasureAssumption (expectationRisk (Nd := Nd)) where
  lawInvariant := by
    intro P₁ P₂ _ _ ℓ₁ ℓ₂ h₁ _ h₂ _ hmap
    simp only [expectationRisk_def]
    change ∫ d, id (ℓ₁ d) ∂P₁ = ∫ d, id (ℓ₂ d) ∂P₂
    rw [← integral_map h₁.aemeasurable aestronglyMeasurable_id, hmap,
      integral_map h₂.aemeasurable aestronglyMeasurable_id]
  transInvariant := by
    intro P hP Z _ hZLp t
    have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    simp only [expectationRisk_def]
    rw [integral_add (hZLp.integrable one_le_two) (integrable_const t), integral_const]
    simp
  posHom := by
    intro P _ Z _ _ lam _
    simp only [expectationRisk_def, integral_const_mul]
  monotonic := by
    intro P hP Z Z' _ hZLp _ hZ'Lp hae
    have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    simp only [expectationRisk_def]
    exact integral_mono_ae (hZLp.integrable one_le_two) (hZ'Lp.integrable one_le_two) hae
  closed := by
    intro P hP t Zseq Z _ hZseqLp _ hZLp hle htend
    have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    simp only [expectationRisk_def] at hle ⊢
    have hbound (k : ℕ) : |∫ d, Zseq k d ∂P - ∫ d, Z d ∂P| ≤
        (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal := by
      rw [← integral_sub ((hZseqLp k).integrable one_le_two) (hZLp.integrable one_le_two),
        ← Real.norm_eq_abs]
      have hlp := ((hZseqLp k).sub hZLp).integral_norm_le_mul_eLpNorm one_le_two
      simp only [Pi.sub_apply, measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at hlp
      exact (norm_integral_le_integral_norm _).trans (by convert hlp)
    have htend_real : Tendsto (fun k ↦ (eLpNorm (fun d ↦ Zseq k d - Z d) 2 P).toReal)
        atTop (nhds 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    have htend_int : Tendsto (fun k ↦ ∫ d, Zseq k d ∂P) atTop (nhds (∫ d, Z d ∂P)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k ↦ norm_nonneg _) hbound htend_real
    exact le_of_tendsto htend_int (.of_forall hle)
  alphaNonneg := by
    rw [standardRiskCoeff_expectationRisk]

end Papers.arxiv_2412_17257
