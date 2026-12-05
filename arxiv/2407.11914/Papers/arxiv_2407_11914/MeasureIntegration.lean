module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AddContent

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Probability, Measure Theory, and Lebesgue Integration

Formalization of Sections 2 and 3 of Rohan Shah, *Martingales* (`arXiv:2407.11914v1`,
`main.tex`, lines 191–336), covering $\sigma$-algebras, generated
$\sigma$-algebras with the concrete four-point example, finitely additive contents on set rings,
$\sigma$-additive measures, probability spaces, real random variables and their pushforward
distributions, indicator functions and their measurability characterization, simple functions and
their finite indicator-sum integrals, linearity, monotonicity, and countable additivity of the
Lebesgue and Bochner integrals, and the monotone simple-function approximation theorem.

## Main declarations

* `MeasureTheory.measurableSet_sigmaAlgebra_rules`: closure of measurable sets in a measurable
  space under empty set, `Set.univ`, complement, set difference from `Set.univ`, binary union, and
  binary intersection.
* `MeasureTheory.measurableSet_biUnion_range`: closure of measurable sets under finite indexed
  unions over `Finset.range n`.
* `MeasureTheory.generateFrom_eq_sInf_superset`: the generated $\sigma$-algebra
  `MeasurableSpace.generateFrom M` equals the infimum of all $\sigma$-algebras containing `M`.
* `MeasureTheory.generateFrom_subset_and_le`: containment of `M` and minimality of
  `MeasurableSpace.generateFrom M`.
* `ProbabilityTheory.fourPointGenSets`, `ProbabilityTheory.fourPointGenSets_def`,
  `ProbabilityTheory.measurableSet_generateFrom_fourPointGenSets_iff`: the generating family
  `{{0}, {1}}` on `Fin 4` and exact characterization of its 8 generated measurable events.
* `MeasureTheory.addContent_biUnion_range_of_disjoint`: closure and finite disjoint additivity of
  an additive content `AddContent ℝ≥0∞ C` over `Finset.range n` on a set ring `IsSetRing C`.
* `MeasureTheory.measure_biUnion_range_of_disjoint`: finite disjoint additivity of a measure over
  `Finset.range n`.
* `MeasureTheory.measure_iUnion_of_pairwise_disjoint`: countable disjoint additivity
  ($\sigma$-additivity) of a measure on sequences of measurable sets.
* `ProbabilityTheory.probMeasure_univ_and_mem_Icc`: normalization `P Set.univ = 1`,
  `P.real Set.univ = 1`, and unit-interval bounds `P.real A ∈ Set.Icc 0 1` for a probability
  measure.
* `ProbabilityTheory.measurable_real_iff_preimage_borel`: Borel preimage characterization of
  measurability for real-valued random variables `X : Ω → ℝ`.
* `ProbabilityTheory.randomVarDist`, `ProbabilityTheory.randomVarDist_def`,
  `ProbabilityTheory.randomVarDist_apply`, `ProbabilityTheory.randomVarDist_real_apply`,
  `ProbabilityTheory.instIsProbabilityMeasureRandomVarDist`,
  `ProbabilityTheory.randomVarDist_properties`: the distribution law `Measure.map X P` of a real
  random variable and its Borel preimage evaluation and probability-measure properties.
* `MeasureTheory.indicator_one_eq_one_and_zero`: pointwise values (`1` on `A`, `0` off `A`) of the
  real indicator function `A.indicator (1 : Ω → ℝ)`.
* `MeasureTheory.preimage_indicator_one_cases`: exact four-case preimage formula for
  `A.indicator (1 : Ω → ℝ) ⁻¹' B` according to membership of `0` and `1` in `B`.
* `MeasureTheory.measurable_indicator_one_of_measurableSet`,
  `MeasureTheory.measurable_indicator_one_iff`: measurability of `A.indicator (1 : Ω → ℝ)` in every
  $\sigma$-algebra containing `A`, and equivalence with measurability of `A`.
* `MeasureTheory.SimpleFunc.exists_finset_sum_indicator`: representation of any real simple
  function `g : SimpleFunc Ω ℝ` as a finite linear combination of measurable indicator functions.
* `MeasureTheory.lintegral_sum_range_mul_indicator`,
  `MeasureTheory.integral_sum_range_mul_indicator`: Lebesgue and Bochner integral formulas for
  finite linear combinations of indicator functions.
* `MeasureTheory.integral_linear_combination`, `MeasureTheory.lintegral_linear_combination`,
  `MeasureTheory.integral_mono_of_le`, `MeasureTheory.lintegral_mono_of_le`,
  `MeasureTheory.lintegral_tsum_of_measurable`, `MeasureTheory.integral_tsum_eq_tsum_integral`:
  linearity, monotonicity, and countable additivity of the Lebesgue and Bochner integrals.
* `MeasureTheory.exists_monotone_simpleFunc_tendsto_ennreal`: monotone simple-function pointwise
  approximation of measurable `ℝ≥0∞`-valued functions.

## Source correspondence

* Section 2, Definition 2.1 (`main.tex` lines 193–201):
  `MeasureTheory.measurableSet_sigmaAlgebra_rules`, `MeasureTheory.measurableSet_biUnion_range`.
* Section 2, Definition 2.2 and worked four-element example (`main.tex` lines 203–213):
  `MeasureTheory.generateFrom_eq_sInf_superset`, `MeasureTheory.generateFrom_subset_and_le`,
  `ProbabilityTheory.fourPointGenSets`, `ProbabilityTheory.fourPointGenSets_def`,
  `ProbabilityTheory.measurableSet_generateFrom_fourPointGenSets_iff`.
* Section 2, Definition 2.3 and finite disjoint additivity proof (`main.tex` lines 215–232):
  `MeasureTheory.measurableSet_biUnion_range`,
  `MeasureTheory.addContent_biUnion_range_of_disjoint`,
  `MeasureTheory.measure_biUnion_range_of_disjoint`.
* Section 2, Definition 2.4 (`main.tex` lines 234–240):
  `MeasureTheory.measure_iUnion_of_pairwise_disjoint`.
* Section 2, Definition 2.5 (`main.tex` lines 242–244):
  `ProbabilityTheory.probMeasure_univ_and_mem_Icc`.
* Section 2, Definitions 2.6 and 2.7 (`main.tex` lines 247–252):
  `ProbabilityTheory.measurable_real_iff_preimage_borel`, `ProbabilityTheory.randomVarDist`,
  `ProbabilityTheory.randomVarDist_def`, `ProbabilityTheory.randomVarDist_apply`,
  `ProbabilityTheory.randomVarDist_real_apply`,
  `ProbabilityTheory.instIsProbabilityMeasureRandomVarDist`,
  `ProbabilityTheory.randomVarDist_properties`.
* Section 3, Definition 3.1 and Theorem 3.2 (`main.tex` lines 257–279):
  `MeasureTheory.indicator_one_eq_one_and_zero`, `MeasureTheory.preimage_indicator_one_cases`,
  `MeasureTheory.measurable_indicator_one_of_measurableSet`,
  `MeasureTheory.measurable_indicator_one_iff`.
* Section 3, Definition 3.3 and simple-function integral derivation (`main.tex` lines 281–318):
  `MeasureTheory.SimpleFunc.exists_finset_sum_indicator`,
  `MeasureTheory.lintegral_sum_range_mul_indicator`,
  `MeasureTheory.integral_sum_range_mul_indicator`.
* Section 3, Properties of the Lebesgue integral (`main.tex` lines 320–325):
  `MeasureTheory.integral_linear_combination`, `MeasureTheory.lintegral_linear_combination`,
  `MeasureTheory.integral_mono_of_le`, `MeasureTheory.lintegral_mono_of_le`,
  `MeasureTheory.lintegral_tsum_of_measurable`, `MeasureTheory.integral_tsum_eq_tsum_integral`.
* Section 3, Theorem 3.4 (`main.tex` lines 330–333):
  `MeasureTheory.exists_monotone_simpleFunc_tendsto_ennreal`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Function

namespace Papers.arxiv_2407_11914

section SigmaAlgebraAndMeasures

/-- Measurable sets in a measurable space contain `∅` and `Set.univ` and are closed under
complements, set difference from `Set.univ`, binary unions, and binary intersections. -/
theorem measurableSet_sigmaAlgebra_rules {X : Type*} [MeasurableSpace X] :
    MeasurableSet (∅ : Set X) ∧
    MeasurableSet (Set.univ : Set X) ∧
    (∀ B : Set X, MeasurableSet B → MeasurableSet Bᶜ) ∧
    (∀ B : Set X, MeasurableSet B → MeasurableSet (Set.univ \ B)) ∧
    (∀ B D : Set X, MeasurableSet B → MeasurableSet D →
      MeasurableSet (B ∪ D) ∧ MeasurableSet (B ∩ D)) :=
  ⟨MeasurableSet.empty, MeasurableSet.univ, fun _ hB ↦ hB.compl,
    fun _ hB ↦ MeasurableSet.univ.diff hB, fun _ _ hB hD ↦ ⟨hB.union hD, hB.inter hD⟩⟩

/-- Any finite union over `Finset.range n` of measurable sets in a measurable space is
measurable. -/
theorem measurableSet_biUnion_range {X : Type*} [MeasurableSpace X] {A : ℕ → Set X} {n : ℕ}
    (hA : ∀ i < n, MeasurableSet (A i)) :
    MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
  Finset.measurableSet_biUnion (Finset.range n) fun i hi ↦ hA i (Finset.mem_range.mp hi)

/-- The $\sigma$-algebra generated by a collection of subsets `M` equals the infimum of all
$\sigma$-algebras on `X` in which every element of `M` is measurable. -/
theorem generateFrom_eq_sInf_superset {X : Type*} (M : Set (Set X)) :
    MeasurableSpace.generateFrom M =
      sInf {m : MeasurableSpace X | ∀ B ∈ M, @MeasurableSet X m B} :=
  le_antisymm
    (le_sInf fun _ hm ↦ MeasurableSpace.generateFrom_le hm)
    (sInf_le fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB)

/-- Every set in `M` is measurable in `MeasurableSpace.generateFrom M`, and
`MeasurableSpace.generateFrom M` is less than or equal to any $\sigma$-algebra containing `M`. -/
theorem generateFrom_subset_and_le {X : Type*} (M : Set (Set X)) :
    (∀ B ∈ M, @MeasurableSet X (MeasurableSpace.generateFrom M) B) ∧
    ∀ m : MeasurableSpace X,
      (∀ B ∈ M, @MeasurableSet X m B) → MeasurableSpace.generateFrom M ≤ m :=
  ⟨fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB,
    fun _ hm ↦ MeasurableSpace.generateFrom_le hm⟩

/-- On a ring of sets `C`, the union over `Finset.range n` of pairwise disjoint sets in `C` belongs
to `C`, and any `ℝ≥0∞`-valued additive content `μ` on `C` evaluates on the union to the sum of the
individual values. -/
theorem addContent_biUnion_range_of_disjoint {X : Type*} {C : Set (Set X)}
    (hC : IsSetRing C) (μ : AddContent ℝ≥0∞ C) {A : ℕ → Set X} {n : ℕ}
    (hA : ∀ i < n, A i ∈ C) (hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint A) :
    (⋃ i ∈ Finset.range n, A i) ∈ C ∧
    μ (⋃ i ∈ Finset.range n, A i) = ∑ i ∈ Finset.range n, μ (A i) :=
  ⟨hC.biUnion_mem (Finset.range n) fun i hi ↦ hA i (Finset.mem_range.mp hi),
    addContent_biUnion_eq hC (fun i hi ↦ hA i (Finset.mem_range.mp hi)) hdisj⟩

/-- For a measure `μ` and a sequence of measurable sets `A` that are pairwise disjoint on
`Finset.range n`, the measure of their finite union equals the finite sum of their measures. -/
theorem measure_biUnion_range_of_disjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : ℕ → Set X} {n : ℕ} (hA : ∀ i < n, MeasurableSet (A i))
    (hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint A) :
    μ (⋃ i ∈ Finset.range n, A i) = ∑ i ∈ Finset.range n, μ (A i) :=
  measure_biUnion_finset hdisj fun i hi ↦ hA i (Finset.mem_range.mp hi)

/-- Countable additivity ($\sigma$-additivity) of a measure `μ` on a pairwise disjoint sequence of
measurable sets `A : ℕ → Set X`. -/
theorem measure_iUnion_of_pairwise_disjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) :
    μ (⋃ i, A i) = ∑' i, μ (A i) :=
  measure_iUnion hdisj hA

end SigmaAlgebraAndMeasures

section ProbabilityAndRandomVariables

/-- The generating family `{{0}, {1}}` of singleton subsets on the four-point space `Fin 4`. -/
def fourPointGenSets : Set (Set (Fin 4)) :=
  {{0}, {1}}

/-- Unfolding equation for `ProbabilityTheory.fourPointGenSets`. -/
theorem fourPointGenSets_def :
    fourPointGenSets = ({{0}, {1}} : Set (Set (Fin 4))) := by
  rfl

/-- A subset `S` of `Fin 4` is measurable in the $\sigma$-algebra generated by `{{0}, {1}}` if and
only if `S` is one of the eight events `∅`, `Set.univ`, `{0}`, `{1}`, `{0, 1}`, `{1, 2, 3}`,
`{0, 2, 3}`, or `{2, 3}`. -/
@[simp, grind =]
theorem measurableSet_generateFrom_fourPointGenSets_iff (S : Set (Fin 4)) :
    @MeasurableSet (Fin 4) (MeasurableSpace.generateFrom fourPointGenSets) S ↔
      S ∈ ({∅, Set.univ, {0}, {1}, {0, 1}, {1, 2, 3}, {0, 2, 3}, {2, 3}} :
        Set (Set (Fin 4))) := by
  constructor
  · intro hS
    have h23 : (2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ S := by
      refine (MeasurableSpace.forall_generateFrom_mem_iff_mem_iff.mpr ?_) S hS
      intro B hB
      rcases hB with rfl | rfl <;> simp
    by_cases h0 : (0 : Fin 4) ∈ S <;>
      by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S
    · have h3 : (3 : Fin 4) ∈ S := h23.mp h2
      have hEq : S = Set.univ := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∉ S := fun h ↦ h2 (h23.mpr h)
      have hEq : S = {0, 1} := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∈ S := h23.mp h2
      have hEq : S = {0, 2, 3} := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∉ S := fun h ↦ h2 (h23.mpr h)
      have hEq : S = {0} := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∈ S := h23.mp h2
      have hEq : S = {1, 2, 3} := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∉ S := fun h ↦ h2 (h23.mpr h)
      have hEq : S = {1} := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∈ S := h23.mp h2
      have hEq : S = {2, 3} := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
    · have h3 : (3 : Fin 4) ∉ S := fun h ↦ h2 (h23.mpr h)
      have hEq : S = ∅ := by
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      simp [hEq]
  · intro hS
    have h0 : @MeasurableSet (Fin 4) (MeasurableSpace.generateFrom fourPointGenSets) {0} :=
      MeasurableSpace.measurableSet_generateFrom (by simp [fourPointGenSets])
    have h1 : @MeasurableSet (Fin 4) (MeasurableSpace.generateFrom fourPointGenSets) {1} :=
      MeasurableSpace.measurableSet_generateFrom (by simp [fourPointGenSets])
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom fourPointGenSets)
    · exact @MeasurableSet.univ _ (MeasurableSpace.generateFrom fourPointGenSets)
    · exact h0
    · exact h1
    · have hEq : ({0, 1} : Set (Fin 4)) = {0} ∪ {1} := by ext x; simp [or_comm]
      rw [hEq]
      exact h0.union h1
    · have hEq : ({1, 2, 3} : Set (Fin 4)) = ({0} : Set (Fin 4))ᶜ := by
        ext x
        fin_cases x <;> simp
      rw [hEq]
      exact h0.compl
    · have hEq : ({0, 2, 3} : Set (Fin 4)) = ({1} : Set (Fin 4))ᶜ := by
        ext x
        fin_cases x <;> simp
      rw [hEq]
      exact h1.compl
    · have hEq : ({2, 3} : Set (Fin 4)) = ({0} ∪ {1} : Set (Fin 4))ᶜ := by
        ext x
        fin_cases x <;> simp
      rw [hEq]
      exact (h0.union h1).compl

/-- A probability measure `P` assigns total mass `1` to `Set.univ` (both in `ℝ≥0∞` and `ℝ`) and
assigns every event a real probability in `[0, 1]`. -/
theorem probMeasure_univ_and_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    P Set.univ = 1 ∧ P.real Set.univ = 1 ∧ ∀ A : Set Ω, P.real A ∈ Set.Icc 0 1 :=
  ⟨measure_univ, probReal_univ, fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩⟩

/-- A real-valued function `X : Ω → ℝ` on a measurable space is measurable if and only if the
preimage `X ⁻¹' B` is measurable for every Borel set `B : Set ℝ`. -/
theorem measurable_real_iff_preimage_borel {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) :
    Measurable X ↔ ∀ B : Set ℝ, MeasurableSet B → MeasurableSet (X ⁻¹' B) :=
  Iff.rfl

/-- The distribution (pushforward law) `Measure.map X P` of a real-valued random variable
`X : Ω → ℝ` with respect to a measure `P` on `Ω`. -/
noncomputable def randomVarDist {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) : Measure ℝ :=
  Measure.map X P

/-- Unfolding equation for `ProbabilityTheory.randomVarDist`. -/
theorem randomVarDist_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    randomVarDist P X = Measure.map X P := by
  rfl

/-- Evaluating `ProbabilityTheory.randomVarDist P X` on a Borel set `B` gives `P (X ⁻¹' B)`. -/
@[simp, grind =]
theorem randomVarDist_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) {B : Set ℝ} (hB : MeasurableSet B) :
    randomVarDist P X B = P (X ⁻¹' B) :=
  Measure.map_apply hX hB

/-- Evaluating the real-valued distribution `(ProbabilityTheory.randomVarDist P X).real` on a Borel
set `B` gives `P.real (X ⁻¹' B)`. -/
@[simp, grind =]
theorem randomVarDist_real_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → ℝ}
    (hX : Measurable X) {B : Set ℝ} (hB : MeasurableSet B) :
    (randomVarDist P X).real B = P.real (X ⁻¹' B) :=
  map_measureReal_apply hX hB

/-- The distribution `ProbabilityTheory.randomVarDist P X` of any function `X : Ω → ℝ` under a
probability measure `P` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureRandomVarDist {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    IsProbabilityMeasure (randomVarDist P X) := by
  rw [randomVarDist_def]
  infer_instance

/-- For a probability measure `P`, a measurable real random variable `X : Ω → ℝ`, and a Borel set
`B : Set ℝ`, the pushforward distribution `Measure.map X P` (equivalently `randomVarDist P X`)
evaluates to `P (X ⁻¹' B)` in `ℝ≥0∞` and `P.real (X ⁻¹' B) ∈ [0, 1]` in `ℝ`, and forms a
probability measure on `ℝ`. -/
theorem randomVarDist_properties {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (Measure.map X P) B = P (X ⁻¹' B) ∧
    (Measure.map X P).real B = P.real (X ⁻¹' B) ∧
    (randomVarDist P X).real B ∈ Set.Icc 0 1 ∧
    P.real (X ⁻¹' B) ∈ Set.Icc 0 1 ∧
    IsProbabilityMeasure (Measure.map X P) :=
  ⟨Measure.map_apply hX hB,
    map_measureReal_apply hX hB,
    ⟨measureReal_nonneg, measureReal_le_one⟩,
    ⟨measureReal_nonneg, measureReal_le_one⟩,
    inferInstance⟩

end ProbabilityAndRandomVariables

section LebesgueIntegration

/-- The real indicator function `A.indicator (1 : Ω → ℝ)` evaluates to `1` on `A` and to `0` on
the complement of `A`. -/
theorem indicator_one_eq_one_and_zero {Ω : Type*} (A : Set Ω) :
    (∀ ω ∈ A, A.indicator (1 : Ω → ℝ) ω = 1) ∧
    (∀ ω ∉ A, A.indicator (1 : Ω → ℝ) ω = 0) :=
  ⟨fun _ hω ↦ Set.indicator_of_mem hω _, fun _ hω ↦ Set.indicator_of_notMem hω _⟩

/-- Four-case preimage formula for the real indicator function `A.indicator (1 : Ω → ℝ)` of an
arbitrary subset `A : Set Ω` with respect to any target set `B : Set ℝ`. -/
theorem preimage_indicator_one_cases {Ω : Type*} (A : Set Ω) (B : Set ℝ) :
    (1 ∈ B ∧ 0 ∉ B → (A.indicator (1 : Ω → ℝ)) ⁻¹' B = A) ∧
    (0 ∈ B ∧ 1 ∉ B → (A.indicator (1 : Ω → ℝ)) ⁻¹' B = Aᶜ) ∧
    (0 ∈ B ∧ 1 ∈ B → (A.indicator (1 : Ω → ℝ)) ⁻¹' B = Set.univ) ∧
    (0 ∉ B ∧ 1 ∉ B → (A.indicator (1 : Ω → ℝ)) ⁻¹' B = ∅) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h0⟩
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h1, h0]
  · rintro ⟨h0, h1⟩
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h0, h1]
  · rintro ⟨h0, h1⟩
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h0, h1]
  · rintro ⟨h0, h1⟩
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h0, h1]

/-- The real indicator function `A.indicator (1 : Ω → ℝ)` is measurable with respect to every
$\sigma$-algebra `m` on `Ω` in which `A` is measurable. -/
theorem measurable_indicator_one_of_measurableSet {Ω : Type*} {m : MeasurableSpace Ω}
    {A : Set Ω} (hA : @MeasurableSet Ω m A) :
    @Measurable Ω ℝ m _ (A.indicator (1 : Ω → ℝ)) := by
  intro B _
  have hcases := preimage_indicator_one_cases A B
  by_cases h1 : (1 : ℝ) ∈ B <;> by_cases h0 : (0 : ℝ) ∈ B
  · rw [hcases.2.2.1 ⟨h0, h1⟩]
    exact @MeasurableSet.univ Ω m
  · rw [hcases.1 ⟨h1, h0⟩]
    exact hA
  · rw [hcases.2.1 ⟨h0, h1⟩]
    exact hA.compl
  · rw [hcases.2.2.2 ⟨h0, h1⟩]
    exact @MeasurableSet.empty Ω m

/-- The real indicator function `A.indicator (1 : Ω → ℝ)` is measurable with respect to a
$\sigma$-algebra `m` on `Ω` if and only if `A` is `m`-measurable. -/
theorem measurable_indicator_one_iff {Ω : Type*} {m : MeasurableSpace Ω} {A : Set Ω} :
    @Measurable Ω ℝ m _ (A.indicator (1 : Ω → ℝ)) ↔ @MeasurableSet Ω m A := by
  refine ⟨fun h ↦ ?_, measurable_indicator_one_of_measurableSet⟩
  have hpre : (A.indicator (1 : Ω → ℝ)) ⁻¹' ({1} : Set ℝ) = A :=
    (preimage_indicator_one_cases A {1}).1 ⟨Set.mem_singleton 1, by simp⟩
  rw [← hpre]
  exact h (measurableSet_singleton (1 : ℝ))

/-- Every real-valued simple function `g : SimpleFunc Ω ℝ` can be written as a finite sum
`∑ i : Fin n, a i * (A i).indicator 1` for real coefficients `a i` and measurable sets `A i`. -/
theorem SimpleFunc.exists_finset_sum_indicator {Ω : Type*} [MeasurableSpace Ω]
    (g : SimpleFunc Ω ℝ) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (A : Fin n → Set Ω),
      (∀ i, MeasurableSet (A i)) ∧
      ∀ ω, g ω = ∑ i, a i * (A i).indicator (1 : Ω → ℝ) ω := by
  classical
  let e : Fin g.range.card ≃ g.range := g.range.equivFin.symm
  refine ⟨g.range.card, fun i ↦ (e i : ℝ), fun i ↦ g ⁻¹' {(e i : ℝ)},
    fun i ↦ g.measurableSet_fiber (e i : ℝ), fun ω ↦ ?_⟩
  let i₀ : Fin g.range.card := e.symm ⟨g ω, g.mem_range_self ω⟩
  have hi₀ : (e i₀ : ℝ) = g ω := by
    simp [i₀]
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro i _ hne
    have hnotMem : ω ∉ g ⁻¹' {(e i : ℝ)} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      intro hEq
      apply hne
      apply e.injective
      ext
      exact hEq.symm.trans hi₀.symm
    simp [Set.indicator_of_notMem hnotMem]
  · intro hnotMem
    exact (hnotMem (Finset.mem_univ i₀)).elim

/-- The `ℝ≥0∞`-valued Lebesgue integral of a finite linear combination of indicator functions of
measurable sets over `Finset.range n` equals the corresponding weighted sum of measures. -/
theorem lintegral_sum_range_mul_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℕ → ℝ≥0∞) {A : ℕ → Set Ω} {n : ℕ} (hA : ∀ i < n, MeasurableSet (A i)) :
    ∫⁻ ω, (∑ i ∈ Finset.range n, a i * (A i).indicator 1 ω) ∂μ =
      ∑ i ∈ Finset.range n, a i * μ (A i) := by
  have hmeas : ∀ i ∈ Finset.range n, Measurable fun ω ↦ a i * (A i).indicator 1 ω := by
    intro i hi
    exact measurable_const.mul (measurable_const.indicator (hA i (Finset.mem_range.mp hi)))
  calc
    ∫⁻ ω, (∑ i ∈ Finset.range n, a i * (A i).indicator 1 ω) ∂μ
        = ∑ i ∈ Finset.range n, ∫⁻ ω, a i * (A i).indicator 1 ω ∂μ :=
      lintegral_finsetSum (Finset.range n) hmeas
    _ = ∑ i ∈ Finset.range n, a i * μ (A i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [lintegral_const_mul (a i) (measurable_one.indicator (hA i hi')),
        lintegral_indicator_one (hA i hi')]

/-- The real Bochner integral of a finite linear combination of indicator functions of measurable
sets of finite measure over `Finset.range n` equals the weighted sum of their real measures. -/
theorem integral_sum_range_mul_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℕ → ℝ) {A : ℕ → Set Ω} {n : ℕ} (hA : ∀ i < n, MeasurableSet (A i))
    (hfin : ∀ i < n, μ (A i) < ⊤) :
    ∫ ω, (∑ i ∈ Finset.range n, a i * (A i).indicator (1 : Ω → ℝ) ω) ∂μ =
      ∑ i ∈ Finset.range n, a i * μ.real (A i) := by
  have hint : ∀ i ∈ Finset.range n,
      Integrable (fun ω ↦ a i * (A i).indicator (1 : Ω → ℝ) ω) μ := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hind : Integrable ((A i).indicator (1 : Ω → ℝ)) μ :=
      (integrable_indicator_iff (hA i hi')).mpr (integrableOn_const (hfin i hi').ne)
    exact hind.const_mul (a i)
  calc
    ∫ ω, (∑ i ∈ Finset.range n, a i * (A i).indicator (1 : Ω → ℝ) ω) ∂μ
        = ∑ i ∈ Finset.range n, ∫ ω, a i * (A i).indicator (1 : Ω → ℝ) ω ∂μ :=
      integral_finsetSum (Finset.range n) hint
    _ = ∑ i ∈ Finset.range n, a i * μ.real (A i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [integral_const_mul, integral_indicator (hA i hi')]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]

/-- Linearity of the real Bochner integral for linear combinations `a * f + b * g` of integrable
functions. -/
theorem integral_linear_combination {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : ℝ) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, (a * f ω + b * g ω) ∂μ = a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

/-- Linearity of the `ℝ≥0∞`-valued Lebesgue integral for linear combinations `a * f + b * g` of
measurable functions. -/
theorem lintegral_linear_combination {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : ℝ≥0∞) {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, (a * f ω + b * g ω) ∂μ = a * ∫⁻ ω, f ω ∂μ + b * ∫⁻ ω, g ω ∂μ := by
  rw [lintegral_add_left (hf.const_mul a), lintegral_const_mul a hf,
    lintegral_const_mul b hg]

/-- Monotonicity of the real Bochner integral for integrable functions satisfying `f ≤ g`
pointwise. -/
theorem integral_mono_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hfg : f ≤ g) :
    ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ :=
  integral_mono hf hg hfg

/-- Monotonicity of the `ℝ≥0∞`-valued Lebesgue integral for functions satisfying `f ≤ g`
pointwise. -/
theorem lintegral_mono_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ≥0∞} (hfg : f ≤ g) :
    ∫⁻ ω, f ω ∂μ ≤ ∫⁻ ω, g ω ∂μ :=
  lintegral_mono hfg

/-- Countable additivity of the `ℝ≥0∞`-valued Lebesgue integral for sequences of measurable
functions `f : ℕ → Ω → ℝ≥0∞`. -/
theorem lintegral_tsum_of_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, (∑' i, f i ω) ∂μ = ∑' i, ∫⁻ ω, f i ω ∂μ :=
  lintegral_tsum fun i ↦ (hf i).aemeasurable

/-- Countable additivity of the real Bochner integral for sequences of integrable functions whose
`L¹` norms form a summable series. -/
theorem integral_tsum_eq_tsum_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℕ → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    (hsum : Summable (fun i ↦ ∫ ω, ‖f i ω‖ ∂μ)) :
    ∫ ω, (∑' i, f i ω) ∂μ = ∑' i, ∫ ω, f i ω ∂μ :=
  (integral_tsum_of_summable_integral_norm hf hsum).symm

/-- Every measurable function `f : Ω → ℝ≥0∞` is the pointwise limit of a monotone increasing
sequence of `ℝ≥0∞`-valued simple functions. -/
theorem exists_monotone_simpleFunc_tendsto_ennreal {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∃ x : ℕ → SimpleFunc Ω ℝ≥0∞,
      Monotone x ∧ ∀ ω, Filter.Tendsto (fun i ↦ x i ω) Filter.atTop (nhds (f ω)) :=
  ⟨SimpleFunc.eapprox f, SimpleFunc.monotone_eapprox f, SimpleFunc.tendsto_eapprox hf⟩

end LebesgueIntegration

end Papers.arxiv_2407_11914
