module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Core Definitions for Optimal E-Value Testing of Properly Constrained Hypotheses

This module defines the foundational objects studied in Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v3`),
under standard Lean axioms:

- Borel probability measures `probSpace Y` (`𝒫_Y`) supported in a subset `Y ⊆ ℝⁿ`,
  pullback subtype measures `subMeasure X P`, expectations `expectENN`, `expectReal`,
  and `expectVec`, and integrable domains `probPhi X Φ` (`𝒫_Φ`).
- Hypotheses, e-variables, e-classes, extended logarithmic rewards `elog`, and
  sequential `Ee`-restricted testing strategies (`TestingStrategy`, `cumulativeReward`).
- Pointwise majorisation, majorising and optimal e-classes, and maximal e-variables.
- Constraints, proper and minimal constraints, finitely and properly constrained
  hypotheses, linear span `spanPhi`, dual parameter sets `lambdaSet` / `lambdaFull`,
  and the dual e-class `dualEClassOf` / `dualEClass`.
- Compatible and matching sets, restricted hypotheses `restrictHyp`, and loosely /
  properly loosely constrained hypotheses together with `looseLambda` and
  `looseDualEClass`.

## Main declarations

- `Papers.«arxiv-2412.21125».probSpace`, `Papers.«arxiv-2412.21125».probPhi`
- `Papers.«arxiv-2412.21125».IsHypothesis`, `Papers.«arxiv-2412.21125».IsEVariable`
- `Papers.«arxiv-2412.21125».TestingStrategy`, `Papers.«arxiv-2412.21125».cumulativeReward`
- `Papers.«arxiv-2412.21125».IsMajorisingEClass`, `Papers.«arxiv-2412.21125».IsOptimalEClass`
- `Papers.«arxiv-2412.21125».IsConstraint`, `Papers.«arxiv-2412.21125».IsProperConstraint`,
  `Papers.«arxiv-2412.21125».IsMinimalConstraint`
- `Papers.«arxiv-2412.21125».IsFinitelyConstrained`,
  `Papers.«arxiv-2412.21125».IsProperlyConstrained`
- `Papers.«arxiv-2412.21125».dualEClassOf`, `Papers.«arxiv-2412.21125».dualEClass`
- `Papers.«arxiv-2412.21125».IsCompatibleSet`, `Papers.«arxiv-2412.21125».IsMatchingSet`
- `Papers.«arxiv-2412.21125».IsLooselyConstrained`,
  `Papers.«arxiv-2412.21125».IsProperlyLooselyConstrained`

## Source correspondence

- Notation (`sec:introduction`, `main.tex:127–138`): `probSpace`, `l1Norm`, `probPhi`,
  `expectENN`, `expectReal`, `expectVec`, `spanPhi`, `relBoundary`.
- Section 2 (`sec:AHT`, `main.tex:155–173`): `IsHypothesis`, `IsEVariable`, `eVars`,
  `IsEClass`, `TestingStrategy` (`def:game`), `cumulativeReward`.
- Section 3 (`sec:majopt`, `main.tex:195–201`): `IsMajorisingEClass`, `IsOptimalEClass`
  (`def:maj`), `IsMaximalEVar`, `maxEVars`.
- Section 4 (`sec:PCH`, `main.tex:277–283`): `IsConstraint`, `IsProperConstraint`,
  `IsMinimalConstraint`, `IsFinitelyConstrained`, `IsProperlyConstrained`.
- Section 5 (`sec:dual`, `main.tex:325–330`): `lambdaFull`, `dualEVar`, `dualEClassOf`,
  `dualEClass` (`def:dual`).
- Section 7 (`sec:matching`, `main.tex:406–412`): `IsCompatibleSet`, `IsMatchingSet`,
  `restrictHyp`.
- Section 8 (`sec:optimal`, `main.tex:447`): `lambdaSet`.
- Section 9 (`sec:extensions`, `main.tex:562–571`): `pairConstraint`,
  `IsLooseConstraintPair`, `IsProperLooseConstraintPair`, `IsLooselyConstrained`,
  `IsProperlyLooselyConstrained` (`def:loosely`), `looseLambda`, `looseDualEClass`.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Ambient Euclidean probability measures and expectations -/

/-- The `ℓ¹` norm `∑ i, |v i|` of a vector `v` in Euclidean `m`-space. -/
def l1Norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, |v i|

theorem l1Norm_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l1Norm v = ∑ i : Fin m, |v i| := by rfl

@[simp, grind =]
theorem l1Norm_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l1Norm v = ∑ i : Fin m, |v i| := by rfl

theorem l1Norm_zero {m : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [l1Norm]

theorem l1Norm_nonneg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem norm_le_l1Norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ‖v‖ ≤ l1Norm v := by
  have hv : v = ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    ‖v‖ = ‖∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hv]
    _ ≤ ∑ i : Fin m, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |v i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

theorem l1Norm_le_card_mul_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    l1Norm v ≤ m * ‖v‖ := by
  calc
    ∑ i : Fin m, |v i| ≤ ∑ _i : Fin m, ‖v‖ :=
      Finset.sum_le_sum fun i _ ↦ by simpa using PiLp.norm_apply_le v i
    _ = m * ‖v‖ := by simp

theorem continuous_l1Norm {m : ℕ} : Continuous (l1Norm (m := m)) := by
  unfold l1Norm
  fun_prop

/-- The set `𝒫_Y` of Borel probability measures on `ℝⁿ` whose topological support is
contained in `Y`. -/
def probSpace {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  {P | (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ Y}

theorem probSpace_def {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) :
    probSpace Y =
      {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) |
        (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ Y} := by rfl

@[simp, grind =]
theorem mem_probSpace_iff {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ probSpace Y ↔ (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ Y := by rfl

theorem probSpace_mono {n : ℕ} {Y₁ Y₂ : Set (EuclideanSpace ℝ (Fin n))} (h : Y₁ ⊆ Y₂) :
    probSpace Y₁ ⊆ probSpace Y₂ :=
  fun _ hP ↦ Subset.trans hP h

/-- The Dirac probability measure concentrated at `x ∈ ℝⁿ`. -/
noncomputable def diracProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

theorem diracProb_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    diracProb x = ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩ := by rfl

@[simp]
theorem coe_diracProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ((diracProb x : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) = Measure.dirac x := by rfl

theorem support_diracProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ((diracProb x : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))).support = {x} := by
  ext y
  rw [coe_diracProb, Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hyx
    have hopen : IsOpen ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
    have hnhds : ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∈ 𝓝 y := hopen.mem_nhds hyx
    have hpos := h _ hnhds
    simp at hpos
  · intro hyx U hU
    subst hyx
    have hxU : y ∈ U := mem_of_mem_nhds hU
    have hmeas : (0 : ℝ≥0∞) < Measure.dirac y {y} := by simp
    exact hmeas.trans_le (measure_mono (singleton_subset_iff.mpr hxU))

theorem diracProb_mem_probSpace {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y) : diracProb x ∈ probSpace Y := by
  rw [mem_probSpace_iff, support_diracProb, singleton_subset_iff]
  exact hx

/-- The pullback Borel measure on a subset `X ⊆ ℝⁿ` induced by a probability measure `P`
on `ℝⁿ`. -/
noncomputable def subMeasure {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure X :=
  (P : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val

theorem subMeasure_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    subMeasure X P = (P : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val := by rfl

theorem measure_compl_eq_zero_of_mem_probSpace {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probSpace X) :
    (P : Measure (EuclideanSpace ℝ (Fin n))) Xᶜ = 0 := by
  apply measure_mono_null (compl_subset_compl.mpr hP)
  exact Measure.measure_compl_support

theorem measure_eq_one_of_mem_probSpace {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ probSpace X) :
    (P : Measure (EuclideanSpace ℝ (Fin n))) X = 1 := by
  have hcompl := measure_compl_eq_zero_of_mem_probSpace hP
  have hpart := measure_add_measure_compl (μ := (P : Measure (EuclideanSpace ℝ (Fin n))))
    hX.measurableSet
  rw [hcompl, add_zero, measure_univ] at hpart
  exact hpart

theorem subMeasure_apply {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) {s : Set X} (hs : MeasurableSet s) :
    subMeasure X P s = (P : Measure (EuclideanSpace ℝ (Fin n))) (Subtype.val '' s) := by
  rw [subMeasure]
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht ↦ (MeasurableEmbedding.subtype_coe hX.measurableSet).measurableSet_image.mpr ht)
    (P : Measure (EuclideanSpace ℝ (Fin n))) hs

theorem subMeasure_singleton {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (x : X) :
    subMeasure X P {x} =
      (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} := by
  rw [subMeasure_apply hX P (measurableSet_singleton x), image_singleton]

theorem isProbabilityMeasure_subMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ probSpace X) : IsProbabilityMeasure (subMeasure X P) := by
  refine ⟨?_⟩
  rw [subMeasure_apply hX P MeasurableSet.univ, Subtype.coe_image_univ]
  exact measure_eq_one_of_mem_probSpace hX hP

/-- Pushforward of a probability measure on a subset `X ⊆ ℝⁿ` to a probability measure on `ℝⁿ`. -/
noncomputable def liftProbMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (μ : ProbabilityMeasure X) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  ⟨(μ : Measure X).map Subtype.val,
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp⟩⟩

theorem liftProbMeasure_def {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (μ : ProbabilityMeasure X) :
    liftProbMeasure μ =
      ⟨(μ : Measure X).map Subtype.val,
        ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp⟩⟩ := by rfl

@[simp]
theorem coe_liftProbMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (μ : ProbabilityMeasure X) :
    ((liftProbMeasure μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) = (μ : Measure X).map Subtype.val := by rfl

theorem liftProbMeasure_mem_probSpace {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (μ : ProbabilityMeasure X) :
    liftProbMeasure μ ∈ probSpace X := by
  rw [mem_probSpace_iff, coe_liftProbMeasure]
  apply Measure.support_subset_of_isClosed hX
  rw [mem_ae_iff, Measure.map_apply measurable_subtype_coe hX.isOpen_compl.measurableSet]
  have hpre : (Subtype.val : X → EuclideanSpace ℝ (Fin n)) ⁻¹' Xᶜ = ∅ := by
    ext x; simp
  simp [hpre]

@[simp]
theorem subMeasure_liftProbMeasure {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (μ : ProbabilityMeasure X) :
    subMeasure X (liftProbMeasure μ) = (μ : Measure X) := by
  rw [subMeasure, coe_liftProbMeasure]
  exact (MeasurableEmbedding.subtype_coe hX.measurableSet).comap_map (μ : Measure X)

@[simp]
theorem subMeasure_diracProb {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (x : X) :
    subMeasure X (diracProb (x : EuclideanSpace ℝ (Fin n))) = Measure.dirac x := by
  let δx : ProbabilityMeasure X := ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
  have heq : diracProb (x : EuclideanSpace ℝ (Fin n)) = liftProbMeasure δx := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_diracProb, coe_liftProbMeasure]
    exact (Measure.map_dirac' measurable_subtype_coe x).symm
  rw [heq, subMeasure_liftProbMeasure hX]
  rfl

/-- Lebesgue expectation `∫⁻ x, ENNReal.ofReal (f x) ∂P` of a scalar function `f : X → ℝ`. -/
noncomputable def expectENN {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) ∂(subMeasure X P)

theorem expectENN_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) :
    expectENN X P f = ∫⁻ x, ENNReal.ofReal (f x) ∂(subMeasure X P) := by rfl

@[simp]
theorem expectENN_apply {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) :
    expectENN X P f = ∫⁻ x, ENNReal.ofReal (f x) ∂(subMeasure X P) := by rfl

/-- Bochner expectation `∫ x, f x ∂P` of a real-valued function `f : X → ℝ`. -/
noncomputable def expectReal {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂(subMeasure X P)

theorem expectReal_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) :
    expectReal X P f = ∫ x, f x ∂(subMeasure X P) := by rfl

@[simp]
theorem expectReal_apply {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (f : X → ℝ) :
    expectReal X P f = ∫ x, f x ∂(subMeasure X P) := by rfl

/-- Bochner expectation `∫ x, Φ x ∂P` of a vector-valued function `Φ : X → ℝᵐ`. -/
noncomputable def expectVec {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∫ x, Φ x ∂(subMeasure X P)

theorem expectVec_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    expectVec X P Φ = ∫ x, Φ x ∂(subMeasure X P) := by rfl

@[simp]
theorem expectVec_apply {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    expectVec X P Φ = ∫ x, Φ x ∂(subMeasure X P) := by rfl

/-- The set `𝒫_Φ` of measures `P ∈ 𝒫_X` under which `‖Φ‖₁` has finite expectation. -/
def probPhi {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  {P ∈ probSpace X | expectENN X P (fun x ↦ l1Norm (Φ x)) < ⊤}

theorem probPhi_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    probPhi X Φ = {P ∈ probSpace X | expectENN X P (fun x ↦ l1Norm (Φ x)) < ⊤} := by rfl

@[simp, grind =]
theorem mem_probPhi_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ probPhi X Φ ↔ P ∈ probSpace X ∧ expectENN X P (fun x ↦ l1Norm (Φ x)) < ⊤ := by rfl

theorem probPhi_subset_probSpace {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Φ : X → EuclideanSpace ℝ (Fin m)) : probPhi X Φ ⊆ probSpace X :=
  fun _ hP ↦ hP.1

theorem mem_probPhi_iff_integrable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Measurable Φ)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ probPhi X Φ ↔ P ∈ probSpace X ∧ Integrable Φ (subMeasure X P) := by
  rw [mem_probPhi_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Integrable, and_iff_right hΦ.aestronglyMeasurable, HasFiniteIntegral, expectENN_apply]
  have henorm : ∀ x : X, ‖Φ x‖ₑ = ENNReal.ofReal ‖Φ x‖ := fun x ↦ by
    rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    rfl
  constructor
  · intro hfin
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hfin
    rw [henorm x]
    exact ENNReal.ofReal_le_ofReal (norm_le_l1Norm (Φ x))
  · intro hfin
    have hmul : ∫⁻ x, ENNReal.ofReal ((m : ℝ) * ‖Φ x‖) ∂(subMeasure X P) < ⊤ := by
      have hrewrite : (fun x ↦ ENNReal.ofReal ((m : ℝ) * ‖Φ x‖)) =
          fun x ↦ ENNReal.ofReal (m : ℝ) * ‖Φ x‖ₑ := by
        ext x
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), henorm x]
      rw [hrewrite, lintegral_const_mul'' _ hΦ.aestronglyMeasurable.eNorm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hmul
    exact ENNReal.ofReal_le_ofReal (l1Norm_le_card_mul_norm (Φ x))

/-! ### Hypotheses, e-variables, and sequential testing games (Section 2) -/

/-- A hypothesis on `X` is a non-empty subset `H ⊆ 𝒫_X`. -/
def IsHypothesis {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  H.Nonempty ∧ H ⊆ probSpace X

theorem isHypothesis_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsHypothesis X H = (H.Nonempty ∧ H ⊆ probSpace X) := by rfl

@[simp, grind =]
theorem isHypothesis_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    IsHypothesis X H ↔ H.Nonempty ∧ H ⊆ probSpace X := by rfl

theorem IsHypothesis.nonempty_domain {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsHypothesis X H) :
    X.Nonempty := by
  obtain ⟨P, hPH⟩ := hH.1
  have h0 : (P : Measure (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    intro h
    simpa [h] using (measure_univ (μ := (P : Measure (EuclideanSpace ℝ (Fin n)))))
  exact (Measure.nonempty_support h0).mono (hH.2 hPH)

/-- An e-variable with respect to `H` on `X` is a non-negative Borel function `E : X → ℝ`
satisfying `⟨P, E⟩ ≤ 1` for every `P ∈ H`. -/
def IsEVariable {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (E : X → ℝ) : Prop :=
  Measurable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ H, expectENN X P E ≤ 1

theorem isEVariable_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (E : X → ℝ) :
    IsEVariable X H E = (Measurable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ H, expectENN X P E ≤ 1) := by rfl

@[simp, grind =]
theorem isEVariable_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    IsEVariable X H E ↔ Measurable E ∧ (∀ x, 0 ≤ E x) ∧ ∀ P ∈ H, expectENN X P E ≤ 1 := by rfl

/-- The set `ℰ_H` of all e-variables on `X` with respect to `H`. -/
def eVars {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Set (X → ℝ) :=
  {E | IsEVariable X H E}

theorem eVars_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    eVars X H = {E | IsEVariable X H E} := by rfl

@[simp, grind =]
theorem mem_eVars_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    E ∈ eVars X H ↔ IsEVariable X H E := by rfl

theorem const_one_mem_eVars {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : H ⊆ probSpace X) :
    (fun _ : X ↦ (1 : ℝ)) ∈ eVars X H := by
  refine ⟨measurable_const, fun _ ↦ zero_le_one, fun P hPH ↦ ?_⟩
  have hprob := isProbabilityMeasure_subMeasure hX (hH hPH)
  simp [expectENN]

/-- An e-class for `H` on `X` is a subset `Ee ⊆ ℰ_H`. -/
def IsEClass {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (Ee : Set (X → ℝ)) : Prop :=
  Ee ⊆ eVars X H

theorem isEClass_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (Ee : Set (X → ℝ)) :
    IsEClass X H Ee = (Ee ⊆ eVars X H) := by rfl

@[simp, grind =]
theorem isEClass_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)} :
    IsEClass X H Ee ↔ Ee ⊆ eVars X H := by rfl

/-- Extended natural logarithm mapping `(0, +∞)` to `ℝ ⊆ [-∞, +∞]` and `(-∞, 0]` to `-∞`. -/
noncomputable def elog (r : ℝ) : EReal :=
  if r ≤ 0 then ⊥ else (Real.log r : EReal)

theorem elog_def (r : ℝ) : elog r = if r ≤ 0 then ⊥ else (Real.log r : EReal) := by rfl

@[simp]
theorem elog_of_nonpos {r : ℝ} (hr : r ≤ 0) : elog r = ⊥ := by
  simp [elog, hr]

@[simp]
theorem elog_of_pos {r : ℝ} (hr : 0 < r) : elog r = (Real.log r : EReal) := by
  simp [elog, not_le.mpr hr]

theorem elog_zero : elog 0 = ⊥ := by simp [elog]

theorem elog_one : elog 1 = 0 := by simp [elog]

theorem elog_ne_top (r : ℝ) : elog r ≠ ⊤ := by
  by_cases hr : r ≤ 0
  · simp [hr]
  · simp [not_le.mp hr]

/-- A measurable player strategy in an `Ee`-restricted sequential testing game on `X`:
at round `t = k + 1 ≥ 1`, given previous observations `(x₁, …, x_k)`, the player selects
`choose k (x₁, …, x_k) ∈ Ee` such that `(x₁, …, x_{k+1}) ↦ E_{k+1}(x_{k+1})` is Borel
measurable. -/
structure TestingStrategy {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Ee : Set (X → ℝ)) where
  /-- History-dependent choice of single-round e-variable at round `k + 1`. -/
  choose : ∀ k : ℕ, (Fin k → X) → (X → ℝ)
  /-- Every chosen function belongs to the restricted pool `Ee`. -/
  choose_mem : ∀ (k : ℕ) (hist : Fin k → X), choose k hist ∈ Ee
  /-- Joint Borel measurability of `(x₁, …, x_{k+1}) ↦ E_{k+1}(x₁, …, x_k)(x_{k+1})`. -/
  measurable_eval : ∀ k : ℕ,
    Measurable fun obs : Fin (k + 1) → X ↦ choose k (Fin.init obs) (obs (Fin.last k))

/-- Constant testing strategy that plays a fixed measurable `E₀ ∈ Ee` at every round. -/
def TestingStrategy.const {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {Ee : Set (X → ℝ)}
    (E₀ : X → ℝ) (hE₀ : E₀ ∈ Ee) (hm : Measurable E₀) : TestingStrategy X Ee where
  choose _ _ := E₀
  choose_mem _ _ := hE₀
  measurable_eval k := hm.comp (measurable_pi_apply (Fin.last k))

@[simp]
theorem TestingStrategy.const_choose {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (E₀ : X → ℝ) (hE₀ : E₀ ∈ Ee) (hm : Measurable E₀)
    (k : ℕ) (hist : Fin k → X) :
    (TestingStrategy.const E₀ hE₀ hm).choose k hist = E₀ := by rfl

/-- Cumulative logarithmic reward `R_T = ∑_{t=1}^T log E_t(X_t) ∈ [-∞, +∞)` after `T` rounds
on a 1-indexed observation sequence `(seq t)_{t ≥ 1}`. -/
noncomputable def cumulativeReward {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (seq : ℕ → X) (T : ℕ) : EReal :=
  ∑ k ∈ Finset.range T,
    elog (strat.choose k (fun i : Fin k ↦ seq (i.1 + 1)) (seq (k + 1)))

theorem cumulativeReward_def {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (seq : ℕ → X) (T : ℕ) :
    cumulativeReward strat seq T =
      ∑ k ∈ Finset.range T,
        elog (strat.choose k (fun i : Fin k ↦ seq (i.1 + 1)) (seq (k + 1))) := by rfl

@[simp]
theorem cumulativeReward_zero {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (seq : ℕ → X) :
    cumulativeReward strat seq 0 = 0 := by
  simp [cumulativeReward]

/-! ### Majorising, optimal, and maximal e-classes (Section 3) -/

/-- An e-class `Ee ⊆ ℰ_H` is majorising if every `E ∈ ℰ_H` is pointwise dominated by some
`E' ∈ Ee`. -/
def IsMajorisingEClass {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (Ee : Set (X → ℝ)) : Prop :=
  Ee ⊆ eVars X H ∧ ∀ E ∈ eVars X H, ∃ E' ∈ Ee, E ≤ E'

theorem isMajorisingEClass_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (Ee : Set (X → ℝ)) :
    IsMajorisingEClass X H Ee = (Ee ⊆ eVars X H ∧ ∀ E ∈ eVars X H, ∃ E' ∈ Ee, E ≤ E') := by rfl

@[simp, grind =]
theorem isMajorisingEClass_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)} :
    IsMajorisingEClass X H Ee ↔ Ee ⊆ eVars X H ∧ ∀ E ∈ eVars X H, ∃ E' ∈ Ee, E ≤ E' := by rfl

/-- A majorising e-class `Ee` is optimal if it is included in every majorising e-class. -/
def IsOptimalEClass {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (Ee : Set (X → ℝ)) : Prop :=
  IsMajorisingEClass X H Ee ∧ ∀ Ee', IsMajorisingEClass X H Ee' → Ee ⊆ Ee'

theorem isOptimalEClass_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (Ee : Set (X → ℝ)) :
    IsOptimalEClass X H Ee =
      (IsMajorisingEClass X H Ee ∧ ∀ Ee', IsMajorisingEClass X H Ee' → Ee ⊆ Ee') := by rfl

@[simp, grind =]
theorem isOptimalEClass_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)} :
    IsOptimalEClass X H Ee ↔
      IsMajorisingEClass X H Ee ∧ ∀ Ee', IsMajorisingEClass X H Ee' → Ee ⊆ Ee' := by rfl

/-- An e-variable `E ∈ ℰ_H` is maximal if no `E' ∈ ℰ_H` strictly majorises `E`. -/
def IsMaximalEVar {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (E : X → ℝ) : Prop :=
  E ∈ eVars X H ∧ ¬ ∃ E' ∈ eVars X H, E < E'

theorem isMaximalEVar_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) (E : X → ℝ) :
    IsMaximalEVar X H E = (E ∈ eVars X H ∧ ¬ ∃ E' ∈ eVars X H, E < E') := by rfl

@[simp, grind =]
theorem isMaximalEVar_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    IsMaximalEVar X H E ↔ E ∈ eVars X H ∧ ¬ ∃ E' ∈ eVars X H, E < E' := by rfl

/-- The set of all maximal e-variables on `X` with respect to `H`. -/
def maxEVars {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Set (X → ℝ) :=
  {E | IsMaximalEVar X H E}

theorem maxEVars_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    maxEVars X H = {E | IsMaximalEVar X H E} := by rfl

@[simp, grind =]
theorem mem_maxEVars_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    E ∈ maxEVars X H ↔ IsMaximalEVar X H E := by rfl

/-! ### Relative boundary, constraints, and dual e-classes (Sections 4, 5, 8) -/

/-- The relative boundary `C \ relint(C)` of a subset `C ⊆ ℝᵐ`. -/
noncomputable def relBoundary {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  C \ intrinsicInterior ℝ C

theorem relBoundary_def {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) :
    relBoundary C = C \ intrinsicInterior ℝ C := by rfl

@[simp, grind =]
theorem mem_relBoundary_iff {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ relBoundary C ↔ y ∈ C ∧ y ∉ intrinsicInterior ℝ C := by rfl

/-- The family `Π₀` of supporting hyperplanes `{y | ⟪v, y⟫ = 0}` (`v ≠ 0`) of `C` in `ℝᵐ`
containing `0`. -/
def supportingHyperplanesZero {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) :
    Set (Set (EuclideanSpace ℝ (Fin m))) :=
  {π | ∃ v : EuclideanSpace ℝ (Fin m),
    v ≠ 0 ∧ π = {y | inner ℝ v y = 0} ∧ ∀ y ∈ C, 0 ≤ inner ℝ v y}

theorem supportingHyperplanesZero_def {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) :
    supportingHyperplanesZero C =
      {π | ∃ v : EuclideanSpace ℝ (Fin m),
        v ≠ 0 ∧ π = {y | inner ℝ v y = 0} ∧ ∀ y ∈ C, 0 ≤ inner ℝ v y} := by rfl

@[simp, grind =]
theorem mem_supportingHyperplanesZero_iff {m : ℕ} {C π : Set (EuclideanSpace ℝ (Fin m))} :
    π ∈ supportingHyperplanesZero C ↔
      ∃ v : EuclideanSpace ℝ (Fin m),
        v ≠ 0 ∧ π = {y | inner ℝ v y = 0} ∧ ∀ y ∈ C, 0 ≤ inner ℝ v y := by rfl

/-- A continuous map `Φ : X → ℝᵐ` is a constraint for a hypothesis `H` on `X` if
`H = {P ∈ 𝒫_Φ | ⟨P, Φ⟩ = 0}`. -/
def IsConstraint {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ : X → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsHypothesis X H ∧ Continuous Φ ∧ H = {P ∈ probPhi X Φ | expectVec X P Φ = 0}

theorem isConstraint_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    IsConstraint X H Φ =
      (IsHypothesis X H ∧ Continuous Φ ∧ H = {P ∈ probPhi X Φ | expectVec X P Φ = 0}) := by rfl

@[simp, grind =]
theorem isConstraint_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} :
    IsConstraint X H Φ ↔
      IsHypothesis X H ∧ Continuous Φ ∧ H = {P ∈ probPhi X Φ | expectVec X P Φ = 0} := by rfl

/-- A constraint `Φ : X → ℝᵐ` for `H` is proper if `0 ∈ relint(conv Φ(X))`. -/
def IsProperConstraint {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ : X → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsConstraint X H Φ ∧
    (0 : EuclideanSpace ℝ (Fin m)) ∈ intrinsicInterior ℝ (convexHull ℝ (range Φ))

theorem isProperConstraint_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    IsProperConstraint X H Φ =
      (IsConstraint X H Φ ∧
        (0 : EuclideanSpace ℝ (Fin m)) ∈ intrinsicInterior ℝ (convexHull ℝ (range Φ))) := by rfl

@[simp, grind =]
theorem isProperConstraint_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} :
    IsProperConstraint X H Φ ↔
      IsConstraint X H Φ ∧
        (0 : EuclideanSpace ℝ (Fin m)) ∈ intrinsicInterior ℝ (convexHull ℝ (range Φ)) := by rfl

/-- A constraint `Φ : X → ℝᵐ` for `H` is minimal if `0 ∈ int(conv Φ(X))`. -/
def IsMinimalConstraint {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ : X → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsConstraint X H Φ ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (convexHull ℝ (range Φ))

theorem isMinimalConstraint_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    IsMinimalConstraint X H Φ =
      (IsConstraint X H Φ ∧
        (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (convexHull ℝ (range Φ))) := by rfl

@[simp, grind =]
theorem isMinimalConstraint_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} :
    IsMinimalConstraint X H Φ ↔
      IsConstraint X H Φ ∧
        (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (convexHull ℝ (range Φ)) := by rfl

theorem IsMinimalConstraint.isProperConstraint {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (h : IsMinimalConstraint X H Φ) :
    IsProperConstraint X H Φ :=
  ⟨h.1, interior_subset_intrinsicInterior h.2⟩

/-- A hypothesis `H` on `X` is finitely constrained if it admits a constraint `Φ : X → ℝᵐ`. -/
def IsFinitelyConstrained {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsConstraint X H Φ

theorem isFinitelyConstrained_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsFinitelyConstrained X H =
      ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsConstraint X H Φ := by rfl

@[simp, grind =]
theorem isFinitelyConstrained_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    IsFinitelyConstrained X H ↔
      ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsConstraint X H Φ := by rfl

/-- A hypothesis `H` on `X` is properly constrained if it admits a proper constraint
`Φ : X → ℝᵐ`. -/
def IsProperlyConstrained {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsProperConstraint X H Φ

theorem isProperlyConstrained_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsProperlyConstrained X H =
      ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsProperConstraint X H Φ := by rfl

@[simp, grind =]
theorem isProperlyConstrained_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    IsProperlyConstrained X H ↔
      ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsProperConstraint X H Φ := by rfl

theorem IsProperlyConstrained.isFinitelyConstrained {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (h : IsProperlyConstrained X H) :
    IsFinitelyConstrained X H := by
  obtain ⟨m, Φ, hΦ, _⟩ := h
  exact ⟨m, Φ, hΦ⟩

theorem IsFinitelyConstrained.isHypothesis {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (h : IsFinitelyConstrained X H) :
    IsHypothesis X H := by
  obtain ⟨_, _, hΦ, _, _⟩ := h
  exact hΦ

theorem IsProperlyConstrained.isHypothesis {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (h : IsProperlyConstrained X H) :
    IsHypothesis X H :=
  h.isFinitelyConstrained.isHypothesis

/-- Linear map sending `v ∈ ℝᵐ` to the scalar function `x ↦ ⟪v, Φ(x)⟫` on `X`. -/
noncomputable def evalPhiLin {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (X → ℝ) where
  toFun v x := inner ℝ v (Φ x)
  map_add' u v := by ext x; exact inner_add_left u v (Φ x)
  map_smul' c v := by ext x; exact real_inner_smul_left v (Φ x) c

@[simp]
theorem evalPhiLin_apply {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) (x : X) :
    evalPhiLin Φ v x = inner ℝ v (Φ x) := by rfl

/-- The linear span `Span Φ = {x ↦ ⟪λ, Φ(x)⟫ | λ ∈ ℝᵐ}` of the coordinate functions of `Φ`
inside `X → ℝ`. -/
noncomputable def spanPhi {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) : Submodule ℝ (X → ℝ) :=
  LinearMap.range (evalPhiLin Φ)

theorem spanPhi_def {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    spanPhi Φ = LinearMap.range (evalPhiLin Φ) := by rfl

@[simp, grind =]
theorem mem_spanPhi_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : X → ℝ} :
    f ∈ spanPhi Φ ↔ ∃ v : EuclideanSpace ℝ (Fin m), ∀ x : X, inner ℝ v (Φ x) = f x := by
  rw [spanPhi, LinearMap.mem_range]
  simp [funext_iff]

/-- The restricted dual parameter set `Λ_{Φ|S} = {λ ∈ ℝᵐ | ∀ x ∈ X ∩ S, ⟪λ, Φ(x)⟫ ≤ 1}`. -/
def lambdaSet {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {v | ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ S → inner ℝ v (Φ x) ≤ 1}

theorem lambdaSet_def {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin n))) :
    lambdaSet Φ S =
      {v | ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ S → inner ℝ v (Φ x) ≤ 1} := by rfl

@[simp, grind =]
theorem mem_lambdaSet_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {S : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ lambdaSet Φ S ↔ ∀ x : X, (x : EuclideanSpace ℝ (Fin n)) ∈ S → inner ℝ v (Φ x) ≤ 1 := by
  rfl

/-- The full dual parameter set `Λ_Φ = {λ ∈ ℝᵐ | ∀ x ∈ X, ⟪λ, Φ(x)⟫ ≤ 1}`. -/
def lambdaFull {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {v | ∀ x : X, inner ℝ v (Φ x) ≤ 1}

theorem lambdaFull_def {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    lambdaFull Φ = {v | ∀ x : X, inner ℝ v (Φ x) ≤ 1} := by rfl

@[simp, grind =]
theorem mem_lambdaFull_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ lambdaFull Φ ↔ ∀ x : X, inner ℝ v (Φ x) ≤ 1 := by rfl

@[simp]
theorem lambdaSet_self {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    lambdaSet Φ X = lambdaFull Φ := by
  ext v; simp

/-- The dual e-variable candidate `E_λ(x) = 1 - ⟪λ, Φ(x)⟫` associated with `λ ∈ ℝᵐ`. -/
noncomputable def dualEVar {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) : X → ℝ :=
  fun x ↦ 1 - inner ℝ v (Φ x)

theorem dualEVar_def {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    dualEVar Φ v = fun x ↦ 1 - inner ℝ v (Φ x) := by rfl

@[simp, grind =]
theorem dualEVar_apply {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) (x : X) :
    dualEVar Φ v x = 1 - inner ℝ v (Φ x) := by rfl

/-- The dual e-class `{1 - λ · Φ | λ ∈ Λ_Φ}` associated with a specific constraint `Φ`. -/
noncomputable def dualEClassOf {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) : Set (X → ℝ) :=
  dualEVar Φ '' lambdaFull Φ

theorem dualEClassOf_def {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : X → EuclideanSpace ℝ (Fin m)) :
    dualEClassOf Φ = dualEVar Φ '' lambdaFull Φ := by rfl

@[simp, grind =]
theorem mem_dualEClassOf_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {E : X → ℝ} :
    E ∈ dualEClassOf Φ ↔ ∃ v ∈ lambdaFull Φ, dualEVar Φ v = E := by rfl

/-- The constraint-independent dual e-class `ℰ_H^∨` of a hypothesis `H` on `X`. For any
properly constrained hypothesis `H`, this coincides with `dualEClassOf Φ` for every
constraint `Φ` of `H`. -/
def dualEClass {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Set (X → ℝ) :=
  {E | ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsConstraint X H Φ ∧ E ∈ dualEClassOf Φ}

theorem dualEClass_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    dualEClass X H =
      {E | ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)),
        IsConstraint X H Φ ∧ E ∈ dualEClassOf Φ} := by rfl

@[simp, grind =]
theorem mem_dualEClass_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {E : X → ℝ} :
    E ∈ dualEClass X H ↔
      ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)),
        IsConstraint X H Φ ∧ E ∈ dualEClassOf Φ := by rfl

/-! ### Compatible sets, matching sets, and restricted hypotheses (Section 7) -/

/-- A closed subset `S ⊆ X` is compatible for `H` if some `P ∈ H` has `supp P ⊆ S`. -/
def IsCompatibleSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed S ∧ S ⊆ X ∧ ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ S

theorem isCompatibleSet_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompatibleSet X H S =
      (IsClosed S ∧ S ⊆ X ∧
        ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ S) := by rfl

@[simp, grind =]
theorem isCompatibleSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsCompatibleSet X H S ↔
      IsClosed S ∧ S ⊆ X ∧
        ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ S := by rfl

/-- A subset `S ⊆ X` is a matching set for `H` if `S` is closed, `S ⊆ X`, and some `P ∈ H`
satisfies `supp P = S`. -/
def IsMatchingSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed S ∧ S ⊆ X ∧ ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support = S

theorem isMatchingSet_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsMatchingSet X H S =
      (IsClosed S ∧ S ⊆ X ∧
        ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support = S) := by rfl

@[simp, grind =]
theorem isMatchingSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsMatchingSet X H S ↔
      IsClosed S ∧ S ⊆ X ∧
        ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support = S := by rfl

theorem IsMatchingSet.isCompatibleSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMatchingSet X H S) :
    IsCompatibleSet X H S := by
  obtain ⟨hcl, hSX, P, hPH, hsupp⟩ := h
  exact ⟨hcl, hSX, P, hPH, hsupp.subset⟩

/-- The restriction `H_S = H ∩ 𝒫_S = {P ∈ H | supp P ⊆ S}` of `H` to `S`. -/
def restrictHyp {n : ℕ} (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  H ∩ probSpace S

theorem restrictHyp_def {n : ℕ} (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    restrictHyp H S = H ∩ probSpace S := by rfl

@[simp, grind =]
theorem mem_restrictHyp_iff {n : ℕ} {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {S : Set (EuclideanSpace ℝ (Fin n))} {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ restrictHyp H S ↔
      P ∈ H ∧ (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ S := by rfl

/-- Restriction `Φ|_S : S → α` of a map `Φ : X → α` along an inclusion `S ⊆ X`. -/
def restrictFun {α : Type*} {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X)
    (Φ : X → α) : S → α :=
  fun s ↦ Φ ⟨s.1, hSX s.2⟩

theorem restrictFun_def {α : Type*} {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X)
    (Φ : X → α) : restrictFun hSX Φ = fun s ↦ Φ ⟨s.1, hSX s.2⟩ := by rfl

@[simp, grind =]
theorem restrictFun_apply {α : Type*} {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hSX : S ⊆ X) (Φ : X → α) (s : S) :
    restrictFun hSX Φ s = Φ ⟨s.1, hSX s.2⟩ := by rfl

/-! ### Loosely constrained hypotheses (Section 9) -/

/-- Block concatenation `x ↦ (Φ'(x), Φ''(x)) ∈ ℝ^{m' + m''}` of tight and slack maps. -/
def pairConstraint {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    X → EuclideanSpace ℝ (Fin (m' + m'')) :=
  fun x ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ Φ' x i) (fun j ↦ Φ'' x j))

theorem pairConstraint_def {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    pairConstraint Φ' Φ'' =
      fun x ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ Φ' x i) (fun j ↦ Φ'' x j)) := by rfl

@[simp]
theorem pairConstraint_castAdd {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (x : X) (i : Fin m') :
    pairConstraint Φ' Φ'' x (Fin.castAdd m'' i) = Φ' x i := by
  simp [pairConstraint]

@[simp]
theorem pairConstraint_natAdd {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (x : X) (j : Fin m'') :
    pairConstraint Φ' Φ'' x (Fin.natAdd m' j) = Φ'' x j := by
  simp [pairConstraint]

/-- Continuous maps `Φ' : X → ℝ^{m'}` (tight) and `Φ'' : X → ℝ^{m''}` (slack) form a loose
constraint pair for `H` on `X` if `0 ∈ conv((Φ', Φ'')(X))` and
`H = {P ∈ 𝒫_{Φ'} ∩ 𝒫_{Φ''} | ⟨P, Φ'⟩ = 0 ∧ ⟨P, Φ''⟩ ≥ 0}`. -/
def IsLooseConstraintPair {n m' m'' : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) : Prop :=
  IsHypothesis X H ∧ Continuous Φ' ∧ Continuous Φ'' ∧
    (0 : EuclideanSpace ℝ (Fin (m' + m''))) ∈
      convexHull ℝ (range (pairConstraint Φ' Φ'')) ∧
    H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
      expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j}

theorem isLooseConstraintPair_def {n m' m'' : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    IsLooseConstraintPair X H Φ' Φ'' =
      (IsHypothesis X H ∧ Continuous Φ' ∧ Continuous Φ'' ∧
        (0 : EuclideanSpace ℝ (Fin (m' + m''))) ∈
          convexHull ℝ (range (pairConstraint Φ' Φ'')) ∧
        H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
          expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j}) := by rfl

@[simp, grind =]
theorem isLooseConstraintPair_iff {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')} :
    IsLooseConstraintPair X H Φ' Φ'' ↔
      IsHypothesis X H ∧ Continuous Φ' ∧ Continuous Φ'' ∧
        (0 : EuclideanSpace ℝ (Fin (m' + m''))) ∈
          convexHull ℝ (range (pairConstraint Φ' Φ'')) ∧
        H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
          expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j} := by rfl

/-- Tight and slack constraints `(Φ', Φ'')` form a proper loose constraint pair for `H` on `X`
if `0 ∈ relint(conv((Φ', Φ'')(X)))` and
`H = {P ∈ 𝒫_{Φ'} ∩ 𝒫_{Φ''} | ⟨P, Φ'⟩ = 0 ∧ ⟨P, Φ''⟩ ≥ 0}`. -/
def IsProperLooseConstraintPair {n m' m'' : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) : Prop :=
  IsHypothesis X H ∧ Continuous Φ' ∧ Continuous Φ'' ∧
    (0 : EuclideanSpace ℝ (Fin (m' + m''))) ∈
      intrinsicInterior ℝ (convexHull ℝ (range (pairConstraint Φ' Φ''))) ∧
    H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
      expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j}

theorem isProperLooseConstraintPair_def {n m' m'' : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    IsProperLooseConstraintPair X H Φ' Φ'' =
      (IsHypothesis X H ∧ Continuous Φ' ∧ Continuous Φ'' ∧
        (0 : EuclideanSpace ℝ (Fin (m' + m''))) ∈
          intrinsicInterior ℝ (convexHull ℝ (range (pairConstraint Φ' Φ''))) ∧
        H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
          expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j}) := by rfl

@[grind =]
theorem isProperLooseConstraintPair_iff {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')} :
    IsProperLooseConstraintPair X H Φ' Φ'' ↔
      IsHypothesis X H ∧ Continuous Φ' ∧ Continuous Φ'' ∧
        (0 : EuclideanSpace ℝ (Fin (m' + m''))) ∈
          intrinsicInterior ℝ (convexHull ℝ (range (pairConstraint Φ' Φ''))) ∧
        H = {P ∈ probPhi X Φ' ∩ probPhi X Φ'' |
          expectVec X P Φ' = 0 ∧ ∀ j : Fin m'', 0 ≤ expectVec X P Φ'' j} := by rfl

theorem IsProperLooseConstraintPair.isLooseConstraintPair {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (h : IsProperLooseConstraintPair X H Φ' Φ'') :
    IsLooseConstraintPair X H Φ' Φ'' :=
  ⟨h.1, h.2.1, h.2.2.1, intrinsicInterior_subset h.2.2.2.1, h.2.2.2.2⟩

/-- A hypothesis `H` on `X` is loosely constrained if it admits a loose constraint pair. -/
def IsLooselyConstrained {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∃ (m' m'' : ℕ) (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')),
    IsLooseConstraintPair X H Φ' Φ''

theorem isLooselyConstrained_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsLooselyConstrained X H =
      ∃ (m' m'' : ℕ) (Φ' : X → EuclideanSpace ℝ (Fin m'))
        (Φ'' : X → EuclideanSpace ℝ (Fin m'')), IsLooseConstraintPair X H Φ' Φ'' := by rfl

@[simp, grind =]
theorem isLooselyConstrained_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    IsLooselyConstrained X H ↔
      ∃ (m' m'' : ℕ) (Φ' : X → EuclideanSpace ℝ (Fin m'))
        (Φ'' : X → EuclideanSpace ℝ (Fin m'')), IsLooseConstraintPair X H Φ' Φ'' := by rfl

/-- A hypothesis `H` on `X` is properly loosely constrained if it admits a proper loose
constraint pair. -/
def IsProperlyLooselyConstrained {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∃ (m' m'' : ℕ) (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')),
    IsProperLooseConstraintPair X H Φ' Φ''

theorem isProperlyLooselyConstrained_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsProperlyLooselyConstrained X H =
      ∃ (m' m'' : ℕ) (Φ' : X → EuclideanSpace ℝ (Fin m'))
        (Φ'' : X → EuclideanSpace ℝ (Fin m'')), IsProperLooseConstraintPair X H Φ' Φ'' := by rfl

@[grind =]
theorem isProperlyLooselyConstrained_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    IsProperlyLooselyConstrained X H ↔
      ∃ (m' m'' : ℕ) (Φ' : X → EuclideanSpace ℝ (Fin m'))
        (Φ'' : X → EuclideanSpace ℝ (Fin m'')), IsProperLooseConstraintPair X H Φ' Φ'' := by rfl

theorem IsProperlyLooselyConstrained.isLooselyConstrained {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (h : IsProperlyLooselyConstrained X H) : IsLooselyConstrained X H := by
  obtain ⟨m', m'', Φ', Φ'', hΦ⟩ := h
  exact ⟨m', m'', Φ', Φ'', hΦ.isLooseConstraintPair⟩

/-- Dual e-variable candidate `1 - ⟪λ', Φ'(x)⟫ - ⟪λ'', Φ''(x)⟫` for loose constraints. -/
noncomputable def looseDualEVar {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (p : EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin m'')) : X → ℝ :=
  fun x ↦ 1 - inner ℝ p.1 (Φ' x) - inner ℝ p.2 (Φ'' x)

theorem looseDualEVar_def {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (p : EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin m'')) :
    looseDualEVar Φ' Φ'' p = fun x ↦ 1 - inner ℝ p.1 (Φ' x) - inner ℝ p.2 (Φ'' x) := by rfl

@[simp, grind =]
theorem looseDualEVar_apply {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m''))
    (p : EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin m'')) (x : X) :
    looseDualEVar Φ' Φ'' p x = 1 - inner ℝ p.1 (Φ' x) - inner ℝ p.2 (Φ'' x) := by rfl

/-- The dual parameter set `Λ̃_{Φ',Φ''}` of pairs `(λ', λ'') ∈ ℝ^{m'} × [0, +∞)^{m''}` such
that `1 - λ' · Φ' - λ'' · Φ'' ≥ 0` on `X`. -/
def looseLambda {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    Set (EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin m'')) :=
  {p | (∀ j : Fin m'', 0 ≤ p.2 j) ∧ ∀ x : X, 0 ≤ looseDualEVar Φ' Φ'' p x}

theorem looseLambda_def {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    looseLambda Φ' Φ'' =
      {p | (∀ j : Fin m'', 0 ≤ p.2 j) ∧ ∀ x : X, 0 ≤ looseDualEVar Φ' Φ'' p x} := by rfl

@[simp, grind =]
theorem mem_looseLambda_iff {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    {p : EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin m'')} :
    p ∈ looseLambda Φ' Φ'' ↔
      (∀ j : Fin m'', 0 ≤ p.2 j) ∧ ∀ x : X, 0 ≤ looseDualEVar Φ' Φ'' p x := by rfl

/-- The dual e-class `ℰ̃_H^∨ = {1 - λ' · Φ' - λ'' · Φ'' | (λ', λ'') ∈ Λ̃_{Φ',Φ''}}` for loose
constraints `(Φ', Φ'')`. -/
noncomputable def looseDualEClass {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    Set (X → ℝ) :=
  looseDualEVar Φ' Φ'' '' looseLambda Φ' Φ''

theorem looseDualEClass_def {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (Φ' : X → EuclideanSpace ℝ (Fin m')) (Φ'' : X → EuclideanSpace ℝ (Fin m'')) :
    looseDualEClass Φ' Φ'' = looseDualEVar Φ' Φ'' '' looseLambda Φ' Φ'' := by rfl

@[simp, grind =]
theorem mem_looseDualEClass_iff {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    {E : X → ℝ} :
    E ∈ looseDualEClass Φ' Φ'' ↔
      ∃ p ∈ looseLambda Φ' Φ'', looseDualEVar Φ' Φ'' p = E := by rfl

end Papers.arxiv_2412_21125
