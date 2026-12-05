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

public import Papers.arxiv_2412_21125.TestingGame

import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2412_21125.ConvexGeometry
import Papers.arxiv_2412_21125.FiniteDomain
import Papers.arxiv_2412_21125.OptimalDual
import Papers.arxiv_2412_21125.ProperlyConstrained

/-!
# Mean Estimation for Bounded Random Variables and Coin-Betting Specialization

This module formalizes Subsection 10.1 (`sec:meanbounded`) together with the `[0, 1]` coin-betting
optimal e-class characterization (`sec:PCH`, `main.tex:265–267`, `592`) from Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v2`), under
standard Lean axioms:

- First-moment probability space `probL1 X` (`𝒫_1`), fixed-mean hypotheses `meanHyp X μ`
  (`H_μ = {P ∈ 𝒫_1 | ⟨P, X⟩ = μ}`), and linear mean constraints `meanConstraint X μ`
  (`Φ_μ(x) = μ - x`).
- Convex-hull membership of expectations (`mean_mem_convexHull`), finite constraint structure for
  `μ ∈ conv X` (`isConstraint_meanConstraint`), and proper constraint structure for
  `μ ∈ relint(conv X)` (`isProperConstraint_meanConstraint`).
- Explicit optimal e-class `dualEClass X (meanHyp X μ)` (`optimalEClass_meanHyp`,
  `optimalEClass_meanHyp_of_isCompact`) and anytime-valid confidence sequences
  `boundedMeanConfSet` (`boundedMeanConfSeq_valid`, `boundedMeanConfSeq_optimal_valid`).
- Specialization to `X = [0, 1]` (`unitIntervalEuc`) recovering the coin-betting optimal e-class
  `{x ↦ 1 + λ (x - μ₀) | λ ∈ [1 / (μ₀ - 1), 1 / μ₀]}` for `μ₀ ∈ (0, 1)`
  (`optimalEClass_coinBetting`).

## Main declarations

- `Papers.«arxiv-2412.21125».probL1`, `Papers.«arxiv-2412.21125».meanHyp`,
  `Papers.«arxiv-2412.21125».meanConstraint`
- `Papers.«arxiv-2412.21125».mean_mem_convexHull`
- `Papers.«arxiv-2412.21125».isConstraint_meanConstraint`,
  `Papers.«arxiv-2412.21125».isProperConstraint_meanConstraint`
- `Papers.«arxiv-2412.21125».optimalEClass_meanHyp`,
  `Papers.«arxiv-2412.21125».optimalEClass_meanHyp_of_isCompact`
- `Papers.«arxiv-2412.21125».boundedMeanConfSet`,
  `Papers.«arxiv-2412.21125».boundedMeanConfSeq_valid`,
  `Papers.«arxiv-2412.21125».boundedMeanConfSeq_optimal_valid`
- `Papers.«arxiv-2412.21125».optimalEClass_coinBetting`

## Source correspondence

- Section 4 (`sec:PCH`, `main.tex:265–267`) and Subsection 10.1 (`main.tex:592`):
  `optimalEClass_coinBetting`.
- Subsection 10.1 (`sec:meanbounded`, `main.tex:582–592`): `probL1`,
  `probL1_eq_probSpace_of_isCompact`, `meanHyp`, `meanConstraint`, `mean_mem_convexHull`,
  `isConstraint_meanConstraint`, `isProperConstraint_meanConstraint`, `optimalEClass_meanHyp`,
  `boundedMeanConfSet`, `boundedMeanConfSeq_valid`.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### First-moment probability space, mean hypotheses, and linear mean constraints -/

/-- The space `𝒫_1 = {P ∈ 𝒫_X | ⟨P, ‖X‖₁⟩ < +∞}` of Borel probability measures supported on `X`
with finite first moment. -/
def probL1 {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  probPhi X (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `probL1`. -/
theorem probL1_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    probL1 X = probPhi X (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) := by rfl

/-- Membership in `probL1 X` means membership in `probPhi X Subtype.val`. -/
@[simp, grind =]
theorem mem_probL1_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ probL1 X ↔ P ∈ probPhi X (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) := by rfl

/-- Integrability characterization of `probL1 X`: `P ∈ probL1 X` iff `P ∈ 𝒫_X` and `x ↦ x` is
Bochner integrable under `subMeasure X P`. -/
theorem mem_probL1_iff_integrable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ probL1 X ↔
      P ∈ probSpace X ∧
        Integrable (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) (subMeasure X P) := by
  rw [mem_probL1_iff, mem_probPhi_iff_integrable measurable_subtype_coe]

/-- On a compact domain `X ⊆ ℝⁿ`, every probability measure supported on `X` has finite first
moment, so `probL1 X = probSpace X`. -/
theorem probL1_eq_probSpace_of_isCompact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsCompact X) :
    probL1 X = probSpace X := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hX.isBounded
  ext P
  rw [mem_probL1_iff_integrable]
  refine ⟨fun h ↦ h.1, fun hP ↦ ⟨hP, ?_⟩⟩
  have _ : IsProbabilityMeasure (subMeasure X P) :=
    isProbabilityMeasure_subMeasure hX.isClosed hP
  refine Integrable.of_bound continuous_subtype_val.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ ?_)
  have hx := hC x.2
  rwa [Metric.mem_closedBall, dist_zero_right] at hx

/-- The fixed-mean hypothesis `H_μ = {P ∈ 𝒫_1 | ⟨P, X⟩ = μ}` on `X ⊆ ℝⁿ`. -/
def meanHyp {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n)) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  {P ∈ probL1 X | expectVec X P (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) = μ}

/-- Unfolding identity for `meanHyp`. -/
theorem meanHyp_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n)) :
    meanHyp X μ =
      {P ∈ probL1 X | expectVec X P (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) = μ} := by rfl

/-- Membership in `meanHyp X μ`. -/
@[simp, grind =]
theorem mem_meanHyp_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {μ : EuclideanSpace ℝ (Fin n)} {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ meanHyp X μ ↔
      P ∈ probL1 X ∧ expectVec X P (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) = μ := by rfl

/-- The linear constraint map `Φ_μ(x) = μ - x` for testing mean `μ` on `X ⊆ ℝⁿ`. -/
def meanConstraint {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n)) : X → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ μ - (x : EuclideanSpace ℝ (Fin n))

/-- Unfolding identity for `meanConstraint`. -/
theorem meanConstraint_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n)) :
    meanConstraint X μ = fun x : X ↦ μ - (x : EuclideanSpace ℝ (Fin n)) := by rfl

/-- Pointwise evaluation of `meanConstraint`. -/
@[simp, grind =]
theorem meanConstraint_apply {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (μ : EuclideanSpace ℝ (Fin n)) (x : X) :
    meanConstraint X μ x = μ - (x : EuclideanSpace ℝ (Fin n)) := by rfl

/-! ### Convex-hull barycenters and constraint structure for `meanHyp` -/

private lemma continuous_meanConstraint {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n)) :
    Continuous (meanConstraint X μ) := by
  rw [meanConstraint_def]
  exact continuous_const.sub continuous_subtype_val

private lemma probPhi_meanConstraint_eq_probL1 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (μ : EuclideanSpace ℝ (Fin n)) :
    probPhi X (meanConstraint X μ) = probL1 X := by
  ext P
  rw [mem_probPhi_iff_integrable (continuous_meanConstraint X μ).measurable,
    mem_probL1_iff_integrable]
  refine and_congr_right fun hPX ↦ ?_
  have _ : IsProbabilityMeasure (subMeasure X P) := isProbabilityMeasure_subMeasure hX hPX
  refine ⟨fun hint ↦ ?_, fun hint ↦ ?_⟩
  · have hsub : (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) =
        fun x : X ↦ μ - meanConstraint X μ x := by
      ext x; simp [meanConstraint_apply]
    rw [hsub]
    exact (integrable_const μ).sub hint
  · rw [meanConstraint_def]
    exact (integrable_const μ).sub hint

private lemma expectVec_meanConstraint {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (μ : EuclideanSpace ℝ (Fin n))
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probL1 X) :
    expectVec X P (meanConstraint X μ) =
      μ - expectVec X P (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨hPX, hint⟩ := mem_probL1_iff_integrable.mp hP
  have _ : IsProbabilityMeasure (subMeasure X P) := isProbabilityMeasure_subMeasure hX hPX
  rw [expectVec_apply, meanConstraint_def, integral_sub (integrable_const μ) hint,
    integral_const, probReal_univ, one_smul, ← expectVec_apply]

private lemma map_subMeasure_coe_eq {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ probSpace X) :
    (subMeasure X P).map Subtype.val = (P : Measure (EuclideanSpace ℝ (Fin n))) := by
  ext t ht
  rw [Measure.map_apply measurable_subtype_coe ht,
    subMeasure_apply hX P (measurable_subtype_coe ht)]
  have himg : Subtype.val '' ((Subtype.val : X → _) ⁻¹' t) = t ∩ X := by
    ext z
    simp [and_comm]
  rw [himg]
  have hnull : (P : Measure (EuclideanSpace ℝ (Fin n))) (t \ X) = 0 :=
    measure_mono_null (fun _ hz ↦ hz.2) (measure_compl_eq_zero_of_mem_probSpace hP)
  have hpart := measure_inter_add_sdiff (μ := (P : Measure (EuclideanSpace ℝ (Fin n)))) t
    hX.measurableSet
  rw [hnull, add_zero] at hpart
  exact hpart

private lemma range_meanConstraint_eq_image {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n)) :
    Set.range (meanConstraint X μ) = (AffineEquiv.constVSub ℝ μ) '' X := by
  ext y
  simp only [mem_range, meanConstraint_apply, mem_image, AffineEquiv.coe_constVSub, vsub_eq_sub,
    Subtype.exists]
  exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, hy⟩, fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, hy⟩⟩

/-- Every probability measure `P ∈ probL1 X` on a closed set `X ⊆ ℝⁿ` has its Bochner mean
`⟨P, X⟩` inside `convexHull ℝ X`. -/
theorem mean_mem_convexHull {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hP : P ∈ probL1 X) :
    expectVec X P (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) ∈ convexHull ℝ X := by
  let μ := expectVec X P (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n)))
  have hP_phi : P ∈ probPhi X (meanConstraint X μ) := by
    rwa [probPhi_meanConstraint_eq_probL1 hX μ]
  have hexp0 : expectVec X P (meanConstraint X μ) = 0 := by
    rw [expectVec_meanConstraint hX μ hP, sub_self]
  have h0_mem := lemma_convP_zero_mem hX (continuous_meanConstraint X μ).measurable
    ⟨P, hP_phi, hexp0⟩
  rw [range_meanConstraint_eq_image, ← AffineEquiv.coe_toAffineMap,
    ← AffineMap.image_convexHull, AffineEquiv.coe_toAffineMap] at h0_mem
  obtain ⟨z, hz_conv, hz_eq⟩ := h0_mem
  have hμz : μ = z := sub_eq_zero.mp (by simpa using hz_eq)
  change μ ∈ convexHull ℝ X
  rwa [hμz]

/-- For any closed domain `X ⊆ ℝⁿ` and any `μ ∈ convexHull ℝ X`, `meanConstraint X μ` is a
constraint for `meanHyp X μ`, so `meanHyp X μ` is finitely constrained on `X`. -/
theorem isConstraint_meanConstraint {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ convexHull ℝ X) :
    IsConstraint X (meanHyp X μ) (meanConstraint X μ) ∧
      IsFinitelyConstrained X (meanHyp X μ) := by
  obtain ⟨P₀, hP₀X, _, _, hint_id, hmean_id⟩ := (lemma_car X hμ).2
  have hmap := map_subMeasure_coe_eq hX hP₀X
  have hint_sub : Integrable (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) (subMeasure X P₀) := by
    rw [← hmap] at hint_id
    exact ((MeasurableEmbedding.subtype_coe hX.measurableSet).integrable_map_iff.mp hint_id)
  have hP₀_L1 : P₀ ∈ probL1 X := mem_probL1_iff_integrable.mpr ⟨hP₀X, hint_sub⟩
  have hP₀_mean : expectVec X P₀ (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) = μ := by
    rw [expectVec_apply, ← hmean_id, ← hmap]
    exact (integral_map measurable_subtype_coe.aemeasurable aestronglyMeasurable_id).symm
  have hP₀_H : P₀ ∈ meanHyp X μ := mem_meanHyp_iff.mpr ⟨hP₀_L1, hP₀_mean⟩
  have hHyp : IsHypothesis X (meanHyp X μ) :=
    isHypothesis_iff.mpr ⟨⟨P₀, hP₀_H⟩, fun P hP ↦
      probPhi_subset_probSpace X _ (mem_probL1_iff.mp (mem_meanHyp_iff.mp hP).1)⟩
  have hH_eq : meanHyp X μ =
      {P ∈ probPhi X (meanConstraint X μ) | expectVec X P (meanConstraint X μ) = 0} := by
    ext P
    rw [mem_meanHyp_iff, mem_ofPred_eq, probPhi_meanConstraint_eq_probL1 hX μ]
    refine and_congr_right fun hPL1 ↦ ?_
    rw [expectVec_meanConstraint hX μ hPL1, sub_eq_zero, eq_comm]
  have hcon : IsConstraint X (meanHyp X μ) (meanConstraint X μ) :=
    isConstraint_iff.mpr ⟨hHyp, continuous_meanConstraint X μ, hH_eq⟩
  exact ⟨hcon, isFinitelyConstrained_iff.mpr ⟨n, meanConstraint X μ, hcon⟩⟩

/-- For any closed domain `X ⊆ ℝⁿ` and any `μ ∈ intrinsicInterior ℝ (convexHull ℝ X)`,
`meanConstraint X μ` is a proper constraint for `meanHyp X μ`, so `meanHyp X μ` is properly
constrained on `X`. -/
theorem isProperConstraint_meanConstraint {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {μ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ ∈ intrinsicInterior ℝ (convexHull ℝ X)) :
    IsProperConstraint X (meanHyp X μ) (meanConstraint X μ) ∧
      IsProperlyConstrained X (meanHyp X μ) := by
  have hcon := (isConstraint_meanConstraint hX (intrinsicInterior_subset hμ)).1
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈
      intrinsicInterior ℝ (convexHull ℝ (Set.range (meanConstraint X μ))) := by
    rw [range_meanConstraint_eq_image, ← AffineEquiv.coe_toAffineMap,
      ← AffineMap.image_convexHull, AffineEquiv.coe_toAffineMap,
      (AffineEquiv.constVSub ℝ μ).intrinsicInterior_image]
    exact ⟨μ, hμ, by simp⟩
  have hprop : IsProperConstraint X (meanHyp X μ) (meanConstraint X μ) :=
    isProperConstraint_iff.mpr ⟨hcon, h0_int⟩
  exact ⟨hprop, isProperlyConstrained_iff.mpr ⟨n, meanConstraint X μ, hprop⟩⟩

/-! ### Optimal e-class and anytime-valid confidence sequences (`sec:meanbounded`) -/

/-- For any closed `X ⊆ ℝⁿ` and `μ ∈ intrinsicInterior ℝ (convexHull ℝ X)`, the optimal e-class
for `meanHyp X μ` exists, equals `dualEClass X (meanHyp X μ)`, and has the explicit linear-betting
description `{x ↦ 1 + ⟪v, x - μ⟫ | ∀ x ∈ X, ⟪v, μ - x⟫ ≤ 1}`. -/
theorem optimalEClass_meanHyp {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ intrinsicInterior ℝ (convexHull ℝ X)) :
    IsOptimalEClass X (meanHyp X μ) (dualEClass X (meanHyp X μ)) ∧
      dualEClass X (meanHyp X μ) =
        {E : X → ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
          (∀ x : X, inner ℝ v (μ - (x : EuclideanSpace ℝ (Fin n))) ≤ 1) ∧
          E = fun x : X ↦ 1 + inner ℝ v ((x : EuclideanSpace ℝ (Fin n)) - μ)} := by
  obtain ⟨hprop_con, hprop_H⟩ := isProperConstraint_meanConstraint hX hμ
  have hcon : IsConstraint X (meanHyp X μ) (meanConstraint X μ) :=
    (isProperConstraint_iff.mp hprop_con).1
  refine ⟨thm_dualopt hX hprop_H, ?_⟩
  rw [dualEClass_eq_dualEClassOf hX hprop_H hcon]
  ext E
  rw [mem_dualEClassOf_iff, mem_ofPred_eq]
  refine exists_congr fun v ↦ ?_
  have hlam : v ∈ lambdaFull (meanConstraint X μ) ↔
      ∀ x : X, inner ℝ v (μ - (x : EuclideanSpace ℝ (Fin n))) ≤ 1 := by
    simp [mem_lambdaFull_iff, meanConstraint_apply]
  have hfun : dualEVar (meanConstraint X μ) v =
      fun x : X ↦ 1 + inner ℝ v ((x : EuclideanSpace ℝ (Fin n)) - μ) := by
    ext x
    rw [dualEVar_apply, meanConstraint_apply,
      show μ - (x : EuclideanSpace ℝ (Fin n)) = -((x : EuclideanSpace ℝ (Fin n)) - μ) by abel,
      inner_neg_right]
    ring
  rw [hlam, hfun]
  exact ⟨fun ⟨hv, hE⟩ ↦ ⟨hv, hE.symm⟩, fun ⟨hv, hE⟩ ↦ ⟨hv, hE.symm⟩⟩

/-- Compact-domain specialization of `optimalEClass_meanHyp` (`sec:meanbounded`). -/
theorem optimalEClass_meanHyp_of_isCompact {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsCompact X) {μ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ ∈ intrinsicInterior ℝ (convexHull ℝ X)) :
    IsOptimalEClass X (meanHyp X μ) (dualEClass X (meanHyp X μ)) ∧
      dualEClass X (meanHyp X μ) =
        {E : X → ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
          (∀ x : X, inner ℝ v (μ - (x : EuclideanSpace ℝ (Fin n))) ≤ 1) ∧
          E = fun x : X ↦ 1 + inner ℝ v ((x : EuclideanSpace ℝ (Fin n)) - μ)} :=
  optimalEClass_meanHyp hX.isClosed hμ

/-- The round-`t` confidence set `S_t = {μ ∈ relint(conv X) | R_t(μ) ≤ log(1 / δ)}` induced by a
family of sequential testing strategies `strat μ hμ` indexed by candidate means
`μ ∈ relint(conv X)` (`main.tex:587`). -/
noncomputable def boundedMeanConfSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (δ : ℝ) {Ee : EuclideanSpace ℝ (Fin n) → Set (X → ℝ)}
    (strat : ∀ μ, μ ∈ intrinsicInterior ℝ (convexHull ℝ X) → TestingStrategy X (Ee μ))
    (seq : ℕ → X) (t : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {μ | ∃ hμ : μ ∈ intrinsicInterior ℝ (convexHull ℝ X),
    cumulativeReward (strat μ hμ) seq t ≤ (Real.log (1 / δ) : EReal)}

/-- Unfolding identity for `boundedMeanConfSet`. -/
theorem boundedMeanConfSet_def {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (δ : ℝ) {Ee : EuclideanSpace ℝ (Fin n) → Set (X → ℝ)}
    (strat : ∀ μ, μ ∈ intrinsicInterior ℝ (convexHull ℝ X) → TestingStrategy X (Ee μ))
    (seq : ℕ → X) (t : ℕ) :
    boundedMeanConfSet δ strat seq t =
      {μ | ∃ hμ : μ ∈ intrinsicInterior ℝ (convexHull ℝ X),
        cumulativeReward (strat μ hμ) seq t ≤ (Real.log (1 / δ) : EReal)} := by rfl

/-- Membership in `boundedMeanConfSet`. -/
@[simp, grind =]
theorem mem_boundedMeanConfSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {Ee : EuclideanSpace ℝ (Fin n) → Set (X → ℝ)}
    {strat : ∀ μ, μ ∈ intrinsicInterior ℝ (convexHull ℝ X) → TestingStrategy X (Ee μ)}
    {seq : ℕ → X} {t : ℕ} {μ : EuclideanSpace ℝ (Fin n)} :
    μ ∈ boundedMeanConfSet δ strat seq t ↔
      ∃ hμ : μ ∈ intrinsicInterior ℝ (convexHull ℝ X),
        cumulativeReward (strat μ hμ) seq t ≤ (Real.log (1 / δ) : EReal) := by rfl

/-- Anytime validity of the bounded-mean confidence sequence `(S_t)_{t ≥ 1}` (`main.tex:584–588`):
for independent draws `(X_obs t)_{t ≥ 1}` from `Pstar ∈ 𝒫_X` on compact `X ⊆ ℝⁿ` whose true mean
`μstar = ⟨Pstar, X⟩` lies in `relint(conv X)`, `μstar ∈ S_t` holds simultaneously for all `t ≥ 1`
with probability at least `1 - δ`. -/
theorem boundedMeanConfSeq_valid {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {Pstar : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPstar : Pstar ∈ probSpace X)
    (hμ : expectVec X Pstar (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) ∈
      intrinsicInterior ℝ (convexHull ℝ X))
    (X_obs : ℕ → Ω → X)
    (hindep : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X_obs (k + 1)) ℙ)
    (hlaw : ∀ t : ℕ, 1 ≤ t → ProbabilityTheory.HasLaw (X_obs t) (subMeasure X Pstar) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Ee : EuclideanSpace ℝ (Fin n) → Set (X → ℝ)}
    (hEe : ∀ μ ∈ intrinsicInterior ℝ (convexHull ℝ X), IsEClass X (meanHyp X μ) (Ee μ))
    (strat : ∀ μ, μ ∈ intrinsicInterior ℝ (convexHull ℝ X) → TestingStrategy X (Ee μ)) :
    1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      expectVec X Pstar (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) ∈
        boundedMeanConfSet δ strat (fun s ↦ X_obs s ω) t} := by
  let μstar := expectVec X Pstar (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n)))
  have hPstar_L1 : Pstar ∈ probL1 X := by
    rwa [probL1_eq_probSpace_of_isCompact hX]
  have hPstar_H : Pstar ∈ meanHyp X μstar := mem_meanHyp_iff.mpr ⟨hPstar_L1, rfl⟩
  have hHyp : IsHypothesis X (meanHyp X μstar) :=
    (isConstraint_iff.mp (isConstraint_meanConstraint hX.isClosed
      (intrinsicInterior_subset hμ)).1).1
  have hev_eq :
      {ω | ∀ t : ℕ, 1 ≤ t → μstar ∈ boundedMeanConfSet δ strat (fun s ↦ X_obs s ω) t} =
        {ω | ∀ t : ℕ, 1 ≤ t →
          cumulativeReward (strat μstar hμ) (fun s ↦ X_obs s ω) t ≤
            (Real.log (1 / δ) : EReal)} := by
    ext ω
    simp only [mem_boundedMeanConfSet_iff]
    exact ⟨fun h t ht ↦ (h t ht).2, fun h t ht ↦ ⟨hμ, h t ht⟩⟩
  change 1 - δ ≤ ℙ.real
    {ω | ∀ t : ℕ, 1 ≤ t → μstar ∈ boundedMeanConfSet δ strat (fun s ↦ X_obs s ω) t}
  rw [hev_eq]
  exact prop_game ℙ hX.isClosed hHyp hPstar_H X_obs hindep hlaw hδ
    (hEe μstar hμ) (strat μstar hμ)

/-- Specialization of `boundedMeanConfSeq_valid` to strategies playing in the optimal dual e-class
`dualEClass X (meanHyp X μ)` for `μ ∈ relint(conv X)` (`main.tex:590–591`). -/
theorem boundedMeanConfSeq_optimal_valid {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {Pstar : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPstar : Pstar ∈ probSpace X)
    (hμ : expectVec X Pstar (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) ∈
      intrinsicInterior ℝ (convexHull ℝ X))
    (X_obs : ℕ → Ω → X)
    (hindep : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X_obs (k + 1)) ℙ)
    (hlaw : ∀ t : ℕ, 1 ≤ t → ProbabilityTheory.HasLaw (X_obs t) (subMeasure X Pstar) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (strat : ∀ μ, μ ∈ intrinsicInterior ℝ (convexHull ℝ X) →
      TestingStrategy X (dualEClass X (meanHyp X μ))) :
    1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      expectVec X Pstar (fun x : X ↦ (x : EuclideanSpace ℝ (Fin n))) ∈
        boundedMeanConfSet δ strat (fun s ↦ X_obs s ω) t} :=
  boundedMeanConfSeq_valid ℙ hX hPstar hμ X_obs hindep hlaw hδ
    (fun μ _ ↦ isEClass_dualEClass hX.isClosed (meanHyp X μ)) strat

/-! ### Coin-betting `[0, 1]` specialization (`main.tex:265–267, 592`) -/

private lemma convex_unitIntervalEuc : Convex ℝ unitIntervalEuc := by
  intro u hu v hv α β hα hβ hab
  rw [mem_unitIntervalEuc_iff] at hu hv ⊢
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    convex_Icc (0 : ℝ) 1 hu hv hα hβ hab

/-- Every `μ₀ ∈ (0, 1)` embeds as `EuclideanSpace.single 0 μ₀` inside the relative interior of
`convexHull ℝ unitIntervalEuc`. -/
theorem coinBetting_mean_mem_intrinsicInterior {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    EuclideanSpace.single (0 : Fin 1) μ₀ ∈
      intrinsicInterior ℝ (convexHull ℝ unitIntervalEuc) := by
  rw [convex_unitIntervalEuc.convexHull_eq]
  apply interior_subset_intrinsicInterior
  rw [mem_interior]
  refine ⟨{v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Ioo (0 : ℝ) 1},
    fun v hv ↦ mem_unitIntervalEuc_iff.mpr (Set.Ioo_subset_Icc_self hv),
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1)), ?_⟩
  simpa using hμ₀

/-- Coin-betting optimal e-class on `[0, 1]` (`main.tex:265–267, 592`): for `μ₀ ∈ (0, 1)` and
`μ = EuclideanSpace.single 0 μ₀`, `μ ∈ relint(conv [0, 1])`, the dual e-class
`dualEClass [0, 1] (meanHyp [0, 1] μ)` is optimal, and it equals
`{x ↦ 1 + λ (x₀ - μ₀) | λ ∈ [1 / (μ₀ - 1), 1 / μ₀]}`. -/
theorem optimalEClass_coinBetting {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := EuclideanSpace.single (0 : Fin 1) μ₀
    μ ∈ intrinsicInterior ℝ (convexHull ℝ unitIntervalEuc) ∧
    IsOptimalEClass unitIntervalEuc (meanHyp unitIntervalEuc μ)
      (dualEClass unitIntervalEuc (meanHyp unitIntervalEuc μ)) ∧
    dualEClass unitIntervalEuc (meanHyp unitIntervalEuc μ) =
      {E : unitIntervalEuc → ℝ |
        ∃ lam ∈ Set.Icc (1 / (μ₀ - 1)) (1 / μ₀),
          E = fun x : unitIntervalEuc ↦ 1 + lam * ((x : EuclideanSpace ℝ (Fin 1)) 0 - μ₀)} := by
  intro μ
  have hX_closed : IsClosed unitIntervalEuc := prop_nonex.1
  have hμ_int : μ ∈ intrinsicInterior ℝ (convexHull ℝ unitIntervalEuc) :=
    coinBetting_mean_mem_intrinsicInterior hμ₀
  obtain ⟨hopt, hdual_eq⟩ := optimalEClass_meanHyp hX_closed hμ_int
  refine ⟨hμ_int, hopt, ?_⟩
  rw [hdual_eq]
  have hμ0_apply : μ 0 = μ₀ := by simp [μ]
  have h0 : 0 < μ₀ := hμ₀.1
  have h1 : 0 < 1 - μ₀ := sub_pos.mpr hμ₀.2
  have hsub_ne : μ₀ - 1 ≠ 0 := by linarith
  ext E
  simp only [mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    let lam : ℝ := v 0
    have hv_apply : ∀ w : EuclideanSpace ℝ (Fin 1), inner ℝ v w = lam * w 0 := fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [lam, mul_comm]
    let x0 : unitIntervalEuc := ⟨EuclideanSpace.single 0 0,
      mem_unitIntervalEuc_iff.mpr ⟨ by simp, by simp ⟩⟩
    let x1 : unitIntervalEuc := ⟨EuclideanSpace.single 0 1,
      mem_unitIntervalEuc_iff.mpr ⟨ by simp, by simp ⟩⟩
    have hx0 := hv x0
    have hx1 := hv x1
    rw [hv_apply, PiLp.sub_apply, hμ0_apply] at hx0 hx1
    simp only [x0, x1, PiLp.single_apply, ↓reduceIte, sub_zero] at hx0 hx1
    have hlam_upper : lam ≤ 1 / μ₀ := (le_div_iff₀ h0).mpr hx0
    have hlam_lower : 1 / (μ₀ - 1) ≤ lam := by
      rw [← mul_le_mul_iff_of_pos_right h1]
      have hcancel : 1 / (μ₀ - 1) * (1 - μ₀) = -1 := by
        field_simp [hsub_ne]
        ring
      rw [hcancel]
      linarith
    refine ⟨lam, ⟨hlam_lower, hlam_upper⟩, ?_⟩
    ext x
    rw [hv_apply, PiLp.sub_apply, hμ0_apply]
  · rintro ⟨lam, ⟨hlam_lower, hlam_upper⟩, rfl⟩
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 lam
    have hv_apply : ∀ w : EuclideanSpace ℝ (Fin 1), inner ℝ v w = lam * w 0 := fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [v, mul_comm]
    have hmul0 : lam * μ₀ ≤ 1 := (le_div_iff₀ h0).mp hlam_upper
    have hmul1 : lam * (μ₀ - 1) ≤ 1 := by
      have hle := (mul_le_mul_iff_of_pos_right h1).mpr hlam_lower
      have hcancel : 1 / (μ₀ - 1) * (1 - μ₀) = -1 := by
        field_simp [hsub_ne]
        ring
      rw [hcancel] at hle
      linarith
    refine ⟨v, fun x ↦ ?_, ?_⟩
    · obtain ⟨ht0, ht1⟩ := mem_unitIntervalEuc_iff.mp x.2
      rw [hv_apply, PiLp.sub_apply, hμ0_apply]
      nlinarith
    · ext x
      rw [hv_apply, PiLp.sub_apply, hμ0_apply]

end Papers.arxiv_2412_21125
