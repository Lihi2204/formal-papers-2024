module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.FeatureCosts
public import Papers.arxiv_2402_03942.LossClasses

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Regression Models and Tractable WDRO Regularization Equivalences

This module formalizes the concrete finite-dimensional, functional, nonlinear, and quadratic ridge
regression models and their exact Wasserstein distributionally robust optimization (WDRO)
regularization equivalences from *Wasserstein distributionally robust optimization and its tractable
regularization formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942`),
under standard Lean axioms.

1. **Linear-type regression on `ℝ^n × ℝ`**: the linear residual map `linRegResidual`, its extended
   dual-norm evaluations across the joint feature-label norm, feature-only norm, coordinate-subset
   norm, and range-quotient norm, and unconditional exact WDRO regularization equivalences (valid
   for all dimensions `n, s : ℕ`, coordinate subsets `I : Finset (Fin n)`, and matrices
   `B : Matrix (Fin s) (Fin n) ℝ`, including degenerate discrete `{0}`-indicator cases `n = 0`,
   `I = ∅`, and `B = 0`) for higher-order absolute residuals `|y - ⟨β, x⟩| ^ r`, one-sided hinge
   residuals `max 0 (y - ⟨β, x⟩ - τ) ^ r`, and `τ`-insensitive residuals
   `max 0 (|y - ⟨β, x⟩| - τ) ^ r`.
2. **Scalar-on-function linear regression on `L²[0, 1] × ℝ`**: the functional linear residual
   `functionalLinResidual` and basis-expansion residual `parametricLinResidual`, their Lebesgue set
   integral representations on `[0, 1]`, the `L²` norm square-root integral identity
   `l2Unit_norm_eq_sqrt_setIntegral`, and exact nonparametric and parametric WDRO equivalences for
   all three piecewise linear `r`-power loss families under `l2FeatureCost`.
3. **Nonlinear regression losses on `ℝ^n × ℝ`**: the univariate `logCoshLoss`, `huberLoss`, and
   `quantileLoss` functions, global `1`-Lipschitz continuity and asymptotic unit-slope attainment
   for each, and unconditional `r = 1` WDRO regularization equivalences under both `jointNormCost`
   and `featureOnlyCost`.
4. **Ridge linear ordinary regression on `ℝ^n × ℝ`**: the joint Euclidean norm `ridgeJointNorm` and
   non-translation-invariant cost `ridgeQuadCost`, verification of `IsCostFunction`, failure of
   positive definiteness (`ridgeQuadCost (-z) z = 0`) and failure of convexity in the first
   argument (`not_convexOn_ridgeQuadCost`), weak `(‖β‖₂² + 1, ridgeQuadCost)`-Lipschitzness and
   approximate slope attainment for the squared loss `(y + ⟨β, x⟩) ^ 2`, and the exact Tikhonov
   regularization equivalence `E_{P_N}[(Y + ⟨β, X⟩)²] + ‖β‖₂² δ + δ`.

## Main declarations

- Linear-type regression: `linRegResidual`, `extDualNorm_jointExtendedNorm_linRegResidual`,
  `extDualNorm_featureOnlyNorm_linRegResidual`, `extDualNorm_subsetFeatureNorm_linRegResidual`,
  `extDualNorm_rangeQuotientNorm_linRegResidual`, `wdroWorstCaseReal_jointNormCost_abs_rpow`,
  `wdroWorstCaseReal_jointNormCost_hinge_rpow`, `wdroWorstCaseReal_jointNormCost_insensitive_rpow`,
  `wdroWorstCaseReal_featureOnlyCost_abs_rpow`, `wdroWorstCaseReal_featureOnlyCost_hinge_rpow`,
  `wdroWorstCaseReal_featureOnlyCost_insensitive_rpow`,
  `wdroWorstCaseReal_subsetFeatureCost_abs_rpow`,
  `wdroWorstCaseReal_subsetFeatureCost_hinge_rpow`,
  `wdroWorstCaseReal_subsetFeatureCost_insensitive_rpow`,
  `wdroWorstCaseReal_rangeQuotientCost_abs_rpow`,
  `wdroWorstCaseReal_rangeQuotientCost_hinge_rpow`,
  `wdroWorstCaseReal_rangeQuotientCost_insensitive_rpow`.
- Functional linear regression: `functionalLinResidual`, `functionalLinResidual_eq_setIntegral`,
  `l2Unit_norm_eq_sqrt_setIntegral`, `extDualNorm_l2FeatureNorm_functionalLinResidual`,
  `wdroWorstCaseReal_l2FeatureCost_abs_rpow`, `wdroWorstCaseReal_l2FeatureCost_hinge_rpow`,
  `wdroWorstCaseReal_l2FeatureCost_insensitive_rpow`, `parametricLinResidual`,
  `parametricLinResidual_eq_setIntegral`, `parametricLinResidual_eq_setIntegral_sum`,
  `wdroWorstCaseReal_l2FeatureCost_parametric_abs_rpow`,
  `wdroWorstCaseReal_l2FeatureCost_parametric_hinge_rpow`,
  `wdroWorstCaseReal_l2FeatureCost_parametric_insensitive_rpow`.
- Nonlinear regression: `logCoshLoss`, `huberLoss`, `quantileLoss`, `lipschitzWith_logCoshLoss`,
  `isAsymptoticallyTightSlope_logCoshLoss`, `lipschitzWith_huberLoss`,
  `isAsymptoticallyTightSlope_huberLoss`, `lipschitzWith_quantileLoss`,
  `isAsymptoticallyTightSlope_quantileLoss`, `wdroWorstCaseReal_jointNormCost_logCoshLoss`,
  `wdroWorstCaseReal_jointNormCost_huberLoss`, `wdroWorstCaseReal_jointNormCost_quantileLoss`,
  `wdroWorstCaseReal_featureOnlyCost_logCoshLoss`, `wdroWorstCaseReal_featureOnlyCost_huberLoss`,
  `wdroWorstCaseReal_featureOnlyCost_quantileLoss`.
- Ridge regression: `toLp_two_norm_sq`, `ridgeJointNorm`, `ridgeQuadCost`,
  `isCostFunction_ridgeQuadCost`, `ridgeQuadCost_neg_self`,
  `exists_ne_and_ridgeQuadCost_eq_zero`, `not_convexOn_ridgeQuadCost`,
  `isWeakLipschitzAt_ridgeQuadCost`, `isApproxTightAtRadius_ridgeQuadCost`,
  `wdroWorstCaseReal_ridgeQuadCost`, `wdroWorstCase_ridgeQuadCost`,
  `wdroWorstCaseReal_ridgeQuadCost_sum`.

## Source correspondence

- Section 4.1, Example 4.1 (`\label{ex:linear_regression}`, lines 1055–1083) & Appendix B.3
  (`\label{sec: proof_ex41}`, lines 1874–1929): Section 1 below.
- Section 4.1, Example 4.2 (`\label{eg:functional-LR}`, lines 1084–1105) & Appendix B.4
  (`\label{sec: proof_ex42}`, lines 1930–1969): Section 2 below.
- Section 4.2, Example 4.3 (`\label{ex: logcosh}`, lines 1180–1202) & Appendix B.5
  (`\label{sec: proof_ex44}`, lines 1970–1997): Section 3 below.
- Section 4.3, Example 4.4 (`\label{ex:linear-square}`, lines 1204–1213) & Appendix B.6
  (`\label{appen:proof_special_reg}`, lines 1998–2046): Section 4 below.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2402_03942

/-! ### Internal unified proper-or-discrete linear cost package -/

section InternalModel

private def IsRegCostModel {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [MeasurableSpace Z]
    (d : Z → Z → ℝ≥0∞) (φ : Z →ₗ[ℝ] ℝ) (L : ℝ) : Prop :=
  (∃ ϒ : Z → ℝ≥0∞,
    (∀ z' z, d z' z = ϒ (z' - z)) ∧
      IsAbsHomogeneous ϒ ∧
      IsProperExtended ϒ ∧
      (Measurable fun p : Z × Z ↦ ϒ (p.1 - p.2)) ∧
      (∀ z, ϒ z = 0 → φ z = 0) ∧
      BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}) ∧
      extDualNorm ϒ φ = L) ∨
    (IsCostFunction d ∧ (∀ z' z, z' ≠ z → d z' z = ⊤) ∧ L = 0)

private lemma discrete_rpow_eq {Z : Type*} [MeasurableSpace Z] {N : ℕ} (Z_data : Fin N → Z)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d)
    (hd_top : ∀ z' z, z' ≠ z → d z' z = ⊤) {r : ℝ} (hr : 1 ≤ r) (δ : ℝ) {ℓ : Z → ℝ}
    (hℓ0 : ∀ z, 0 ≤ ℓ z) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal d r P_N δ ℓ = ((∫ z, ℓ z ∂P_N) ^ (1 / r) + 0 * δ) ^ r := by
  dsimp only
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  let P₀ : ProbabilityMeasure Z :=
    ⟨P_N, MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ⟩
  have hreg : ((∫ z, ℓ z ∂P_N) ^ (1 / r) + 0 * δ) ^ r = ∫ z, ℓ z ∂P_N := by
    rw [← wdroRegBound_def]
    exact wdroRegBound_zero_lip P_N hr δ (Or.inr hℓ0)
  rw [hreg]
  exact wdroWorstCaseReal_eq_integral_of_discrete hd hd_top hr P₀ δ ℓ

private lemma IsRegCostModel.abs_rpow {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} {φ : Z →ₗ[ℝ] ℝ}
    {L : ℝ} (hm : IsRegCostModel d φ L) (hφ_meas : Measurable φ) {r δ : ℝ} (hr : 1 ≤ r)
    (hδ : 0 < δ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal d r P_N δ (fun z ↦ |φ z| ^ r) =
      ((∫ z, |φ z| ^ r ∂P_N) ^ (1 / r) + L * δ) ^ r := by
  rcases hm with ⟨ϒ, hd_eq, hϒ, hprop, hϒ_meas, hker, hbdd, rfl⟩ | ⟨hd, hd_top, rfl⟩
  · rw [funext₂ hd_eq]
    exact wdroWorstCaseReal_abs_linear_rpow Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ
  · exact discrete_rpow_eq Z_data hμ hd hd_top hr δ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r

private lemma IsRegCostModel.hinge_rpow {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} {φ : Z →ₗ[ℝ] ℝ}
    {L : ℝ} (hm : IsRegCostModel d φ L) (hφ_meas : Measurable φ) {r δ : ℝ} (hr : 1 ≤ r)
    (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal d r P_N δ (fun z ↦ max 0 (φ z - τ) ^ r) =
      ((∫ z, max 0 (φ z - τ) ^ r ∂P_N) ^ (1 / r) + L * δ) ^ r := by
  rcases hm with ⟨ϒ, hd_eq, hϒ, hprop, hϒ_meas, hker, hbdd, rfl⟩ | ⟨hd, hd_top, rfl⟩
  · rw [funext₂ hd_eq]
    exact wdroWorstCaseReal_hinge_linear_rpow Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ τ
  · exact discrete_rpow_eq Z_data hμ hd hd_top hr δ fun _ ↦
      Real.rpow_nonneg (le_max_left 0 _) r

private lemma IsRegCostModel.insensitive_rpow {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} {φ : Z →ₗ[ℝ] ℝ}
    {L : ℝ} (hm : IsRegCostModel d φ L) (hφ_meas : Measurable φ) {r δ : ℝ} (hr : 1 ≤ r)
    (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal d r P_N δ (fun z ↦ max 0 (|φ z| - τ) ^ r) =
      ((∫ z, max 0 (|φ z| - τ) ^ r ∂P_N) ^ (1 / r) + L * δ) ^ r := by
  rcases hm with ⟨ϒ, hd_eq, hϒ, hprop, hϒ_meas, hker, hbdd, rfl⟩ | ⟨hd, hd_top, rfl⟩
  · rw [funext₂ hd_eq]
    exact wdroWorstCaseReal_insensitive_linear_rpow Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd
      hr hδ τ
  · exact discrete_rpow_eq Z_data hμ hd hd_top hr δ fun _ ↦
      Real.rpow_nonneg (le_max_left 0 _) r

private lemma IsRegCostModel.comp_one {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} {φ : Z →ₗ[ℝ] ℝ}
    {L : ℝ} (hm : IsRegCostModel d φ L) (hφ_meas : Measurable φ) {δ : ℝ} (hδ : 0 < δ)
    {h : ℝ → ℝ} (hLip_h : LipschitzWith 1 h)
    (hH2 : ∀ bound : ℝ, IsAsymptoticallyTightSlope 1 bound h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal d 1 P_N δ (fun z ↦ h (φ z)) = ∫ z, h (φ z) ∂P_N + L * δ := by
  dsimp only
  rcases hm with ⟨ϒ, hd_eq, hϒ, hprop, hϒ_meas, hker, hbdd, rfl⟩ | ⟨hd, hd_top, rfl⟩
  · rw [funext₂ hd_eq]
    have hR := wdroWorstCaseReal_comp_linear_one Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hδ
      (by norm_num : (0 : ℝ) < ((1 : ℝ≥0) : ℝ)) hLip_h (hH2 _)
    simpa only [NNReal.coe_one, one_mul] using hR
  · let P₀ : ProbabilityMeasure Z :=
      ⟨MeasureTheory.finiteProbMeasure Z_data μ,
        MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ⟩
    have hR : wdroWorstCaseReal d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ
        (fun z ↦ h (φ z)) =
        ∫ z, h (φ z) ∂MeasureTheory.finiteProbMeasure Z_data μ :=
      wdroWorstCaseReal_eq_integral_of_discrete hd hd_top le_rfl P₀ δ (fun z ↦ h (φ z))
    rw [hR, zero_mul, add_zero]
end InternalModel

/-! ### 1. Linear-type regression on `ℝ^n × ℝ` -/

section LinearRegression

/-- Linear regression residual map `(x, y) ↦ y - ⟨β, x⟩` on `(Fin n → ℝ) × ℝ`. -/
def linRegResidual {n : ℕ} (β : Fin n → ℝ) : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun z := z.2 - dotProduct β z.1
  map_add' z₁ z₂ := by simp [dotProduct_add]; ring
  map_smul' c z := by simp [dotProduct_smul, smul_eq_mul]; ring

/-- Definitional equation for `linRegResidual`. -/
theorem linRegResidual_def {n : ℕ} (β : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) :
    linRegResidual β z = z.2 - dotProduct β z.1 := rfl

/-- Evaluation of `linRegResidual β` at `z = (x, y)`. -/
@[simp, grind =]
theorem linRegResidual_apply {n : ℕ} (β : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) :
    linRegResidual β z = z.2 - dotProduct β z.1 := rfl

/-- `linRegResidual β` is continuous on `(Fin n → ℝ) × ℝ`. -/
theorem continuous_linRegResidual {n : ℕ} (β : Fin n → ℝ) :
    Continuous (linRegResidual β) :=
  (linRegResidual β).continuous_of_finiteDimensional

/-- `linRegResidual β` is Borel measurable on `(Fin n → ℝ) × ℝ`. -/
theorem measurable_linRegResidual {n : ℕ} (β : Fin n → ℝ) :
    Measurable (linRegResidual β) :=
  (continuous_linRegResidual β).measurable

/-- Extended dual norm of `linRegResidual β` under `jointExtendedNorm e1` equals
`dualNorm e1 (Fin.snoc (-β) 1)`. -/
theorem extDualNorm_jointExtendedNorm_linRegResidual {n : ℕ} {E1 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (β : Fin n → ℝ) :
    extDualNorm (jointExtendedNorm e1) (linRegResidual β) = dualNorm e1 (Fin.snoc (-β) 1) := by
  rw [extDualNorm_def]; exact sSup_jointExtendedNorm_eq e1 β

/-- Extended dual norm of `linRegResidual β` under `featureOnlyNorm e` equals `dualNorm e β`
whenever `0 < n` (`[NeZero n]`). -/
theorem extDualNorm_featureOnlyNorm_linRegResidual {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    extDualNorm (featureOnlyNorm e) (linRegResidual β) = dualNorm e β := by
  rw [extDualNorm_def]; exact sSup_featureOnlyNorm_eq e β

/-- Extended dual norm of `linRegResidual β` under `subsetFeatureNorm I eI` equals
`dualNorm eI (fun i : I ↦ β i.1)` whenever `I.Nonempty`. -/
theorem extDualNorm_subsetFeatureNorm_linRegResidual {n : ℕ} (I : Finset (Fin n)) {EI : Type*}
    [NormedAddCommGroup EI] [NormedSpace ℝ EI] (eI : EI ≃ₗ[ℝ] (I → ℝ)) (hI : I.Nonempty)
    (β : Fin n → ℝ) :
    extDualNorm (subsetFeatureNorm I eI) (linRegResidual β) =
      dualNorm eI (fun i : I ↦ β i.1) := by
  rw [extDualNorm_def]; exact sSup_subsetFeatureNorm_eq I eI hI β

/-- Extended dual norm of `linRegResidual β` under `rangeQuotientNorm es B` equals
`dualNorm es (B.mulVec β)` whenever `B ≠ 0`. -/
theorem extDualNorm_rangeQuotientNorm_linRegResidual {s n : ℕ} {Es : Type*}
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] (es : Es ≃ₗ[ℝ] (Fin s → ℝ))
    {B : Matrix (Fin s) (Fin n) ℝ} (hB : B ≠ 0) (β : Fin n → ℝ) :
    extDualNorm (rangeQuotientNorm es B) (linRegResidual β) = dualNorm es (B.mulVec β) := by
  rw [extDualNorm_def]; exact sSup_rangeQuotientNorm_eq es hB β

private lemma isRegCostModel_jointNormCost {n : ℕ} {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (β : Fin n → ℝ) :
    IsRegCostModel (jointNormCost e1) (linRegResidual β) (dualNorm e1 (Fin.snoc (-β) 1)) := by
  refine Or.inl ⟨jointExtendedNorm e1, jointNormCost_def e1,
    isAbsHomogeneous_jointExtendedNorm e1, isProperExtended_jointExtendedNorm e1, ?_, ?_, ?_,
    extDualNorm_jointExtendedNorm_linRegResidual e1 β⟩
  · simpa [jointNormCost_def] using (isCostFunction_jointNormCost e1).measurable
  · intro z hz; rw [(jointExtendedNorm_eq_zero_iff e1 z).1 hz, map_zero]
  · refine ⟨dualNorm e1 (Fin.snoc (-β) 1), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.mem_ofPred_eq, jointExtendedNorm_def, ENNReal.ofReal_eq_one] at hz
    dsimp only; rw [linRegResidual_apply, ← dotProduct_snoc_neg_one]
    simpa [hz] using abs_dotProduct_le_dualNorm_mul_norm_symm e1 (Fin.snoc (-β) 1)
      (Fin.snoc z.1 z.2)

private lemma isRegCostModel_featureOnlyCost {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    IsRegCostModel (featureOnlyCost e) (linRegResidual β) (dualNorm e β) := by
  by_cases hn : n = 0
  · subst hn
    exact Or.inr ⟨isCostFunction_featureOnlyCost e, fun _ _ hne ↦
      featureOnlyCost_eq_top_of_ne_zero_dim e hne,
      (dualNorm_eq_zero_iff e β).2 (Subsingleton.elim _ _)⟩
  · have : NeZero n := ⟨hn⟩
    refine Or.inl ⟨featureOnlyNorm e, featureOnlyCost_def e,
      isAbsHomogeneous_featureOnlyNorm e, isProperExtended_featureOnlyNorm e, ?_, ?_, ?_,
      extDualNorm_featureOnlyNorm_linRegResidual e β⟩
    · simpa [featureOnlyCost_def] using (isCostFunction_featureOnlyCost e).measurable
    · intro z hz; rw [(featureOnlyNorm_eq_zero_iff e z).1 hz, map_zero]
    · refine ⟨dualNorm e β, ?_⟩
      rintro _ ⟨⟨x, y⟩, hz, rfl⟩
      rw [Set.mem_ofPred_eq, featureOnlyNorm_def] at hz
      have hy : y = 0 := by
        by_contra hne
        rw [setIndicator_of_notMem (by simpa using hne), add_top] at hz
        exact ENNReal.top_ne_one hz
      subst hy
      simp only [setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
        ENNReal.ofReal_eq_one] at hz
      dsimp only; rw [linRegResidual_apply, zero_sub, abs_neg]
      simpa [hz] using abs_dotProduct_le_dualNorm_mul_norm_symm e β x

private lemma isRegCostModel_subsetFeatureCost {n : ℕ} (I : Finset (Fin n)) {EI : Type*}
    [NormedAddCommGroup EI] [NormedSpace ℝ EI] (eI : EI ≃ₗ[ℝ] (I → ℝ)) (β : Fin n → ℝ) :
    IsRegCostModel (subsetFeatureCost I eI) (linRegResidual β)
      (dualNorm eI (fun i : I ↦ β i.1)) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact Or.inr ⟨isCostFunction_subsetFeatureCost ∅ eI, fun _ _ hne ↦
      subsetFeatureCost_empty_eq_top_of_ne hne,
      (dualNorm_eq_zero_iff eI _).2 (Subsingleton.elim _ _)⟩
  · refine Or.inl ⟨subsetFeatureNorm I eI, subsetFeatureCost_def I eI,
      isAbsHomogeneous_subsetFeatureNorm I eI, isProperExtended_subsetFeatureNorm I eI hI,
      ?_, ?_, ?_, extDualNorm_subsetFeatureNorm_linRegResidual I eI hI β⟩
    · simpa [subsetFeatureCost_def] using (isCostFunction_subsetFeatureCost I eI).measurable
    · intro z hz; rw [(subsetFeatureNorm_eq_zero_iff I eI z).1 hz, map_zero]
    · refine ⟨dualNorm eI (fun i : I ↦ β i.1), ?_⟩
      rintro _ ⟨⟨x, y⟩, hz, rfl⟩
      rw [Set.mem_ofPred_eq, subsetFeatureNorm_def] at hz
      have hy : y = 0 := by
        by_contra hne
        have htop : ENNReal.ofReal ‖eI.symm (fun i : I ↦ x i.1)‖ +
            setIndicator {(0 : ↥(Iᶜ : Finset (Fin n)) → ℝ)}
              (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) +
            setIndicator {(0 : ℝ)} y = ⊤ := by simp [hne]
        exact ENNReal.top_ne_one (htop ▸ hz)
      have hIc : (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) = 0 := by
        by_contra hne
        have htop : ENNReal.ofReal ‖eI.symm (fun i : I ↦ x i.1)‖ +
            setIndicator {(0 : ↥(Iᶜ : Finset (Fin n)) → ℝ)}
              (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) +
            setIndicator {(0 : ℝ)} y = ⊤ := by simp [hne]
        exact ENNReal.top_ne_one (htop ▸ hz)
      subst hy; rw [hIc] at hz
      simp only [setIndicator_of_mem (Set.mem_singleton _), add_zero, ENNReal.ofReal_eq_one] at hz
      have hdot : dotProduct β x = dotProduct (fun i : I ↦ β i.1) (fun i : I ↦ x i.1) := by
        symm
        calc
          dotProduct (fun i : I ↦ β i.1) (fun i : I ↦ x i.1)
            = ∑ i ∈ I, β i * x i := Finset.sum_coe_sort I (fun i ↦ β i * x i)
          _ = ∑ i ∈ Finset.univ, β i * x i :=
              Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
                have hxi : x i = 0 := congrFun hIc ⟨i, Finset.mem_compl.2 hi⟩; simp [hxi]
          _ = dotProduct β x := rfl
      dsimp only; rw [linRegResidual_apply, zero_sub, abs_neg, hdot]
      simpa [hz] using
        abs_dotProduct_le_dualNorm_mul_norm_symm eI (fun i : I ↦ β i.1) (fun i : I ↦ x i.1)

private lemma isRegCostModel_rangeQuotientCost {s n : ℕ} {Es : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
    (β : Fin n → ℝ) :
    IsRegCostModel (rangeQuotientCost es B) (linRegResidual β) (dualNorm es (B.mulVec β)) := by
  by_cases hB : B = 0
  · subst hB
    exact Or.inr ⟨isCostFunction_rangeQuotientCost es 0, fun _ _ hne ↦
      rangeQuotientCost_zero_eq_top_of_ne es hne,
      (dualNorm_eq_zero_iff es _).2 (Matrix.zero_mulVec β)⟩
  · refine Or.inl ⟨rangeQuotientNorm es B, rangeQuotientCost_def es B,
      isAbsHomogeneous_rangeQuotientNorm es B, isProperExtended_rangeQuotientNorm es hB,
      ?_, ?_, ?_, extDualNorm_rangeQuotientNorm_linRegResidual es hB β⟩
    · simpa [rangeQuotientCost_def] using (isCostFunction_rangeQuotientCost es B).measurable
    · intro z hz; rw [(rangeQuotientNorm_eq_zero_iff es B z).1 hz, map_zero]
    · refine ⟨dualNorm es (B.mulVec β), ?_⟩
      rintro _ ⟨⟨x, y⟩, hz, rfl⟩
      rw [Set.mem_ofPred_eq, rangeQuotientNorm_def] at hz
      have hy : y = 0 := by
        by_contra hne
        rw [setIndicator_of_notMem (by simpa using hne), add_top] at hz
        exact ENNReal.top_ne_one hz
      subst hy
      simp only [setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero] at hz
      have hex : ∃ xBar : Fin s → ℝ, B.transpose.mulVec xBar = x := by
        by_contra hnot
        rw [rangeQuotientFeatureNorm_eq_top_of_not_exists es B hnot] at hz
        exact ENNReal.top_ne_one hz
      obtain ⟨xBar, hxBar, hnorm⟩ := exists_mulVec_eq_and_rangeQuotientFeatureNorm_eq es B hex
      rw [hnorm, ENNReal.ofReal_eq_one] at hz
      dsimp only
      rw [linRegResidual_apply, zero_sub, abs_neg, ← hxBar, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simpa [hz] using abs_dotProduct_le_dualNorm_mul_norm_symm es (B.mulVec β) xBar

/-! #### 1(i). Joint feature-label norm cost `jointNormCost e1` -/

section JointNormEquiv

variable {n N : ℕ} {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
  (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
  (hμ : MeasureTheory.IsWeightVec μ)
include hμ

/-- Exact WDRO regularization equivalence for higher-order linear regression `|y - ⟨β, x⟩| ^ r`
under `jointNormCost e1`. -/
theorem wdroWorstCaseReal_jointNormCost_abs_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (jointNormCost e1) r P_N δ (fun z ↦ |z.2 - dotProduct β z.1| ^ r) =
      ((∫ z, |z.2 - dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) +
        dualNorm e1 (Fin.snoc (-β) 1) * δ) ^ r := by
  simpa using (isRegCostModel_jointNormCost e1 β).abs_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ

/-- Exact WDRO regularization equivalence for one-sided hinge regression
`max 0 (y - ⟨β, x⟩ - τ) ^ r` under `jointNormCost e1`. -/
theorem wdroWorstCaseReal_jointNormCost_hinge_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (jointNormCost e1) r P_N δ
      (fun z ↦ max 0 (z.2 - dotProduct β z.1 - τ) ^ r) =
      ((∫ z, max 0 (z.2 - dotProduct β z.1 - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm e1 (Fin.snoc (-β) 1) * δ) ^ r := by
  simpa using (isRegCostModel_jointNormCost e1 β).hinge_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

/-- Exact WDRO regularization equivalence for `τ`-insensitive linear regression
`max 0 (|y - ⟨β, x⟩| - τ) ^ r` under `jointNormCost e1`. -/
theorem wdroWorstCaseReal_jointNormCost_insensitive_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (jointNormCost e1) r P_N δ
      (fun z ↦ max 0 (|z.2 - dotProduct β z.1| - τ) ^ r) =
      ((∫ z, max 0 (|z.2 - dotProduct β z.1| - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm e1 (Fin.snoc (-β) 1) * δ) ^ r := by
  simpa using (isRegCostModel_jointNormCost e1 β).insensitive_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

end JointNormEquiv

/-! #### 1(ii). Feature-only norm cost `featureOnlyCost e` -/

section FeatureOnlyEquiv

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
  (hμ : MeasureTheory.IsWeightVec μ)
include hμ

/-- Exact WDRO regularization equivalence for higher-order linear regression `|y - ⟨β, x⟩| ^ r`
under `featureOnlyCost e` (unconditional for all `n : ℕ`). -/
theorem wdroWorstCaseReal_featureOnlyCost_abs_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ (fun z ↦ |z.2 - dotProduct β z.1| ^ r) =
      ((∫ z, |z.2 - dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r := by
  simpa using (isRegCostModel_featureOnlyCost e β).abs_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ

/-- Exact WDRO regularization equivalence for one-sided hinge regression
`max 0 (y - ⟨β, x⟩ - τ) ^ r` under `featureOnlyCost e` (unconditional for all `n : ℕ`). -/
theorem wdroWorstCaseReal_featureOnlyCost_hinge_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ
      (fun z ↦ max 0 (z.2 - dotProduct β z.1 - τ) ^ r) =
      ((∫ z, max 0 (z.2 - dotProduct β z.1 - τ) ^ r ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r := by
  simpa using (isRegCostModel_featureOnlyCost e β).hinge_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

/-- Exact WDRO regularization equivalence for `τ`-insensitive linear regression
`max 0 (|y - ⟨β, x⟩| - τ) ^ r` under `featureOnlyCost e` (unconditional for all `n : ℕ`). -/
theorem wdroWorstCaseReal_featureOnlyCost_insensitive_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ
      (fun z ↦ max 0 (|z.2 - dotProduct β z.1| - τ) ^ r) =
      ((∫ z, max 0 (|z.2 - dotProduct β z.1| - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm e β * δ) ^ r := by
  simpa using (isRegCostModel_featureOnlyCost e β).insensitive_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

end FeatureOnlyEquiv

/-! #### 1(iii). Coordinate-subset norm cost `subsetFeatureCost I eI` -/

section SubsetFeatureEquiv

variable {n N : ℕ} (I : Finset (Fin n)) {EI : Type*} [NormedAddCommGroup EI] [NormedSpace ℝ EI]
  (eI : EI ≃ₗ[ℝ] (I → ℝ)) (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
  (hμ : MeasureTheory.IsWeightVec μ)
include hμ

/-- Exact WDRO regularization equivalence for higher-order linear regression `|y - ⟨β, x⟩| ^ r`
under `subsetFeatureCost I eI` (unconditional for all `n : ℕ` and `I : Finset (Fin n)`). -/
theorem wdroWorstCaseReal_subsetFeatureCost_abs_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (subsetFeatureCost I eI) r P_N δ
      (fun z ↦ |z.2 - dotProduct β z.1| ^ r) =
      ((∫ z, |z.2 - dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) +
        dualNorm eI (fun i : I ↦ β i.1) * δ) ^ r := by
  simpa using (isRegCostModel_subsetFeatureCost I eI β).abs_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ

/-- Exact WDRO regularization equivalence for one-sided hinge regression
`max 0 (y - ⟨β, x⟩ - τ) ^ r` under `subsetFeatureCost I eI` (unconditional for all `n : ℕ` and
`I : Finset (Fin n)`). -/
theorem wdroWorstCaseReal_subsetFeatureCost_hinge_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (subsetFeatureCost I eI) r P_N δ
      (fun z ↦ max 0 (z.2 - dotProduct β z.1 - τ) ^ r) =
      ((∫ z, max 0 (z.2 - dotProduct β z.1 - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm eI (fun i : I ↦ β i.1) * δ) ^ r := by
  simpa using (isRegCostModel_subsetFeatureCost I eI β).hinge_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

/-- Exact WDRO regularization equivalence for `τ`-insensitive linear regression
`max 0 (|y - ⟨β, x⟩| - τ) ^ r` under `subsetFeatureCost I eI` (unconditional for all `n : ℕ` and
`I : Finset (Fin n)`). -/
theorem wdroWorstCaseReal_subsetFeatureCost_insensitive_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (subsetFeatureCost I eI) r P_N δ
      (fun z ↦ max 0 (|z.2 - dotProduct β z.1| - τ) ^ r) =
      ((∫ z, max 0 (|z.2 - dotProduct β z.1| - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm eI (fun i : I ↦ β i.1) * δ) ^ r := by
  simpa using (isRegCostModel_subsetFeatureCost I eI β).insensitive_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

end SubsetFeatureEquiv

/-! #### 1(iv). Range-quotient norm cost `rangeQuotientCost es B` -/

section RangeQuotientEquiv

variable {s n N : ℕ} {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  (es : Es ≃ₗ[ℝ] (Fin s → ℝ)) (B : Matrix (Fin s) (Fin n) ℝ)
  (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
include hμ

/-- Exact WDRO regularization equivalence for higher-order linear regression `|y - ⟨β, x⟩| ^ r`
under `rangeQuotientCost es B` (unconditional for all `s, n : ℕ` and
`B : Matrix (Fin s) (Fin n) ℝ`). -/
theorem wdroWorstCaseReal_rangeQuotientCost_abs_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (rangeQuotientCost es B) r P_N δ
      (fun z ↦ |z.2 - dotProduct β z.1| ^ r) =
      ((∫ z, |z.2 - dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) +
        dualNorm es (B.mulVec β) * δ) ^ r := by
  simpa using (isRegCostModel_rangeQuotientCost es B β).abs_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ

/-- Exact WDRO regularization equivalence for one-sided hinge regression
`max 0 (y - ⟨β, x⟩ - τ) ^ r` under `rangeQuotientCost es B` (unconditional for all `s, n : ℕ` and
`B : Matrix (Fin s) (Fin n) ℝ`). -/
theorem wdroWorstCaseReal_rangeQuotientCost_hinge_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (rangeQuotientCost es B) r P_N δ
      (fun z ↦ max 0 (z.2 - dotProduct β z.1 - τ) ^ r) =
      ((∫ z, max 0 (z.2 - dotProduct β z.1 - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm es (B.mulVec β) * δ) ^ r := by
  simpa using (isRegCostModel_rangeQuotientCost es B β).hinge_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

/-- Exact WDRO regularization equivalence for `τ`-insensitive linear regression
`max 0 (|y - ⟨β, x⟩| - τ) ^ r` under `rangeQuotientCost es B` (unconditional for all `s, n : ℕ` and
`B : Matrix (Fin s) (Fin n) ℝ`). -/
theorem wdroWorstCaseReal_rangeQuotientCost_insensitive_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (rangeQuotientCost es B) r P_N δ
      (fun z ↦ max 0 (|z.2 - dotProduct β z.1| - τ) ^ r) =
      ((∫ z, max 0 (|z.2 - dotProduct β z.1| - τ) ^ r ∂P_N) ^ (1 / r) +
        dualNorm es (B.mulVec β) * δ) ^ r := by
  simpa using (isRegCostModel_rangeQuotientCost es B β).insensitive_rpow Z_data hμ
    (measurable_linRegResidual β) hr hδ τ

end RangeQuotientEquiv

end LinearRegression

/-! ### 2. Scalar-on-function linear regression on `L²[0, 1] × ℝ` -/

section FunctionalLinearRegression

/-- Nonparametric functional linear residual `(x, y) ↦ y - ⟪x, β⟫_{L²[0, 1]}` on `L2Unit × ℝ`. -/
def functionalLinResidual (β : L2Unit) : (L2Unit × ℝ) →ₗ[ℝ] ℝ where
  toFun z := z.2 - @inner ℝ L2Unit _ z.1 β
  map_add' z₁ z₂ := by simp [inner_add_left]; ring
  map_smul' c z := by simp [inner_smul_left]; ring

/-- Definitional equation for `functionalLinResidual`. -/
theorem functionalLinResidual_def (β : L2Unit) (z : L2Unit × ℝ) :
    functionalLinResidual β z = z.2 - @inner ℝ L2Unit _ z.1 β := rfl

/-- Evaluation of `functionalLinResidual β` at `z = (x, y)`. -/
@[simp, grind =]
theorem functionalLinResidual_apply (β : L2Unit) (z : L2Unit × ℝ) :
    functionalLinResidual β z = z.2 - @inner ℝ L2Unit _ z.1 β := rfl

/-- `functionalLinResidual β` is continuous on `L2Unit × ℝ`. -/
theorem continuous_functionalLinResidual (β : L2Unit) :
    Continuous (functionalLinResidual β) :=
  continuous_snd.sub (continuous_fst.inner continuous_const)

/-- `functionalLinResidual β` is Borel measurable on `L2Unit × ℝ`. -/
theorem measurable_functionalLinResidual (β : L2Unit) :
    Measurable (functionalLinResidual β) :=
  (continuous_functionalLinResidual β).measurable

/-- Lebesgue set-integral representation of `functionalLinResidual β` over `[0, 1]`. -/
theorem functionalLinResidual_eq_setIntegral (β : L2Unit) (z : L2Unit × ℝ) :
    functionalLinResidual β z = z.2 - ∫ t in Set.Icc (0 : ℝ) 1, z.1 t * β t := by
  rw [functionalLinResidual_apply, l2Unit_inner_eq_setIntegral]

/-- The `L²[0, 1]` norm of `β : L2Unit` equals `(∫_{0}^{1} |β(t)|^2 dt)^{1/2}`. -/
theorem l2Unit_norm_eq_sqrt_setIntegral (β : L2Unit) :
    ‖β‖ = (∫ t in Set.Icc (0 : ℝ) 1, |β t| ^ 2) ^ (1 / 2 : ℝ) := by
  have hsq : ∫ t in Set.Icc (0 : ℝ) 1, |β t| ^ 2 = ‖β‖ ^ 2 := by
    calc
      ∫ t in Set.Icc (0 : ℝ) 1, |β t| ^ 2
        = ∫ t in Set.Icc (0 : ℝ) 1, β t * β t := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [sq_abs, sq]
      _ = @inner ℝ L2Unit _ β β := (l2Unit_inner_eq_setIntegral β β).symm
      _ = ‖β‖ ^ 2 := real_inner_self_eq_norm_sq β
  rw [hsq, ← Real.rpow_natCast ‖β‖ 2, ← Real.rpow_mul (norm_nonneg β)]
  norm_num

/-- Extended dual norm of `functionalLinResidual β` under `l2FeatureNorm` equals `‖β‖`. -/
theorem extDualNorm_l2FeatureNorm_functionalLinResidual (β : L2Unit) :
    extDualNorm l2FeatureNorm (functionalLinResidual β) = ‖β‖ := by
  rw [extDualNorm_def]
  exact sSup_l2FeatureNorm_eq β

private lemma isRegCostModel_l2FeatureCost (β : L2Unit) :
    IsRegCostModel l2FeatureCost (functionalLinResidual β) ‖β‖ := by
  refine Or.inl ⟨l2FeatureNorm, l2FeatureCost_def, isAbsHomogeneous_l2FeatureNorm,
    isProperExtended_l2FeatureNorm, ?_, ?_, ?_, extDualNorm_l2FeatureNorm_functionalLinResidual β⟩
  · simpa [l2FeatureCost_def] using isCostFunction_l2FeatureCost.measurable
  · intro z hz
    rw [(l2FeatureNorm_eq_zero_iff z).1 hz, map_zero]
  · refine ⟨‖β‖, ?_⟩
    rintro _ ⟨⟨x, y⟩, hz, rfl⟩
    rw [Set.mem_ofPred_eq, l2FeatureNorm_def] at hz
    have hy : y = 0 := by
      by_contra hne
      rw [setIndicator_of_notMem (by simpa using hne), add_top] at hz
      exact ENNReal.top_ne_one hz
    subst hy
    simp only [setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
      ENNReal.ofReal_eq_one] at hz
    dsimp only
    rw [functionalLinResidual_apply, zero_sub, abs_neg]
    simpa [hz] using abs_real_inner_le_norm x β

/-! #### 2(a). Nonparametric functional linear regression -/

/-- Exact WDRO regularization equivalence for nonparametric scalar-on-function higher-order
regression `|functionalLinResidual β z| ^ r` on `L2Unit × ℝ`. -/
theorem wdroWorstCaseReal_l2FeatureCost_abs_rpow {N : ℕ} (Z_data : Fin N → L2Unit × ℝ)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : L2Unit) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal l2FeatureCost r P_N δ (fun z ↦ |functionalLinResidual β z| ^ r) =
      ((∫ z, |functionalLinResidual β z| ^ r ∂P_N) ^ (1 / r) + ‖β‖ * δ) ^ r :=
  (isRegCostModel_l2FeatureCost β).abs_rpow Z_data hμ (measurable_functionalLinResidual β) hr hδ

/-- Exact WDRO regularization equivalence for nonparametric scalar-on-function hinge regression
`max 0 (functionalLinResidual β z - τ) ^ r` on `L2Unit × ℝ`. -/
theorem wdroWorstCaseReal_l2FeatureCost_hinge_rpow {N : ℕ} (Z_data : Fin N → L2Unit × ℝ)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : L2Unit) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal l2FeatureCost r P_N δ
      (fun z ↦ max 0 (functionalLinResidual β z - τ) ^ r) =
      ((∫ z, max 0 (functionalLinResidual β z - τ) ^ r ∂P_N) ^ (1 / r) + ‖β‖ * δ) ^ r :=
  (isRegCostModel_l2FeatureCost β).hinge_rpow Z_data hμ (measurable_functionalLinResidual β) hr
    hδ τ

/-- Exact WDRO regularization equivalence for nonparametric scalar-on-function `τ`-insensitive
regression `max 0 (|functionalLinResidual β z| - τ) ^ r` on `L2Unit × ℝ`. -/
theorem wdroWorstCaseReal_l2FeatureCost_insensitive_rpow {N : ℕ} (Z_data : Fin N → L2Unit × ℝ)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : L2Unit) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal l2FeatureCost r P_N δ
      (fun z ↦ max 0 (|functionalLinResidual β z| - τ) ^ r) =
      ((∫ z, max 0 (|functionalLinResidual β z| - τ) ^ r ∂P_N) ^ (1 / r) + ‖β‖ * δ) ^ r :=
  (isRegCostModel_l2FeatureCost β).insensitive_rpow Z_data hμ (measurable_functionalLinResidual β)
    hr hδ τ

/-! #### 2(b). Parametric functional linear regression -/

/-- Parametric functional linear residual `(x, y) ↦ y - ⟪x, ∑ j, β j • g j⟫_{L²[0, 1]}` for
coefficients `β : Fin n → ℝ` and basis functions `g : Fin n → L2Unit`. -/
def parametricLinResidual {n : ℕ} (β : Fin n → ℝ) (g : Fin n → L2Unit) :
    (L2Unit × ℝ) →ₗ[ℝ] ℝ :=
  functionalLinResidual (∑ j : Fin n, β j • g j)

/-- Definitional equation for `parametricLinResidual`. -/
theorem parametricLinResidual_def {n : ℕ} (β : Fin n → ℝ) (g : Fin n → L2Unit) :
    parametricLinResidual β g = functionalLinResidual (∑ j : Fin n, β j • g j) := rfl

/-- Evaluation of `parametricLinResidual β g` at `z = (x, y)`. -/
@[simp, grind =]
theorem parametricLinResidual_apply {n : ℕ} (β : Fin n → ℝ) (g : Fin n → L2Unit)
    (z : L2Unit × ℝ) :
    parametricLinResidual β g z = z.2 - @inner ℝ L2Unit _ z.1 (∑ j : Fin n, β j • g j) := rfl

/-- Lebesgue set-integral representation of `parametricLinResidual β g` over `[0, 1]`. -/
theorem parametricLinResidual_eq_setIntegral {n : ℕ} (β : Fin n → ℝ) (g : Fin n → L2Unit)
    (z : L2Unit × ℝ) :
    parametricLinResidual β g z =
      z.2 - ∫ t in Set.Icc (0 : ℝ) 1, z.1 t * (∑ j : Fin n, β j • g j) t :=
  functionalLinResidual_eq_setIntegral (∑ j : Fin n, β j • g j) z

/-- Pointwise-sum Lebesgue integral representation of `parametricLinResidual β g` over `[0, 1]`. -/
theorem parametricLinResidual_eq_setIntegral_sum {n : ℕ} (β : Fin n → ℝ) (g : Fin n → L2Unit)
    (z : L2Unit × ℝ) :
    parametricLinResidual β g z =
      z.2 - ∫ t in Set.Icc (0 : ℝ) 1, z.1 t * ∑ j : Fin n, β j * g j t := by
  classical
  rw [parametricLinResidual_eq_setIntegral]
  congr 1
  have hae : ∀ s : Finset (Fin n), ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
      (∑ j ∈ s, β j • g j) t = ∑ j ∈ s, β j * g j t := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact (MeasureTheory.Lp.coeFn_zero ℝ 2
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))).mono fun t ht ↦ by
        simpa using ht
    | @insert j s hj ih =>
      filter_upwards [MeasureTheory.Lp.coeFn_add (β j • g j) (∑ i ∈ s, β i • g i),
        MeasureTheory.Lp.coeFn_smul (β j) (g j), ih] with t hadd hsmul hs
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
        smul_eq_mul, hs]
  refine integral_congr_ae ?_
  filter_upwards [hae Finset.univ] with t ht
  exact congrArg (z.1 t * ·) ht

/-- Exact WDRO regularization equivalence for parametric scalar-on-function higher-order regression
`|parametricLinResidual β g z| ^ r` on `L2Unit × ℝ`. -/
theorem wdroWorstCaseReal_l2FeatureCost_parametric_abs_rpow {n N : ℕ}
    (Z_data : Fin N → L2Unit × ℝ) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) (g : Fin n → L2Unit) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal l2FeatureCost r P_N δ (fun z ↦ |parametricLinResidual β g z| ^ r) =
      ((∫ z, |parametricLinResidual β g z| ^ r ∂P_N) ^ (1 / r) +
        ‖∑ j : Fin n, β j • g j‖ * δ) ^ r :=
  wdroWorstCaseReal_l2FeatureCost_abs_rpow Z_data hμ hr hδ (∑ j : Fin n, β j • g j)

/-- Exact WDRO regularization equivalence for parametric scalar-on-function hinge regression
`max 0 (parametricLinResidual β g z - τ) ^ r` on `L2Unit × ℝ`. -/
theorem wdroWorstCaseReal_l2FeatureCost_parametric_hinge_rpow {n N : ℕ}
    (Z_data : Fin N → L2Unit × ℝ) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) (g : Fin n → L2Unit) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal l2FeatureCost r P_N δ
      (fun z ↦ max 0 (parametricLinResidual β g z - τ) ^ r) =
      ((∫ z, max 0 (parametricLinResidual β g z - τ) ^ r ∂P_N) ^ (1 / r) +
        ‖∑ j : Fin n, β j • g j‖ * δ) ^ r :=
  wdroWorstCaseReal_l2FeatureCost_hinge_rpow Z_data hμ hr hδ (∑ j : Fin n, β j • g j) τ

/-- Exact WDRO regularization equivalence for parametric scalar-on-function `τ`-insensitive
regression `max 0 (|parametricLinResidual β g z| - τ) ^ r` on `L2Unit × ℝ`. -/
theorem wdroWorstCaseReal_l2FeatureCost_parametric_insensitive_rpow {n N : ℕ}
    (Z_data : Fin N → L2Unit × ℝ) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) (g : Fin n → L2Unit) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal l2FeatureCost r P_N δ
      (fun z ↦ max 0 (|parametricLinResidual β g z| - τ) ^ r) =
      ((∫ z, max 0 (|parametricLinResidual β g z| - τ) ^ r ∂P_N) ^ (1 / r) +
        ‖∑ j : Fin n, β j • g j‖ * δ) ^ r :=
  wdroWorstCaseReal_l2FeatureCost_insensitive_rpow Z_data hμ hr hδ (∑ j : Fin n, β j • g j) τ

end FunctionalLinearRegression

/-! ### 3. Nonlinear regression losses on `ℝ^n × ℝ` -/

section NonlinearRegressionLosses

/-- Univariate log-cosh regression loss `t ↦ log (cosh t)`. -/
def logCoshLoss (t : ℝ) : ℝ := Real.log (Real.cosh t)

/-- Definitional equation for `logCoshLoss`. -/
theorem logCoshLoss_def (t : ℝ) : logCoshLoss t = Real.log (Real.cosh t) := rfl

/-- Univariate Huber regression loss: `t^2 / 2` for `|t| ≤ 1` and `|t| - 1 / 2` otherwise. -/
def huberLoss (t : ℝ) : ℝ := if |t| ≤ 1 then t ^ 2 / 2 else |t| - 1 / 2

/-- Definitional equation for `huberLoss`. -/
theorem huberLoss_def (t : ℝ) :
    huberLoss t = if |t| ≤ 1 then t ^ 2 / 2 else |t| - 1 / 2 := rfl

/-- Univariate quantile (pinball) loss: `γ * t` for `0 ≤ t` and `-t` for `t < 0`. -/
def quantileLoss (γ t : ℝ) : ℝ := if 0 ≤ t then γ * t else -t

/-- Definitional equation for `quantileLoss`. -/
theorem quantileLoss_def (γ t : ℝ) :
    quantileLoss γ t = if 0 ≤ t then γ * t else -t := rfl

private lemma tendsto_one_add_div_atTop (c : ℝ) :
    Tendsto (fun t : ℝ ↦ 1 + c / t) atTop (nhds 1) := by
  simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)

private lemma logCoshLoss_sub_le (x y : ℝ) :
    logCoshLoss x - logCoshLoss y ≤ |x - y| := by
  have hx1 : Real.exp x ≤ Real.exp y * Real.exp |x - y| := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [le_abs_self (x - y)])
  have hx2 : Real.exp (-x) ≤ Real.exp (-y) * Real.exp |x - y| := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [neg_le_abs (x - y)])
  have hcosh : Real.cosh x ≤ Real.cosh y * Real.exp |x - y| := by
    rw [Real.cosh_eq, Real.cosh_eq]
    linarith
  have hlog : Real.log (Real.cosh x) ≤ Real.log (Real.cosh y * Real.exp |x - y|) :=
    Real.log_le_log (Real.cosh_pos x) hcosh
  rw [Real.log_mul (Real.cosh_pos y).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [logCoshLoss_def, logCoshLoss_def]
  linarith

/-- `logCoshLoss` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_logCoshLoss : LipschitzWith 1 logCoshLoss := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  refine abs_sub_le_iff.2 ⟨logCoshLoss_sub_le x y, ?_⟩
  simpa [abs_sub_comm] using logCoshLoss_sub_le y x

/-- `logCoshLoss` attains unit asymptotic slope `1` above any threshold `bound : ℝ`. -/
theorem isAsymptoticallyTightSlope_logCoshLoss (bound : ℝ) :
    IsAsymptoticallyTightSlope 1 bound logCoshLoss := by
  refine isAsymptoticallyTightSlope_of_tendsto_atTop bound fun t₀ ↦ ?_
  let c₁ : ℝ := t₀ - Real.log 2 - logCoshLoss t₀
  let c₂ : ℝ := t₀ - logCoshLoss t₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_add_div_atTop c₁) (tendsto_one_add_div_atTop c₂) ?_ ?_
  · filter_upwards [eventually_gt_atTop (max 1 (-t₀))] with t ht
    have ht_pos : 0 < t := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans ht
    have hlow_cosh : Real.exp (t + t₀) / 2 ≤ Real.cosh (t + t₀) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(t + t₀))]
    have hlow_log : t + t₀ - Real.log 2 ≤ logCoshLoss (t + t₀) := by
      have h := Real.log_le_log (by positivity) hlow_cosh
      rwa [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp, ← logCoshLoss_def] at h
    have hdiv : (t + c₁) / t ≤ (logCoshLoss (t + t₀) - logCoshLoss t₀) / t :=
      div_le_div_of_nonneg_right (by dsimp [c₁]; linarith) ht_pos.le
    rwa [add_div, div_self ht_pos.ne'] at hdiv
  · filter_upwards [eventually_gt_atTop (max 1 (-t₀))] with t ht
    have ht_pos : 0 < t := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans ht
    have hu0 : 0 ≤ t + t₀ := by linarith [le_max_right 1 (-t₀)]
    have hupp_cosh : Real.cosh (t + t₀) ≤ Real.exp (t + t₀) := by
      rw [Real.cosh_eq]
      have hexp : Real.exp (-(t + t₀)) ≤ Real.exp (t + t₀) :=
        Real.exp_le_exp.2 (by linarith)
      linarith
    have hupp_log : logCoshLoss (t + t₀) ≤ t + t₀ := by
      have h := Real.log_le_log (Real.cosh_pos _) hupp_cosh
      rwa [Real.log_exp, ← logCoshLoss_def] at h
    have hdiv : (logCoshLoss (t + t₀) - logCoshLoss t₀) / t ≤ (t + c₂) / t :=
      div_le_div_of_nonneg_right (by dsimp [c₂]; linarith) ht_pos.le
    rwa [add_div, div_self ht_pos.ne'] at hdiv

private lemma huberLoss_abs (t : ℝ) : huberLoss |t| = huberLoss t := by
  simp [huberLoss_def]

private lemma abs_huberLoss_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    |huberLoss b - huberLoss a| ≤ b - a := by
  rw [huberLoss_def, huberLoss_def, abs_of_nonneg ha, abs_of_nonneg hb]
  split_ifs with hb1 ha1 ha1'
  · rw [abs_le]
    constructor <;> nlinarith
  · exact absurd (hab.trans hb1) ha1
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> linarith

/-- `huberLoss` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_huberLoss : LipschitzWith 1 huberLoss := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [← huberLoss_abs x, ← huberLoss_abs y]
  have hle : |(huberLoss |x| - huberLoss |y|)| ≤ |(|x| - |y|)| := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [abs_sub_comm (huberLoss |x|), abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
      exact abs_huberLoss_sub_le_of_nonneg (abs_nonneg x) (abs_nonneg y) hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
      exact abs_huberLoss_sub_le_of_nonneg (abs_nonneg y) (abs_nonneg x) hyx
  exact hle.trans (abs_abs_sub_abs_le_abs_sub x y)

/-- `huberLoss` attains unit asymptotic slope `1` above any threshold `bound : ℝ`. -/
theorem isAsymptoticallyTightSlope_huberLoss (bound : ℝ) :
    IsAsymptoticallyTightSlope 1 bound huberLoss := by
  refine isAsymptoticallyTightSlope_of_tendsto_atTop bound fun t₀ ↦ ?_
  let c : ℝ := t₀ - 1 / 2 - huberLoss t₀
  refine (tendsto_one_add_div_atTop c).congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 - t₀))] with t ht
  have ht_pos : 0 < t := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans ht
  have hu_gt : 1 < t + t₀ := by linarith [le_max_right 1 (1 - t₀)]
  have hval : huberLoss (t + t₀) = t + t₀ - 1 / 2 := by
    rw [huberLoss_def, abs_of_pos (zero_lt_one.trans hu_gt), ite_eq_right (not_le.2 hu_gt)]
  rw [hval]
  dsimp [c]
  field_simp [ht_pos.ne']
  ring

/-- `quantileLoss γ` is globally `1`-Lipschitz on `ℝ` for every `γ ∈ (0, 1)`. -/
theorem lipschitzWith_quantileLoss {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzWith 1 (quantileLoss γ) := by
  rcases hγ with ⟨hγ0, hγ1⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, quantileLoss_def]
  split_ifs with hx hy hy'
  · rw [← mul_sub, abs_mul, abs_of_pos hγ0]
    nlinarith [abs_nonneg (x - y)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_le]
    constructor <;> nlinarith
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0), abs_le]
    constructor <;> nlinarith
  · rw [show -x - -y = -(x - y) by ring, abs_neg]

/-- `quantileLoss γ` attains unit asymptotic slope `1` (as `t → -∞`) above any threshold
`bound : ℝ`. -/
theorem isAsymptoticallyTightSlope_quantileLoss (γ bound : ℝ) :
    IsAsymptoticallyTightSlope 1 bound (quantileLoss γ) := by
  refine isAsymptoticallyTightSlope_of_tendsto_neg_atTop bound fun t₀ ↦ ?_
  let c : ℝ := -t₀ - quantileLoss γ t₀
  refine (tendsto_one_add_div_atTop c).congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 t₀)] with s hs
  have hs_pos : 0 < s := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hs
  have hneg : -s + t₀ < 0 := by linarith [le_max_right 1 t₀]
  have hval : quantileLoss γ (-s + t₀) = s - t₀ := by
    rw [quantileLoss_def, ite_eq_right (not_le.2 hneg)]
    ring
  rw [hval]
  dsimp [c]
  field_simp [hs_pos.ne']
  ring

/-! #### 3(i). Nonlinear regression equivalences under `jointNormCost e1` -/

section JointNormNonlinearEquiv

variable {n N : ℕ} {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
  (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
  (hμ : MeasureTheory.IsWeightVec μ)
include hμ

/-- Exact `r = 1` WDRO regularization equivalence for `logCoshLoss` under `jointNormCost e1`. -/
theorem wdroWorstCaseReal_jointNormCost_logCoshLoss {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (jointNormCost e1) 1 P_N δ
      (fun z ↦ logCoshLoss (z.2 - dotProduct β z.1)) =
      ∫ z, logCoshLoss (z.2 - dotProduct β z.1) ∂P_N +
        dualNorm e1 (Fin.snoc (-β) 1) * δ := by
  simpa using (isRegCostModel_jointNormCost e1 β).comp_one Z_data hμ
    (measurable_linRegResidual β) hδ lipschitzWith_logCoshLoss
    isAsymptoticallyTightSlope_logCoshLoss

/-- Exact `r = 1` WDRO regularization equivalence for `huberLoss` under `jointNormCost e1`. -/
theorem wdroWorstCaseReal_jointNormCost_huberLoss {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (jointNormCost e1) 1 P_N δ
      (fun z ↦ huberLoss (z.2 - dotProduct β z.1)) =
      ∫ z, huberLoss (z.2 - dotProduct β z.1) ∂P_N +
        dualNorm e1 (Fin.snoc (-β) 1) * δ := by
  simpa using (isRegCostModel_jointNormCost e1 β).comp_one Z_data hμ
    (measurable_linRegResidual β) hδ lipschitzWith_huberLoss
    isAsymptoticallyTightSlope_huberLoss

/-- Exact `r = 1` WDRO regularization equivalence for `quantileLoss γ` (`γ ∈ (0, 1)`) under
`jointNormCost e1`. -/
theorem wdroWorstCaseReal_jointNormCost_quantileLoss {δ : ℝ} (hδ : 0 < δ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (jointNormCost e1) 1 P_N δ
      (fun z ↦ quantileLoss γ (z.2 - dotProduct β z.1)) =
      ∫ z, quantileLoss γ (z.2 - dotProduct β z.1) ∂P_N +
        dualNorm e1 (Fin.snoc (-β) 1) * δ := by
  simpa using (isRegCostModel_jointNormCost e1 β).comp_one Z_data hμ
    (measurable_linRegResidual β) hδ (lipschitzWith_quantileLoss hγ)
    (isAsymptoticallyTightSlope_quantileLoss γ)

end JointNormNonlinearEquiv

/-! #### 3(ii). Nonlinear regression equivalences under `featureOnlyCost e` -/

section FeatureOnlyNonlinearEquiv

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (Z_data : Fin N → (Fin n → ℝ) × ℝ) {μ : Fin N → ℝ}
  (hμ : MeasureTheory.IsWeightVec μ)
include hμ

/-- Exact `r = 1` WDRO regularization equivalence for `logCoshLoss` under `featureOnlyCost e`
(unconditional for all `n : ℕ`). -/
theorem wdroWorstCaseReal_featureOnlyCost_logCoshLoss {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) 1 P_N δ
      (fun z ↦ logCoshLoss (z.2 - dotProduct β z.1)) =
      ∫ z, logCoshLoss (z.2 - dotProduct β z.1) ∂P_N + dualNorm e β * δ := by
  simpa using (isRegCostModel_featureOnlyCost e β).comp_one Z_data hμ
    (measurable_linRegResidual β) hδ lipschitzWith_logCoshLoss
    isAsymptoticallyTightSlope_logCoshLoss

/-- Exact `r = 1` WDRO regularization equivalence for `huberLoss` under `featureOnlyCost e`
(unconditional for all `n : ℕ`). -/
theorem wdroWorstCaseReal_featureOnlyCost_huberLoss {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) 1 P_N δ
      (fun z ↦ huberLoss (z.2 - dotProduct β z.1)) =
      ∫ z, huberLoss (z.2 - dotProduct β z.1) ∂P_N + dualNorm e β * δ := by
  simpa using (isRegCostModel_featureOnlyCost e β).comp_one Z_data hμ
    (measurable_linRegResidual β) hδ lipschitzWith_huberLoss
    isAsymptoticallyTightSlope_huberLoss

/-- Exact `r = 1` WDRO regularization equivalence for `quantileLoss γ` (`γ ∈ (0, 1)`) under
`featureOnlyCost e` (unconditional for all `n : ℕ`). -/
theorem wdroWorstCaseReal_featureOnlyCost_quantileLoss {δ : ℝ} (hδ : 0 < δ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) 1 P_N δ
      (fun z ↦ quantileLoss γ (z.2 - dotProduct β z.1)) =
      ∫ z, quantileLoss γ (z.2 - dotProduct β z.1) ∂P_N + dualNorm e β * δ := by
  simpa using (isRegCostModel_featureOnlyCost e β).comp_one Z_data hμ
    (measurable_linRegResidual β) hδ (lipschitzWith_quantileLoss hγ)
    (isAsymptoticallyTightSlope_quantileLoss γ)

end FeatureOnlyNonlinearEquiv

end NonlinearRegressionLosses

/-! ### 4. Ridge linear ordinary regression on `ℝ^n × ℝ` -/

section RidgeRegression

/-- Squared Euclidean `L²` norm of `β : Fin n → ℝ` equals the coordinate sum of squares
`∑ i, (β i) ^ 2`. -/
theorem toLp_two_norm_sq {n : ℕ} (β : Fin n → ℝ) :
    ‖WithLp.toLp 2 β‖ ^ 2 = ∑ i : Fin n, (β i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖β i‖ ^ 2 = (β i) ^ 2; rw [Real.norm_eq_abs, sq_abs]

/-- Joint Euclidean norm `‖[x; y]‖₂` on `(Fin n → ℝ) × ℝ`. -/
def ridgeJointNorm {n : ℕ} (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ)‖

/-- Definitional equation for `ridgeJointNorm`. -/
theorem ridgeJointNorm_def {n : ℕ} (z : (Fin n → ℝ) × ℝ) :
    ridgeJointNorm z = ‖WithLp.toLp 2 (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ)‖ := rfl

/-- Non-translation-invariant quadratic ridge cost `d(z', z) = ‖z' - z‖₂ ‖z' + z‖₂` on
`(Fin n → ℝ) × ℝ`. -/
def ridgeQuadCost {n : ℕ} (z' z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ridgeJointNorm (z' - z) * ridgeJointNorm (z' + z))

/-- Definitional equation for `ridgeQuadCost`. -/
theorem ridgeQuadCost_def {n : ℕ} (z' z : (Fin n → ℝ) × ℝ) :
    ridgeQuadCost z' z =
      ENNReal.ofReal (ridgeJointNorm (z' - z) * ridgeJointNorm (z' + z)) := rfl

private def ridgeEuclideanEquiv (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (prodCoordEquiv n).trans (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm

private lemma ridgeEuclideanEquiv_apply {n : ℕ} (z : (Fin n → ℝ) × ℝ) :
    ridgeEuclideanEquiv n z = WithLp.toLp 2 (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ) := rfl

private lemma ridgeJointNorm_eq_norm {n : ℕ} (z : (Fin n → ℝ) × ℝ) :
    ridgeJointNorm z = ‖ridgeEuclideanEquiv n z‖ := rfl

/-- `ridgeJointNorm` is nonnegative. -/
theorem ridgeJointNorm_nonneg {n : ℕ} (z : (Fin n → ℝ) × ℝ) : 0 ≤ ridgeJointNorm z :=
  norm_nonneg _

/-- `ridgeJointNorm` vanishes if and only if `z = 0`. -/
@[simp, grind =]
theorem ridgeJointNorm_eq_zero_iff {n : ℕ} (z : (Fin n → ℝ) × ℝ) :
    ridgeJointNorm z = 0 ↔ z = 0 := by
  rw [ridgeJointNorm_eq_norm, norm_eq_zero]
  exact ⟨fun h ↦ (ridgeEuclideanEquiv n).injective (h.trans (map_zero _).symm),
    fun h ↦ by simp [h]⟩

/-- `ridgeJointNorm` is continuous on `(Fin n → ℝ) × ℝ`. -/
theorem continuous_ridgeJointNorm {n : ℕ} :
    Continuous (@ridgeJointNorm n) :=
  continuous_norm.comp (ridgeEuclideanEquiv n).toLinearMap.continuous_of_finiteDimensional

/-- `ridgeQuadCost` is a cost function on `(Fin n → ℝ) × ℝ`. -/
theorem isCostFunction_ridgeQuadCost {n : ℕ} :
    IsCostFunction (@ridgeQuadCost n) := by
  have hcont : Continuous fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      ridgeJointNorm (p.1 - p.2) * ridgeJointNorm (p.1 + p.2) :=
    (continuous_ridgeJointNorm.comp (continuous_fst.sub continuous_snd)).mul
      (continuous_ridgeJointNorm.comp (continuous_fst.add continuous_snd))
  refine isCostFunction_iff.2 ⟨ENNReal.continuous_ofReal.measurable.comp hcont.measurable, ?_⟩
  intro z
  rw [ridgeQuadCost_def, sub_self, (ridgeJointNorm_eq_zero_iff 0).2 rfl, zero_mul,
    ENNReal.ofReal_zero]

/-- `ridgeQuadCost` vanishes at antipodal pairs `(-z, z)`. -/
@[simp, grind =]
theorem ridgeQuadCost_neg_self {n : ℕ} (z : (Fin n → ℝ) × ℝ) :
    ridgeQuadCost (-z) z = 0 := by
  rw [ridgeQuadCost_def, neg_add_cancel, (ridgeJointNorm_eq_zero_iff 0).2 rfl, mul_zero,
    ENNReal.ofReal_zero]

/-- Failure of positive definiteness at any nonzero point `z ≠ 0`: `-z ≠ z` yet
`ridgeQuadCost (-z) z = 0`. -/
theorem neg_ne_and_ridgeQuadCost_eq_zero {n : ℕ} {z : (Fin n → ℝ) × ℝ} (hz : z ≠ 0) :
    -z ≠ z ∧ ridgeQuadCost (-z) z = 0 := by
  refine ⟨fun h ↦ hz ?_, ridgeQuadCost_neg_self z⟩
  calc
    z = (1 / 2 : ℝ) • (z + z) := by rw [← two_smul ℝ z, smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • (-z + z) := by nth_rw 1 [← h]
    _ = 0 := by simp

/-- `ridgeQuadCost` is never positive definite on `(Fin n → ℝ) × ℝ` (for any `n : ℕ`, including
`n = 0`). -/
theorem exists_ne_and_ridgeQuadCost_eq_zero (n : ℕ) :
    ∃ z' z : (Fin n → ℝ) × ℝ, z' ≠ z ∧ ridgeQuadCost z' z = 0 := by
  have hz : ((0 : Fin n → ℝ), (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h2 := congrArg Prod.snd h; norm_num at h2
  exact ⟨-(0, 1), (0, 1), neg_ne_and_ridgeQuadCost_eq_zero hz⟩

/-- Non-convexity of `z' ↦ (ridgeQuadCost z' z).toReal` on `Set.univ` whenever `z ≠ 0`: the cost
vanishes at both `z` and `-z`, whereas at their midpoint `0` it equals `ridgeJointNorm z ^ 2 > 0`.
-/
theorem not_convexOn_ridgeQuadCost {n : ℕ} {z : (Fin n → ℝ) × ℝ} (hz : z ≠ 0) :
    ¬ ConvexOn ℝ Set.univ (fun z' : (Fin n → ℝ) × ℝ ↦ (ridgeQuadCost z' z).toReal) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ z) (Set.mem_univ (-z))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hmid
  have hcomb : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) = 0 := by
    rw [smul_neg, ← sub_eq_add_neg, sub_self]
  rw [hcomb, isCostFunction_ridgeQuadCost.self_eq_zero z, ridgeQuadCost_neg_self z,
    ENNReal.toReal_zero, smul_eq_mul, mul_zero, add_zero] at hmid
  have hpos_norm : 0 < ridgeJointNorm z :=
    lt_of_le_of_ne (ridgeJointNorm_nonneg z)
      (Ne.symm ((ridgeJointNorm_eq_zero_iff z).not.2 hz))
  have hneg_norm : ridgeJointNorm (-z) = ridgeJointNorm z := by
    rw [ridgeJointNorm_eq_norm, ridgeJointNorm_eq_norm, map_neg, norm_neg]
  have hzero_val : (ridgeQuadCost 0 z).toReal = ridgeJointNorm z * ridgeJointNorm z := by
    rw [ridgeQuadCost_def, zero_sub, zero_add, hneg_norm,
      ENNReal.toReal_ofReal (mul_nonneg hpos_norm.le hpos_norm.le)]
  rw [hzero_val] at hmid; nlinarith

private lemma ridge_inner_eq {n : ℕ} (β : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin (n + 1))) _
      (WithLp.toLp 2 (Fin.snoc β 1 : Fin (n + 1) → ℝ)) (ridgeEuclideanEquiv n z) =
      z.2 + dotProduct β z.1 := by
  rw [ridgeEuclideanEquiv_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dotProduct_snoc_snoc, one_mul, add_comm]

private lemma ridge_aug_norm_sq {n : ℕ} (β : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc β 1 : Fin (n + 1) → ℝ)‖ ^ 2 = ‖WithLp.toLp 2 β‖ ^ 2 + 1 := by
  rw [toLp_two_norm_sq, toLp_two_norm_sq, Fin.sum_univ_castSucc]; simp

private lemma ridge_sq_sub_eq {n : ℕ} (β : Fin n → ℝ) (z' z : (Fin n → ℝ) × ℝ) :
    (z'.2 + dotProduct β z'.1) ^ 2 - (z.2 + dotProduct β z.1) ^ 2 =
      (@inner ℝ (EuclideanSpace ℝ (Fin (n + 1))) _
        (WithLp.toLp 2 (Fin.snoc β 1 : Fin (n + 1) → ℝ)) (ridgeEuclideanEquiv n (z' - z))) *
      (@inner ℝ (EuclideanSpace ℝ (Fin (n + 1))) _
        (WithLp.toLp 2 (Fin.snoc β 1 : Fin (n + 1) → ℝ)) (ridgeEuclideanEquiv n (z' + z))) := by
  rw [map_sub (ridgeEuclideanEquiv n) z' z, map_add (ridgeEuclideanEquiv n) z' z, inner_sub_right,
    inner_add_right, ridge_inner_eq β z', ridge_inner_eq β z]
  ring

/-- Weak `(‖β‖₂² + 1, ridgeQuadCost)`-Lipschitzness on `Set.univ` of the squared linear loss
`z ↦ (z.2 + dotProduct β z.1) ^ 2`. -/
theorem isWeakLipschitzAt_ridgeQuadCost {n : ℕ} (β : Fin n → ℝ) :
    IsWeakLipschitzAt ridgeQuadCost Set.univ (‖WithLp.toLp 2 β‖ ^ 2 + 1)
      (fun z : (Fin n → ℝ) × ℝ ↦ (z.2 + dotProduct β z.1) ^ 2) := by
  let u : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.snoc β 1 : Fin (n + 1) → ℝ)
  refine isWeakLipschitzAt_iff.2 ⟨by positivity, fun z _ z' ↦ ?_⟩
  have hcs1 : |@inner ℝ _ _ u (ridgeEuclideanEquiv n (z' - z))| ≤
      ‖u‖ * ridgeJointNorm (z' - z) := by
    rw [ridgeJointNorm_eq_norm]; exact abs_real_inner_le_norm u _
  have hcs2 : |@inner ℝ _ _ u (ridgeEuclideanEquiv n (z' + z))| ≤
      ‖u‖ * ridgeJointNorm (z' + z) := by
    rw [ridgeJointNorm_eq_norm]; exact abs_real_inner_le_norm u _
  have hle : |(z'.2 + dotProduct β z'.1) ^ 2 - (z.2 + dotProduct β z.1) ^ 2| ≤
      (‖WithLp.toLp 2 β‖ ^ 2 + 1) * (ridgeJointNorm (z' - z) * ridgeJointNorm (z' + z)) := by
    rw [ridge_sq_sub_eq β z' z, abs_mul, ← ridge_aug_norm_sq β]
    calc
      |@inner ℝ _ _ u (ridgeEuclideanEquiv n (z' - z))| *
          |@inner ℝ _ _ u (ridgeEuclideanEquiv n (z' + z))|
        ≤ (‖u‖ * ridgeJointNorm (z' - z)) * (‖u‖ * ridgeJointNorm (z' + z)) :=
          mul_le_mul hcs1 hcs2 (abs_nonneg _) (mul_nonneg (norm_nonneg u) (ridgeJointNorm_nonneg _))
      _ = ‖u‖ ^ 2 * (ridgeJointNorm (z' - z) * ridgeJointNorm (z' + z)) := by ring
  rw [ridgeQuadCost_def, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Approximate slope attainment on `Set.univ` for the squared linear loss
`z ↦ (z.2 + dotProduct β z.1) ^ 2` with respect to `ridgeQuadCost` at any radius `0 < δ`. -/
theorem isApproxTightAtRadius_ridgeQuadCost {n : ℕ} (β : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsApproxTightAtRadius ridgeQuadCost Set.univ (‖WithLp.toLp 2 β‖ ^ 2 + 1) δ
      (fun z : (Fin n → ℝ) × ℝ ↦ (z.2 + dotProduct β z.1) ^ 2) := by
  let L : ℝ := ‖WithLp.toLp 2 β‖ ^ 2 + 1
  let u : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.snoc β 1 : Fin (n + 1) → ℝ)
  have hu_sq : ‖u‖ ^ 2 = L := ridge_aug_norm_sq β
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle
    have h0 : ‖u‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg u)
    nlinarith [hu_sq]
  let Δ_E : EuclideanSpace ℝ (Fin (n + 1)) := ‖u‖⁻¹ • u
  have hΔ_norm : ‖Δ_E‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have huΔ : @inner ℝ _ _ u Δ_E = ‖u‖ := by
    change @inner ℝ _ _ u (‖u‖⁻¹ • u) = ‖u‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hu_pos.ne', one_mul]
  let Δ : (Fin n → ℝ) × ℝ := (ridgeEuclideanEquiv n).symm Δ_E
  have hΔ_emb : ridgeEuclideanEquiv n Δ = Δ_E := (ridgeEuclideanEquiv n).apply_symm_apply Δ_E
  refine isApproxTightAtRadius_iff.2 fun ε hε z _ ↦ ?_
  let vz : EuclideanSpace ℝ (Fin (n + 1)) := ridgeEuclideanEquiv n z
  have huvz : @inner ℝ _ _ u vz = ‖u‖ * @inner ℝ _ _ Δ_E vz := by
    change @inner ℝ _ _ u vz = ‖u‖ * @inner ℝ _ _ (‖u‖⁻¹ • u) vz
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
  let k : ℝ := max δ (max (2 * ‖vz‖ + 1) (4 * L * ‖vz‖ / ε + 1))
  have hk_δ : δ ≤ k := le_max_left _ _
  have hk_vz : 2 * ‖vz‖ + 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk_ε : 4 * L * ‖vz‖ / ε + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hk_pos : 0 < k := hδ.trans_le hk_δ
  let z' : (Fin n → ℝ) × ℝ := z + k • Δ
  have hsub_emb : ridgeEuclideanEquiv n (z' - z) = k • Δ_E := by
    rw [show z' - z = k • Δ by simp [z'], map_smul, hΔ_emb]
  have hsub_norm : ridgeJointNorm (z' - z) = k := by
    rw [ridgeJointNorm_eq_norm, hsub_emb, norm_smul k Δ_E, hΔ_norm, mul_one,
      Real.norm_of_nonneg hk_pos.le]
  have hadd_emb : ridgeEuclideanEquiv n (z' + z) = (2 : ℝ) • vz + k • Δ_E := by
    have h1 : z' + z = (z + z) + k • Δ := by dsimp [z']; abel
    rw [h1, map_add, map_add, map_smul, hΔ_emb, ← two_smul ℝ vz]
  have hadd_ge : 1 ≤ ridgeJointNorm (z' + z) := by
    rw [ridgeJointNorm_eq_norm, hadd_emb]
    have htri := norm_sub_le ((2 : ℝ) • vz + k • Δ_E) ((2 : ℝ) • vz)
    rw [add_sub_cancel_left, norm_smul k Δ_E, norm_smul (2 : ℝ) vz, hΔ_norm, mul_one,
      Real.norm_of_nonneg hk_pos.le, Real.norm_of_nonneg zero_le_two] at htri
    linarith
  have hadd_le : ridgeJointNorm (z' + z) ≤ k + 2 * ‖vz‖ := by
    rw [ridgeJointNorm_eq_norm, hadd_emb]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (2 : ℝ) vz, norm_smul k Δ_E, hΔ_norm, mul_one, Real.norm_of_nonneg hk_pos.le,
      Real.norm_of_nonneg zero_le_two]
    linarith
  have hd_real_ge : δ ≤ k * ridgeJointNorm (z' + z) :=
    hk_δ.trans (le_mul_of_one_le_right hk_pos.le hadd_ge)
  have hd_eq : ridgeQuadCost z' z = ENNReal.ofReal (k * ridgeJointNorm (z' + z)) := by
    rw [ridgeQuadCost_def, hsub_norm]
  refine ⟨z', hd_eq ▸ ENNReal.ofReal_le_ofReal hd_real_ge, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [hd_eq, ENNReal.toReal_ofReal (mul_nonneg hk_pos.le (ridgeJointNorm_nonneg _))]
  have hpsi_diff : (z'.2 + dotProduct β z'.1) ^ 2 - (z.2 + dotProduct β z.1) ^ 2 =
      k * (L * (k + 2 * @inner ℝ _ _ Δ_E vz)) := by
    rw [ridge_sq_sub_eq β z' z]
    change (@inner ℝ _ _ u (ridgeEuclideanEquiv n (z' - z))) *
      (@inner ℝ _ _ u (ridgeEuclideanEquiv n (z' + z))) = _
    rw [hsub_emb, hadd_emb, real_inner_smul_right u Δ_E k, inner_add_right,
      real_inner_smul_right u vz 2, real_inner_smul_right u Δ_E k, huΔ, huvz]
    calc
      (k * ‖u‖) * (2 * (‖u‖ * @inner ℝ _ _ Δ_E vz) + k * ‖u‖)
        = k * ((‖u‖ ^ 2) * (k + 2 * @inner ℝ _ _ Δ_E vz)) := by ring
      _ = k * (L * (k + 2 * @inner ℝ _ _ Δ_E vz)) := by rw [hu_sq]
  have hinner_ge : -‖vz‖ ≤ @inner ℝ _ _ Δ_E vz := by
    have hcs := abs_real_inner_le_norm Δ_E vz
    rw [hΔ_norm, one_mul] at hcs
    exact neg_le_of_abs_le hcs
  have hεk : 4 * L * ‖vz‖ ≤ ε * k := by
    have hmul := mul_le_mul_of_nonneg_left hk_ε hε.1.le
    rw [mul_add, mul_div_cancel₀ _ hε.1.ne', mul_one] at hmul
    linarith [hε.1]
  have hlin : (L - ε) * (k + 2 * ‖vz‖) ≤ L * (k + 2 * @inner ℝ _ _ Δ_E vz) := by
    nlinarith [hε.1, hε.2, norm_nonneg vz, hL_pos]
  rw [hpsi_diff]
  calc
    (L - ε) * (k * ridgeJointNorm (z' + z))
      ≤ (L - ε) * (k * (k + 2 * ‖vz‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [hε.2])
        exact mul_le_mul_of_nonneg_left hadd_le hk_pos.le
    _ = k * ((L - ε) * (k + 2 * ‖vz‖)) := by ring
    _ ≤ k * (L * (k + 2 * @inner ℝ _ _ Δ_E vz)) := mul_le_mul_of_nonneg_left hlin hk_pos.le

/-- **Exact WDRO Tikhonov regularization equivalence for ridge ordinary linear regression (`ℝ`
form)**: under `ridgeQuadCost`, the `1`-Wasserstein worst-case expected squared loss equals
`∫ z, (z.2 + dotProduct β z.1) ^ 2 ∂P_N + ‖WithLp.toLp 2 β‖ ^ 2 * δ + δ`. -/
theorem wdroWorstCaseReal_ridgeQuadCost {n N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × ℝ)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal ridgeQuadCost 1 P_N δ (fun z ↦ (z.2 + dotProduct β z.1) ^ 2) =
      ∫ z, (z.2 + dotProduct β z.1) ^ 2 ∂P_N + ‖WithLp.toLp 2 β‖ ^ 2 * δ + δ := by
  dsimp only
  let ψ : (Fin n → ℝ) × ℝ → ℝ := fun z ↦ (z.2 + dotProduct β z.1) ^ 2
  have hψ_cont : Continuous ψ := by
    have hlin : Continuous fun z : (Fin n → ℝ) × ℝ ↦ z.2 - dotProduct (-β) z.1 :=
      continuous_linRegResidual (-β)
    refine (hlin.congr fun z ↦ ?_).pow 2
    simp [neg_dotProduct, sub_neg_eq_add]
  have hL_pos : 0 < ‖WithLp.toLp 2 β‖ ^ 2 + 1 := by positivity
  have hR := wdroWorstCaseReal_one_eq Z_data hμ isCostFunction_ridgeQuadCost hL_pos hδ
    hψ_cont.measurable
    ((isWeakLipschitzAt_ridgeQuadCost β).mono_set (Set.subset_univ _))
    ((isApproxTightAtRadius_ridgeQuadCost β hδ).mono_set (Set.subset_univ _))
  dsimp only [ψ] at hR
  linarith

/-- **Exact WDRO Tikhonov regularization equivalence for ridge ordinary linear regression (`EReal`
form)**. -/
theorem wdroWorstCase_ridgeQuadCost {n N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × ℝ)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase ridgeQuadCost 1 P_N δ (fun z ↦ (z.2 + dotProduct β z.1) ^ 2) =
      ((∫ z, (z.2 + dotProduct β z.1) ^ 2 ∂P_N +
        ‖WithLp.toLp 2 β‖ ^ 2 * δ + δ : ℝ) : EReal) := by
  dsimp only
  let ψ : (Fin n → ℝ) × ℝ → ℝ := fun z ↦ (z.2 + dotProduct β z.1) ^ 2
  have hψ_cont : Continuous ψ := by
    have hlin : Continuous fun z : (Fin n → ℝ) × ℝ ↦ z.2 - dotProduct (-β) z.1 :=
      continuous_linRegResidual (-β)
    refine (hlin.congr fun z ↦ ?_).pow 2
    simp [neg_dotProduct, sub_neg_eq_add]
  have hL_pos : 0 < ‖WithLp.toLp 2 β‖ ^ 2 + 1 := by positivity
  have hE := (wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one Z_data hμ
    isCostFunction_ridgeQuadCost hL_pos hδ hψ_cont.measurable
    ((isWeakLipschitzAt_ridgeQuadCost β).mono_set (Set.subset_univ _))
    ((isApproxTightAtRadius_ridgeQuadCost β hδ).mono_set (Set.subset_univ _))).2
  dsimp only [ψ] at hE
  rw [hE, EReal.coe_eq_coe_iff]
  ring

/-- Coordinate-sum reformulation of `wdroWorstCaseReal_ridgeQuadCost` using `∑ i, (β i) ^ 2`. -/
theorem wdroWorstCaseReal_ridgeQuadCost_sum {n N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × ℝ)
    {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal ridgeQuadCost 1 P_N δ (fun z ↦ (z.2 + dotProduct β z.1) ^ 2) =
      ∫ z, (z.2 + dotProduct β z.1) ^ 2 ∂P_N + (∑ i : Fin n, (β i) ^ 2) * δ + δ := by
  dsimp only
  rw [wdroWorstCaseReal_ridgeQuadCost Z_data hμ hδ β, toLp_two_norm_sq]

end RidgeRegression

end Papers.arxiv_2402_03942
