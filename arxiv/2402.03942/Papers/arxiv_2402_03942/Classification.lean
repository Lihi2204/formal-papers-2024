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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_03942.LossClasses

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Binary Classification Regularization Equivalences: SVM, Hinge, and Nonlinear Losses

This module formalizes the finite-dimensional Wasserstein distributionally robust optimization
(WDRO) regularization equivalences for higher-order support vector machine (SVM), higher-order
hinge, and nonlinear binary classification loss functions from *Wasserstein distributionally robust
optimization and its tractable regularization formulations* by Hong T. M. Chu, Meixia Lin, and
Kim-Chuan Toh (`arXiv:2402.03942`), under standard Lean axioms.

1. **Linear score functional and coordinate dual norm**: `linClassFeature β` (`x ↦ dotProduct β x`)
   and exact dual-norm identification `extDualNorm_coordExtendedNorm_linClassFeature` for all `n`.
2. **Higher-order SVM and hinge classification on `(Fin n → ℝ) × BinaryLabel`**: exact `ℝ` and
   `EReal` equivalences under `binaryFeatureCost e` across all `n : ℕ`, `1 ≤ r`, `0 < δ`, and `β`
   for `|1 - (z.2 : ℝ) * dotProduct β z.1| ^ r` and `max 0 (1 - (z.2 : ℝ) * dotProduct β z.1) ^ r`.
3. **Real-ambient companion and non-binary counterexample on `(Fin n → ℝ) × ℝ`**: exact equivalences
   under `featureOnlyCost e` when `(Z_data i).2 ∈ binaryLabelSet`, and counterexamples on
   `(Fin 1 → ℝ) × ℝ` with `P_N = δ_{(0, 0)}` when empirical labels lie outside `binaryLabelSet`.
4. **Nonlinear binary classification losses (`r = 1`)**: `logExpLoss`, `smoothHingeLoss`, and
   `truncatedPinballLoss` (`not_convexOn_truncatedPinballLoss`, `LipschitzWith 1`,
   `IsAsymptoticallyTightSlope 1 bound`), together with exact `r = 1` WDRO equivalences across all
   `n : ℕ`.

## Main declarations

- Score & dual norm: `linClassFeature`, `linClassFeature_def`, `linClassFeature_apply`,
  `extDualNorm_coordExtendedNorm_linClassFeature`.
- Higher-order SVM & hinge: `wdroWorstCaseReal_svm_binaryFeatureCost`,
  `wdroWorstCase_svm_binaryFeatureCost`, `wdroWorstCaseReal_hinge_binaryFeatureCost`,
  `wdroWorstCase_hinge_binaryFeatureCost`.
- Real-ambient & counterexamples: `wdroWorstCaseReal_svm_featureOnlyCost_of_binaryLabels`,
  `wdroWorstCase_svm_featureOnlyCost_of_binaryLabels`,
  `wdroWorstCaseReal_hinge_featureOnlyCost_of_binaryLabels`,
  `wdroWorstCase_hinge_featureOnlyCost_of_binaryLabels`,
  `wdroWorstCaseReal_svm_featureOnlyCost_nonbinary_counterexample`,
  `wdroWorstCaseReal_hinge_featureOnlyCost_nonbinary_counterexample`.
- Nonlinear losses & equivalences: `logExpLoss`, `smoothHingeLoss`, `truncatedPinballLoss`,
  `not_convexOn_truncatedPinballLoss`, `lipschitzWith_logExpLoss`, `lipschitzWith_smoothHingeLoss`,
  `lipschitzWith_truncatedPinballLoss`, `isAsymptoticallyTightSlope_logExpLoss`,
  `isAsymptoticallyTightSlope_smoothHingeLoss`, `isAsymptoticallyTightSlope_truncatedPinballLoss`,
  `not_lipschitzWith_appendixB8_truncatedPinball`,
  `wdroWorstCaseReal_logExpLoss_binaryFeatureCost`, `wdroWorstCase_logExpLoss_binaryFeatureCost`,
  `wdroWorstCaseReal_smoothHingeLoss_binaryFeatureCost`,
  `wdroWorstCase_smoothHingeLoss_binaryFeatureCost`,
  `wdroWorstCaseReal_truncatedPinballLoss_binaryFeatureCost`,
  `wdroWorstCase_truncatedPinballLoss_binaryFeatureCost`.

## Source correspondence

- Section 2 (line 299) & Table 2 (lines 399–430): `not_convexOn_truncatedPinballLoss` and
  classification summary.
- Section 4.4, Example 4.5 (`\label{eg:hinge-class}`, lines 1235–1248) & Appendix B.7
  (`\label{sec: proof_ex43}`, lines 2047–2059): Sections 1–3 below.
- Section 4.4, Example 4.6 (`\label{exam:nonlin-class}`, lines 1268–1290) & Appendix B.8
  (`\label{sec: proof_ex45}`, lines 2060–2109): Section 4 below.

## Formalization Notes

- **Empirical label domain in Example 4.5 (`arXiv:2402.03942`, Section 4.4 Example 4.5,
  line 1238)**: Example 4.5 defines `d((x', y'), (x, y)) = ‖x' - x‖_{ℝ^n} + δ_{0}(y' - y)` on
  `ℝ^n × {-1, 1}` in its first sentence (matching Table 2 line 404, Corollary 4.3, and Example 4.6
  line 1271), while the second sentence writes "any empirical distribution `P_N` on `ℝ^n × ℝ`". The
  equivalences hold unconditionally on `(Fin n → ℝ) × BinaryLabel` (`binaryFeatureCost e`) and on
  `(Fin n → ℝ) × ℝ` (`featureOnlyCost e`) whenever all empirical labels lie in `{-1, 1}`. If `P_N`
  places mass outside `{-1, 1}` — e.g. `n = 1`, `r = 1`, `δ = 1`, `β = ![1]`, and `P_N = δ_{(0, 0)}`
  — any finite-cost perturbation keeps `y = 0`, giving worst-case loss `1` while
  `∫ ℓ dP_N + ‖β‖_* δ = 2` (`wdroWorstCaseReal_svm_featureOnlyCost_nonbinary_counterexample`,
  `wdroWorstCaseReal_hinge_featureOnlyCost_nonbinary_counterexample`).
- **Transposed branch inequalities in Appendix B.8(c) (`arXiv:2402.03942`, lines 2095–2101)**:
  Example 4.6(c) (lines 1283–1287, matching Table 2 lines 426–430) defines `truncatedPinballLoss`
  with branches `t ≤ 1`, `1 < t < τ₂ + 1`, and `t ≥ τ₂ + 1`, which is continuous and globally
  `1`-Lipschitz for all `τ₁ ∈ [0, 1]` and `τ₂ ≥ 0` (`lipschitzWith_truncatedPinballLoss`).
  Appendix B.8(c) displays transposed branch conditions (`t ≥ 1` and `-τ₂ < t < 0`) and states that
  this displayed function is globally `1`-Lipschitz on `ℝ`; for `τ₁ = 1 ∈ [0, 1]` and `τ₂ = 1 ≥ 0`,
  that literal formula has a jump discontinuity at `t = 1` and is not `1`-Lipschitz on `ℝ`
  (`not_lipschitzWith_appendixB8_truncatedPinball`). This module formalizes the Example 4.6(c)
  definition `truncatedPinballLoss`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_03942

/-! ### 1. Linear classification score functional and coordinate dual norm -/

section LinearScoreAndDualNorm

/-- Linear classification score functional `x ↦ dotProduct β x` on `Fin n → ℝ`. -/
def linClassFeature {n : ℕ} (β : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dotProduct β x
  map_add' x y := dotProduct_add β x y
  map_smul' c x := by simp [dotProduct_smul, smul_eq_mul]

/-- Definitional equation for `linClassFeature`. -/
theorem linClassFeature_def {n : ℕ} (β : Fin n → ℝ) :
    linClassFeature β =
      { toFun := fun x ↦ dotProduct β x
        map_add' := fun x y ↦ dotProduct_add β x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] } := rfl

/-- Applying `linClassFeature β` computes `dotProduct β x`. -/
@[simp, grind =]
theorem linClassFeature_apply {n : ℕ} (β x : Fin n → ℝ) :
    linClassFeature β x = dotProduct β x := rfl

/-- The linear score functional at `β = 0` is the zero linear map. -/
@[simp, grind =]
theorem linClassFeature_zero (n : ℕ) : linClassFeature (0 : Fin n → ℝ) = 0 := by ext x; simp

/-- `linClassFeature β` is measurable for every `β : Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_linClassFeature {n : ℕ} (β : Fin n → ℝ) : Measurable (linClassFeature β) :=
  (linClassFeature β).continuous_of_finiteDimensional.measurable

private lemma ker_coordExtendedNorm_linClassFeature {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    ∀ x : Fin n → ℝ, coordExtendedNorm e x = 0 → linClassFeature β x = 0 := fun x hx ↦ by
  rw [(coordExtendedNorm_eq_zero_iff e x).1 hx, map_zero]

private lemma bddAbove_coordExtendedNorm_linClassFeature {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    BddAbove ((fun x : Fin n → ℝ ↦ |linClassFeature β x|) ''
      {x : Fin n → ℝ | coordExtendedNorm e x = 1}) := by
  refine ⟨dualNorm e β, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq, coordExtendedNorm_def, ENNReal.ofReal_eq_one] at hx
  simpa [hx] using abs_dotProduct_le_dualNorm_mul_norm_symm e β x

/-- The extended dual norm of `linClassFeature β` with respect to `coordExtendedNorm e` equals
`dualNorm e β` in every dimension `n : ℕ` (including `n = 0`). -/
theorem extDualNorm_coordExtendedNorm_linClassFeature {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    extDualNorm (coordExtendedNorm e) (linClassFeature β) = dualNorm e β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : β = 0 := Subsingleton.elim β 0
    rw [linClassFeature_zero, extDualNorm_zero, (dualNorm_eq_zero_iff e 0).2 rfl]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [extDualNorm_def]; simpa using sSup_coordExtendedNorm_eq e β

private lemma binaryFeatureCost_eq_top_of_ne_zero_dim {E0 : Type*} [NormedAddCommGroup E0]
    [NormedSpace ℝ E0] (e0 : E0 ≃ₗ[ℝ] (Fin 0 → ℝ))
    {z' z : (Fin 0 → ℝ) × BinaryLabel} (hne : z' ≠ z) : binaryFeatureCost e0 z' z = ⊤ :=
  binaryFeatureCost_eq_top_of_snd_ne e0 fun h2 ↦ hne (Prod.ext (Subsingleton.elim z'.1 z.1) h2)

private lemma wdroWorstCase_binaryFeatureCost_zero_dim {E0 : Type*} [NormedAddCommGroup E0]
    [NormedSpace ℝ E0] (e0 : E0 ≃ₗ[ℝ] (Fin 0 → ℝ)) {N : ℕ}
    (Z_data : Fin N → (Fin 0 → ℝ) × BinaryLabel) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {r : ℝ} (hr : 1 ≤ r) (δ : ℝ)
    (ℓ : (Fin 0 → ℝ) × BinaryLabel → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e0) r P_N δ ℓ = ∫ z, ℓ z ∂P_N ∧
      wdroWorstCase (binaryFeatureCost e0) r P_N δ ℓ = ((∫ z, ℓ z ∂P_N : ℝ) : EReal) := by
  dsimp only
  let P_N : Measure ((Fin 0 → ℝ) × BinaryLabel) := MeasureTheory.finiteProbMeasure Z_data μ
  let P₀ : ProbabilityMeasure ((Fin 0 → ℝ) × BinaryLabel) :=
    ⟨P_N, MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ⟩
  have hR := wdroWorstCaseReal_eq_integral_of_discrete (isCostFunction_binaryFeatureCost e0)
    (fun _ _ hne ↦ binaryFeatureCost_eq_top_of_ne_zero_dim e0 hne) hr P₀ δ ℓ
  have hE := wdroWorstCase_eq_erealExpect_of_discrete (isCostFunction_binaryFeatureCost e0)
    (fun _ _ hne ↦ binaryFeatureCost_eq_top_of_ne_zero_dim e0 hne) hr P₀ δ ℓ
  change wdroWorstCaseReal (binaryFeatureCost e0) r P_N δ ℓ = ∫ z, ℓ z ∂P_N at hR
  change wdroWorstCase (binaryFeatureCost e0) r P_N δ ℓ = erealExpect P_N ℓ at hE
  rw [erealExpect_of_integrable (MeasureTheory.integrable_finiteProbMeasure Z_data μ ℓ)] at hE
  exact ⟨hR, hE⟩

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ M : ℝ} (h1 : |a₁ - b₁| ≤ M) (h2 : |a₂ - b₂| ≤ M) :
    |max a₁ a₂ - max b₁ b₂| ≤ M := by
  rw [abs_le] at h1 h2 ⊢
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; exact h2
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]; exact h1

private lemma extBinaryCost_eq_binaryFeatureCost {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    extBinaryCost (coordExtendedNorm e) = binaryFeatureCost e :=
  funext fun z' ↦ funext fun z ↦ extBinaryCost_coordExtendedNorm_eq_binaryFeatureCost e z' z

end LinearScoreAndDualNorm

/-! ### 2. Higher-order SVM and higher-order hinge classification on `(Fin n → ℝ) × BinaryLabel` -/

section HigherOrderBinaryClassification

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × BinaryLabel)
  {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
include hμ

private lemma zero_dim_rpow_pair {E0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    (e0 : E0 ≃ₗ[ℝ] (Fin 0 → ℝ)) (Z0 : Fin N → (Fin 0 → ℝ) × BinaryLabel) {r : ℝ} (hr : 1 ≤ r)
    (δ : ℝ) (β : Fin 0 → ℝ) (ℓ : (Fin 0 → ℝ) × BinaryLabel → ℝ) (hℓ0 : ∀ z, 0 ≤ ℓ z) :
    let P_N := MeasureTheory.finiteProbMeasure Z0 μ
    wdroWorstCaseReal (binaryFeatureCost e0) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e0 β * δ) ^ r ∧
      wdroWorstCase (binaryFeatureCost e0) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e0 β * δ) ^ r : ℝ) : EReal) := by
  dsimp only; let P_N := MeasureTheory.finiteProbMeasure Z0 μ
  obtain ⟨hR, hE⟩ := wdroWorstCase_binaryFeatureCost_zero_dim e0 Z0 hμ hr δ ℓ
  have hdual : dualNorm e0 β = 0 := (dualNorm_eq_zero_iff e0 β).2 (Subsingleton.elim β 0)
  have hreg : ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e0 β * δ) ^ r = ∫ z, ℓ z ∂P_N := by
    rw [hdual, ← wdroRegBound_def]; exact wdroRegBound_zero_lip P_N hr δ (Or.inr hℓ0)
  rw [hreg]; exact ⟨hR, hE⟩

private lemma svm_binaryFeatureCost_pair {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : (Fin n → ℝ) × BinaryLabel ↦ |1 - (z.2 : ℝ) * dotProduct β z.1| ^ r
    wdroWorstCaseReal (binaryFeatureCost e) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r ∧
      wdroWorstCase (binaryFeatureCost e) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r : ℝ) : EReal) := by
  dsimp only; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact zero_dim_rpow_pair hμ e Z_data hr δ β _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h1 := isAbsHomogeneous_coordExtendedNorm e
    have h2 := isProperExtended_coordExtendedNorm e
    have h3 := (isCostFunction_coordExtendedNorm_sub e).measurable
    have h4 := measurable_linClassFeature β
    have h5 := ker_coordExtendedNorm_linClassFeature e β
    have h6 := bddAbove_coordExtendedNorm_linClassFeature e β
    have hR := wdroWorstCaseReal_abs_binaryLinear_rpow Z_data hμ h1 h2 h3 h4 h5 h6 hr hδ 1
    have hE := wdroWorstCase_abs_binaryLinear_rpow Z_data hμ h1 h2 h3 h4 h5 h6 hr hδ 1
    rw [extBinaryCost_eq_binaryFeatureCost e,
      extDualNorm_coordExtendedNorm_linClassFeature] at hR hE; exact ⟨hR, hE⟩

private lemma hinge_binaryFeatureCost_pair {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : (Fin n → ℝ) × BinaryLabel ↦ max 0 (1 - (z.2 : ℝ) * dotProduct β z.1) ^ r
    wdroWorstCaseReal (binaryFeatureCost e) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r ∧
      wdroWorstCase (binaryFeatureCost e) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r : ℝ) : EReal) := by
  dsimp only; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact zero_dim_rpow_pair hμ e Z_data hr δ β _ fun _ ↦ Real.rpow_nonneg (le_max_left 0 _) r
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h1 := isAbsHomogeneous_coordExtendedNorm e
    have h2 := isProperExtended_coordExtendedNorm e
    have h3 := (isCostFunction_coordExtendedNorm_sub e).measurable
    have h4 := measurable_linClassFeature β
    have h5 := ker_coordExtendedNorm_linClassFeature e β
    have h6 := bddAbove_coordExtendedNorm_linClassFeature e β
    have hR := wdroWorstCaseReal_hinge_binaryLinear_rpow Z_data hμ h1 h2 h3 h4 h5 h6 hr hδ 1
    have hE := wdroWorstCase_hinge_binaryLinear_rpow Z_data hμ h1 h2 h3 h4 h5 h6 hr hδ 1
    rw [extBinaryCost_eq_binaryFeatureCost e,
      extDualNorm_coordExtendedNorm_linClassFeature] at hR hE; exact ⟨hR, hE⟩

/-- **Higher-order SVM WDRO equivalence (`ℝ` form)** on `(Fin n → ℝ) × BinaryLabel`. -/
theorem wdroWorstCaseReal_svm_binaryFeatureCost {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e) r P_N δ
      (fun z ↦ |1 - (z.2 : ℝ) * dotProduct β z.1| ^ r) =
      ((∫ z, |1 - (z.2 : ℝ) * dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r :=
  (svm_binaryFeatureCost_pair e Z_data hμ hr hδ β).1

/-- **Higher-order SVM WDRO equivalence (`EReal` form)** on `(Fin n → ℝ) × BinaryLabel`. -/
theorem wdroWorstCase_svm_binaryFeatureCost {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (binaryFeatureCost e) r P_N δ (fun z ↦ |1 - (z.2 : ℝ) * dotProduct β z.1| ^ r) =
      ((((∫ z, |1 - (z.2 : ℝ) * dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) +
        dualNorm e β * δ) ^ r : ℝ) : EReal) :=
  (svm_binaryFeatureCost_pair e Z_data hμ hr hδ β).2

/-- **Higher-order hinge WDRO equivalence (`ℝ` form)** on `(Fin n → ℝ) × BinaryLabel`. -/
theorem wdroWorstCaseReal_hinge_binaryFeatureCost {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e) r P_N δ
      (fun z ↦ max 0 (1 - (z.2 : ℝ) * dotProduct β z.1) ^ r) =
      ((∫ z, max 0 (1 - (z.2 : ℝ) * dotProduct β z.1) ^ r ∂P_N) ^ (1 / r) +
        dualNorm e β * δ) ^ r :=
  (hinge_binaryFeatureCost_pair e Z_data hμ hr hδ β).1

/-- **Higher-order hinge WDRO equivalence (`EReal` form)** on `(Fin n → ℝ) × BinaryLabel`. -/
theorem wdroWorstCase_hinge_binaryFeatureCost {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (binaryFeatureCost e) r P_N δ
      (fun z ↦ max 0 (1 - (z.2 : ℝ) * dotProduct β z.1) ^ r) =
      ((((∫ z, max 0 (1 - (z.2 : ℝ) * dotProduct β z.1) ^ r ∂P_N) ^ (1 / r) +
        dualNorm e β * δ) ^ r : ℝ) : EReal) :=
  (hinge_binaryFeatureCost_pair e Z_data hμ hr hδ β).2

end HigherOrderBinaryClassification

/-! ### 3. Real-ambient companion and non-binary label counterexample on `(Fin n → ℝ) × ℝ` -/

section RealAmbientClassification

private lemma measurable_real_score {n : ℕ} (β : Fin n → ℝ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ ↦ z.2 * dotProduct β z.1) :=
  measurable_snd.mul ((measurable_linClassFeature β).comp measurable_fst)

section BinaryEmpiricalLabels

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × ℝ)
  {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)

private lemma abs_and_sq_of_mem_binaryLabelSet {y : ℝ} (hy : y ∈ binaryLabelSet) :
    |y| = 1 ∧ y * y = 1 :=
  ⟨abs_coe_binaryLabel ⟨y, hy⟩, mul_self_coe_binaryLabel ⟨y, hy⟩⟩

private lemma isWeakLipschitzAt_score_featureOnlyCost
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) (β : Fin n → ℝ)
    (hpos : 0 < dualNorm e β) :
    IsWeakLipschitzAt (featureOnlyCost e) (Set.range Z_data) (dualNorm e β)
      (fun z : (Fin n → ℝ) × ℝ ↦ z.2 * dotProduct β z.1) := by
  refine isWeakLipschitzAt_iff.2 ⟨dualNorm_nonneg e β, ?_⟩
  rintro z ⟨i, rfl⟩ z'
  obtain ⟨hy_abs, _⟩ := abs_and_sq_of_mem_binaryLabelSet (hlabels i)
  rw [featureOnlyCost_def, featureOnlyNorm_def, Prod.snd_sub]
  by_cases hy : z'.2 = (Z_data i).2
  · rw [sub_eq_zero.2 hy, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero, Prod.fst_sub]
    have hdiff : z'.2 * dotProduct β z'.1 - (Z_data i).2 * dotProduct β (Z_data i).1 =
        (Z_data i).2 * dotProduct β (z'.1 - (Z_data i).1) := by rw [hy, dotProduct_sub, mul_sub]
    rw [hdiff, abs_mul, hy_abs, one_mul, ← ENNReal.ofReal_mul (dualNorm_nonneg e β)]
    exact ENNReal.ofReal_le_ofReal (abs_dotProduct_le_dualNorm_mul_norm_symm e β _)
  · rw [setIndicator_of_notMem (Set.mem_singleton_iff.not.2 (sub_ne_zero.2 hy)), add_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top

private lemma exists_exact_signed_step_featureOnlyCost {β : Fin n → ℝ}
    (hpos : 0 < dualNorm e β) {z : (Fin n → ℝ) × ℝ} (hz : z.2 ∈ binaryLabelSet)
    {s σ : ℝ} (hs : |s| = 1) (hσ : 0 ≤ σ) :
    ∃ z' : (Fin n → ℝ) × ℝ,
      featureOnlyCost e z' z = ENNReal.ofReal σ ∧
        z'.2 * dotProduct β z'.1 = z.2 * dotProduct β z.1 + s * (σ * dualNorm e β) := by
  have hβ_ne : β ≠ 0 := (dualNorm_pos_iff e β).1 hpos
  have : Nonempty (Fin n) := by
    by_contra hemp; have : IsEmpty (Fin n) := not_nonempty_iff.1 hemp
    exact hβ_ne (Subsingleton.elim β 0)
  obtain ⟨α, hα_norm, hα_dot⟩ := exists_unit_norm_dotProduct_eq_dualNorm e β
  obtain ⟨hy_abs, hy_sq⟩ := abs_and_sq_of_mem_binaryLabelSet hz
  refine ⟨(z.1 + (s * z.2 * σ) • α, z.2), ?_, ?_⟩
  · rw [featureOnlyCost_def, featureOnlyNorm_def, Prod.fst_sub, Prod.snd_sub,
      add_sub_cancel_left, sub_self, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
      map_smul, norm_smul, hα_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, hs, hy_abs,
      one_mul, one_mul, abs_of_nonneg hσ]
  · dsimp only
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm β α, hα_dot]
    linear_combination (s * (σ * dualNorm e β)) * hy_sq

include hμ

private lemma maxZero_featureOnlyCost_pair
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) (G : ℝ → ℝ) (hG_meas : Measurable G) (hG_lip : ∀ a b : ℝ, |G a - G b| ≤ |a - b|)
    (hstep : 0 < dualNorm e β → ∀ i : Fin N, ∀ σ : ℝ, 0 ≤ σ → ∃ z' : (Fin n → ℝ) × ℝ,
      featureOnlyCost e z' (Z_data i) = ENNReal.ofReal σ ∧
        G (z'.2 * dotProduct β z'.1) =
          G ((Z_data i).2 * dotProduct β (Z_data i).1) + σ * dualNorm e β) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : (Fin n → ℝ) × ℝ ↦ max 0 (G (z.2 * dotProduct β z.1)) ^ r
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r ∧
      wdroWorstCase (featureOnlyCost e) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r : ℝ) : EReal) := by
  dsimp only
  let P_N := MeasureTheory.finiteProbMeasure Z_data μ
  let L := dualNorm e β
  let ψ : (Fin n → ℝ) × ℝ → ℝ := fun z ↦ max 0 (G (z.2 * dotProduct β z.1))
  let ℓ : (Fin n → ℝ) × ℝ → ℝ := fun z ↦ ψ z ^ r
  rcases eq_or_lt_of_le (dualNorm_nonneg e β) with hL0 | hL_pos
  · have hβ0 : β = 0 := (dualNorm_eq_zero_iff e β).1 hL0.symm
    have hLip0 : IsWeakLipschitzAt (featureOnlyCost e) (Set.range Z_data) 0 ψ :=
      isWeakLipschitzAt_iff.2 ⟨le_rfl, fun z _ z' ↦ by simp [ψ, hβ0]⟩
    have hR := wdroWorstCaseReal_eq_of_isWeakLipschitzAt_zero Z_data hμ
      (isCostFunction_featureOnlyCost e) hr δ hLip0
    have hE := wdroWorstCase_eq_of_isWeakLipschitzAt_zero Z_data hμ
      (isCostFunction_featureOnlyCost e) hr δ hLip0
    rw [erealExpect_of_integrable (MeasureTheory.integrable_finiteProbMeasure Z_data μ ℓ)] at hE
    have hreg : ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r = ∫ z, ℓ z ∂P_N := by
      rw [← hL0, ← wdroRegBound_def]
      exact wdroRegBound_zero_lip P_N hr δ (Or.inr fun z ↦ Real.rpow_nonneg (le_max_left 0 _) r)
    rw [hreg]; exact ⟨hR, hE⟩
  · have hψ_meas : Measurable ψ := measurable_const.max (hG_meas.comp (measurable_real_score β))
    have hψ0 : ∀ z, 0 ≤ ψ z := fun _ ↦ le_max_left 0 _
    have hLip : IsWeakLipschitzAt (featureOnlyCost e) (Set.range Z_data) L ψ := by
      have hg := isWeakLipschitzAt_score_featureOnlyCost e Z_data hlabels β hL_pos
      refine isWeakLipschitzAt_iff.2 ⟨hg.nonneg, fun z hz z' ↦ ?_⟩
      have hle := abs_max_sub_max_le (a₁ := 0) (b₁ := 0) (by simp)
        (hG_lip (z'.2 * dotProduct β z'.1) (z.2 * dotProduct β z.1))
      exact (ENNReal.ofReal_le_ofReal hle).trans (hg.bound hz z')
    have hA2 : IsApproxTightAtRadius (featureOnlyCost e) (Set.range Z_data) L δ ψ := by
      refine isApproxTightAtRadius_iff.2 ?_; rintro ε ⟨hε_pos, _⟩ _ ⟨i, rfl⟩
      let u : ℝ := G ((Z_data i).2 * dotProduct β (Z_data i).1)
      rcases le_or_gt 0 u with hu | hu
      · obtain ⟨z', hd_eq, hu_eq⟩ := hstep hL_pos i δ hδ.le
        refine ⟨z', hd_eq.symm.le, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
        rw [hd_eq, ENNReal.toReal_ofReal hδ.le]
        change (L - ε) * δ ≤ max 0 (G (z'.2 * dotProduct β z'.1)) - max 0 u
        rw [hu_eq, max_eq_right (by nlinarith), max_eq_right hu]; nlinarith
      · let σ : ℝ := (-u) / ε + δ
        have hσ_ge : δ ≤ σ := by
          have hdiv : 0 < (-u) / ε := div_pos (by linarith) hε_pos
          dsimp [σ]; linarith
        have hσ_pos : 0 < σ := hδ.trans_le hσ_ge
        obtain ⟨z', hd_eq, hu_eq⟩ := hstep hL_pos i σ hσ_pos.le
        refine ⟨z', hd_eq ▸ ENNReal.ofReal_le_ofReal hσ_ge, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
        rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le]
        change (L - ε) * σ ≤ max 0 (G (z'.2 * dotProduct β z'.1)) - max 0 u
        rw [max_eq_left hu.le, sub_zero, hu_eq]
        have h1 : -u ≤ ε * σ := by
          have hmul := mul_le_mul_of_nonneg_left (by dsimp [σ]; linarith : (-u) / ε ≤ σ) hε_pos.le
          rwa [mul_div_cancel₀ _ hε_pos.ne'] at hmul
        exact (by nlinarith : (L - ε) * σ ≤ u + σ * L).trans (le_max_right 0 _)
    rcases eq_or_lt_of_le hr with rfl | hr_gt
    · have hℓ_eq : ℓ = ψ := funext fun z ↦ Real.rpow_one (ψ z)
      have hR := wdroWorstCaseReal_one_eq Z_data hμ (isCostFunction_featureOnlyCost e) hL_pos hδ
        hψ_meas hLip hA2
      have hE := (wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one Z_data hμ
        (isCostFunction_featureOnlyCost e) hL_pos hδ hψ_meas hLip hA2).2
      change wdroWorstCaseReal (featureOnlyCost e) 1 P_N δ ℓ =
          ((∫ z, ℓ z ∂P_N) ^ (1 / (1 : ℝ)) + L * δ) ^ (1 : ℝ) ∧
        wdroWorstCase (featureOnlyCost e) 1 P_N δ ℓ =
          ((((∫ z, ℓ z ∂P_N) ^ (1 / (1 : ℝ)) + L * δ) ^ (1 : ℝ) : ℝ) : EReal)
      rw [hℓ_eq]; simp only [div_self one_ne_zero, Real.rpow_one]; exact ⟨hR, hE⟩
    · have hB : IsApproxTightRpow P_N (featureOnlyCost e) (Set.range Z_data) r L δ ψ := by
        by_cases hI : ∫ u, ψ u ^ r ∂P_N = 0
        · exact (isApproxTightRpow_iff_isApproxTightAtRadius_of_integral_eq_zero hI).2 hA2
        · refine isApproxTightRpow_iff.2 ?_; rintro ε ⟨hε_pos, _⟩ _ ⟨i, rfl⟩
          let u : ℝ := G ((Z_data i).2 * dotProduct β (Z_data i).1)
          rcases le_or_gt u 0 with hu | hu
          · obtain ⟨h1, h2, h3⟩ := zero_mem_targetDistSet_self (isCostFunction_featureOnlyCost e)
              hI (max_eq_left hu : ψ (Z_data i) = 0)
            exact ⟨Z_data i, h1, h2, h3 L ε⟩
          · have hI_pos : 0 < ∫ w, ψ w ^ r ∂P_N :=
              lt_of_le_of_ne (integral_nonneg fun w ↦ Real.rpow_nonneg (hψ0 w) r) (Ne.symm hI)
            have ha_pos : 0 < (∫ w, ψ w ^ r ∂P_N) ^ (1 / r) := Real.rpow_pos_of_pos hI_pos _
            let σ : ℝ := ψ (Z_data i) / (∫ w, ψ w ^ r ∂P_N) ^ (1 / r) * δ
            have hσ_pos : 0 < σ := mul_pos (div_pos (hu.trans_le (le_max_right 0 u)) ha_pos) hδ
            obtain ⟨z', hd_eq, hu_eq⟩ := hstep hL_pos i σ hσ_pos.le
            refine ⟨z', hd_eq ▸ ENNReal.ofReal_lt_top, ?_, ?_⟩
            · rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le, targetDistSet_of_ne_zero hI]
              exact Set.mem_singleton σ
            · rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le]
              change (L - ε) * σ ≤ max 0 (G (z'.2 * dotProduct β z'.1)) - max 0 u
              rw [hu_eq, max_eq_right (by nlinarith), max_eq_right hu.le]; nlinarith
      have hR := wdroWorstCaseReal_rpow_eq_wdroRegBound Z_data hμ
        (isCostFunction_featureOnlyCost e) hr_gt hL_pos hδ hψ_meas hψ0 hLip hB
      have hE := wdroWorstCase_rpow_eq_wdroRegBound Z_data hμ
        (isCostFunction_featureOnlyCost e) hr_gt hL_pos hδ hψ_meas hψ0 hLip hB
      rw [wdroRegBound_def] at hE; exact ⟨hR, hE⟩

private lemma svm_featureOnlyCost_of_binaryLabels_pair
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : (Fin n → ℝ) × ℝ ↦ |1 - z.2 * dotProduct β z.1| ^ r
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r ∧
      wdroWorstCase (featureOnlyCost e) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r : ℝ) : EReal) := by
  have hpair := maxZero_featureOnlyCost_pair e Z_data hμ hlabels hr hδ β (fun t ↦ |1 - t|)
    (continuous_abs.measurable.comp (measurable_const.sub measurable_id))
    (fun a b ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
      (by rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]))
    (fun hL_pos i σ hσ ↦ by
      let u : ℝ := 1 - (Z_data i).2 * dotProduct β (Z_data i).1
      obtain ⟨z', hd_eq, hg_eq⟩ := exists_exact_signed_step_featureOnlyCost e hL_pos (hlabels i)
        (s := -paperSign u) (by simp) hσ
      refine ⟨z', hd_eq, ?_⟩
      have h1 : 1 - z'.2 * dotProduct β z'.1 = u + paperSign u * (σ * dualNorm e β) := by
        dsimp [u]; linarith
      rw [h1, abs_add_paperSign_mul (mul_nonneg hσ hL_pos.le)])
  have hmax : (fun z : (Fin n → ℝ) × ℝ ↦ max 0 |1 - z.2 * dotProduct β z.1| ^ r) =
      fun z ↦ |1 - z.2 * dotProduct β z.1| ^ r := funext fun _ ↦ by rw [max_eq_right (abs_nonneg _)]
  simpa [hmax] using hpair

private lemma hinge_featureOnlyCost_of_binaryLabels_pair
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : (Fin n → ℝ) × ℝ ↦ max 0 (1 - z.2 * dotProduct β z.1) ^ r
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r ∧
      wdroWorstCase (featureOnlyCost e) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r : ℝ) : EReal) :=
  maxZero_featureOnlyCost_pair e Z_data hμ hlabels hr hδ β (fun t ↦ 1 - t)
    (measurable_const.sub measurable_id)
    (fun a b ↦ by rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg])
    (fun hL_pos i σ hσ ↦ by
      obtain ⟨z', hd_eq, hg_eq⟩ := exists_exact_signed_step_featureOnlyCost e hL_pos (hlabels i)
        (s := -1) (by norm_num) hσ
      exact ⟨z', hd_eq, by linarith⟩)

/-- **Real-ambient higher-order SVM WDRO equivalence under binary empirical labels (`ℝ` form)**. -/
theorem wdroWorstCaseReal_svm_featureOnlyCost_of_binaryLabels
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ (fun z ↦ |1 - z.2 * dotProduct β z.1| ^ r) =
      ((∫ z, |1 - z.2 * dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r :=
  (svm_featureOnlyCost_of_binaryLabels_pair e Z_data hμ hlabels hr hδ β).1

/-- **Real-ambient higher-order SVM WDRO equivalence under binary empirical labels (`EReal`
form)**. -/
theorem wdroWorstCase_svm_featureOnlyCost_of_binaryLabels
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (featureOnlyCost e) r P_N δ (fun z ↦ |1 - z.2 * dotProduct β z.1| ^ r) =
      ((((∫ z, |1 - z.2 * dotProduct β z.1| ^ r ∂P_N) ^ (1 / r) +
        dualNorm e β * δ) ^ r : ℝ) : EReal) :=
  (svm_featureOnlyCost_of_binaryLabels_pair e Z_data hμ hlabels hr hδ β).2

/-- **Real-ambient higher-order hinge WDRO equivalence under binary empirical labels (`ℝ`
form)**. -/
theorem wdroWorstCaseReal_hinge_featureOnlyCost_of_binaryLabels
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (featureOnlyCost e) r P_N δ (fun z ↦ max 0 (1 - z.2 * dotProduct β z.1) ^ r) =
      ((∫ z, max 0 (1 - z.2 * dotProduct β z.1) ^ r ∂P_N) ^ (1 / r) + dualNorm e β * δ) ^ r :=
  (hinge_featureOnlyCost_of_binaryLabels_pair e Z_data hμ hlabels hr hδ β).1

/-- **Real-ambient higher-order hinge WDRO equivalence under binary empirical labels (`EReal`
form)**. -/
theorem wdroWorstCase_hinge_featureOnlyCost_of_binaryLabels
    (hlabels : ∀ i, (Z_data i).2 ∈ binaryLabelSet) {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (featureOnlyCost e) r P_N δ (fun z ↦ max 0 (1 - z.2 * dotProduct β z.1) ^ r) =
      ((((∫ z, max 0 (1 - z.2 * dotProduct β z.1) ^ r ∂P_N) ^ (1 / r) +
        dualNorm e β * δ) ^ r : ℝ) : EReal) :=
  (hinge_featureOnlyCost_of_binaryLabels_pair e Z_data hμ hlabels hr hδ β).2

end BinaryEmpiricalLabels

section NonBinaryCounterexample

/-- The dual norm of `![1]` under the standard norm on `Fin 1 → ℝ` equals `1`. -/
theorem dualNorm_refl_finOne_one :
    dualNorm (LinearEquiv.refl ℝ (Fin 1 → ℝ)) ![(1 : ℝ)] = 1 := by
  let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  refine le_antisymm ?_ ?_
  · obtain ⟨α, hα_norm, hα_dot⟩ := exists_unit_norm_dotProduct_eq_dualNorm e ![(1 : ℝ)]
    have hα_norm' : ‖α‖ = 1 := by simpa [e] using hα_norm
    have hα0 : |α 0| ≤ 1 := by simpa [Real.norm_eq_abs, hα_norm'] using norm_le_pi_norm α 0
    linarith [le_abs_self (α 0), hα_dot, show dotProduct α ![(1 : ℝ)] = α 0 by simp [dotProduct]]
  · have hv_norm : ‖(![(1 : ℝ)] : Fin 1 → ℝ)‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by fin_cases i; simp)
      (by simpa using norm_le_pi_norm (![(1 : ℝ)] : Fin 1 → ℝ) 0)
    simpa [e, dotProduct, hv_norm] using abs_dotProduct_le_dualNorm_mul_norm e ![(1 : ℝ)] ![(1 : ℝ)]

private lemma isWeightVec_singleton_one : MeasureTheory.IsWeightVec ![(1 : ℝ)] :=
  ⟨fun i ↦ by fin_cases i; exact zero_le_one, by simp⟩

private lemma ae_cost_lt_top_right {Z : Type*} [MeasurableSpace Z] {d : Z → Z → ℝ≥0∞}
    (hd : Measurable fun p : Z × Z ↦ d p.1 p.2) (z₀ : Z) {P : Measure Z}
    (h : (∫⁻ z, d z z₀ ∂P) ≠ ⊤) : ∀ᵐ z ∂P, d z z₀ < ⊤ :=
  ae_lt_top (hd.comp (measurable_id.prodMk measurable_const)) h

private abbrev nonbinEquiv : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := LinearEquiv.refl ℝ (Fin 1 → ℝ)
private def nonbinData : Fin 1 → (Fin 1 → ℝ) × ℝ := ![(0, (0 : ℝ))]
private def nonbinWeights : Fin 1 → ℝ := ![(1 : ℝ)]

private lemma nonbinary_counterexample_pair (F : ℝ → ℝ) (hF1 : F 1 = 1) :
    let P_N := MeasureTheory.finiteProbMeasure nonbinData nonbinWeights
    let ℓ : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ F (1 - z.2 * dotProduct ![(1 : ℝ)] z.1)
    MeasureTheory.IsWeightVec nonbinWeights ∧ (nonbinData 0).2 ∉ binaryLabelSet ∧
      wdroWorstCaseReal (featureOnlyCost nonbinEquiv) 1 P_N 1 ℓ = 1 ∧
      ∫ z, ℓ z ∂P_N + dualNorm nonbinEquiv ![(1 : ℝ)] * 1 = 2 ∧
      wdroWorstCaseReal (featureOnlyCost nonbinEquiv) 1 P_N 1 ℓ ≠
        ∫ z, ℓ z ∂P_N + dualNorm nonbinEquiv ![(1 : ℝ)] * 1 := by
  dsimp only [nonbinEquiv, nonbinData, nonbinWeights]
  let z₀ : (Fin 1 → ℝ) × ℝ := (0, 0)
  let ℓ : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ F (1 - z.2 * dotProduct ![(1 : ℝ)] z.1)
  have hd : IsCostFunction (featureOnlyCost nonbinEquiv) := isCostFunction_featureOnlyCost _
  have hPN : MeasureTheory.finiteProbMeasure ![z₀] ![(1 : ℝ)] = Measure.dirac z₀ := by
    rw [MeasureTheory.finiteProbMeasure_def]; simp
  have hball_int : ∀ P ∈ wassersteinBall (featureOnlyCost nonbinEquiv) 1 (Measure.dirac z₀) 1,
      ∫ z, ℓ z ∂P.toMeasure = 1 := fun P hP ↦ by
    rw [mem_wassersteinBall_iff,
      wassersteinDiscrepancy_dirac_right P.toMeasure z₀ 1 hd.measurable] at hP
    simp only [ENNReal.rpow_one, div_self one_ne_zero] at hP
    have hlt_top := lt_of_le_of_lt hP ENNReal.ofReal_lt_top
    have hae_eq : ∀ᵐ z ∂P.toMeasure, ℓ z = 1 :=
      (ae_cost_lt_top_right hd.measurable z₀ hlt_top.ne).mono fun z hz ↦ by
        have hz2 : z.2 = 0 := by
          by_contra hne
          rw [featureOnlyCost_def, featureOnlyNorm_def, Prod.snd_sub, show z₀.2 = 0 from rfl,
            sub_zero, setIndicator_of_notMem (Set.mem_singleton_iff.not.2 hne), add_top] at hz
          exact lt_irrefl ⊤ hz
        simp [ℓ, hz2, hF1]
    rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
  let P₀ : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) := ⟨Measure.dirac z₀, inferInstance⟩
  have hP₀ : P₀ ∈ wassersteinBall (featureOnlyCost nonbinEquiv) 1 (Measure.dirac z₀) 1 :=
    self_mem_wassersteinBall hd le_rfl P₀ 1
  have hW : wdroWorstCaseReal (featureOnlyCost nonbinEquiv) 1
      (MeasureTheory.finiteProbMeasure ![z₀] ![(1 : ℝ)]) 1 ℓ = 1 := by
    rw [hPN, wdroWorstCaseReal_def]
    have himg : ((fun P : ProbabilityMeasure ((Fin 1 → ℝ) × ℝ) ↦ ∫ z, ℓ z ∂P.toMeasure) ''
        wassersteinBall (featureOnlyCost nonbinEquiv) 1 (Measure.dirac z₀) 1) = {1} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨P, hP, hy⟩ ↦ hy.symm.trans (hball_int P hP),
        fun hy ↦ ⟨P₀, hP₀, (hball_int P₀ hP₀).trans hy.symm⟩⟩
    rw [himg, csSup_singleton]
  have hR : ∫ z, ℓ z ∂MeasureTheory.finiteProbMeasure ![z₀] ![(1 : ℝ)] +
      dualNorm nonbinEquiv ![(1 : ℝ)] * 1 = 2 := by
    rw [hPN, integral_dirac, dualNorm_refl_finOne_one]; simp [ℓ, z₀, hF1]; norm_num
  have hnot_bin : z₀.2 ∉ binaryLabelSet := by rintro (h | h) <;> norm_num [z₀] at h
  exact ⟨isWeightVec_singleton_one, by simpa [z₀] using hnot_bin, hW, hR, by linarith⟩

/-- **Non-binary empirical label counterexample for SVM loss on `(Fin 1 → ℝ) × ℝ`**. -/
theorem wdroWorstCaseReal_svm_featureOnlyCost_nonbinary_counterexample :
    let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let P_N := MeasureTheory.finiteProbMeasure ![(0, (0 : ℝ))] ![(1 : ℝ)]
    let ℓ : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ |1 - z.2 * dotProduct ![(1 : ℝ)] z.1|
    MeasureTheory.IsWeightVec ![(1 : ℝ)] ∧ ((![(0, (0 : ℝ))] : Fin 1 → (Fin 1 → ℝ) × ℝ) 0).2 ∉
        binaryLabelSet ∧
      wdroWorstCaseReal (featureOnlyCost e) 1 P_N 1 ℓ = 1 ∧
      ∫ z, ℓ z ∂P_N + dualNorm e ![(1 : ℝ)] * 1 = 2 ∧
      wdroWorstCaseReal (featureOnlyCost e) 1 P_N 1 ℓ ≠
        ∫ z, ℓ z ∂P_N + dualNorm e ![(1 : ℝ)] * 1 :=
  nonbinary_counterexample_pair abs (by norm_num)

/-- **Non-binary empirical label counterexample for hinge loss on `(Fin 1 → ℝ) × ℝ`**. -/
theorem wdroWorstCaseReal_hinge_featureOnlyCost_nonbinary_counterexample :
    let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let P_N := MeasureTheory.finiteProbMeasure ![(0, (0 : ℝ))] ![(1 : ℝ)]
    let ℓ : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ max 0 (1 - z.2 * dotProduct ![(1 : ℝ)] z.1)
    MeasureTheory.IsWeightVec ![(1 : ℝ)] ∧ ((![(0, (0 : ℝ))] : Fin 1 → (Fin 1 → ℝ) × ℝ) 0).2 ∉
        binaryLabelSet ∧
      wdroWorstCaseReal (featureOnlyCost e) 1 P_N 1 ℓ = 1 ∧
      ∫ z, ℓ z ∂P_N + dualNorm e ![(1 : ℝ)] * 1 = 2 ∧
      wdroWorstCaseReal (featureOnlyCost e) 1 P_N 1 ℓ ≠
        ∫ z, ℓ z ∂P_N + dualNorm e ![(1 : ℝ)] * 1 :=
  nonbinary_counterexample_pair (fun t ↦ max 0 t) (by norm_num)

end NonBinaryCounterexample

end RealAmbientClassification

/-! ### 4. Nonlinear binary classification loss functions and `r = 1` equivalences -/

section NonlinearBinaryClassification

/-! #### 4(a). Univariate nonlinear loss definitions, Lipschitzness, and asymptotic slope -/

/-- Log-exponential (logistic) classification loss `h(t) = log(1 + exp(-t))`. -/
def logExpLoss (t : ℝ) : ℝ := Real.log (1 + Real.exp (-t))

/-- Definitional equation for `logExpLoss`. -/
theorem logExpLoss_def (t : ℝ) : logExpLoss t = Real.log (1 + Real.exp (-t)) := rfl

/-- `logExpLoss t` is strictly positive for all `t : ℝ`. -/
theorem logExpLoss_pos (t : ℝ) : 0 < logExpLoss t :=
  Real.log_pos (by linarith [Real.exp_pos (-t)])

/-- Smooth hinge classification loss: `0` for `1 ≤ t`, `(1 - t) ^ 2 / 2` for `0 < t < 1`, and
`1 / 2 - t` for `t ≤ 0`. -/
def smoothHingeLoss (t : ℝ) : ℝ :=
  if 1 ≤ t then 0 else if 0 < t then (1 - t) ^ 2 / 2 else 1 / 2 - t

/-- Definitional equation for `smoothHingeLoss`. -/
theorem smoothHingeLoss_def (t : ℝ) :
    smoothHingeLoss t =
      if 1 ≤ t then 0 else if 0 < t then (1 - t) ^ 2 / 2 else 1 / 2 - t := rfl

/-- On `[1, ∞)`, `smoothHingeLoss t` vanishes. -/
@[simp, grind =]
theorem smoothHingeLoss_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothHingeLoss t = 0 := ite_eq_left ht

/-- On `[0, 1]`, `smoothHingeLoss t` equals `(1 - t) ^ 2 / 2`. -/
theorem smoothHingeLoss_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    smoothHingeLoss t = (1 - t) ^ 2 / 2 := by
  rw [smoothHingeLoss_def]; split_ifs with h1 h2
  · obtain rfl : t = 1 := le_antisymm ht.2 h1; norm_num
  · rfl
  · obtain rfl : t = 0 := le_antisymm (le_of_not_gt h2) ht.1; norm_num

/-- On `(-∞, 0]`, `smoothHingeLoss t` equals `1 / 2 - t`. -/
theorem smoothHingeLoss_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothHingeLoss t = 1 / 2 - t := by
  rw [smoothHingeLoss_def, ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge ht)]

/-- `smoothHingeLoss` is nonnegative on `ℝ`. -/
theorem smoothHingeLoss_nonneg (t : ℝ) : 0 ≤ smoothHingeLoss t := by
  rw [smoothHingeLoss_def]; split_ifs <;> [exact le_rfl; positivity; linarith]

/-- Truncated pinball classification loss with slope parameter `τ₁` and truncation width `τ₂`:
`1 - t` for `t ≤ 1`, `τ₁ * (t - 1)` for `1 < t < τ₂ + 1`, and `τ₁ * τ₂` for `τ₂ + 1 ≤ t`. -/
def truncatedPinballLoss (τ₁ τ₂ t : ℝ) : ℝ :=
  if t ≤ 1 then 1 - t else if t < τ₂ + 1 then τ₁ * (t - 1) else τ₁ * τ₂

/-- Definitional equation for `truncatedPinballLoss`. -/
theorem truncatedPinballLoss_def (τ₁ τ₂ t : ℝ) :
    truncatedPinballLoss τ₁ τ₂ t =
      if t ≤ 1 then 1 - t else if t < τ₂ + 1 then τ₁ * (t - 1) else τ₁ * τ₂ := rfl

/-- On `(-∞, 1]`, `truncatedPinballLoss τ₁ τ₂ t` equals `1 - t`. -/
theorem truncatedPinballLoss_of_le_one (τ₁ τ₂ : ℝ) {t : ℝ} (ht : t ≤ 1) :
    truncatedPinballLoss τ₁ τ₂ t = 1 - t := ite_eq_left ht

/-- Closed `max`/`min` representation of `truncatedPinballLoss τ₁ τ₂` when `0 ≤ τ₁` and `0 ≤ τ₂`. -/
theorem truncatedPinballLoss_eq_max_min {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (t : ℝ) :
    truncatedPinballLoss τ₁ τ₂ t = max (1 - t) (τ₁ * min (t - 1) τ₂) := by
  rw [truncatedPinballLoss_def]; split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_left]
    linarith [mul_nonpos_of_nonneg_of_nonpos hτ₁ (by linarith : t - 1 ≤ 0)]
  · rw [min_eq_left (by linarith), max_eq_right]
    linarith [mul_nonneg hτ₁ (by linarith : 0 ≤ t - 1)]
  · rw [min_eq_right (by linarith), max_eq_right]; linarith [mul_nonneg hτ₁ hτ₂]

/-- **Non-convexity benchmark**: `truncatedPinballLoss 1 1` is not convex on `ℝ`. -/
theorem not_convexOn_truncatedPinballLoss :
    ¬ ConvexOn ℝ Set.univ (truncatedPinballLoss 1 1) := by
  intro hconv
  have hmid := @hconv.2 (1 : ℝ) (Set.mem_univ _) (3 : ℝ) (Set.mem_univ _)
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have h1 : truncatedPinballLoss 1 1 1 = 0 := by rw [truncatedPinballLoss_def]; norm_num
  have h2 : truncatedPinballLoss 1 1 ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ)) = 1 := by
    rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 by norm_num,
      truncatedPinballLoss_def]; norm_num
  have h3 : truncatedPinballLoss 1 1 3 = 1 := by rw [truncatedPinballLoss_def]; norm_num
  rw [h1, h2, h3] at hmid; norm_num [smul_eq_mul] at hmid

private lemma logExpLoss_sub_le_abs (x y : ℝ) : logExpLoss x - logExpLoss y ≤ |x - y| := by
  have hx_pos : 0 < 1 + Real.exp (-x) := by positivity
  have hy_pos : 0 < 1 + Real.exp (-y) := by positivity
  have h1 : 1 ≤ Real.exp |x - y| := Real.one_le_exp (abs_nonneg (x - y))
  have h2 : Real.exp (-x) ≤ Real.exp (-y) * Real.exp |x - y| := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [abs_sub_comm]; linarith [le_abs_self (y - x)])
  have hlog := Real.log_le_log hx_pos (by linarith : 1 + Real.exp (-x) ≤
    (1 + Real.exp (-y)) * Real.exp |x - y|)
  rw [Real.log_mul hy_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [logExpLoss_def, logExpLoss_def]; linarith

/-- `logExpLoss` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_logExpLoss : LipschitzWith 1 logExpLoss := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [logExpLoss_sub_le_abs y x, abs_sub_comm x y], logExpLoss_sub_le_abs x y⟩

private lemma mono_diff_trans {f : ℝ → ℝ} {a m b : ℝ}
    (h1 : 0 ≤ f a - f m ∧ f a - f m ≤ m - a) (h2 : 0 ≤ f m - f b ∧ f m - f b ≤ b - m) :
    0 ≤ f a - f b ∧ f a - f b ≤ b - a := ⟨by linarith, by linarith⟩

private lemma smoothHingeLoss_mono_diff {a b : ℝ} (hab : a ≤ b) :
    0 ≤ smoothHingeLoss a - smoothHingeLoss b ∧ smoothHingeLoss a - smoothHingeLoss b ≤ b - a := by
  have h_neg : ∀ u v : ℝ, u ≤ v → v ≤ 0 →
      0 ≤ smoothHingeLoss u - smoothHingeLoss v ∧ smoothHingeLoss u - smoothHingeLoss v ≤ v - u :=
    fun u v huv hv0 ↦ by
      rw [smoothHingeLoss_of_nonpos (huv.trans hv0), smoothHingeLoss_of_nonpos hv0]
      exact ⟨by linarith, by linarith⟩
  have h_mid : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ smoothHingeLoss u - smoothHingeLoss v ∧ smoothHingeLoss u - smoothHingeLoss v ≤ v - u :=
    fun u v hu0 huv hv1 ↦ by
      rw [smoothHingeLoss_of_mem_Icc ⟨hu0, huv.trans hv1⟩,
        smoothHingeLoss_of_mem_Icc ⟨hu0.trans huv, hv1⟩]; exact ⟨by nlinarith, by nlinarith⟩
  have h_pos : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      0 ≤ smoothHingeLoss u - smoothHingeLoss v ∧ smoothHingeLoss u - smoothHingeLoss v ≤ v - u :=
    fun u v hu1 huv ↦ by
      rw [smoothHingeLoss_of_one_le hu1, smoothHingeLoss_of_one_le (hu1.trans huv)]
      exact ⟨by linarith, by linarith⟩
  have h_le_one : ∀ u v : ℝ, u ≤ v → v ≤ 1 →
      0 ≤ smoothHingeLoss u - smoothHingeLoss v ∧ smoothHingeLoss u - smoothHingeLoss v ≤ v - u :=
    fun u v huv hv1 ↦ (le_or_gt v 0).elim (h_neg u v huv) fun hv0 ↦
      (le_or_gt 0 u).elim (fun hu0 ↦ h_mid u v hu0 huv hv1) fun hu0 ↦
        mono_diff_trans (h_neg u 0 hu0.le le_rfl) (h_mid 0 v le_rfl hv0.le hv1)
  exact (le_or_gt b 1).elim (h_le_one a b hab) fun hb1 ↦
    (le_or_gt 1 a).elim (fun ha1 ↦ h_pos a b ha1 hab) fun ha1 ↦
      mono_diff_trans (h_le_one a 1 ha1.le le_rfl) (h_pos 1 b le_rfl hb1.le)

/-- `smoothHingeLoss` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_smoothHingeLoss : LipschitzWith 1 smoothHingeLoss := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hle⟩ := smoothHingeLoss_mono_diff hxy
    rw [abs_of_nonneg h0, abs_of_nonpos (sub_nonpos.2 hxy)]; linarith
  · obtain ⟨h0, hle⟩ := smoothHingeLoss_mono_diff hyx
    rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hyx)]; exact hle

/-- `truncatedPinballLoss τ₁ τ₂` is globally `1`-Lipschitz on `ℝ` for `τ₁ ∈ [0, 1]` and `0 ≤ τ₂`. -/
theorem lipschitzWith_truncatedPinballLoss {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : 0 ≤ τ₂) : LipschitzWith 1 (truncatedPinballLoss τ₁ τ₂) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    truncatedPinballLoss_eq_max_min hτ₁.1 hτ₂ x, truncatedPinballLoss_eq_max_min hτ₁.1 hτ₂ y]
  have hmin : |min (x - 1) τ₂ - min (y - 1) τ₂| ≤ |x - y| := by
    have h1 := le_abs_self (x - y); have h2 := neg_le_abs (x - y); rw [abs_le]
    rcases le_total (x - 1) τ₂ with hx | hx <;> rcases le_total (y - 1) τ₂ with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]; constructor <;> linarith
    · rw [min_eq_left hx, min_eq_right hy]; constructor <;> linarith
    · rw [min_eq_right hx, min_eq_left hy]; constructor <;> linarith
    · rw [min_eq_right hx, min_eq_right hy]; constructor <;> linarith
  have hmul : |τ₁ * min (x - 1) τ₂ - τ₁ * min (y - 1) τ₂| ≤ |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ₁.1]
    exact (mul_le_mul_of_nonneg_right hτ₁.2 (abs_nonneg _)).trans (by simpa using hmin)
  exact abs_max_sub_max_le (by rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]) hmul

private lemma tendsto_one_add_const_div_atTop (C : ℝ) :
    Tendsto (fun s : ℝ ↦ 1 + C / s) atTop (nhds 1) := by
  have h0 : Tendsto (fun s : ℝ ↦ C / s) atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0

/-- `logExpLoss` satisfies `IsAsymptoticallyTightSlope 1 bound` for every threshold `bound : ℝ`. -/
theorem isAsymptoticallyTightSlope_logExpLoss (bound : ℝ) :
    IsAsymptoticallyTightSlope 1 bound logExpLoss := by
  refine isAsymptoticallyTightSlope_of_tendsto_neg_atTop bound fun t₀ ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_add_const_div_atTop (-t₀ - logExpLoss t₀))
    (tendsto_one_add_const_div_atTop (Real.log 2 - t₀ - logExpLoss t₀)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hlow : s - t₀ ≤ logExpLoss (-s + t₀) := by
      rw [logExpLoss_def, show -(-s + t₀) = s - t₀ by ring]
      have hlog := Real.log_le_log (Real.exp_pos (s - t₀))
        (by linarith : Real.exp (s - t₀) ≤ 1 + Real.exp (s - t₀))
      rwa [Real.log_exp] at hlog
    have hdiv : (s - t₀ - logExpLoss t₀) / s ≤ (logExpLoss (-s + t₀) - logExpLoss t₀) / s :=
      div_le_div_of_nonneg_right (by linarith) hs.le
    exact (by field_simp [hs.ne']; ring : 1 + (-t₀ - logExpLoss t₀) / s =
      (s - t₀ - logExpLoss t₀) / s).trans_le hdiv
  · filter_upwards [eventually_gt_atTop (max 0 t₀)] with s hs
    have hs_pos : 0 < s := (le_max_left 0 t₀).trans_lt hs
    have hs_t0 : t₀ ≤ s := (le_max_right 0 t₀).trans hs.le
    have hupp : logExpLoss (-s + t₀) ≤ Real.log 2 + (s - t₀) := by
      rw [logExpLoss_def, show -(-s + t₀) = s - t₀ by ring]
      have hexp1 : 1 ≤ Real.exp (s - t₀) := Real.one_le_exp (by linarith)
      have hle := Real.log_le_log (by positivity)
        (by linarith : 1 + Real.exp (s - t₀) ≤ 2 * Real.exp (s - t₀))
      rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hle
    exact (div_le_div_of_nonneg_right (by linarith : logExpLoss (-s + t₀) - logExpLoss t₀ ≤
      Real.log 2 + (s - t₀) - logExpLoss t₀) hs_pos.le).trans_eq (by field_simp [hs_pos.ne']; ring)

/-- `smoothHingeLoss` satisfies `IsAsymptoticallyTightSlope 1 bound` for every `bound : ℝ`. -/
theorem isAsymptoticallyTightSlope_smoothHingeLoss (bound : ℝ) :
    IsAsymptoticallyTightSlope 1 bound smoothHingeLoss := by
  refine isAsymptoticallyTightSlope_of_tendsto_neg_atTop bound fun t₀ ↦ ?_
  refine (tendsto_one_add_const_div_atTop (1 / 2 - t₀ - smoothHingeLoss t₀)).congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 t₀)] with s hs
  have hs_pos : 0 < s := (le_max_left 0 t₀).trans_lt hs
  have hs_t0 : t₀ < s := (le_max_right 0 t₀).trans_lt hs
  rw [smoothHingeLoss_of_nonpos (by linarith : -s + t₀ ≤ 0)]; field_simp [hs_pos.ne']; ring

/-- `truncatedPinballLoss τ₁ τ₂` satisfies `IsAsymptoticallyTightSlope 1 bound` for all
`τ₁, τ₂, bound : ℝ`. -/
theorem isAsymptoticallyTightSlope_truncatedPinballLoss (τ₁ τ₂ bound : ℝ) :
    IsAsymptoticallyTightSlope 1 bound (truncatedPinballLoss τ₁ τ₂) := by
  refine isAsymptoticallyTightSlope_of_tendsto_neg_atTop bound fun t₀ ↦ ?_
  refine (tendsto_one_add_const_div_atTop (1 - t₀ - truncatedPinballLoss τ₁ τ₂ t₀)).congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (t₀ - 1))] with s hs
  have hs_pos : 0 < s := (le_max_left 0 (t₀ - 1)).trans_lt hs
  have hs_t0 : t₀ - 1 < s := (le_max_right 0 (t₀ - 1)).trans_lt hs
  rw [truncatedPinballLoss_of_le_one τ₁ τ₂ (by linarith : -s + t₀ ≤ 1)]
  field_simp [hs_pos.ne']; ring

/-- For admissible parameters `τ₁ = 1 ∈ [0, 1]` and `τ₂ = 1 ≥ 0`, the piecewise expression with
transposed branch conditions `t ≥ 1` and `-τ₂ < t < 0` is discontinuous at `t = 1` and therefore
not `1`-Lipschitz on `ℝ`. -/
theorem not_lipschitzWith_appendixB8_truncatedPinball :
    ∃ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∃ τ₂ ≥ (0 : ℝ),
      ¬ LipschitzWith 1 (fun t : ℝ ↦
        if 1 ≤ t then 1 - t else if -τ₂ < t ∧ t < 0 then -τ₁ * (1 - t) else τ₁ * τ₂) := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, 1, zero_le_one, fun hLip ↦ ?_⟩
  have hdist := hLip.dist_le_mul (1 : ℝ) (1 / 2 : ℝ)
  norm_num [Real.dist_eq] at hdist

/-! #### 4(b). Finite-dimensional nonlinear binary classification WDRO equivalences (`r = 1`) -/

section FiniteDimNonlinearEquivalences

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {N : ℕ} (Z_data : Fin N → (Fin n → ℝ) × BinaryLabel)
  {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
include hμ

private lemma comp_binaryFeatureCost_one_pair {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) {L_h : ℝ≥0}
    (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (dualNorm e β * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : (Fin n → ℝ) × BinaryLabel ↦ h ((z.2 : ℝ) * dotProduct β z.1)
    wdroWorstCaseReal (binaryFeatureCost e) 1 P_N δ ℓ =
      ∫ z, ℓ z ∂P_N + (L_h : ℝ) * dualNorm e β * δ ∧
      wdroWorstCase (binaryFeatureCost e) 1 P_N δ ℓ =
        ((∫ z, ℓ z ∂P_N + (L_h : ℝ) * dualNorm e β * δ : ℝ) : EReal) := by
  dsimp only; let ℓ := fun z : (Fin n → ℝ) × BinaryLabel ↦ h ((z.2 : ℝ) * dotProduct β z.1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hR, hE⟩ := wdroWorstCase_binaryFeatureCost_zero_dim e Z_data hμ le_rfl δ ℓ
    have hdual : dualNorm e β = 0 := (dualNorm_eq_zero_iff e β).2 (Subsingleton.elim β 0)
    simp only [hdual, mul_zero, zero_mul, add_zero]; exact ⟨hR, hE⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hH2' : IsAsymptoticallyTightSlope (L_h : ℝ)
        (extDualNorm (coordExtendedNorm e) (linClassFeature β) * δ) h := by
      rwa [extDualNorm_coordExtendedNorm_linClassFeature]
    have hR := wdroWorstCaseReal_comp_binaryLinear_one Z_data hμ
      (isAbsHomogeneous_coordExtendedNorm e) (isProperExtended_coordExtendedNorm e)
      (isCostFunction_coordExtendedNorm_sub e).measurable (measurable_linClassFeature β)
      (ker_coordExtendedNorm_linClassFeature e β) (bddAbove_coordExtendedNorm_linClassFeature e β)
      hδ hLh_pos hLip_h hH2'
    have hE := wdroWorstCase_comp_binaryLinear_one Z_data hμ
      (isAbsHomogeneous_coordExtendedNorm e) (isProperExtended_coordExtendedNorm e)
      (isCostFunction_coordExtendedNorm_sub e).measurable (measurable_linClassFeature β)
      (ker_coordExtendedNorm_linClassFeature e β) (bddAbove_coordExtendedNorm_linClassFeature e β)
      hδ hLh_pos hLip_h hH2'
    rw [extBinaryCost_eq_binaryFeatureCost e,
      extDualNorm_coordExtendedNorm_linClassFeature] at hR hE; exact ⟨hR, hE⟩

/-- **General `r = 1` nonlinear binary classification WDRO equivalence (`ℝ` form)**. -/
theorem wdroWorstCaseReal_comp_binaryFeatureCost_one {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ)
    {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (dualNorm e β * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e) 1 P_N δ (fun z ↦ h ((z.2 : ℝ) * dotProduct β z.1)) =
      ∫ z, h ((z.2 : ℝ) * dotProduct β z.1) ∂P_N + (L_h : ℝ) * dualNorm e β * δ :=
  (comp_binaryFeatureCost_one_pair e Z_data hμ hδ β hLh_pos hLip_h hH2).1

/-- **General `r = 1` nonlinear binary classification WDRO equivalence (`EReal` form)**. -/
theorem wdroWorstCase_comp_binaryFeatureCost_one {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ)
    {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (dualNorm e β * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (binaryFeatureCost e) 1 P_N δ (fun z ↦ h ((z.2 : ℝ) * dotProduct β z.1)) =
      ((∫ z, h ((z.2 : ℝ) * dotProduct β z.1) ∂P_N +
        (L_h : ℝ) * dualNorm e β * δ : ℝ) : EReal) :=
  (comp_binaryFeatureCost_one_pair e Z_data hμ hδ β hLh_pos hLip_h hH2).2

/-- **Log-exponential binary classification WDRO equivalence (`ℝ` form)**. -/
theorem wdroWorstCaseReal_logExpLoss_binaryFeatureCost {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e) 1 P_N δ
      (fun z ↦ logExpLoss ((z.2 : ℝ) * dotProduct β z.1)) =
      ∫ z, logExpLoss ((z.2 : ℝ) * dotProduct β z.1) ∂P_N + dualNorm e β * δ := by
  simpa using wdroWorstCaseReal_comp_binaryFeatureCost_one e Z_data hμ hδ β zero_lt_one
    lipschitzWith_logExpLoss (isAsymptoticallyTightSlope_logExpLoss _)

/-- **Log-exponential binary classification WDRO equivalence (`EReal` form)**. -/
theorem wdroWorstCase_logExpLoss_binaryFeatureCost {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (binaryFeatureCost e) 1 P_N δ
      (fun z ↦ logExpLoss ((z.2 : ℝ) * dotProduct β z.1)) =
      ((∫ z, logExpLoss ((z.2 : ℝ) * dotProduct β z.1) ∂P_N + dualNorm e β * δ : ℝ) : EReal) := by
  simpa using wdroWorstCase_comp_binaryFeatureCost_one e Z_data hμ hδ β zero_lt_one
    lipschitzWith_logExpLoss (isAsymptoticallyTightSlope_logExpLoss _)

/-- **Smooth hinge binary classification WDRO equivalence (`ℝ` form)**. -/
theorem wdroWorstCaseReal_smoothHingeLoss_binaryFeatureCost {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e) 1 P_N δ
      (fun z ↦ smoothHingeLoss ((z.2 : ℝ) * dotProduct β z.1)) =
      ∫ z, smoothHingeLoss ((z.2 : ℝ) * dotProduct β z.1) ∂P_N + dualNorm e β * δ := by
  simpa using wdroWorstCaseReal_comp_binaryFeatureCost_one e Z_data hμ hδ β zero_lt_one
    lipschitzWith_smoothHingeLoss (isAsymptoticallyTightSlope_smoothHingeLoss _)

/-- **Smooth hinge binary classification WDRO equivalence (`EReal` form)**. -/
theorem wdroWorstCase_smoothHingeLoss_binaryFeatureCost {δ : ℝ} (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (binaryFeatureCost e) 1 P_N δ
      (fun z ↦ smoothHingeLoss ((z.2 : ℝ) * dotProduct β z.1)) =
      ((∫ z, smoothHingeLoss ((z.2 : ℝ) * dotProduct β z.1) ∂P_N +
        dualNorm e β * δ : ℝ) : EReal) := by
  simpa using wdroWorstCase_comp_binaryFeatureCost_one e Z_data hμ hδ β zero_lt_one
    lipschitzWith_smoothHingeLoss (isAsymptoticallyTightSlope_smoothHingeLoss _)

/-- **Truncated pinball binary classification WDRO equivalence (`ℝ` form)** for `τ₁ ∈ [0, 1]` and
`0 ≤ τ₂`. -/
theorem wdroWorstCaseReal_truncatedPinballLoss_binaryFeatureCost {τ₁ τ₂ δ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : 0 ≤ τ₂) (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (binaryFeatureCost e) 1 P_N δ
      (fun z ↦ truncatedPinballLoss τ₁ τ₂ ((z.2 : ℝ) * dotProduct β z.1)) =
      ∫ z, truncatedPinballLoss τ₁ τ₂ ((z.2 : ℝ) * dotProduct β z.1) ∂P_N + dualNorm e β * δ := by
  simpa using wdroWorstCaseReal_comp_binaryFeatureCost_one e Z_data hμ hδ β zero_lt_one
    (lipschitzWith_truncatedPinballLoss hτ₁ hτ₂)
    (isAsymptoticallyTightSlope_truncatedPinballLoss τ₁ τ₂ _)

/-- **Truncated pinball binary classification WDRO equivalence (`EReal` form)** for `τ₁ ∈ [0, 1]`
and `0 ≤ τ₂`. -/
theorem wdroWorstCase_truncatedPinballLoss_binaryFeatureCost {τ₁ τ₂ δ : ℝ}
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : 0 ≤ τ₂) (hδ : 0 < δ) (β : Fin n → ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (binaryFeatureCost e) 1 P_N δ
      (fun z ↦ truncatedPinballLoss τ₁ τ₂ ((z.2 : ℝ) * dotProduct β z.1)) =
      ((∫ z, truncatedPinballLoss τ₁ τ₂ ((z.2 : ℝ) * dotProduct β z.1) ∂P_N +
        dualNorm e β * δ : ℝ) : EReal) := by
  simpa using wdroWorstCase_comp_binaryFeatureCost_one e Z_data hμ hδ β zero_lt_one
    (lipschitzWith_truncatedPinballLoss hτ₁ hτ₂)
    (isAsymptoticallyTightSlope_truncatedPinballLoss τ₁ τ₂ _)

end FiniteDimNonlinearEquivalences

end NonlinearBinaryClassification

end Papers.arxiv_2402_03942
