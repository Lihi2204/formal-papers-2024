module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v1),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.CovarianceOperator
public import PaperLib.Analysis.OperatorDilation.NaimarkDilation

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.RankOne

/-!
# Positive Operator-Valued Measures and Operator Kernels (`arXiv:2407.11846v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 3 of Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in
Non-Commutative Probability"* (`arXiv:2407.11846v1`, `qpoly.tex`).

## Mathematical Overview

1. **Weak measurability and trace-class covariance operators**: for weakly measurable Hilbert
   space-valued fields `F, G : S → H` into a separable complex Hilbert space `H`, `s ↦ ‖F s‖` and
   `s ↦ ⟪F₁ s, F₂ s⟫_ℂ` are measurable. Under `∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ < ⊤` and
   `∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ < ⊤`, the rank-one ket-bra integrand
   `s ↦ InnerProductSpace.rankOne ℂ (G s) (F s)` is Bochner integrable in `H →L[ℂ] H`, its Bochner
   integral equals `OperatorDilation.covarianceOperator μ F G`, and the covariance operator is of
   trace class with canonical trace `∫ s, ⟪F s, G s⟫_ℂ ∂μ`.
2. **Projection-valued measures (PVMs) and positive operator-valued measures (POVMs)**: complete
   axiomatic characterizations of `TauCeti.ProjValMeasure S H` and
   `OperatorDilation.PosOpValMeasure S H` in terms of strong operator topology `σ`-additivity,
   weak `σ`-additivity, and polarized scalar complex measures, together with Naimark's dilation
   theorem `Q(A) = V† P(A) V`.
3. **Operator-valued positive semidefinite kernels and non-commutative Radon–Nikodym derivatives**:
   finite quadratic-form and RKHS factorization characterizations `K(s, t) = V_s† V_t`, the kernel
   Loewner order `L ≤ K` and unique contractive positive self-adjoint Radon–Nikodym derivative
   `Γ = dL / dK` satisfying `L(s, t) = V_s† Γ V_t`, and the RKHS realization of Naimark dilation via
   the intersection kernel `K(A, B) = Q(A ∩ B)`.

## Main declarations

- `Papers.arxiv_2407_11846.weaklyMeasurable_iff`,
  `Papers.arxiv_2407_11846.weaklyMeasurable_measurable_norm`,
  `Papers.arxiv_2407_11846.weaklyMeasurable_measurable_inner`,
  `Papers.arxiv_2407_11846.weaklyMeasurable_aestronglyMeasurable`:
  weak measurability and measurability of norms and inner products on separable Hilbert spaces.
- `Papers.arxiv_2407_11846.covarianceOperator_apply_eq`,
  `Papers.arxiv_2407_11846.covarianceOperator_apply_of_lintegral`,
  `Papers.arxiv_2407_11846.inner_covarianceOperator_eq`,
  `Papers.arxiv_2407_11846.covarianceRankOneIntegrand_apply`,
  `Papers.arxiv_2407_11846.operatorTrace_covarianceRankOneIntegrand`,
  `Papers.arxiv_2407_11846.covarianceOperator_eq_bochner_integral_rankOne`,
  `Papers.arxiv_2407_11846.integrable_inner_of_lintegral_lt_top`,
  `Papers.arxiv_2407_11846.covarianceOperator_traceClass_and_trace_of_lintegral`,
  `Papers.arxiv_2407_11846.covarianceOperator_traceClass_and_trace`,
  `Papers.arxiv_2407_11846.exists_covarianceOperator_lp_witness`:
  ket-bra Bochner representation, trace-class membership, trace formula, and `ℓ²(ℕ, ℂ)` witness.
- `Papers.arxiv_2407_11846.pvm_empty_and_univ`, `Papers.arxiv_2407_11846.pvm_sq_and_adjoint`,
  `Papers.arxiv_2407_11846.pvm_inter_eq_mul`, `Papers.arxiv_2407_11846.pvm_sot_sigma_additive`,
  `Papers.arxiv_2407_11846.pvm_weak_sigma_additive`,
  `Papers.arxiv_2407_11846.pvm_scalar_complexMeasure`,
  `Papers.arxiv_2407_11846.IsProjValMeasureAxioms`,
  `Papers.arxiv_2407_11846.projValMeasureOfSOT`,
  `Papers.arxiv_2407_11846.isProjValMeasureAxioms_iff_exists_projValMeasure`:
  defining properties and converse SOT constructor for projection-valued measures.
- `Papers.arxiv_2407_11846.povm_empty_and_univ`,
  `Papers.arxiv_2407_11846.povm_isPositive_and_selfAdjoint`,
  `Papers.arxiv_2407_11846.povm_sot_sigma_additive`,
  `Papers.arxiv_2407_11846.povm_weak_sigma_additive`,
  `Papers.arxiv_2407_11846.povm_scalar_complexMeasure`,
  `Papers.arxiv_2407_11846.IsPosOpValMeasureAxioms`,
  `Papers.arxiv_2407_11846.posOpValMeasureOfSOT`,
  `Papers.arxiv_2407_11846.isPosOpValMeasureAxioms_iff_exists_posOpValMeasure`,
  `Papers.arxiv_2407_11846.exists_nonProjective_qubit_povm`,
  `Papers.arxiv_2407_11846.naimark_dilation_povm`:
  defining properties, SOT constructor, non-projective witness, and Naimark dilation for POVMs.
- `Papers.arxiv_2407_11846.operatorKernel_posSemidef_iff_sum`,
  `Papers.arxiv_2407_11846.rkhs_kernelFactorization`,
  `Papers.arxiv_2407_11846.exists_rkhs_factorization_of_posSemidef`,
  `Papers.arxiv_2407_11846.operatorKernel_posSemidef_iff_exists_factorization`,
  `Papers.arxiv_2407_11846.operatorKernel_le_iff_sum`,
  `Papers.arxiv_2407_11846.operatorKernel_le_iff_exists_radonNikodym`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_properties`,
  `Papers.arxiv_2407_11846.existsUnique_radonNikodymDeriv`,
  `Papers.arxiv_2407_11846.povm_interKernel_posSemidef`,
  `Papers.arxiv_2407_11846.naimark_dilation_rkhs`:
  operator-valued RKHS factorization, non-commutative Radon–Nikodym theorem, and intersection-kernel
  realization of Naimark dilation.

## Source correspondence

Corresponds to Section 3 (`\label{sec:3}`, lines 250–446) of
`qpoly.tex` (`arXiv:2407.11846v1`):
- Lines 273–284: `weaklyMeasurable_iff`, `weaklyMeasurable_measurable_norm`,
  `weaklyMeasurable_measurable_inner`, and `weaklyMeasurable_aestronglyMeasurable`.
- Lines 285–327 (Remark 3.1 `\label{rem:b1}`, Proposition 3.2 `\label{eq:BB2}`):
  `covarianceOperator_apply_eq`, `covarianceOperator_apply_of_lintegral`,
  `inner_covarianceOperator_eq`, `covarianceRankOneIntegrand_apply`,
  `operatorTrace_covarianceRankOneIntegrand`, `covarianceOperator_eq_bochner_integral_rankOne`,
  `covarianceOperator_traceClass_and_trace_of_lintegral`, and
  `covarianceOperator_traceClass_and_trace`.
- Lines 328–355 (Definition 3.3 `\label{def:pvm}`): `pvm_empty_and_univ`, `pvm_sq_and_adjoint`,
  `pvm_inter_eq_mul`, `pvm_sot_sigma_additive`, `pvm_weak_sigma_additive`,
  `pvm_scalar_complexMeasure`, `IsProjValMeasureAxioms`, `projValMeasureOfSOT`, and
  `isProjValMeasureAxioms_iff_exists_projValMeasure`.
- Lines 357–385 (Definition 3.4 and Theorem 3.5 `\label{thm:B5}`): `povm_empty_and_univ`,
  `povm_isPositive_and_selfAdjoint`, `povm_sot_sigma_additive`, `IsPosOpValMeasureAxioms`,
  `posOpValMeasureOfSOT`, `isPosOpValMeasureAxioms_iff_exists_posOpValMeasure`, and
  `naimark_dilation_povm`.
- Lines 390–446 (Theorem 3.6 `\label{thm:c6}`,
  Remark 3.7 `\label{rem:3-7}`):
  `operatorKernel_posSemidef_iff_sum`, `rkhs_kernelFactorization`,
  `exists_rkhs_factorization_of_posSemidef`,
  `operatorKernel_posSemidef_iff_exists_factorization`, `operatorKernel_le_iff_sum`,
  `operatorKernel_le_iff_exists_radonNikodym`, `radonNikodymDeriv_properties`,
  `existsUnique_radonNikodymDeriv`, `povm_interKernel_posSemidef`, and `naimark_dilation_rkhs`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Function Topology TopologicalSpace OperatorDilation
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate lp

namespace Papers.arxiv_2407_11846

/-! ### Weak measurability and measurable norm / inner product -/

section WeakMeasurability

variable {S H : Type*} [MeasurableSpace S] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weak measurability of `F : S → H` means that `s ↦ ⟪h, F s⟫_ℂ` is measurable for every
`h : H`. -/
theorem weaklyMeasurable_iff (F : S → H) :
    IsWeaklyMeasurable F ↔ ∀ h : H, Measurable fun s ↦ ⟪h, F s⟫_ℂ :=
  OperatorDilation.isWeaklyMeasurable_iff F

/-- On a separable complex Hilbert space, weak measurability implies `μ`-almost everywhere strong
measurability for every measure `μ`. -/
theorem weaklyMeasurable_aestronglyMeasurable [SeparableSpace H] {F : S → H}
    (hF : IsWeaklyMeasurable F) (μ : Measure S) :
    AEStronglyMeasurable F μ :=
  hF.aestronglyMeasurable μ

/-- For any weakly measurable map `F : S → H` into a separable complex Hilbert space, the pointwise
norm `s ↦ ‖F s‖` is measurable. -/
theorem weaklyMeasurable_measurable_norm [CompleteSpace H] [SeparableSpace H] {F : S → H}
    (hF : IsWeaklyMeasurable F) :
    Measurable fun s ↦ ‖F s‖ :=
  hF.measurable_norm

/-- For any two weakly measurable maps `F₁, F₂ : S → H` into a separable complex Hilbert space, the
pointwise inner product `s ↦ ⟪F₁ s, F₂ s⟫_ℂ` is measurable. -/
theorem weaklyMeasurable_measurable_inner [CompleteSpace H] [SeparableSpace H] {F₁ F₂ : S → H}
    (hF₁ : IsWeaklyMeasurable F₁) (hF₂ : IsWeaklyMeasurable F₂) :
    Measurable fun s ↦ ⟪F₁ s, F₂ s⟫_ℂ :=
  hF₁.measurable_inner hF₂

end WeakMeasurability

/-! ### Covariance operators and ket-bra trace formula -/

section CovarianceOperator

variable {S H : Type*} [MeasurableSpace S] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise evaluation formula `C(φ) = ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ` for the covariance operator of
weakly measurable square-integrable fields into a separable complex inner product space. -/
theorem covarianceOperator_apply_eq {μ : Measure S} [SeparableSpace H] {F G : S → H}
    (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) (φ : H) :
    covarianceOperator μ F G φ = ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ :=
  OperatorDilation.covarianceOperator_apply hF hG hF2 hG2 φ

/-- Pointwise evaluation formula `C(φ) = ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ` under finiteness of the
Lebesgue square-norm integrals `∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ < ⊤` and `∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ < ⊤`. -/
theorem covarianceOperator_apply_of_lintegral {μ : Measure S} [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF_lt : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤) (hG_lt : (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) < ⊤) (φ : H) :
    covarianceOperator μ F G φ = ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ :=
  OperatorDilation.covarianceOperator_apply hF hG
    (integrable_sq_norm_of_lintegral_lt_top μ hF hF_lt)
    (integrable_sq_norm_of_lintegral_lt_top μ hG hG_lt) φ

/-- Weak (Pettis) sesquilinear integral characterization of the covariance operator:
`⟪ψ, C φ⟫_ℂ = ∫ s, ⟪ψ, G s⟫_ℂ * ⟪F s, φ⟫_ℂ ∂μ`. -/
theorem inner_covarianceOperator_eq {μ : Measure S} [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF_lt : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤) (hG_lt : (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) < ⊤) (ψ φ : H) :
    ⟪ψ, covarianceOperator μ F G φ⟫_ℂ = ∫ s, ⟪ψ, G s⟫_ℂ * ⟪F s, φ⟫_ℂ ∂μ :=
  OperatorDilation.inner_covarianceOperator hF hG
    (integrable_sq_norm_of_lintegral_lt_top μ hF hF_lt)
    (integrable_sq_norm_of_lintegral_lt_top μ hG hG_lt) ψ φ

omit [MeasurableSpace S] in
/-- Pointwise action of the rank-one ket-bra operator `|G(s)⟩⟨F(s)|`:
`InnerProductSpace.rankOne ℂ (G s) (F s) φ = ⟪F s, φ⟫_ℂ • G s`. -/
theorem covarianceRankOneIntegrand_apply (F G : S → H) (s : S) (φ : H) :
    InnerProductSpace.rankOne ℂ (G s) (F s) φ = ⟪F s, φ⟫_ℂ • G s :=
  InnerProductSpace.rankOne_apply (G s) (F s) φ

omit [MeasurableSpace S] in
/-- Pointwise operator trace of the rank-one ket-bra integrand `|G(s)⟩⟨F(s)|`:
`(InnerProductSpace.rankOne ℂ (G s) (F s)).operatorTrace = ⟪F s, G s⟫_ℂ`. -/
theorem operatorTrace_covarianceRankOneIntegrand [CompleteSpace H] (F G : S → H) (s : S) :
    (InnerProductSpace.rankOne ℂ (G s) (F s)).operatorTrace = ⟪F s, G s⟫_ℂ :=
  ContinuousLinearMap.operatorTrace_rankOne (G s) (F s)

omit [MeasurableSpace S] in
private lemma norm_rankOne_le_half_add_sq (u v : H) :
    ‖InnerProductSpace.rankOne ℂ v u‖ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hle_mul : ‖InnerProductSpace.rankOne ℂ v u‖ ≤ ‖v‖ * ‖u‖ := by
    refine (InnerProductSpace.rankOne ℂ v u).opNorm_le_bound
      (mul_nonneg (norm_nonneg v) (norm_nonneg u)) fun φ ↦ ?_
    rw [InnerProductSpace.rankOne_apply, norm_smul]
    calc ‖⟪u, φ⟫_ℂ‖ * ‖v‖
        ≤ (‖u‖ * ‖φ‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) u φ) (norm_nonneg v)
      _ = ‖v‖ * ‖u‖ * ‖φ‖ := by ring
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Operator-valued Bochner representation of the covariance operator: when `F, G : S → H` are
weakly measurable into a separable complex Hilbert space with finite square-norm Lebesgue integrals,
the ket-bra operator field `s ↦ InnerProductSpace.rankOne ℂ (G s) (F s)` is Bochner integrable in
`H →L[ℂ] H` and its Bochner integral equals `covarianceOperator μ F G`. -/
theorem covarianceOperator_eq_bochner_integral_rankOne {μ : Measure S} [CompleteSpace H]
    [SeparableSpace H] {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF_lt : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤) (hG_lt : (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) < ⊤) :
    Integrable (fun s ↦ InnerProductSpace.rankOne ℂ (G s) (F s)) μ ∧
      covarianceOperator μ F G = ∫ s, InnerProductSpace.rankOne ℂ (G s) (F s) ∂μ := by
  have hF2 := integrable_sq_norm_of_lintegral_lt_top μ hF hF_lt
  have hG2 := integrable_sq_norm_of_lintegral_lt_top μ hG hG_lt
  have hmeas : AEStronglyMeasurable (fun s ↦ InnerProductSpace.rankOne ℂ (G s) (F s)) μ :=
    (hG.aestronglyMeasurable μ).rankOne (hF.aestronglyMeasurable μ)
  have hdom : Integrable (fun s ↦ (1 / 2 : ℝ) * (‖F s‖ ^ 2 + ‖G s‖ ^ 2)) μ :=
    (hF2.add hG2).const_mul (1 / 2)
  have hint : Integrable (fun s ↦ InnerProductSpace.rankOne ℂ (G s) (F s)) μ :=
    hdom.mono' hmeas (Filter.Eventually.of_forall fun s ↦ norm_rankOne_le_half_add_sq (F s) (G s))
  refine ⟨hint, ?_⟩
  ext φ
  rw [covarianceOperator_apply_eq hF hG hF2 hG2 φ, ContinuousLinearMap.integral_apply hint φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (InnerProductSpace.rankOne_apply (G s) (F s) φ).symm

/-- Bochner integrability of the pointwise inner product `s ↦ ⟪F s, G s⟫_ℂ` for weakly measurable
fields satisfying `∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ < ⊤` and `∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ < ⊤`. -/
theorem integrable_inner_of_lintegral_lt_top {μ : Measure S} [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF_lt : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤) (hG_lt : (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) < ⊤) :
    Integrable (fun s ↦ ⟪F s, G s⟫_ℂ) μ := by
  have hF2 := integrable_sq_norm_of_lintegral_lt_top μ hF hF_lt
  have hG2 := integrable_sq_norm_of_lintegral_lt_top μ hG hG_lt
  have hdom : Integrable (fun s ↦ (1 / 2 : ℝ) * (‖F s‖ ^ 2 + ‖G s‖ ^ 2)) μ :=
    (hF2.add hG2).const_mul (1 / 2)
  refine hdom.mono' (hF.measurable_inner hG).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (F s) (G s)
  nlinarith [sq_nonneg (‖F s‖ - ‖G s‖)]

/-- Trace-class membership and canonical trace formula for `covarianceOperator μ F G` under
finiteness of the square-norm Lebesgue integrals `∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ < ⊤` and
`∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ < ⊤`. -/
theorem covarianceOperator_traceClass_and_trace_of_lintegral {μ : Measure S} [CompleteSpace H]
    [SeparableSpace H] {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF_lt : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤) (hG_lt : (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) < ⊤) :
    covarianceOperator μ F G ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      Integrable (fun s ↦ ⟪F s, G s⟫_ℂ) μ ∧
      (covarianceOperator μ F G).operatorTrace = ∫ s, ⟪F s, G s⟫_ℂ ∂μ := by
  have hF2 := integrable_sq_norm_of_lintegral_lt_top μ hF hF_lt
  have hG2 := integrable_sq_norm_of_lintegral_lt_top μ hG hG_lt
  exact ⟨covarianceOperator_mem_traceClass hF hG hF2 hG2,
    integrable_inner_of_lintegral_lt_top hF hG hF_lt hG_lt,
    operatorTrace_covarianceOperator hF hG hF2 hG2⟩

/-- Trace-class membership and canonical trace formula for `covarianceOperator μ F G` under
Bochner integrability of `s ↦ ‖F s‖ ^ 2` and `s ↦ ‖G s‖ ^ 2`. -/
theorem covarianceOperator_traceClass_and_trace {μ : Measure S} [CompleteSpace H]
    [SeparableSpace H] {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    covarianceOperator μ F G ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      Integrable (fun s ↦ ⟪F s, G s⟫_ℂ) μ ∧
      (covarianceOperator μ F G).operatorTrace = ∫ s, ⟪F s, G s⟫_ℂ ∂μ := by
  have hdom : Integrable (fun s ↦ (1 / 2 : ℝ) * (‖F s‖ ^ 2 + ‖G s‖ ^ 2)) μ :=
    (hF2.add hG2).const_mul (1 / 2)
  have hint_in : Integrable (fun s ↦ ⟪F s, G s⟫_ℂ) μ :=
    hdom.mono' (hF.measurable_inner hG).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (F s) (G s)
        nlinarith [sq_nonneg (‖F s‖ - ‖G s‖)])
  exact ⟨covarianceOperator_mem_traceClass hF hG hF2 hG2, hint_in,
    operatorTrace_covarianceOperator hF hG hF2 hG2⟩

/-- Infinite-dimensional witness on `ℓ²(ℕ, ℂ)` with counting measure: there exists a weakly
measurable field `F : ℕ → ℓ²(ℕ, ℂ)` with `∫⁻ n, ‖F n‖ₑ ^ 2 ∂Measure.count < ⊤` whose covariance
operator is nonzero, belongs to the trace-class ideal, equals the Bochner integral of its ket-bra
rank-one projections, and has operator trace `4 / 3`. -/
theorem exists_covarianceOperator_lp_witness :
    ∃ F : ℕ → ℓ^2(ℕ, ℂ),
      IsWeaklyMeasurable F ∧
      (∫⁻ n : ℕ, ‖F n‖ₑ ^ 2 ∂Measure.count) < ⊤ ∧
      covarianceOperator Measure.count F F ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      covarianceOperator Measure.count F F =
        ∫ n : ℕ, InnerProductSpace.rankOne ℂ (F n) (F n) ∂Measure.count ∧
      (covarianceOperator Measure.count F F).operatorTrace = (4 / 3 : ℂ) ∧
      covarianceOperator Measure.count F F ≠ 0 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : SeparableSpace ℓ^2(ℕ, ℂ) := lp.separableSpace ENNReal.ofNat_ne_top
  obtain ⟨F, hF_meas, hF2, hmem, htr, hne⟩ :=
    OperatorDilation.exists_covarianceOperator_traceClass_witness
  have hF_lt : (∫⁻ n : ℕ, ‖F n‖ₑ ^ 2 ∂Measure.count) < ⊤ := by
    have heq : (fun n : ℕ ↦ ‖F n‖ₑ ^ 2) = fun n : ℕ ↦ ENNReal.ofReal (‖F n‖ ^ 2) :=
      funext fun n ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hF2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact ⟨F, hF_meas, hF_lt, hmem,
    (covarianceOperator_eq_bochner_integral_rankOne hF_meas hF_meas hF_lt hF_lt).2, htr, hne⟩

end CovarianceOperator

/-! ### Projection-valued measures (PVMs) -/

section ProjValMeasure

variable {S H : Type*} [MeasurableSpace S] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Normalization of a projection-valued measure on the empty set and the whole space:
`P(∅) = 0` and `P(S) = id`. -/
theorem pvm_empty_and_univ (P : TauCeti.ProjValMeasure S H) :
    P.proj ∅ MeasurableSet.empty = 0 ∧
      P.proj Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H :=
  ⟨P.proj_empty, P.proj_univ⟩

/-- Idempotence and self-adjointness of every PVM projection:
`P(A) * P(A) = P(A)` and `P(A)† = P(A)`. -/
theorem pvm_sq_and_adjoint (P : TauCeti.ProjValMeasure S H) (A : Set S) (hA : MeasurableSet A) :
    P.proj A hA * P.proj A hA = P.proj A hA ∧ (P.proj A hA).adjoint = P.proj A hA :=
  ⟨P.proj_idem A hA, (P.isSelfAdjoint_proj A hA).adjoint_eq⟩

/-- Multiplicativity of a projection-valued measure on intersections:
`P(A ∩ B) = P(A) * P(B)`. -/
theorem pvm_inter_eq_mul (P : TauCeti.ProjValMeasure S H) (A B : Set S) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    P.proj (A ∩ B) (hA.inter hB) = P.proj A hA * P.proj B hB :=
  (P.proj_inter A B hA hB).symm

/-- Strong operator topology `σ`-additivity of a projection-valued measure on pairwise disjoint
measurable sets. -/
theorem pvm_sot_sigma_additive (P : TauCeti.ProjValMeasure S H) {A : ℕ → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) (φ : H) :
    HasSum (fun i ↦ P.proj (A i) (hA i) φ) (P.proj (⋃ i, A i) (MeasurableSet.iUnion hA) φ) :=
  P.hasSum_proj_of_pairwise_disjoint hA hdisj φ

/-- Weak operator topology `σ`-additivity of a projection-valued measure: for pairwise disjoint
measurable sets `A i` and all `h, k ∈ H`,
`∑' i, ⟪h, P(A i) k⟫_ℂ = ⟪h, P(⋃ i, A i) k⟫_ℂ` in the sense of `HasSum`. -/
theorem pvm_weak_sigma_additive (P : TauCeti.ProjValMeasure S H) {A : ℕ → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) (h k : H) :
    HasSum (fun i ↦ ⟪h, P.proj (A i) (hA i) k⟫_ℂ)
      ⟪h, P.proj (⋃ i, A i) (MeasurableSet.iUnion hA) k⟫_ℂ :=
  P.toPosOpValMeasure.hasSum_inner_op_of_pairwise_disjoint hA hdisj h k

/-- Polarized matrix elements `A ↦ ⟪h, P(A) k⟫_ℂ` of a projection-valued measure form a genuine
countably additive scalar `ComplexMeasure` on `(S, MeasurableSpace S)`. -/
theorem pvm_scalar_complexMeasure (P : TauCeti.ProjValMeasure S H) (h k : H) (A : Set S)
    (hA : MeasurableSet A) :
    P.toPosOpValMeasure.polarizedComplexMeasure h k A = ⟪h, P.proj A hA k⟫_ℂ := by
  rw [P.toPosOpValMeasure.polarizedComplexMeasure_apply h k A hA, P.toPosOpValMeasure_op]

/-- Textbook strong-operator-topology axioms for a projection-valued measure on `(S, ℬ_S)`:
(1) `Q(∅) = 0` and `Q(S) = I`, (2) `Q(A)² = Q(A)† = Q(A)`, (3) `Q(A ∩ B) = Q(A) Q(B)`, and
(4) strong operator topology `σ`-additivity on pairwise disjoint measurable sets. -/
def IsProjValMeasureAxioms (op : ∀ A : Set S, MeasurableSet A → (H →L[ℂ] H)) : Prop :=
  (op ∅ MeasurableSet.empty = 0 ∧ op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H) ∧
    (∀ (A : Set S) (hA : MeasurableSet A),
      op A hA * op A hA = op A hA ∧ (op A hA).adjoint = op A hA) ∧
    (∀ (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B),
      op (A ∩ B) (hA.inter hB) = op A hA * op B hB) ∧
    (∀ (A : ℕ → Set S) (hA : ∀ i, MeasurableSet (A i)),
      Pairwise (Disjoint on A) → ∀ φ : H,
        HasSum (fun i ↦ op (A i) (hA i) φ) (op (⋃ i, A i) (MeasurableSet.iUnion hA) φ))

/-- Definitional characterization of `IsProjValMeasureAxioms`. -/
theorem isProjValMeasureAxioms_def (op : ∀ A : Set S, MeasurableSet A → (H →L[ℂ] H)) :
    IsProjValMeasureAxioms op =
      ((op ∅ MeasurableSet.empty = 0 ∧
          op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H) ∧
        (∀ (A : Set S) (hA : MeasurableSet A),
          op A hA * op A hA = op A hA ∧ (op A hA).adjoint = op A hA) ∧
        (∀ (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B),
          op (A ∩ B) (hA.inter hB) = op A hA * op B hB) ∧
        (∀ (A : ℕ → Set S) (hA : ∀ i, MeasurableSet (A i)),
          Pairwise (Disjoint on A) → ∀ φ : H,
            HasSum (fun i ↦ op (A i) (hA i) φ) (op (⋃ i, A i) (MeasurableSet.iUnion hA) φ))) := by
  rfl

/-- Characterization of `IsProjValMeasureAxioms`. -/
@[simp]
theorem isProjValMeasureAxioms_iff (op : ∀ A : Set S, MeasurableSet A → (H →L[ℂ] H)) :
    IsProjValMeasureAxioms op ↔
      (op ∅ MeasurableSet.empty = 0 ∧
          op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H) ∧
        (∀ (A : Set S) (hA : MeasurableSet A),
          op A hA * op A hA = op A hA ∧ (op A hA).adjoint = op A hA) ∧
        (∀ (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B),
          op (A ∩ B) (hA.inter hB) = op A hA * op B hB) ∧
        (∀ (A : ℕ → Set S) (hA : ∀ i, MeasurableSet (A i)),
          Pairwise (Disjoint on A) → ∀ φ : H,
            HasSum (fun i ↦ op (A i) (hA i) φ) (op (⋃ i, A i) (MeasurableSet.iUnion hA) φ)) := by
  rfl

/-- Converse constructor building a canonical `TauCeti.ProjValMeasure S H` from any operator-valued
set function satisfying `IsProjValMeasureAxioms`. -/
noncomputable def projValMeasureOfSOT (op : ∀ A : Set S, MeasurableSet A → (H →L[ℂ] H))
    (hop : IsProjValMeasureAxioms op) : TauCeti.ProjValMeasure S H :=
  OperatorDilation.projValMeasureOfWeakCountablyAdditive op hop.1.2
    (fun A B hA hB ↦ (hop.2.2.1 A B hA hB).symm)
    (fun A hA ↦ ContinuousLinearMap.isSelfAdjoint_iff'.mpr (hop.2.1 A hA).2)
    (fun A hA hdisj ξ ↦ (innerSL ℂ ξ).hasSum (hop.2.2.2 A hA hdisj ξ))

/-- Evaluating `projValMeasureOfSOT` on any measurable set recovers `op`. -/
@[simp]
theorem projValMeasureOfSOT_proj (op : ∀ A : Set S, MeasurableSet A → (H →L[ℂ] H))
    (hop : IsProjValMeasureAxioms op) (A : Set S) (hA : MeasurableSet A) :
    (projValMeasureOfSOT op hop).proj A hA = op A hA := by
  rfl

/-- Exact equivalence between the four SOT axioms for a projection-valued measure and
realizability by a `TauCeti.ProjValMeasure S H`. -/
theorem isProjValMeasureAxioms_iff_exists_projValMeasure
    (op : ∀ A : Set S, MeasurableSet A → (H →L[ℂ] H)) :
    IsProjValMeasureAxioms op ↔
      ∃ P : TauCeti.ProjValMeasure S H,
        ∀ (A : Set S) (hA : MeasurableSet A), P.proj A hA = op A hA := by
  refine ⟨fun hop ↦ ⟨projValMeasureOfSOT op hop, fun A hA ↦ by rfl⟩, ?_⟩
  rintro ⟨P, hP⟩
  have heq : op = P.proj := funext₂ fun A hA ↦ (hP A hA).symm
  subst heq
  exact ⟨pvm_empty_and_univ P, pvm_sq_and_adjoint P, pvm_inter_eq_mul P,
    fun A hA hdisj φ ↦ pvm_sot_sigma_additive P hA hdisj φ⟩

end ProjValMeasure

/-! ### Positive operator-valued measures (POVMs) and Naimark dilation -/

section PosOpValMeasure

universe u v

variable {S : Type u} [MeasurableSpace S] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normalization of a POVM on the empty set and the whole space: `Q(∅) = 0` and `Q(S) = id`. -/
theorem povm_empty_and_univ (Q : PosOpValMeasure S H) :
    Q.op ∅ MeasurableSet.empty = 0 ∧
      Q.op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H :=
  ⟨Q.op_empty, Q.op_univ⟩

/-- Positivity and self-adjointness of every measurable-set operator `Q(E)` of a POVM. -/
theorem povm_isPositive_and_selfAdjoint (Q : PosOpValMeasure S H) (E : Set S)
    (hE : MeasurableSet E) :
    (Q.op E hE).IsPositive ∧ IsSelfAdjoint (Q.op E hE) ∧ 0 ≤ Q.op E hE :=
  ⟨Q.isPositive_op E hE, Q.isSelfAdjoint_op E hE, Q.op_nonneg E hE⟩

/-- Strong operator topology `σ`-additivity of a POVM on pairwise disjoint measurable sets. -/
theorem povm_sot_sigma_additive (Q : PosOpValMeasure S H) {A : ℕ → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) (φ : H) :
    HasSum (fun i ↦ Q.op (A i) (hA i) φ) (Q.op (⋃ i, A i) (MeasurableSet.iUnion hA) φ) :=
  Q.hasSum_op_of_pairwise_disjoint hA hdisj φ

/-- Weak operator topology `σ`-additivity of a POVM on pairwise disjoint measurable sets. -/
theorem povm_weak_sigma_additive (Q : PosOpValMeasure S H) {A : ℕ → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) (h k : H) :
    HasSum (fun i ↦ ⟪h, Q.op (A i) (hA i) k⟫_ℂ)
      ⟪h, Q.op (⋃ i, A i) (MeasurableSet.iUnion hA) k⟫_ℂ :=
  Q.hasSum_inner_op_of_pairwise_disjoint hA hdisj h k

/-- Polarized matrix elements `E ↦ ⟪h, Q(E) k⟫_ℂ` of a POVM form a countably additive scalar
`ComplexMeasure` on `(S, MeasurableSpace S)`. -/
theorem povm_scalar_complexMeasure (Q : PosOpValMeasure S H) (h k : H) (E : Set S)
    (hE : MeasurableSet E) :
    Q.polarizedComplexMeasure h k E = ⟪h, Q.op E hE k⟫_ℂ :=
  Q.polarizedComplexMeasure_apply h k E hE

omit [CompleteSpace H] in
/-- Textbook strong-operator-topology axioms for a positive operator-valued measure on `(S, ℬ_S)`:
(1) `Q(∅) = 0` and `Q(S) = I`, (2) `Q(E)` is positive (and hence self-adjoint) for every measurable
`E`, and (3) strong operator topology `σ`-additivity on pairwise disjoint measurable sets. -/
def IsPosOpValMeasureAxioms (op : ∀ E : Set S, MeasurableSet E → (H →L[ℂ] H)) : Prop :=
  (op ∅ MeasurableSet.empty = 0 ∧ op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H) ∧
    (∀ (E : Set S) (hE : MeasurableSet E), (op E hE).IsPositive) ∧
    (∀ (A : ℕ → Set S) (hA : ∀ i, MeasurableSet (A i)),
      Pairwise (Disjoint on A) → ∀ φ : H,
        HasSum (fun i ↦ op (A i) (hA i) φ) (op (⋃ i, A i) (MeasurableSet.iUnion hA) φ))

omit [CompleteSpace H] in
/-- Definitional characterization of `IsPosOpValMeasureAxioms`. -/
theorem isPosOpValMeasureAxioms_def (op : ∀ E : Set S, MeasurableSet E → (H →L[ℂ] H)) :
    IsPosOpValMeasureAxioms op =
      ((op ∅ MeasurableSet.empty = 0 ∧
          op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H) ∧
        (∀ (E : Set S) (hE : MeasurableSet E), (op E hE).IsPositive) ∧
        (∀ (A : ℕ → Set S) (hA : ∀ i, MeasurableSet (A i)),
          Pairwise (Disjoint on A) → ∀ φ : H,
            HasSum (fun i ↦ op (A i) (hA i) φ) (op (⋃ i, A i) (MeasurableSet.iUnion hA) φ))) := by
  rfl

omit [CompleteSpace H] in
/-- Characterization of `IsPosOpValMeasureAxioms`. -/
@[simp]
theorem isPosOpValMeasureAxioms_iff (op : ∀ E : Set S, MeasurableSet E → (H →L[ℂ] H)) :
    IsPosOpValMeasureAxioms op ↔
      (op ∅ MeasurableSet.empty = 0 ∧
          op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H) ∧
        (∀ (E : Set S) (hE : MeasurableSet E), (op E hE).IsPositive) ∧
        (∀ (A : ℕ → Set S) (hA : ∀ i, MeasurableSet (A i)),
          Pairwise (Disjoint on A) → ∀ φ : H,
            HasSum (fun i ↦ op (A i) (hA i) φ) (op (⋃ i, A i) (MeasurableSet.iUnion hA) φ)) := by
  rfl

/-- Converse constructor building a canonical `OperatorDilation.PosOpValMeasure S H` from any
operator-valued set function satisfying `IsPosOpValMeasureAxioms`. -/
noncomputable def posOpValMeasureOfSOT (op : ∀ E : Set S, MeasurableSet E → (H →L[ℂ] H))
    (hop : IsPosOpValMeasureAxioms op) : PosOpValMeasure S H :=
  PosOpValMeasure.ofStrongCountablyAdditive op hop.1.1 hop.1.2 hop.2.1 hop.2.2

/-- Evaluating `posOpValMeasureOfSOT` on any measurable set recovers `op`. -/
@[simp]
theorem posOpValMeasureOfSOT_op (op : ∀ E : Set S, MeasurableSet E → (H →L[ℂ] H))
    (hop : IsPosOpValMeasureAxioms op) (E : Set S) (hE : MeasurableSet E) :
    (posOpValMeasureOfSOT op hop).op E hE = op E hE := by
  rfl

/-- Exact equivalence between the three SOT axioms for a POVM and realizability by an
`OperatorDilation.PosOpValMeasure S H`. -/
theorem isPosOpValMeasureAxioms_iff_exists_posOpValMeasure
    (op : ∀ E : Set S, MeasurableSet E → (H →L[ℂ] H)) :
    IsPosOpValMeasureAxioms op ↔
      ∃ Q : PosOpValMeasure S H, ∀ (E : Set S) (hE : MeasurableSet E), Q.op E hE = op E hE := by
  refine ⟨fun hop ↦ ⟨posOpValMeasureOfSOT op hop, fun E hE ↦ by rfl⟩, ?_⟩
  rintro ⟨Q, hQ⟩
  have heq : op = Q.op := funext₂ fun E hE ↦ (hQ E hE).symm
  subst heq
  exact ⟨povm_empty_and_univ Q, Q.isPositive_op,
    fun A hA hdisj φ ↦ povm_sot_sigma_additive Q hA hdisj φ⟩

/-- Naimark dilation theorem for POVMs: every POVM `Q` on `(S, MeasurableSpace S)` acting on a
complex Hilbert space `H` dilates to a projection-valued measure `P` on a Hilbert space `K` via a
linear isometry `V : H →ₗᵢ[ℂ] K` such that `Q(A) = V† ∘L P(A) ∘L V` for all measurable `A`. -/
theorem naimark_dilation_povm (Q : PosOpValMeasure S H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →ₗᵢ[ℂ] K) (P : TauCeti.ProjValMeasure S K),
      ∀ (A : Set S) (hA : MeasurableSet A),
        Q.op A hA =
          V.toContinuousLinearMap.adjoint ∘L P.proj A hA ∘L V.toContinuousLinearMap := by
  obtain ⟨K, instN, instI, instC, V, P, hdil, _⟩ := Q.exists_naimark_dilation
  exact ⟨K, instN, instI, instC, V, P, fun A hA ↦ (hdil A hA).symm⟩

end PosOpValMeasure

/-- Existence of a genuine non-projective POVM on `Bool` acting on the two-dimensional Hilbert
space `EuclideanSpace ℂ (Fin 2)` (`Q({true})² ≠ Q({true})`). -/
theorem exists_nonProjective_qubit_povm :
    ∃ Q : PosOpValMeasure Bool (EuclideanSpace ℂ (Fin 2)),
      Q.op {true} (MeasurableSet.singleton true) *
        Q.op {true} (MeasurableSet.singleton true) ≠
        Q.op {true} (MeasurableSet.singleton true) :=
  OperatorDilation.exists_nonProjective_posOpValMeasure_witness

/-! ### Operator-valued positive kernels and non-commutative Radon–Nikodym theorem -/

section OperatorKernels

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite quadratic-form characterization of positive semidefinite `ℒ(H)`-valued kernels:
`K : Matrix S S (H →L[ℂ] H)` is positive semidefinite if and only if
`0 ≤ ∑ i, ∑ j, ⟪h i, K (s i) (s j) (h j)⟫_ℂ` for all finite families `s : Fin n → S` and
`h : Fin n → H`. -/
theorem operatorKernel_posSemidef_iff_sum (K : Matrix S S (H →L[ℂ] H)) :
    K.PosSemidef ↔
      ∀ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ :=
  OperatorDilation.posSemidef_iff_forall_fin K

/-- Canonical RKHS Kolmogorov factorization of an operator-valued positive semidefinite kernel:
on `KernelRKHS hK`, the evaluation-adjoint operators `kernelFactor hK s : H →L[ℂ] KernelRKHS hK`
satisfy `K s t = (kernelFactor hK s)† ∘L kernelFactor hK t`. -/
theorem rkhs_kernelFactorization {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) (s t : S) :
    K s t = (kernelFactor hK s).adjoint ∘L kernelFactor hK t :=
  (OperatorDilation.kernelFactor_adjoint_comp hK s t).symm

/-- Existence of a reproducing kernel Hilbert space `K'` and continuous linear operators
`V : S → H →L[ℂ] K'` factoring an operator-valued positive semidefinite kernel as
`K s t = (V s)† ∘L V t`. -/
theorem exists_rkhs_factorization_of_posSemidef {K : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef) :
    ∃ (K' : Type (max u v)) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K')
      (_ : CompleteSpace K') (_ : RKHS ℂ K' S H) (V : S → H →L[ℂ] K'),
      ∀ s t : S, K s t = (V s).adjoint ∘L V t :=
  ⟨KernelRKHS hK, inferInstance, inferInstance, inferInstance, inferInstance,
    kernelFactor hK, rkhs_kernelFactorization hK⟩

/-- Characterization of `ℒ(H)`-valued positive semidefinite kernels by Gram factorizations
`K(s, t) = V_s† V_t` into a complex Hilbert space `K'`. -/
theorem operatorKernel_posSemidef_iff_exists_factorization (K : Matrix S S (H →L[ℂ] H)) :
    K.PosSemidef ↔
      ∃ (K' : Type (max u v)) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K')
        (_ : CompleteSpace K') (V : S → H →L[ℂ] K'),
        ∀ s t : S, (V s).adjoint ∘L V t = K s t := by
  refine ⟨fun hK ↦ ⟨KernelRKHS hK, inferInstance, inferInstance, inferInstance,
    kernelFactor hK, OperatorDilation.kernelFactor_adjoint_comp hK⟩, ?_⟩
  rintro ⟨K', instN, instI, instC, V, hV⟩
  have heq : K = Matrix.of fun s t ↦ (V s).adjoint ∘L V t := by
    ext s t v
    simp [← hV s t]
  rw [heq]
  exact OperatorDilation.posSemidef_comp_adjoint V

/-- Finite quadratic-form characterization of the Loewner order `L ≤ K` (i.e., `(K - L).PosSemidef`)
on Hermitian operator-valued kernels. -/
theorem operatorKernel_le_iff_sum {K L : Matrix S S (H →L[ℂ] H)} (hK : K.IsHermitian)
    (hL : L.IsHermitian) :
    (K - L).PosSemidef ↔
      ∀ (n : ℕ) (s : Fin n → S) (h : Fin n → H),
        ∑ i : Fin n, ∑ j : Fin n, ⟪h i, L (s i) (s j) (h j)⟫_ℂ ≤
          ∑ i : Fin n, ∑ j : Fin n, ⟪h i, K (s i) (s j) (h j)⟫_ℂ :=
  OperatorDilation.kernel_le_iff_forall_fin hK hL

/-- Non-commutative Radon–Nikodym order characterization for operator-valued positive semidefinite
kernels: `(K - L).PosSemidef` holds if and only if there exists a positive contraction
`Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK` (`0 ≤ Γ ≤ 1`) such that
`L s t = (kernelFactor hK s)† ∘L Γ ∘L kernelFactor hK t` for all `s, t : S`. -/
theorem operatorKernel_le_iff_exists_radonNikodym {K L : Matrix S S (H →L[ℂ] H)}
    (hK : K.PosSemidef) (hL : L.PosSemidef) :
    (K - L).PosSemidef ↔
      ∃ Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK,
        0 ≤ Γ ∧ Γ ≤ 1 ∧
          ∀ s t : S, L s t = (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t := by
  rw [OperatorDilation.posSemidef_sub_iff_exists_radonNikodym hK hL]
  refine exists_congr fun Γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun s t ↦ eq_comm

/-- Positivity, self-adjointness, contractivity, and reproducing sandwich formula for the
canonical non-commutative Radon–Nikodym derivative `Γ = radonNikodymDeriv hK hL hKL` (`dL / dK`). -/
theorem radonNikodymDeriv_properties {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef)
    (hL : L.PosSemidef) (hKL : (K - L).PosSemidef) :
    0 ≤ radonNikodymDeriv hK hL hKL ∧
      radonNikodymDeriv hK hL hKL ≤ 1 ∧
      (radonNikodymDeriv hK hL hKL).IsPositive ∧
      IsSelfAdjoint (radonNikodymDeriv hK hL hKL) ∧
      ∀ s t : S,
        L s t =
          (kernelFactor hK s).adjoint ∘L radonNikodymDeriv hK hL hKL ∘L kernelFactor hK t :=
  ⟨OperatorDilation.radonNikodymDeriv_nonneg hK hL hKL,
    OperatorDilation.radonNikodymDeriv_le_one hK hL hKL,
    OperatorDilation.radonNikodymDeriv_isPositive hK hL hKL,
    OperatorDilation.isSelfAdjoint_radonNikodymDeriv hK hL hKL,
    fun s t ↦ (OperatorDilation.kernelFactor_adjoint_comp_radonNikodymDeriv hK hL hKL s t).symm⟩

/-- Existence and uniqueness of the RKHS Radon–Nikodym operator `Γ = dL / dK` factoring a
dominated positive semidefinite kernel `L ≤ K`. -/
theorem existsUnique_radonNikodymDeriv {K L : Matrix S S (H →L[ℂ] H)} (hK : K.PosSemidef)
    (hL : L.PosSemidef) (hKL : (K - L).PosSemidef) :
    ∃! Γ : KernelRKHS hK →L[ℂ] KernelRKHS hK,
      0 ≤ Γ ∧ Γ ≤ 1 ∧
        ∀ s t : S, (kernelFactor hK s).adjoint ∘L Γ ∘L kernelFactor hK t = L s t :=
  OperatorDilation.existsUnique_radonNikodym_of_posSemidef hK hL hKL

/-- Positive semidefiniteness of the intersection kernel `K(A, B) = Q(A ∩ B)` associated with a
POVM `Q`. -/
theorem povm_interKernel_posSemidef [MeasurableSpace S] (Q : PosOpValMeasure S H) :
    Q.interKernel.PosSemidef ∧
      ∀ A B : {E : Set S // MeasurableSet E},
        Q.interKernel A B = Q.op (A.1 ∩ B.1) (A.2.inter B.2) :=
  ⟨Q.posSemidef_interKernel, Q.interKernel_apply⟩

/-- Canonical RKHS realization of Naimark's dilation theorem via the intersection kernel
`K(A, B) = Q(A ∩ B)`: on `Q.NaimarkSpace = KernelRKHS Q.posSemidef_interKernel`, the isometric
embedding `Q.naimarkIsometry` and projection-valued measure `Q.naimarkPVM` satisfy
`Q(A) = V† P(A) V` with minimal cyclic span. -/
theorem naimark_dilation_rkhs [MeasurableSpace S] (Q : PosOpValMeasure S H) :
    Q.NaimarkSpace = KernelRKHS Q.posSemidef_interKernel ∧
      (∀ (A : Set S) (hA : MeasurableSet A),
        Q.op A hA =
          Q.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
            Q.naimarkPVM.proj A hA ∘L Q.naimarkIsometry.toContinuousLinearMap) ∧
      (Submodule.span ℂ {Q.naimarkPVM.proj A hA (Q.naimarkIsometry h) |
        (A : Set S) (hA : MeasurableSet A) (h : H)}).topologicalClosure = ⊤ :=
  ⟨rfl, fun A hA ↦ (Q.naimark_dilation A hA).symm, Q.naimark_minimal⟩

end OperatorKernels

end Papers.arxiv_2407_11846
