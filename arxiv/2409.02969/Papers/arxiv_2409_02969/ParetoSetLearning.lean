module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Zhang, Liang Zhao,
Yingying Yu, Xi Lin, Yifan Chen, Han Zhao, and Qingfu Zhang, "LibMOON: A
Gradient-based MultiObjective OptimizatioN Library in PyTorch",
arXiv:2409.02969 (v1), https://arxiv.org/abs/2409.02969. Original paper
copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2409_02969/README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2409_02969.Aggregation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gradient-Based MOO Equivalence, Pareto Set Learning, and MOBO Acquisition Functions

This module formalizes the two-step generalized aggregation equivalence for gradient manipulation
methods (Section 3.2), the Pareto Set Learning (PSL) architecture,
training losses, three-factor chain rule, and exact Pareto recovery theorem (Section 3.3, Figure
2 `\label{fig:psl:arch}`), and the
preference-conditional acquisition functions for multiobjective Bayesian optimization (Section
3.4, Table 4 `\label{tab:mobod:acquisition}`) of `arXiv:2409.02969v1`:

- **Gradient descent and two-step generalized aggregation equivalence (Section 3.2,
  lines 241–295)**:
  `mooGradStep` for iterative parameter updates $\theta_{k+1} = \theta_k - \eta d_k$; the
  generalized aggregation function `genAgg` ($\tilde{g}_\lambda(L(\theta)) = \sum_i \tilde{\alpha}_i
  L_i(\theta)$); Fréchet derivative equivalence (`hasFDerivAt_genAgg`, `fderiv_genAgg`) showing
  that backpropagation on `genAgg alpha L` produces the exact dynamic gradient combination
  $\sum_i \tilde{\alpha}_i \nabla L_i(\theta)$; and first-order Pareto criticality consequences
  (`isParetoCritical_of_genAgg_stationary`, `isParetoCritical_of_fderiv_genAgg_eq_zero`,
  `isParetoCritical_of_mem_stdSimplexSet_fderiv_genAgg_eq_zero`).
- **Pareto Set Learning (PSL) architecture, training losses, and three-factor chain rule
  (Section 3.3, lines 299–359)**:
  expected and finite-dataset empirical multitask learning objectives `mtlExpectedObj` and
  `mtlEmpiricalObj` (Figure 2b); pointwise, preference-distribution
  expected, and mini-batch PSL training losses `pslPointwiseLoss`, `pslExpectedLoss`, and
  `pslBatchLoss`; three-factor chain rules (`hasFDerivAt_pslPointwiseLoss`,
  `fderiv_pslPointwiseLoss`, `hasFDerivAt_pslBatchLoss`, `fderiv_pslBatchLoss`); the
  $(1 \times m) \cdot (m \times n) \cdot (n \times D)$ Jacobian product (`pslAlphaRow`,
  `pslChainMatrix_associative`, `pslChainCoord_eq_sum`, `pslChainCoord_eq_linear_comp_single`,
  `fderiv_pslPointwiseLoss_single_eq_chainMatrix`); and exact Pareto recovery theorems
  (`pslExpectedLoss_le_of_pointwise_isMinOn`,
  `pslBatchLoss_isMin_and_isEfficient_of_pointwise_isMinOn`,
  `pslBatchLoss_isMin_and_isEfficient_nonvacuous`).
- **Multiobjective Bayesian optimization (MOBO) preference-conditional acquisition functions
  (Section 3.4, Table 4 `\label{tab:mobod:acquisition}`, lines 362–387)**:
  TLCB (`tlcbAcq`, `tlcbAcq_eq_tcheAgg`, `tlcbAcq_anti_beta`,
  `isWeaklyEfficient_lcb_of_isMinOn_tlcbAcq`) and DirHV-EI (`dirHVEIIntegrand`, `dirHVEIAcq`,
  `dirHVEIIntegrand_nonneg`, `dirHVEIAcq_nonneg`, `dirHVEIIntegrand_eq_hypervolume_singleton`,
  `dirHVEIIntegrand_pos_iff`, `dirHVEIIntegrand_eq_zero_of_not_le`, `dirHVEIIntegrand_eq_zero_iff`,
  `dirHVEIIntegrand_anti_y`, `dirHVEIIntegrand_mono_xi`).

## Main declarations

- `Papers.arxiv_2409_02969.mooGradStep`, `Papers.arxiv_2409_02969.genAgg`,
  `Papers.arxiv_2409_02969.hasFDerivAt_genAgg`, `Papers.arxiv_2409_02969.fderiv_genAgg`,
  `Papers.arxiv_2409_02969.isParetoCritical_of_genAgg_stationary`,
  `Papers.arxiv_2409_02969.isParetoCritical_of_fderiv_genAgg_eq_zero`,
  `Papers.arxiv_2409_02969.isParetoCritical_of_mem_stdSimplexSet_fderiv_genAgg_eq_zero`.
- `Papers.arxiv_2409_02969.mtlExpectedObj`, `Papers.arxiv_2409_02969.mtlEmpiricalObj`,
  `Papers.arxiv_2409_02969.pslPointwiseLoss`, `Papers.arxiv_2409_02969.pslExpectedLoss`,
  `Papers.arxiv_2409_02969.pslBatchLoss`,
  `Papers.arxiv_2409_02969.hasFDerivAt_pslPointwiseLoss`,
  `Papers.arxiv_2409_02969.fderiv_pslPointwiseLoss`,
  `Papers.arxiv_2409_02969.hasFDerivAt_pslBatchLoss`,
  `Papers.arxiv_2409_02969.fderiv_pslBatchLoss`, `Papers.arxiv_2409_02969.pslAlphaRow`,
  `Papers.arxiv_2409_02969.pslChainMatrix_associative`,
  `Papers.arxiv_2409_02969.pslChainCoord_eq_sum`,
  `Papers.arxiv_2409_02969.pslChainCoord_eq_linear_comp_single`,
  `Papers.arxiv_2409_02969.fderiv_pslPointwiseLoss_single_eq_chainMatrix`,
  `Papers.arxiv_2409_02969.pslExpectedLoss_le_of_pointwise_isMinOn`,
  `Papers.arxiv_2409_02969.pslBatchLoss_isMin_and_isEfficient_of_pointwise_isMinOn`,
  `Papers.arxiv_2409_02969.pslBatchLoss_isMin_and_isEfficient_nonvacuous`.
- `Papers.arxiv_2409_02969.tlcbAcq`, `Papers.arxiv_2409_02969.tlcbAcq_eq_tcheAgg`,
  `Papers.arxiv_2409_02969.tlcbAcq_zero_beta`, `Papers.arxiv_2409_02969.tlcbAcq_anti_beta`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_lcb_of_isMinOn_tlcbAcq`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand`, `Papers.arxiv_2409_02969.dirHVEIAcq`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_nonneg`,
  `Papers.arxiv_2409_02969.dirHVEIAcq_nonneg`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_eq_hypervolume_singleton`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_pos_iff`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_eq_zero_of_not_le`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_eq_zero_iff`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_anti_y`,
  `Papers.arxiv_2409_02969.dirHVEIIntegrand_mono_xi`.

## Source correspondence

Anchored to `main.tex`:
- Section 3.2 (`\label{sec:moo_solvers}`, lines 241–295): `mooGradStep`, `genAgg`,
  `hasFDerivAt_genAgg`, `fderiv_genAgg`, `isParetoCritical_of_genAgg_stationary`,
  `isParetoCritical_of_fderiv_genAgg_eq_zero`,
  `isParetoCritical_of_mem_stdSimplexSet_fderiv_genAgg_eq_zero`.
- Section 3.3 (`\label{sec:psl}`, Figure 2 `\label{fig:psl:arch}`,
  lines 299–359): `mtlExpectedObj`, `mtlEmpiricalObj`, `pslPointwiseLoss`, `pslExpectedLoss`,
  `pslBatchLoss`, `hasFDerivAt_pslPointwiseLoss`, `fderiv_pslPointwiseLoss`,
  `hasFDerivAt_pslBatchLoss`, `fderiv_pslBatchLoss`, `pslAlphaRow`, `pslChainMatrix_associative`,
  `pslChainCoord_eq_sum`, `pslChainCoord_eq_linear_comp_single`,
  `fderiv_pslPointwiseLoss_single_eq_chainMatrix`, `pslExpectedLoss_le_of_pointwise_isMinOn`,
  `pslBatchLoss_isMin_and_isEfficient_of_pointwise_isMinOn`,
  `pslBatchLoss_isMin_and_isEfficient_nonvacuous`.
- Section 3.4 (`\label{sec:mobod}`, Table 4 `\label{tab:mobod:acquisition}`, lines 362–387):
  `tlcbAcq`, `tlcbAcq_eq_tcheAgg`, `tlcbAcq_zero_beta`, `tlcbAcq_anti_beta`,
  `isWeaklyEfficient_lcb_of_isMinOn_tlcbAcq`, `dirHVEIIntegrand`, `dirHVEIAcq`,
  `dirHVEIIntegrand_nonneg`, `dirHVEIAcq_nonneg`, `dirHVEIIntegrand_eq_hypervolume_singleton`,
  `dirHVEIIntegrand_pos_iff`, `dirHVEIIntegrand_eq_zero_of_not_le`, `dirHVEIIntegrand_eq_zero_iff`,
  `dirHVEIIntegrand_anti_y`, `dirHVEIIntegrand_mono_xi`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_02969

open Multiobjective

/-! ### Section 3.2: Gradient descent and two-step generalized aggregation equivalence -/

section GeneralizedAggregation

/-- Single gradient descent parameter update `mooGradStep η θ d := θ - η • d` with step size
`η : ℝ`, current decision parameter `θ : Θ`, and updating direction `d : Θ`
(Section 3.2, line 243). -/
def mooGradStep {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ d : Θ) : Θ :=
  θ - η • d

/-- Definitional equality for `Papers.arxiv_2409_02969.mooGradStep`. -/
theorem mooGradStep_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ d : Θ) :
    mooGradStep η θ d = θ - η • d := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.mooGradStep`. -/
@[simp, grind =]
theorem mooGradStep_apply {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ d : Θ) :
    mooGradStep η θ d = θ - η • d := by rfl

/-- A gradient descent step with zero step size `η = 0` leaves `θ` fixed. -/
theorem mooGradStep_zero_eta {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (θ d : Θ) :
    mooGradStep 0 θ d = θ := by
  simp only [mooGradStep_apply, zero_smul, sub_zero]

/-- A gradient descent step along the zero updating direction `d = 0` leaves `θ` fixed. -/
theorem mooGradStep_zero_dir {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ : Θ) :
    mooGradStep η θ 0 = θ := by
  simp only [mooGradStep_apply, smul_zero, sub_zero]

/-- In a module without zero scalar divisors, `mooGradStep η θ d = θ` holds if and only if
`η = 0` or `d = 0`. -/
theorem mooGradStep_eq_self_iff {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    [NoZeroSMulDivisors ℝ Θ] {η : ℝ} {θ d : Θ} :
    mooGradStep η θ d = θ ↔ η = 0 ∨ d = 0 := by
  rw [mooGradStep_apply, sub_eq_self, smul_eq_zero]

/-- The induced generalized aggregation function
`genAgg alpha L θ := ∑ i, alpha i * L θ i` associated with a dynamic weight vector
`alpha : ι → ℝ` in the two-step formulation of gradient manipulation methods
(Section 3.2, line 292). -/
def genAgg {U ι : Type*} [Fintype ι] (alpha : ι → ℝ) (L : U → ι → ℝ) (θ : U) : ℝ :=
  ∑ i, alpha i * L θ i

/-- Definitional equality for `Papers.arxiv_2409_02969.genAgg`. -/
theorem genAgg_def {U ι : Type*} [Fintype ι] (alpha : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    genAgg alpha L θ = ∑ i, alpha i * L θ i := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.genAgg`. -/
@[simp, grind =]
theorem genAgg_apply {U ι : Type*} [Fintype ι] (alpha : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    genAgg alpha L θ = ∑ i, alpha i * L θ i := by rfl

/-- Bridge identifying `genAgg alpha L θ` with `lsAgg alpha L θ` when the dynamic weight vector
`alpha` is held fixed during the backpropagation step. -/
theorem genAgg_eq_lsAgg {U ι : Type*} [Fintype ι] (alpha : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    genAgg alpha L θ = lsAgg alpha L θ := by
  simp only [genAgg_apply, lsAgg_apply]

/-- Bridge identifying `genAgg alpha L θ` with `Multiobjective.weightedObj alpha L θ`. -/
theorem genAgg_eq_weightedObj {U ι : Type*} [Fintype ι] (alpha : ι → ℝ) (L : U → ι → ℝ)
    (θ : U) : genAgg alpha L θ = weightedObj alpha L θ := by
  simp only [genAgg_apply, weightedObj_apply]

/-- **Two-step generalized aggregation Fréchet derivative equivalence** (Section 3.2, line 292):
if each coordinate objective `fun θ' ↦ L θ' i` has Fréchet derivative `B i : Θ →L[ℝ] ℝ` at `θ`,
then the generalized aggregation function `genAgg alpha L` has Fréchet derivative
`∑ i, alpha i • B i` at `θ`. -/
theorem hasFDerivAt_genAgg {Θ ι : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype ι]
    (alpha : ι → ℝ) {L : Θ → ι → ℝ} {B : ι → Θ →L[ℝ] ℝ} {θ : Θ}
    (hL : ∀ i, HasFDerivAt (fun θ' ↦ L θ' i) (B i) θ) :
    HasFDerivAt (genAgg alpha L) (∑ i, alpha i • B i) θ := by
  have hfun : genAgg alpha L = fun θ' ↦ ∑ i, alpha i * L θ' i := by
    ext θ'
    exact genAgg_apply alpha L θ'
  rw [hfun]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hL i).const_mul (alpha i)

/-- **Two-step generalized aggregation `fderiv` formula** (Section 3.2, line 292): when every
coordinate objective `fun θ' ↦ L θ' i` is Fréchet differentiable at `θ`, the Fréchet derivative of
`genAgg alpha L` at `θ` equals the dynamic weight combination
`∑ i, alpha i • fderiv ℝ (fun θ' ↦ L θ' i) θ`. -/
theorem fderiv_genAgg {Θ ι : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype ι]
    (alpha : ι → ℝ) {L : Θ → ι → ℝ} {θ : Θ}
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θ' ↦ L θ' i) θ) :
    fderiv ℝ (genAgg alpha L) θ = ∑ i, alpha i • fderiv ℝ (fun θ' ↦ L θ' i) θ :=
  (hasFDerivAt_genAgg alpha fun i ↦ (hdiff i).hasFDerivAt).fderiv

/-- If a nonnegative normalized dynamic weight vector `alpha : ι → ℝ` (`∀ i, 0 ≤ alpha i` and
`∑ i, alpha i = 1`) produces a vanishing combined derivative
`∑ i, alpha i • fderiv ℝ (fun θ' ↦ L θ' i) θ = 0`, then `θ` is Pareto critical for `L`. -/
theorem isParetoCritical_of_genAgg_stationary {Θ ι : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] {alpha : ι → ℝ} {L : Θ → ι → ℝ} {θ : Θ}
    (halpha_nn : ∀ i, 0 ≤ alpha i) (halpha_sum : ∑ i, alpha i = 1)
    (hstat : ∑ i, alpha i • fderiv ℝ (fun θ' ↦ L θ' i) θ = 0) :
    IsParetoCritical L θ :=
  isParetoCritical_iff.mpr ⟨alpha, halpha_nn, halpha_sum, hstat⟩

/-- If `∀ i, 0 ≤ alpha i`, `∑ i, alpha i = 1`, each coordinate objective is differentiable at `θ`,
and the generalized aggregation derivative `fderiv ℝ (genAgg alpha L) θ` vanishes, then `θ` is
Pareto critical (`IsParetoCritical L θ`). -/
theorem isParetoCritical_of_fderiv_genAgg_eq_zero {Θ ι : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] {alpha : ι → ℝ} {L : Θ → ι → ℝ} {θ : Θ}
    (halpha_nn : ∀ i, 0 ≤ alpha i) (halpha_sum : ∑ i, alpha i = 1)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θ' ↦ L θ' i) θ)
    (hfderiv : fderiv ℝ (genAgg alpha L) θ = 0) :
    IsParetoCritical L θ := by
  rw [fderiv_genAgg alpha hdiff] at hfderiv
  exact isParetoCritical_of_genAgg_stationary halpha_nn halpha_sum hfderiv

/-- Simplex form of Pareto criticality from the two-step generalized aggregation derivative: if
`alpha ∈ stdSimplexSet m` and `∑ i, alpha i • fderiv ℝ (fun θ' ↦ L θ' i) θ = 0`, then `θ` is
Pareto critical (`IsParetoCritical L θ`). -/
theorem isParetoCritical_of_mem_stdSimplexSet {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {m : ℕ} {alpha : Fin m → ℝ} {L : Θ → Fin m → ℝ} {θ : Θ}
    (halpha : alpha ∈ stdSimplexSet m)
    (hstat : ∑ i, alpha i • fderiv ℝ (fun θ' ↦ L θ' i) θ = 0) :
    IsParetoCritical L θ := by
  rw [mem_stdSimplexSet_iff] at halpha
  exact isParetoCritical_of_genAgg_stationary halpha.1 halpha.2 hstat

/-- Simplex form of Pareto criticality when `alpha ∈ stdSimplexSet m` and
`fderiv ℝ (genAgg alpha L) θ = 0`. -/
theorem isParetoCritical_of_mem_stdSimplexSet_fderiv_genAgg_eq_zero {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m : ℕ} {alpha : Fin m → ℝ}
    {L : Θ → Fin m → ℝ} {θ : Θ} (halpha : alpha ∈ stdSimplexSet m)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun θ' ↦ L θ' i) θ)
    (hfderiv : fderiv ℝ (genAgg alpha L) θ = 0) :
    IsParetoCritical L θ := by
  rw [mem_stdSimplexSet_iff] at halpha
  exact isParetoCritical_of_fderiv_genAgg_eq_zero halpha.1 halpha.2 hdiff hfderiv

end GeneralizedAggregation

/-! ### Section 3.3: Pareto Set Learning (PSL) architecture, losses, and three-factor chain rule -/

section ParetoSetLearning

/-- Expected MultiTask Learning (MTL) objective vector
`mtlExpectedObj tNet sampleLoss μData θ i := ∫ xy, sampleLoss (tNet θ xy.1) xy.2 i ∂μData`
for a target network `tNet : Θ → X → Yhat`, sample loss `sampleLoss : Yhat → Y → ι → ℝ`, and
dataset distribution `μData : Measure (X × Y)` (Section 3.3, line 343, Figure 2b
`\label{fig:psl:arch}`). -/
noncomputable def mtlExpectedObj {Θ X Y Yhat ι : Type*} [MeasurableSpace (X × Y)]
    (tNet : Θ → X → Yhat) (sampleLoss : Yhat → Y → ι → ℝ)
    (μData : MeasureTheory.Measure (X × Y)) (θ : Θ) (i : ι) : ℝ :=
  ∫ xy, sampleLoss (tNet θ xy.1) xy.2 i ∂μData

/-- Definitional equality for `Papers.arxiv_2409_02969.mtlExpectedObj`. -/
theorem mtlExpectedObj_def {Θ X Y Yhat ι : Type*} [MeasurableSpace (X × Y)]
    (tNet : Θ → X → Yhat) (sampleLoss : Yhat → Y → ι → ℝ)
    (μData : MeasureTheory.Measure (X × Y)) (θ : Θ) (i : ι) :
    mtlExpectedObj tNet sampleLoss μData θ i =
      ∫ xy, sampleLoss (tNet θ xy.1) xy.2 i ∂μData := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.mtlExpectedObj`. -/
@[simp, grind =]
theorem mtlExpectedObj_apply {Θ X Y Yhat ι : Type*} [MeasurableSpace (X × Y)]
    (tNet : Θ → X → Yhat) (sampleLoss : Yhat → Y → ι → ℝ)
    (μData : MeasureTheory.Measure (X × Y)) (θ : Θ) (i : ι) :
    mtlExpectedObj tNet sampleLoss μData θ i =
      ∫ xy, sampleLoss (tNet θ xy.1) xy.2 i ∂μData := by rfl

/-- Empirical finite-dataset MultiTask Learning (MTL) objective vector
`mtlEmpiricalObj tNet sampleLoss D θ i := (1 / D.card) * ∑ xy ∈ D, sampleLoss (tNet θ xy.1) xy.2 i`
over a finite dataset `D : Finset (X × Y)` (Section 3.3, line 343, Figure 2b
`\label{fig:psl:arch}`). -/
noncomputable def mtlEmpiricalObj {Θ X Y Yhat ι : Type*} (tNet : Θ → X → Yhat)
    (sampleLoss : Yhat → Y → ι → ℝ) (D : Finset (X × Y)) (θ : Θ) (i : ι) : ℝ :=
  (1 / (D.card : ℝ)) * ∑ xy ∈ D, sampleLoss (tNet θ xy.1) xy.2 i

/-- Definitional equality for `Papers.arxiv_2409_02969.mtlEmpiricalObj`. -/
theorem mtlEmpiricalObj_def {Θ X Y Yhat ι : Type*} (tNet : Θ → X → Yhat)
    (sampleLoss : Yhat → Y → ι → ℝ) (D : Finset (X × Y)) (θ : Θ) (i : ι) :
    mtlEmpiricalObj tNet sampleLoss D θ i =
      (1 / (D.card : ℝ)) * ∑ xy ∈ D, sampleLoss (tNet θ xy.1) xy.2 i := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.mtlEmpiricalObj`. -/
@[simp, grind =]
theorem mtlEmpiricalObj_apply {Θ X Y Yhat ι : Type*} (tNet : Θ → X → Yhat)
    (sampleLoss : Yhat → Y → ι → ℝ) (D : Finset (X × Y)) (θ : Θ) (i : ι) :
    mtlEmpiricalObj tNet sampleLoss D θ i =
      (1 / (D.card : ℝ)) * ∑ xy ∈ D, sampleLoss (tNet θ xy.1) xy.2 i := by rfl

/-- Pointwise Pareto Set Learning (PSL) loss
`pslPointwiseLoss g L θModel φ lam := g lam (L (θModel φ lam))` for preference-indexed
aggregation function `g : Λ → (ι → ℝ) → ℝ`, objective map `L : Θ → ι → ℝ`, and Pareto set model
`θModel : Φ → Λ → Θ` at model parameter `φ : Φ` and preference `lam : Λ`
(Section 3.3, line 347). -/
def pslPointwiseLoss {Φ Λ Θ ι : Type*} (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) (φ : Φ) (lam : Λ) : ℝ :=
  g lam (L (θModel φ lam))

/-- Definitional equality for `Papers.arxiv_2409_02969.pslPointwiseLoss`. -/
theorem pslPointwiseLoss_def {Φ Λ Θ ι : Type*} (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) (φ : Φ) (lam : Λ) :
    pslPointwiseLoss g L θModel φ lam = g lam (L (θModel φ lam)) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.pslPointwiseLoss`. -/
@[simp, grind =]
theorem pslPointwiseLoss_apply {Φ Λ Θ ι : Type*} (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) (φ : Φ) (lam : Λ) :
    pslPointwiseLoss g L θModel φ lam = g lam (L (θModel φ lam)) := by rfl

/-- Expected Pareto Set Learning (PSL) training loss
`pslExpectedLoss μPref g L θModel φ := ∫ lam, pslPointwiseLoss g L θModel φ lam ∂μPref`
over a preference distribution `μPref : Measure Λ` (such as $\mathrm{Dir}(\bm{p})$,
Section 3.3, line 347). -/
noncomputable def pslExpectedLoss {Φ Λ Θ ι : Type*} [MeasurableSpace Λ]
    (μPref : MeasureTheory.Measure Λ) (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) (φ : Φ) : ℝ :=
  ∫ lam, pslPointwiseLoss g L θModel φ lam ∂μPref

/-- Definitional equality for `Papers.arxiv_2409_02969.pslExpectedLoss`. -/
theorem pslExpectedLoss_def {Φ Λ Θ ι : Type*} [MeasurableSpace Λ]
    (μPref : MeasureTheory.Measure Λ) (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) (φ : Φ) :
    pslExpectedLoss μPref g L θModel φ =
      ∫ lam, pslPointwiseLoss g L θModel φ lam ∂μPref := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.pslExpectedLoss`. -/
@[simp, grind =]
theorem pslExpectedLoss_apply {Φ Λ Θ ι : Type*} [MeasurableSpace Λ]
    (μPref : MeasureTheory.Measure Λ) (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) (φ : Φ) :
    pslExpectedLoss μPref g L θModel φ =
      ∫ lam, pslPointwiseLoss g L θModel φ lam ∂μPref := by rfl

/-- Mini-batch empirical Pareto Set Learning (PSL) training loss
`pslBatchLoss batch g L θModel φ := (1 / K) * ∑ k : Fin K, pslPointwiseLoss g L θModel φ (batch k)`
over a mini-batch of $K$ preferences `batch : Fin K → Λ` (Section 3.3, line 358). -/
noncomputable def pslBatchLoss {Φ Λ Θ ι : Type*} {K : ℕ} (batch : Fin K → Λ)
    (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ) (θModel : Φ → Λ → Θ) (φ : Φ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, pslPointwiseLoss g L θModel φ (batch k)

/-- Definitional equality for `Papers.arxiv_2409_02969.pslBatchLoss`. -/
theorem pslBatchLoss_def {Φ Λ Θ ι : Type*} {K : ℕ} (batch : Fin K → Λ)
    (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ) (θModel : Φ → Λ → Θ) (φ : Φ) :
    pslBatchLoss batch g L θModel φ =
      (1 / (K : ℝ)) * ∑ k : Fin K, pslPointwiseLoss g L θModel φ (batch k) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.pslBatchLoss`. -/
@[simp, grind =]
theorem pslBatchLoss_apply {Φ Λ Θ ι : Type*} {K : ℕ} (batch : Fin K → Λ)
    (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ) (θModel : Φ → Λ → Θ) (φ : Φ) :
    pslBatchLoss batch g L θModel φ =
      (1 / (K : ℝ)) * ∑ k : Fin K, pslPointwiseLoss g L θModel φ (batch k) := by rfl

/-- **Three-factor Fréchet derivative chain rule for pointwise PSL loss**
(Section 3.3, Eq. 3): if `fun φ' ↦ θModel φ' lam` has Fréchet derivative
`C : Φ →L[ℝ] Θ` at `φ`, `L` has Fréchet derivative `B : Θ →L[ℝ] (Fin m → ℝ)` at `θModel φ lam`,
and `g lam` has Fréchet derivative `alpha : (Fin m → ℝ) →L[ℝ] ℝ` at `L (θModel φ lam)`, then
`fun φ' ↦ pslPointwiseLoss g L θModel φ' lam` has Fréchet derivative `alpha.comp (B.comp C)` at
`φ`. -/
theorem hasFDerivAt_pslPointwiseLoss {Φ Λ Θ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m : ℕ}
    (g : Λ → (Fin m → ℝ) → ℝ) (L : Θ → Fin m → ℝ) (θModel : Φ → Λ → Θ) {φ : Φ} (lam : Λ)
    {C : Φ →L[ℝ] Θ} {B : Θ →L[ℝ] (Fin m → ℝ)} {alpha : (Fin m → ℝ) →L[ℝ] ℝ}
    (hC : HasFDerivAt (fun φ' ↦ θModel φ' lam) C φ)
    (hB : HasFDerivAt L B (θModel φ lam))
    (halpha : HasFDerivAt (g lam) alpha (L (θModel φ lam))) :
    HasFDerivAt (fun φ' ↦ pslPointwiseLoss g L θModel φ' lam) (alpha.comp (B.comp C)) φ :=
  halpha.comp φ (hB.comp φ hC)

/-- **Three-factor `fderiv` chain rule for pointwise PSL loss**
(Section 3.3, Eq. 3). -/
theorem fderiv_pslPointwiseLoss {Φ Λ Θ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m : ℕ}
    (g : Λ → (Fin m → ℝ) → ℝ) (L : Θ → Fin m → ℝ) (θModel : Φ → Λ → Θ) {φ : Φ} (lam : Λ)
    (hC : DifferentiableAt ℝ (fun φ' ↦ θModel φ' lam) φ)
    (hB : DifferentiableAt ℝ L (θModel φ lam))
    (halpha : DifferentiableAt ℝ (g lam) (L (θModel φ lam))) :
    fderiv ℝ (fun φ' ↦ pslPointwiseLoss g L θModel φ' lam) φ =
      (fderiv ℝ (g lam) (L (θModel φ lam))).comp
        ((fderiv ℝ L (θModel φ lam)).comp (fderiv ℝ (fun φ' ↦ θModel φ' lam) φ)) :=
  (hasFDerivAt_pslPointwiseLoss g L θModel lam hC.hasFDerivAt hB.hasFDerivAt
    halpha.hasFDerivAt).fderiv

/-- **Mini-batch three-factor Fréchet derivative chain rule for PSL**
(Section 3.3, Eq. 3 and line 358): the Fréchet derivative of the
$K$-preference mini-batch PSL loss `pslBatchLoss batch g L θModel` at `φ` is the empirical average
`(1 / K) • ∑ k, (alpha k).comp ((B k).comp (C k))` of the three-factor compositions across the
mini-batch. -/
theorem hasFDerivAt_pslBatchLoss {Φ Λ Θ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m K : ℕ}
    (batch : Fin K → Λ) (g : Λ → (Fin m → ℝ) → ℝ) (L : Θ → Fin m → ℝ) (θModel : Φ → Λ → Θ)
    {φ : Φ} {C : Fin K → Φ →L[ℝ] Θ} {B : Fin K → Θ →L[ℝ] (Fin m → ℝ)}
    {alpha : Fin K → (Fin m → ℝ) →L[ℝ] ℝ}
    (hC : ∀ k, HasFDerivAt (fun φ' ↦ θModel φ' (batch k)) (C k) φ)
    (hB : ∀ k, HasFDerivAt L (B k) (θModel φ (batch k)))
    (halpha : ∀ k, HasFDerivAt (g (batch k)) (alpha k) (L (θModel φ (batch k)))) :
    HasFDerivAt (pslBatchLoss batch g L θModel)
      ((1 / (K : ℝ)) • ∑ k : Fin K, (alpha k).comp ((B k).comp (C k))) φ := by
  have hfun : pslBatchLoss batch g L θModel =
      fun φ' ↦ (1 / (K : ℝ)) * ∑ k : Fin K, pslPointwiseLoss g L θModel φ' (batch k) := by
    ext φ'
    exact pslBatchLoss_apply batch g L θModel φ'
  rw [hfun]
  have hsum : HasFDerivAt (fun φ' ↦ ∑ k : Fin K, pslPointwiseLoss g L θModel φ' (batch k))
      (∑ k : Fin K, (alpha k).comp ((B k).comp (C k))) φ :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      hasFDerivAt_pslPointwiseLoss g L θModel (batch k) (hC k) (hB k) (halpha k)
  exact hsum.const_mul (1 / (K : ℝ))

/-- **Mini-batch `fderiv` chain rule for PSL** (Section 3.3, Eq. 3 and line 358). -/
theorem fderiv_pslBatchLoss {Φ Λ Θ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {m K : ℕ}
    (batch : Fin K → Λ) (g : Λ → (Fin m → ℝ) → ℝ) (L : Θ → Fin m → ℝ) (θModel : Φ → Λ → Θ)
    {φ : Φ} (hC : ∀ k, DifferentiableAt ℝ (fun φ' ↦ θModel φ' (batch k)) φ)
    (hB : ∀ k, DifferentiableAt ℝ L (θModel φ (batch k)))
    (halpha : ∀ k, DifferentiableAt ℝ (g (batch k)) (L (θModel φ (batch k)))) :
    fderiv ℝ (pslBatchLoss batch g L θModel) φ =
      (1 / (K : ℝ)) • ∑ k : Fin K,
        (fderiv ℝ (g (batch k)) (L (θModel φ (batch k)))).comp
          ((fderiv ℝ L (θModel φ (batch k))).comp
            (fderiv ℝ (fun φ' ↦ θModel φ' (batch k)) φ)) :=
  (hasFDerivAt_pslBatchLoss batch g L θModel (fun k ↦ (hC k).hasFDerivAt)
    (fun k ↦ (hB k).hasFDerivAt) (fun k ↦ (halpha k).hasFDerivAt)).fderiv

/-- The $1 \times m$ row matrix representation `pslAlphaRow alphaVec` of the gradient weight vector
$\tilde{\bm{\alpha}} \in \mathbb{R}^{1 \times m}$ in Equation 3. -/
def pslAlphaRow {m : ℕ} (alphaVec : Fin m → ℝ) : Matrix Unit (Fin m) ℝ :=
  Matrix.of fun _ i ↦ alphaVec i

/-- Definitional equality for `Papers.arxiv_2409_02969.pslAlphaRow`. -/
theorem pslAlphaRow_def {m : ℕ} (alphaVec : Fin m → ℝ) :
    pslAlphaRow alphaVec = Matrix.of fun _ i ↦ alphaVec i := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.pslAlphaRow`. -/
@[simp, grind =]
theorem pslAlphaRow_apply {m : ℕ} (alphaVec : Fin m → ℝ) (u : Unit) (i : Fin m) :
    pslAlphaRow alphaVec u i = alphaVec i := by rfl

/-- Associativity of the three-factor Jacobian matrix product
$\tilde{\bm{\alpha}}_{(1 \times m)} \cdot \mathbf{B}_{(m \times n)} \cdot \mathbf{C}_{(n \times D)}$
in Equation 3 (`\label{eqn:grad:psl}`, line 354). -/
theorem pslChainMatrix_associative {m n D : ℕ} (alphaVec : Fin m → ℝ)
    (BMat : Matrix (Fin m) (Fin n) ℝ) (CMat : Matrix (Fin n) (Fin D) ℝ) :
    (Matrix.of (fun (_ : Unit) (i : Fin m) ↦ alphaVec i) * BMat) * CMat =
      Matrix.of (fun (_ : Unit) (i : Fin m) ↦ alphaVec i) * (BMat * CMat) :=
  Matrix.mul_assoc _ BMat CMat

/-- Explicit coordinate expansion of the $(1 \times m) \cdot (m \times n) \cdot (n \times D)$
matrix product in Equation 3 (`\label{eqn:grad:psl}`, line 354): the $d$-th entry equals
`∑ i : Fin m, ∑ j : Fin n, alphaVec i * BMat i j * CMat j d`. -/
theorem pslChainCoord_eq_sum {m n D : ℕ} (alphaVec : Fin m → ℝ)
    (BMat : Matrix (Fin m) (Fin n) ℝ) (CMat : Matrix (Fin n) (Fin D) ℝ) (d : Fin D) :
    (Matrix.of (fun (_ : Unit) (i : Fin m) ↦ alphaVec i) * BMat * CMat) () d =
      ∑ i : Fin m, ∑ j : Fin n, alphaVec i * BMat i j * CMat j d := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Coincidence between the $d$-th entry of the $(1 \times m) \cdot (m \times n) \cdot (n \times D)$
matrix product in Equation 3 and the composed linear map evaluated on the
$d$-th standard basis vector `Pi.single d 1`. -/
theorem pslChainCoord_eq_linear_comp_single {m n D : ℕ}
    (alphaVec : Fin m → ℝ) (BMat : Matrix (Fin m) (Fin n) ℝ)
    (CMat : Matrix (Fin n) (Fin D) ℝ) (d : Fin D) :
    (Matrix.toLin' (pslAlphaRow alphaVec)).comp
        ((Matrix.toLin' BMat).comp (Matrix.toLin' CMat)) (Pi.single d (1 : ℝ)) () =
      (Matrix.of (fun (_ : Unit) (i : Fin m) ↦ alphaVec i) * BMat * CMat) () d := by
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp only [pslAlphaRow_def, Matrix.col_apply, Matrix.mul_assoc]

/-- **Jacobian matrix product identity for the pointwise PSL Fréchet derivative**
(Section 3.3, Eq. 3): on $\Phi = \mathbb{R}^D$ and $\Theta = \mathbb{R}^n$,
evaluating `fderiv ℝ (fun φ' ↦ pslPointwiseLoss g L θModel φ' lam) φ` on `Pi.single d 1` equals
the $((), d)$ entry of `pslAlphaRow alphaVec * BMat * CMat`. -/
theorem fderiv_pslPointwiseLoss_single_eq_chainMatrix {Λ : Type*} {m n D : ℕ}
    (g : Λ → (Fin m → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin m → ℝ))
    (θModel : (Fin D → ℝ) → Λ → (Fin n → ℝ)) {φ : Fin D → ℝ} (lam : Λ)
    (hC : DifferentiableAt ℝ (fun φ' ↦ θModel φ' lam) φ)
    (hB : DifferentiableAt ℝ L (θModel φ lam))
    (halpha : DifferentiableAt ℝ (g lam) (L (θModel φ lam))) (d : Fin D) :
    let alphaVec : Fin m → ℝ := fun i ↦
      fderiv ℝ (g lam) (L (θModel φ lam)) (Pi.single i 1)
    let BMat : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
      fderiv ℝ L (θModel φ lam) (Pi.single j 1) i
    let CMat : Matrix (Fin n) (Fin D) ℝ := Matrix.of fun j d' ↦
      fderiv ℝ (fun φ' ↦ θModel φ' lam) φ (Pi.single d' 1) j
    fderiv ℝ (fun φ' ↦ pslPointwiseLoss g L θModel φ' lam) φ (Pi.single d 1) =
      (pslAlphaRow alphaVec * BMat * CMat) () d := by
  intro alphaVec BMat CMat
  rw [fderiv_pslPointwiseLoss g L θModel lam hC hB halpha]
  simp only [ContinuousLinearMap.comp_apply]
  rw [pi_eq_sum_univ' (fderiv ℝ (fun φ' ↦ θModel φ' lam) φ (Pi.single d 1)), map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hsum_rhs : (pslAlphaRow alphaVec * BMat * CMat) () d =
      ∑ j : Fin n, ∑ i : Fin m, alphaVec i * BMat i j * CMat j d := by
    rw [pslAlphaRow_def, pslChainCoord_eq_sum, Finset.sum_comm]
  rw [hsum_rhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pi_eq_sum_univ' (fderiv ℝ L (θModel φ lam) (Pi.single j 1)), map_sum]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [alphaVec, BMat, CMat, Matrix.of_apply]
    ring

/-- **Global optimality of expected PSL loss from pointwise optimality** (Section 3.3, Eq. 2,
line 347): if `θModel φStar lam` minimizes `fun θ ↦ g lam (L θ)` on `S` for every preference
`lam : Λ`, then `pslExpectedLoss μPref g L θModel φStar ≤ pslExpectedLoss μPref g L θModel φ` for
every parameter `φ : Φ` whose predictions lie in `S`, provided both pointwise losses are
`μPref`-integrable. -/
theorem pslExpectedLoss_le_of_pointwise_isMinOn {Φ Λ Θ ι : Type*} [MeasurableSpace Λ]
    {S : Set Θ} (μPref : MeasureTheory.Measure Λ) (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) {φStar φ : Φ}
    (hmin : ∀ lam : Λ, IsMinOn (fun θ ↦ g lam (L θ)) S (θModel φStar lam))
    (hφ : ∀ lam : Λ, θModel φ lam ∈ S)
    (hintStar : MeasureTheory.Integrable (fun lam ↦ pslPointwiseLoss g L θModel φStar lam) μPref)
    (hint : MeasureTheory.Integrable (fun lam ↦ pslPointwiseLoss g L θModel φ lam) μPref) :
    pslExpectedLoss μPref g L θModel φStar ≤ pslExpectedLoss μPref g L θModel φ := by
  rw [pslExpectedLoss_apply, pslExpectedLoss_apply]
  exact MeasureTheory.integral_mono hintStar hint fun lam ↦
    isMinOn_iff.mp (hmin lam) (θModel φ lam) (hφ lam)

/-- **PSL Exact Pareto Set Recovery Theorem** (Section 3.3, combining `\label{thm:po}` with the PSL
mini-batch objective, lines 345–358): if for every preference `batch k` in a mini-batch
`batch : Fin K → Λ`, the aggregation function `g (batch k)` is strictly decreasing
(`IsStrictlyDecreasingAgg (g (batch k))`) and the Pareto set model output
`θModel φStar (batch k) ∈ S` minimizes `fun θ ↦ g (batch k) (L θ)` over the feasible set `S`, then:
1. every predicted decision `θModel φStar (batch k)` is Pareto optimal on `S`
   (`IsEfficient S L (θModel φStar (batch k))` and `θModel φStar (batch k) ∈ paretoSet S L`), and
2. `φStar` globally minimizes the mini-batch PSL loss `pslBatchLoss batch g L θModel` among all
   model parameters `φ : Φ` whose predictions lie in `S`. -/
theorem pslBatchLoss_isMin_and_isEfficient_of_pointwise_isMinOn {Φ Λ Θ ι : Type*} {K : ℕ}
    {S : Set Θ} (batch : Fin K → Λ) (g : Λ → (ι → ℝ) → ℝ) (L : Θ → ι → ℝ)
    (θModel : Φ → Λ → Θ) {φStar : Φ}
    (hg : ∀ k : Fin K, IsStrictlyDecreasingAgg (g (batch k)))
    (hmem : ∀ k : Fin K, θModel φStar (batch k) ∈ S)
    (hmin : ∀ k : Fin K, IsMinOn (fun θ ↦ g (batch k) (L θ)) S (θModel φStar (batch k))) :
    (∀ k : Fin K, IsEfficient S L (θModel φStar (batch k))) ∧
      (∀ k : Fin K, θModel φStar (batch k) ∈ paretoSet S L) ∧
      ∀ φ : Φ, (∀ k : Fin K, θModel φ (batch k) ∈ S) →
        pslBatchLoss batch g L θModel φStar ≤ pslBatchLoss batch g L θModel φ := by
  have hEff : ∀ k : Fin K, IsEfficient S L (θModel φStar (batch k)) := fun k ↦
    isEfficient_of_isMinOn_strictlyDecreasingAgg (hg k) (hmem k) (hmin k)
  refine ⟨hEff, fun k ↦ mem_paretoSet_iff.mpr (hEff k), fun φ hφ ↦ ?_⟩
  simp only [pslBatchLoss_apply, pslPointwiseLoss_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg K))
  exact isMinOn_iff.mp (hmin k) (θModel φ (batch k)) (hφ k)

/-- **Non-vacuity witness for `pslBatchLoss_isMin_and_isEfficient_of_pointwise_isMinOn`**: on
`L θ = ![θ ^ 2, (θ - 1) ^ 2]` over `S = Set.univ : Set ℝ` with `g lam y = lsAgg lam id y`,
`batch = ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]`, `θModel φ lam = φ * lam 1`, and `φStar = 1`, all
hypotheses hold jointly and yield two distinct Pareto-optimal solutions `1 / 4` and `3 / 4`. -/
theorem pslBatchLoss_isMin_and_isEfficient_nonvacuous :
    ∃ (S : Set ℝ) (batch : Fin 2 → Fin 2 → ℝ)
      (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (L : ℝ → Fin 2 → ℝ)
      (θModel : ℝ → (Fin 2 → ℝ) → ℝ) (φStar : ℝ),
      (∀ k : Fin 2, IsStrictlyDecreasingAgg (g (batch k))) ∧
      (∀ k : Fin 2, θModel φStar (batch k) ∈ S) ∧
      (∀ k : Fin 2, IsMinOn (fun θ ↦ g (batch k) (L θ)) S (θModel φStar (batch k))) ∧
      (θModel φStar (batch 0) ≠ θModel φStar (batch 1)) ∧
      (∀ k : Fin 2, IsEfficient S L (θModel φStar (batch k))) ∧
      (∀ k : Fin 2, θModel φStar (batch k) ∈ paretoSet S L) ∧
      ∀ φ : ℝ, (∀ k : Fin 2, θModel φ (batch k) ∈ S) →
        pslBatchLoss batch g L θModel φStar ≤ pslBatchLoss batch g L θModel φ := by
  let S : Set ℝ := Set.univ
  let batch : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun lam y ↦ lsAgg lam id y
  let L : ℝ → Fin 2 → ℝ := fun θ ↦ ![θ ^ 2, (θ - 1) ^ 2]
  let θModel : ℝ → (Fin 2 → ℝ) → ℝ := fun φ lam ↦ φ * lam 1
  let φStar : ℝ := 1
  have hg : ∀ k : Fin 2, IsStrictlyDecreasingAgg (g (batch k)) := by
    intro k
    simpa only [g, lsAgg_apply, id_eq] using isStrictlyDecreasingAgg_lsAgg (lam := batch k)
      (by rw [Fin.forall_fin_two]; fin_cases k <;> norm_num [batch])
  have hmem : ∀ k : Fin 2, θModel φStar (batch k) ∈ S := fun _ ↦ Set.mem_univ _
  have hmin : ∀ k : Fin 2, IsMinOn (fun θ ↦ g (batch k) (L θ)) S (θModel φStar (batch k)) := by
    rw [Fin.forall_fin_two]
    refine ⟨isMinOn_iff.mpr fun θ _ ↦ ?_, isMinOn_iff.mpr fun θ _ ↦ ?_⟩ <;>
      · simp only [g, lsAgg_apply, id_eq, Fin.sum_univ_two, batch, Matrix.cons_val_zero,
          Matrix.cons_val_one, L, θModel, φStar]
        first | linarith [sq_nonneg (θ - 1 / 4)] | linarith [sq_nonneg (θ - 3 / 4)]
  have hne : θModel φStar (batch 0) ≠ θModel φStar (batch 1) := by norm_num [θModel, φStar, batch]
  obtain ⟨hEff, hPareto, hBatch⟩ :=
    pslBatchLoss_isMin_and_isEfficient_of_pointwise_isMinOn batch g L θModel hg hmem hmin
  exact ⟨S, batch, g, L, θModel, φStar, hg, hmem, hmin, hne, hEff, hPareto, hBatch⟩

end ParetoSetLearning

/-! ### Section 3.4: Multiobjective Bayesian optimization (MOBO) acquisition functions -/

section MOBOAcquisition

/-! #### TLCB: Tchebycheff scalarization of lower confidence bound (Table 4, line 378) -/

/-- The TLCB (Tchebycheff scalarization of lower confidence bound) preference-conditional
acquisition function
`tlcbAcq beta lam zStar muHat sigmaHat θ`
`:= max_{i ∈ ι} lam i * (muHat θ i - beta * sigmaHat θ i - zStar i)`
for GP posterior mean `muHat : U → ι → ℝ`, GP posterior standard deviation `sigmaHat : U → ι → ℝ`,
exploration weight `beta : ℝ`, utopia point `zStar : ι → ℝ`, and preference vector `lam : ι → ℝ`
(Section 3.4, Table 4 `\label{tab:mobod:acquisition}`, line 378). -/
noncomputable def tlcbAcq {U ι : Type*} [Fintype ι] [Nonempty ι] (beta : ℝ) (lam zStar : ι → ℝ)
    (muHat sigmaHat : U → ι → ℝ) (θ : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    lam i * (muHat θ i - beta * sigmaHat θ i - zStar i)

/-- Definitional equality for `Papers.arxiv_2409_02969.tlcbAcq`. -/
theorem tlcbAcq_def {U ι : Type*} [Fintype ι] [Nonempty ι] (beta : ℝ) (lam zStar : ι → ℝ)
    (muHat sigmaHat : U → ι → ℝ) (θ : U) :
    tlcbAcq beta lam zStar muHat sigmaHat θ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        lam i * (muHat θ i - beta * sigmaHat θ i - zStar i) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.tlcbAcq`. -/
@[simp, grind =]
theorem tlcbAcq_apply {U ι : Type*} [Fintype ι] [Nonempty ι] (beta : ℝ) (lam zStar : ι → ℝ)
    (muHat sigmaHat : U → ι → ℝ) (θ : U) :
    tlcbAcq beta lam zStar muHat sigmaHat θ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        lam i * (muHat θ i - beta * sigmaHat θ i - zStar i) := by rfl

/-- Exact identification of `tlcbAcq` as the Tchebycheff aggregation `tcheAgg` applied to the lower
confidence bound vector objective `fun θ' i ↦ muHat θ' i - beta * sigmaHat θ' i`
(Section 3.4, Table 4 `\label{tab:mobod:acquisition}`, line 378). -/
theorem tlcbAcq_eq_tcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] (beta : ℝ) (lam zStar : ι → ℝ)
    (muHat sigmaHat : U → ι → ℝ) (θ : U) :
    tlcbAcq beta lam zStar muHat sigmaHat θ =
      tcheAgg lam zStar (fun θ' i ↦ muHat θ' i - beta * sigmaHat θ' i) θ := by
  simp only [tlcbAcq_apply, tcheAgg_apply]

/-- At zero exploration weight `beta = 0`, `tlcbAcq` reduces to pure Tchebycheff exploitation
`tcheAgg lam zStar muHat θ` of the GP posterior mean `muHat`. -/
theorem tlcbAcq_zero_beta {U ι : Type*} [Fintype ι] [Nonempty ι] (lam zStar : ι → ℝ)
    (muHat sigmaHat : U → ι → ℝ) (θ : U) :
    tlcbAcq 0 lam zStar muHat sigmaHat θ = tcheAgg lam zStar muHat θ := by
  simp only [tlcbAcq_apply, tcheAgg_apply, zero_mul, sub_zero]

/-- Increasing the exploration parameter `beta` decreases the TLCB acquisition value whenever
`∀ i, 0 ≤ lam i` and `∀ i, 0 ≤ sigmaHat θ i`. -/
theorem tlcbAcq_anti_beta {U ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ} (zStar : ι → ℝ)
    (muHat sigmaHat : U → ι → ℝ) {θ : U} (hlam : ∀ i, 0 ≤ lam i)
    (hsigma : ∀ i, 0 ≤ sigmaHat θ i) {beta₁ beta₂ : ℝ} (hbeta : beta₁ ≤ beta₂) :
    tlcbAcq beta₂ lam zStar muHat sigmaHat θ ≤ tlcbAcq beta₁ lam zStar muHat sigmaHat θ := by
  rw [tlcbAcq_eq_tcheAgg, tlcbAcq_eq_tcheAgg, tcheAgg_le_iff]
  intro i
  have hsub :
      muHat θ i - beta₂ * sigmaHat θ i - zStar i ≤
        muHat θ i - beta₁ * sigmaHat θ i - zStar i := by
    have hmul : beta₁ * sigmaHat θ i ≤ beta₂ * sigmaHat θ i :=
      mul_le_mul_of_nonneg_right hbeta (hsigma i)
    linarith
  exact (mul_le_mul_of_nonneg_left hsub (hlam i)).trans
    (le_tcheAgg lam zStar (fun θ' j ↦ muHat θ' j - beta₁ * sigmaHat θ' j) θ i)

/-- For strictly positive preference weights (`∀ i, 0 < lam i`), any feasible minimizer of the TLCB
acquisition function `tlcbAcq beta lam zStar muHat sigmaHat` on `S` is weakly Pareto optimal on `S`
with respect to the lower confidence bound objective `fun θ i ↦ muHat θ i - beta * sigmaHat θ i`. -/
theorem isWeaklyEfficient_lcb_of_isMinOn_tlcbAcq {U ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set U} {beta : ℝ} {lam zStar : ι → ℝ} {muHat sigmaHat : U → ι → ℝ} {θStar : U}
    (hθStar : θStar ∈ S) (hlam : ∀ i, 0 < lam i)
    (hmin : IsMinOn (tlcbAcq beta lam zStar muHat sigmaHat) S θStar) :
    IsWeaklyEfficient S (fun θ i ↦ muHat θ i - beta * sigmaHat θ i) θStar := by
  have hfun :
      tlcbAcq beta lam zStar muHat sigmaHat =
        tcheAgg lam zStar (fun θ i ↦ muHat θ i - beta * sigmaHat θ i) := by
    ext θ
    exact tlcbAcq_eq_tcheAgg beta lam zStar muHat sigmaHat θ
  rw [hfun] at hmin
  exact isWeaklyEfficient_of_isMinOn_tcheAgg_of_pos hθStar hlam hmin

/-! #### DirHV-EI: Expected direction-based hypervolume improvement (Table 4, line 379) -/

/-- The pointwise direction-based hypervolume improvement integrand
`dirHVEIIntegrand xi y := ∏ i, max (xi i - y i) 0` ($\prod_{i=1}^m [\xi_i - y_i]_+$)
with respect to target vector `xi : ι → ℝ` and objective sample `y : ι → ℝ`
(Section 3.4, Table 4 `\label{tab:mobod:acquisition}`, line 379). -/
def dirHVEIIntegrand {ι : Type*} [Fintype ι] (xi y : ι → ℝ) : ℝ :=
  ∏ i, max (xi i - y i) 0

/-- Definitional equality for `Papers.arxiv_2409_02969.dirHVEIIntegrand`. -/
theorem dirHVEIIntegrand_def {ι : Type*} [Fintype ι] (xi y : ι → ℝ) :
    dirHVEIIntegrand xi y = ∏ i, max (xi i - y i) 0 := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.dirHVEIIntegrand`. -/
@[simp, grind =]
theorem dirHVEIIntegrand_apply {ι : Type*} [Fintype ι] (xi y : ι → ℝ) :
    dirHVEIIntegrand xi y = ∏ i, max (xi i - y i) 0 := by rfl

/-- The DirHV-EI (Expected Direction-based Hypervolume Improvement) acquisition function
`dirHVEIAcq pPost xi θ := ∫ y, dirHVEIIntegrand xi y ∂(pPost θ)` integrating
`dirHVEIIntegrand xi` against the GP posterior distribution `pPost θ`
(Section 3.4, Table 4 `\label{tab:mobod:acquisition}`, line 379). -/
noncomputable def dirHVEIAcq {U ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℝ)]
    (pPost : U → MeasureTheory.Measure (ι → ℝ)) (xi : ι → ℝ) (θ : U) : ℝ :=
  ∫ y, dirHVEIIntegrand xi y ∂(pPost θ)

/-- Definitional equality for `Papers.arxiv_2409_02969.dirHVEIAcq`. -/
theorem dirHVEIAcq_def {U ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℝ)]
    (pPost : U → MeasureTheory.Measure (ι → ℝ)) (xi : ι → ℝ) (θ : U) :
    dirHVEIAcq pPost xi θ = ∫ y, dirHVEIIntegrand xi y ∂(pPost θ) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.dirHVEIAcq`. -/
@[simp, grind =]
theorem dirHVEIAcq_apply {U ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℝ)]
    (pPost : U → MeasureTheory.Measure (ι → ℝ)) (xi : ι → ℝ) (θ : U) :
    dirHVEIAcq pPost xi θ = ∫ y, dirHVEIIntegrand xi y ∂(pPost θ) := by rfl

/-- The DirHV-EI integrand `dirHVEIIntegrand xi y` is always nonnegative. -/
theorem dirHVEIIntegrand_nonneg {ι : Type*} [Fintype ι] (xi y : ι → ℝ) :
    0 ≤ dirHVEIIntegrand xi y := by
  rw [dirHVEIIntegrand_apply]
  exact Finset.prod_nonneg fun _ _ ↦ le_max_right _ 0

/-- The DirHV-EI acquisition function `dirHVEIAcq pPost xi θ` is always nonnegative. -/
theorem dirHVEIAcq_nonneg {U ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℝ)]
    (pPost : U → MeasureTheory.Measure (ι → ℝ)) (xi : ι → ℝ) (θ : U) :
    0 ≤ dirHVEIAcq pPost xi θ := by
  rw [dirHVEIAcq_apply]
  exact MeasureTheory.integral_nonneg fun y ↦ dirHVEIIntegrand_nonneg xi y

/-- **Exact hypervolume identity for DirHV-EI** (Section 3.4, lines 379 and 386): the pointwise
DirHV-EI integrand $\prod_{i=1}^m [\xi_i - y_i]_+$ coincides with the Zitzler–Thiele hypervolume
indicator `hypervolume {y} xi` of the singleton `{y}` relative to reference vector `xi`. -/
theorem dirHVEIIntegrand_eq_hypervolume_singleton {ι : Type*} [Fintype ι] (xi y : ι → ℝ) :
    dirHVEIIntegrand xi y = hypervolume ({y} : Finset (ι → ℝ)) xi := by
  rw [dirHVEIIntegrand_apply, hypervolume_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ max_comm (xi i - y i) 0

/-- The DirHV-EI integrand `dirHVEIIntegrand xi y` is strictly positive if and only if `y` strongly
dominates the reference point `xi` (`StronglyDominates y xi`, i.e., `∀ i, y i < xi i`). -/
theorem dirHVEIIntegrand_pos_iff {ι : Type*} [Fintype ι] {xi y : ι → ℝ} :
    0 < dirHVEIIntegrand xi y ↔ StronglyDominates y xi := by
  rw [dirHVEIIntegrand_eq_hypervolume_singleton, hypervolume_pos_iff]
  simp only [Finset.mem_singleton, exists_eq_left]

/-- If `xi i ≤ y i` in at least one coordinate `i`, then `dirHVEIIntegrand xi y = 0`. -/
theorem dirHVEIIntegrand_eq_zero_of_not_le {ι : Type*} [Fintype ι] {xi y : ι → ℝ}
    (h : ∃ i, xi i ≤ y i) : dirHVEIIntegrand xi y = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [dirHVEIIntegrand_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (sub_nonpos.mpr hi))

/-- `dirHVEIIntegrand xi y = 0` holds if and only if `∃ i, xi i ≤ y i`. -/
theorem dirHVEIIntegrand_eq_zero_iff {ι : Type*} [Fintype ι] {xi y : ι → ℝ} :
    dirHVEIIntegrand xi y = 0 ↔ ∃ i, xi i ≤ y i := by
  refine ⟨fun hzero ↦ ?_, dirHVEIIntegrand_eq_zero_of_not_le⟩
  by_contra! hlt
  have hpos : 0 < dirHVEIIntegrand xi y :=
    dirHVEIIntegrand_pos_iff.mpr (stronglyDominates_iff.mpr hlt)
  exact hpos.ne' hzero

/-- The DirHV-EI integrand is antitone in the sample objective vector `y`:
`y₁ ≤ y₂ → dirHVEIIntegrand xi y₂ ≤ dirHVEIIntegrand xi y₁`. -/
theorem dirHVEIIntegrand_anti_y {ι : Type*} [Fintype ι] (xi : ι → ℝ) {y₁ y₂ : ι → ℝ}
    (hy : y₁ ≤ y₂) : dirHVEIIntegrand xi y₂ ≤ dirHVEIIntegrand xi y₁ := by
  rw [dirHVEIIntegrand_apply, dirHVEIIntegrand_apply]
  exact Finset.prod_le_prod₀ (fun i _ ↦ le_max_right _ 0) fun i _ ↦
    max_le_max_right 0 (sub_le_sub_left (hy i) (xi i))

/-- The DirHV-EI integrand is monotone in the reference target vector `xi`:
`xi₁ ≤ xi₂ → dirHVEIIntegrand xi₁ y ≤ dirHVEIIntegrand xi₂ y`. -/
theorem dirHVEIIntegrand_mono_xi {ι : Type*} [Fintype ι] {xi₁ xi₂ : ι → ℝ} (y : ι → ℝ)
    (hxi : xi₁ ≤ xi₂) : dirHVEIIntegrand xi₁ y ≤ dirHVEIIntegrand xi₂ y := by
  rw [dirHVEIIntegrand_apply, dirHVEIIntegrand_apply]
  exact Finset.prod_le_prod₀ (fun i _ ↦ le_max_right _ 0) fun i _ ↦
    max_le_max_right 0 (sub_le_sub_right (hxi i) (y i))

end MOBOAcquisition

end Papers.arxiv_2409_02969
