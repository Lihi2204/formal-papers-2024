module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssem Sifaou, Osvaldo Simeone,
   "Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems",
   arXiv:2405.15415 (v2), https://arxiv.org/abs/2405.15415v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Neural-Network PPI, Meta Pseudo-Labeling, and Meta-CPPI

Formalization of Section V and Appendix B (including Algorithm 2) of Sifaou and Simeone,
*Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems*
(`arXiv:2405.15415v2`), in Lean under standard Lean axioms.

## Main declarations

- `nnPpiLoss`, `nnTunedCppiLoss`, `nnPpiLoss_expectation`, `nnPpiLoss_unbiased_at_one`,
  `nnTunedCppiLoss_expectation`, `nnTunedCppiLoss_eq_K_mul_at_one`: SGD-adapted PPI/CPPI losses.
- `mplStudentLoss`, `mplTeacherLoss`, `mplOneStepUpdate`, `mplOneStepParam`,
  `mcppiStudentLoss`, `mcppiStudentLoss_expectation`, `mcppiTeacherLoss`,
  `mcppiOneStepUpdate`: MPL and MCPPI student/teacher objectives and one-step updates.
- `pointCrossEntropy`, `crossEntropy`, `expectedPointCrossEntropy_eq_crossEntropy`,
  `hasFDerivAt_sum_mul_eq_neg_sum_mul_fderiv_pointCrossEntropy`,
  `gradient_sum_mul_eq_neg_sum_mul_gradient_pointCrossEntropy`: cross-entropy and REINFORCE.
- `mcppiBatchStudentLoss`, `mcppiBatchOneStepParam`, `mcppiBatchFeedbackObj`,
  `mcppiReinforceEstimator`, `mcppiExpectedReinforce`, `hasFDerivAt_mcppiBatchFeedbackObj`,
  `gradient_mcppiBatchFeedbackObj_eq_expected_reinforce`, `mcppiBatchTeacherObj`,
  `gradient_mcppiBatchTeacherObj_eq`, `mcppiStep`, `exists_mcppi_reinforce_witness`: batch
  MCPPI feedback gradient identity, Algorithm 2 step, and 2-class softmax witness.

## Source correspondence

- Section V-A (`\label{PPI_nn}`, `\eqref{ppi_loss_nn}`, `\eqref{tcploss_nn}`): `nnPpiLoss`,
  `nnTunedCppiLoss`, `nnPpiLoss_expectation`, `nnTunedCppiLoss_expectation`.
- Section V-B (`\label{CPPI_mpl}`, `\eqref{mpl_student_loss}`–`\eqref{mpl_theta_approx}`):
  `mplStudentLoss`, `mplTeacherLoss`, `mplOneStepUpdate`, `mplOneStepParam`.
- Section V-C (`\eqref{metacppi_student_loss}`–`\eqref{metacppi_theta_approx}`):
  `mcppiStudentLoss`, `mcppiStudentLoss_expectation`, `mcppiTeacherLoss`, `mcppiOneStepUpdate`.
- Appendix B & Algorithm 2 (`\label{appen_B}`, `\eqref{J_a}`, `\eqref{J_approx}`):
  `pointCrossEntropy`, `crossEntropy`, `mcppiBatchStudentLoss`,
  `mcppiBatchFeedbackObj`, `mcppiReinforceEstimator`, `hasFDerivAt_mcppiBatchFeedbackObj`,
  `gradient_mcppiBatchFeedbackObj_eq_expected_reinforce`, `mcppiStep`.

## Formalization notes

None (minor source notation slips handled faithfully: eq. (30) (`\eqref{ppi_loss_nn}`) writes
$f(X)$ instead of $f(\tilde X)$ inside $\mathbb{E}_{\tilde X \sim \tilde{\mathcal{D}}}[\cdot]$
and prose line 694 writes $k_t$ for $\kappa_t$; eqs. (31) (`\eqref{tcploss_nn}`) and (36)
(`\eqref{metacppi_student_loss}`) omit $1/K$ normalization, yielding expectation $K \cdot L(\theta)$
at $\kappa_t = 1$ as proved in `nnTunedCppiLoss_eq_K_mul_at_one` and `mcppiStudentLoss_expectation`;
and eq. (`\eqref{J_approx}`) reverses the `CE` argument order relative to eq. (`\eqref{J_a}`)).
-/

@[expose] public section

namespace Papers.arxiv_2405_15415

open scoped Gradient RealInnerProductSpace
open MeasureTheory InnerProductSpace Finset

section NeuralNetPPI

variable {𝒳 𝒴 Θ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- SGD-adapted prediction-powered inference (PPI) loss with rectifier weight `κ_t`. -/
noncomputable def nnPpiLoss (loss : Θ → 𝒳 → 𝒴 → ℝ) (θ : Θ) (f : 𝒳 → 𝒴) (κ_t : ℝ)
    (μ_u : Measure 𝒳) (μ_l : Measure (𝒳 × 𝒴)) : ℝ :=
  ∫ x, loss θ x (f x) ∂μ_u - κ_t * ∫ p : 𝒳 × 𝒴, (loss θ p.1 (f p.1) - loss θ p.1 p.2) ∂μ_l

/-- Definitional expansion of `nnPpiLoss`. -/
lemma nnPpiLoss_def (loss : Θ → 𝒳 → 𝒴 → ℝ) (θ : Θ) (f : 𝒳 → 𝒴) (κ_t : ℝ) (μ_u : Measure 𝒳)
    (μ_l : Measure (𝒳 × 𝒴)) : nnPpiLoss loss θ f κ_t μ_u μ_l = ∫ x, loss θ x (f x) ∂μ_u -
      κ_t * ∫ p : 𝒳 × 𝒴, (loss θ p.1 (f p.1) - loss θ p.1 p.2) ∂μ_l := rfl

/-- SGD-adapted tuned cross-PPI (CPPI) loss over `K` folds with parameter `lam` and `κ_t`. -/
noncomputable def nnTunedCppiLoss {K : ℕ} (loss : Θ → 𝒳 → 𝒴 → ℝ) (θ : Θ) (f : Fin K → 𝒳 → 𝒴)
    (lam κ_t : ℝ) (μ_u : Measure 𝒳) (μ_l : Fin K → Measure (𝒳 × 𝒴)) : ℝ :=
  lam * ∑ k : Fin K, ∫ x, loss θ x (f k x) ∂μ_u -
    κ_t * ∑ k : Fin K, ∫ p : 𝒳 × 𝒴, (lam * loss θ p.1 (f k p.1) - loss θ p.1 p.2) ∂(μ_l k)

/-- Definitional expansion of `nnTunedCppiLoss`. -/
lemma nnTunedCppiLoss_def {K : ℕ} (loss : Θ → 𝒳 → 𝒴 → ℝ) (θ : Θ) (f : Fin K → 𝒳 → 𝒴)
    (lam κ_t : ℝ) (μ_u : Measure 𝒳) (μ_l : Fin K → Measure (𝒳 × 𝒴)) :
    nnTunedCppiLoss loss θ f lam κ_t μ_u μ_l = lam * ∑ k : Fin K, ∫ x, loss θ x (f k x) ∂μ_u -
      κ_t * ∑ k : Fin K, ∫ p : 𝒳 × 𝒴, (lam * loss θ p.1 (f k p.1) - loss θ p.1 p.2) ∂(μ_l k) :=
  rfl

/-- Population expectation of `nnPpiLoss` when `P_X` is the first marginal of `P_XY`. -/
theorem nnPpiLoss_expectation {loss : Θ → 𝒳 → 𝒴 → ℝ} {θ : Θ} {f : 𝒳 → 𝒴} {κ_t : ℝ}
    {P_X : Measure 𝒳} {P_XY : Measure (𝒳 × 𝒴)} (h_marg : P_X = P_XY.map Prod.fst)
    (hf : Integrable (fun x ↦ loss θ x (f x)) P_X)
    (hy : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 p.2) P_XY) :
    nnPpiLoss loss θ f κ_t P_X P_XY =
      (1 - κ_t) * ∫ x, loss θ x (f x) ∂P_X + κ_t * ∫ p : 𝒳 × 𝒴, loss θ p.1 p.2 ∂P_XY := by
  have hm : AEStronglyMeasurable (fun x ↦ loss θ x (f x)) (P_XY.map Prod.fst) :=
    h_marg ▸ hf.aestronglyMeasurable
  have hp : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 (f p.1)) P_XY :=
    (integrable_map_measure hm measurable_fst.aemeasurable).1 (h_marg ▸ hf)
  have heq : ∫ p : 𝒳 × 𝒴, loss θ p.1 (f p.1) ∂P_XY = ∫ x, loss θ x (f x) ∂P_X := by
    rw [h_marg, integral_map measurable_fst.aemeasurable hm]
  rw [nnPpiLoss_def, integral_sub hp hy, heq]; ring

/-- At `κ_t = 1`, `nnPpiLoss` is an unbiased estimator of the population risk under `P_XY`. -/
theorem nnPpiLoss_unbiased_at_one {loss : Θ → 𝒳 → 𝒴 → ℝ} {θ : Θ} {f : 𝒳 → 𝒴}
    {P_X : Measure 𝒳} {P_XY : Measure (𝒳 × 𝒴)} (h_marg : P_X = P_XY.map Prod.fst)
    (hf : Integrable (fun x ↦ loss θ x (f x)) P_X)
    (hy : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 p.2) P_XY) :
    nnPpiLoss loss θ f 1 P_X P_XY = ∫ p : 𝒳 × 𝒴, loss θ p.1 p.2 ∂P_XY := by
  rw [nnPpiLoss_expectation h_marg hf hy]; ring

/-- Population expectation of `nnTunedCppiLoss` when `P_X` is the first marginal of `P_XY`. -/
theorem nnTunedCppiLoss_expectation {K : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ} {θ : Θ}
    {f : Fin K → 𝒳 → 𝒴} {lam κ_t : ℝ} {P_X : Measure 𝒳} {P_XY : Measure (𝒳 × 𝒴)}
    (h_marg : P_X = P_XY.map Prod.fst)
    (hf : ∀ k : Fin K, Integrable (fun x ↦ loss θ x (f k x)) P_X)
    (hy : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 p.2) P_XY) :
    nnTunedCppiLoss loss θ f lam κ_t P_X (fun _ ↦ P_XY) =
      lam * (1 - κ_t) * ∑ k : Fin K, ∫ x, loss θ x (f k x) ∂P_X +
        κ_t * (K : ℝ) * ∫ p : 𝒳 × 𝒴, loss θ p.1 p.2 ∂P_XY := by
  have hterm (k : Fin K) : ∫ p : 𝒳 × 𝒴, (lam * loss θ p.1 (f k p.1) - loss θ p.1 p.2) ∂P_XY =
      lam * ∫ x, loss θ x (f k x) ∂P_X - ∫ p : 𝒳 × 𝒴, loss θ p.1 p.2 ∂P_XY := by
    have hm : AEStronglyMeasurable (fun x ↦ loss θ x (f k x)) (P_XY.map Prod.fst) :=
      h_marg ▸ (hf k).aestronglyMeasurable
    have hp : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 (f k p.1)) P_XY :=
      (integrable_map_measure hm measurable_fst.aemeasurable).1 (h_marg ▸ hf k)
    have heq : ∫ p : 𝒳 × 𝒴, loss θ p.1 (f k p.1) ∂P_XY = ∫ x, loss θ x (f k x) ∂P_X := by
      rw [h_marg, integral_map measurable_fst.aemeasurable hm]
    rw [integral_sub (hp.const_mul lam) hy, integral_const_mul, heq]
  rw [nnTunedCppiLoss_def]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]; ring

/-- At `κ_t = 1`, `nnTunedCppiLoss` has expectation `K` times population risk for any `lam`. -/
theorem nnTunedCppiLoss_eq_K_mul_at_one {K : ℕ} {loss : Θ → 𝒳 → 𝒴 → ℝ} {θ : Θ}
    {f : Fin K → 𝒳 → 𝒴} {lam : ℝ} {P_X : Measure 𝒳} {P_XY : Measure (𝒳 × 𝒴)}
    (h_marg : P_X = P_XY.map Prod.fst)
    (hf : ∀ k : Fin K, Integrable (fun x ↦ loss θ x (f k x)) P_X)
    (hy : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 p.2) P_XY) :
    nnTunedCppiLoss loss θ f lam 1 P_X (fun _ ↦ P_XY) =
      (K : ℝ) * ∫ p : 𝒳 × 𝒴, loss θ p.1 p.2 ∂P_XY := by
  rw [nnTunedCppiLoss_expectation h_marg hf hy]; ring

end NeuralNetPPI

section MetaLearning

variable {K : ℕ} {𝒳 𝒴 Θ Φ I_θ : Type*}

/-- Meta Pseudo-Labeling (MPL) student objective on unlabeled distribution/batch `μ_u`. -/
noncomputable def mplStudentLoss [MeasurableSpace 𝒳] (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (f : Φ → 𝒳 → 𝒴) (μ_u : Measure 𝒳) (θ : Θ) (φ : Φ) : ℝ := ∫ x, loss θ x (f φ x) ∂μ_u

/-- Definitional expansion of `mplStudentLoss`. -/
lemma mplStudentLoss_def [MeasurableSpace 𝒳] (loss : Θ → 𝒳 → 𝒴 → ℝ) (f : Φ → 𝒳 → 𝒴)
    (μ_u : Measure 𝒳) (θ : Θ) (φ : Φ) :
    mplStudentLoss loss f μ_u θ φ = ∫ x, loss θ x (f φ x) ∂μ_u := rfl

/-- Meta Pseudo-Labeling (MPL) teacher objective combining ERM and student feedback losses. -/
noncomputable def mplTeacherLoss [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (teacherLoss : Φ → 𝒳 → 𝒴 → ℝ) (loss : Θ → 𝒳 → 𝒴 → ℝ) (thetaStar : Φ → Θ)
    (μ_l : Measure (𝒳 × 𝒴)) (φ : Φ) : ℝ :=
  ∫ p : 𝒳 × 𝒴, teacherLoss φ p.1 p.2 ∂μ_l + ∫ p : 𝒳 × 𝒴, loss (thetaStar φ) p.1 p.2 ∂μ_l

/-- Definitional expansion of `mplTeacherLoss`. -/
lemma mplTeacherLoss_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (teacherLoss : Φ → 𝒳 → 𝒴 → ℝ) (loss : Θ → 𝒳 → 𝒴 → ℝ) (thetaStar : Φ → Θ)
    (μ_l : Measure (𝒳 × 𝒴)) (φ : Φ) : mplTeacherLoss teacherLoss loss thetaStar μ_l φ =
      ∫ p : 𝒳 × 𝒴, teacherLoss φ p.1 p.2 ∂μ_l + ∫ p : 𝒳 × 𝒴, loss (thetaStar φ) p.1 p.2 ∂μ_l :=
  rfl

/-- Generic one-step gradient descent update `θ - η_S • gradθ`. -/
def mplOneStepUpdate {Θ' : Type*} [Sub Θ'] [SMul ℝ Θ'] (θ : Θ') (η_S : ℝ) (gradθ : Θ') : Θ' :=
  θ - η_S • gradθ

/-- Definitional expansion of `mplOneStepUpdate`. -/
lemma mplOneStepUpdate_def {Θ' : Type*} [Sub Θ'] [SMul ℝ Θ'] (θ : Θ') (η_S : ℝ) (gradθ : Θ') :
    mplOneStepUpdate θ η_S gradθ = θ - η_S • gradθ := rfl

/-- One-step student parameter `θ'(φ) = θ - η_S • ∇_θ L(θ, φ)` in MPL. -/
noncomputable def mplOneStepParam [Fintype I_θ] (L : EuclideanSpace ℝ I_θ → Φ → ℝ)
    (θ : EuclideanSpace ℝ I_θ) (η_S : ℝ) (φ : Φ) : EuclideanSpace ℝ I_θ :=
  mplOneStepUpdate θ η_S (gradient (fun ϑ ↦ L ϑ φ) θ)

/-- Definitional expansion of `mplOneStepParam`. -/
lemma mplOneStepParam_def [Fintype I_θ] (L : EuclideanSpace ℝ I_θ → Φ → ℝ)
    (θ : EuclideanSpace ℝ I_θ) (η_S : ℝ) (φ : Φ) :
    mplOneStepParam L θ η_S φ = θ - η_S • gradient (fun ϑ ↦ L ϑ φ) θ := rfl

/-- Meta-CPPI (MCPPI) student loss `L_λ^{MCP}(θ, {φ^k}_{k=1}^K)`. -/
noncomputable def mcppiStudentLoss [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (f : Fin K → Φ → 𝒳 → 𝒴) (lam : ℝ) (μ_u : Measure 𝒳)
    (μ_l : Fin K → Measure (𝒳 × 𝒴)) (θ : Θ) (φ : Fin K → Φ) : ℝ :=
  lam * ∑ k : Fin K, ∫ x, loss θ x (f k (φ k) x) ∂μ_u -
    ∑ k : Fin K, ∫ p : 𝒳 × 𝒴, (lam * loss θ p.1 (f k (φ k) p.1) - loss θ p.1 p.2) ∂(μ_l k)

/-- Definitional expansion of `mcppiStudentLoss`. -/
lemma mcppiStudentLoss_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (loss : Θ → 𝒳 → 𝒴 → ℝ)
    (f : Fin K → Φ → 𝒳 → 𝒴) (lam : ℝ) (μ_u : Measure 𝒳) (μ_l : Fin K → Measure (𝒳 × 𝒴))
    (θ : Θ) (φ : Fin K → Φ) : mcppiStudentLoss loss f lam μ_u μ_l θ φ =
      lam * ∑ k : Fin K, ∫ x, loss θ x (f k (φ k) x) ∂μ_u - ∑ k : Fin K,
        ∫ p : 𝒳 × 𝒴, (lam * loss θ p.1 (f k (φ k) p.1) - loss θ p.1 p.2) ∂(μ_l k) := rfl

/-- `mcppiStudentLoss` is `nnTunedCppiLoss` at `κ_t = 1` with predictors `k ↦ f k (φ k)`. -/
lemma mcppiStudentLoss_eq_nnTunedCppiLoss [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (loss : Θ → 𝒳 → 𝒴 → ℝ) (f : Fin K → Φ → 𝒳 → 𝒴) (lam : ℝ) (μ_u : Measure 𝒳)
    (μ_l : Fin K → Measure (𝒳 × 𝒴)) (θ : Θ) (φ : Fin K → Φ) :
    mcppiStudentLoss loss f lam μ_u μ_l θ φ =
      nnTunedCppiLoss loss θ (fun k x ↦ f k (φ k) x) lam 1 μ_u μ_l := by
  simp [mcppiStudentLoss_def, nnTunedCppiLoss_def]

/-- Population expectation of `mcppiStudentLoss` equals `K` times population risk under `P_XY`. -/
theorem mcppiStudentLoss_expectation [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {loss : Θ → 𝒳 → 𝒴 → ℝ} {f : Fin K → Φ → 𝒳 → 𝒴} {lam : ℝ} {P_X : Measure 𝒳}
    {P_XY : Measure (𝒳 × 𝒴)} {θ : Θ} {φ : Fin K → Φ} (h_marg : P_X = P_XY.map Prod.fst)
    (hf : ∀ k : Fin K, Integrable (fun x ↦ loss θ x (f k (φ k) x)) P_X)
    (hy : Integrable (fun p : 𝒳 × 𝒴 ↦ loss θ p.1 p.2) P_XY) :
    mcppiStudentLoss loss f lam P_X (fun _ ↦ P_XY) θ φ =
      (K : ℝ) * ∫ p : 𝒳 × 𝒴, loss θ p.1 p.2 ∂P_XY := by
  rw [mcppiStudentLoss_eq_nnTunedCppiLoss, nnTunedCppiLoss_eq_K_mul_at_one h_marg hf hy]

/-- Meta-CPPI (MCPPI) teacher `k` loss `ℒ^k(φ^k)` on labeled distribution/batch `μ_l`. -/
noncomputable def mcppiTeacherLoss [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (teacherLoss : Φ → 𝒳 → 𝒴 → ℝ) (studentLoss : Θ → 𝒳 → 𝒴 → ℝ)
    (thetaStar : (Fin K → Φ) → Θ) (μ_l : Measure (𝒳 × 𝒴)) (k : Fin K) (φ : Fin K → Φ) : ℝ :=
  ∫ p : 𝒳 × 𝒴, (teacherLoss (φ k) p.1 p.2 + studentLoss (thetaStar φ) p.1 p.2) ∂μ_l

/-- Definitional expansion of `mcppiTeacherLoss`. -/
lemma mcppiTeacherLoss_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (teacherLoss : Φ → 𝒳 → 𝒴 → ℝ)
    (studentLoss : Θ → 𝒳 → 𝒴 → ℝ) (thetaStar : (Fin K → Φ) → Θ) (μ_l : Measure (𝒳 × 𝒴))
    (k : Fin K) (φ : Fin K → Φ) : mcppiTeacherLoss teacherLoss studentLoss thetaStar μ_l k φ =
      ∫ p : 𝒳 × 𝒴, (teacherLoss (φ k) p.1 p.2 + studentLoss (thetaStar φ) p.1 p.2) ∂μ_l := rfl

/-- Linearity decomposition of `mcppiTeacherLoss` into ERM and feedback integrals. -/
lemma mcppiTeacherLoss_eq_add [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {teacherLoss : Φ → 𝒳 → 𝒴 → ℝ} {studentLoss : Θ → 𝒳 → 𝒴 → ℝ} {thetaStar : (Fin K → Φ) → Θ}
    {μ_l : Measure (𝒳 × 𝒴)} {k : Fin K} {φ : Fin K → Φ}
    (ht : Integrable (fun p : 𝒳 × 𝒴 ↦ teacherLoss (φ k) p.1 p.2) μ_l)
    (hs : Integrable (fun p : 𝒳 × 𝒴 ↦ studentLoss (thetaStar φ) p.1 p.2) μ_l) :
    mcppiTeacherLoss teacherLoss studentLoss thetaStar μ_l k φ = ∫ p : 𝒳 × 𝒴,
      teacherLoss (φ k) p.1 p.2 ∂μ_l + ∫ p : 𝒳 × 𝒴, studentLoss (thetaStar φ) p.1 p.2 ∂μ_l :=
  integral_add ht hs

/-- One-step student parameter `θ - η_S • ∇_θ L_λ^{MCP}(θ, {φ^k})` in MCPPI. -/
noncomputable def mcppiOneStepUpdate [Fintype I_θ]
    (studentLoss : EuclideanSpace ℝ I_θ → (Fin K → Φ) → ℝ) (θ : EuclideanSpace ℝ I_θ)
    (η_S : ℝ) (φ : Fin K → Φ) : EuclideanSpace ℝ I_θ :=
  θ - η_S • gradient (fun ϑ ↦ studentLoss ϑ φ) θ

/-- Definitional expansion of `mcppiOneStepUpdate`. -/
lemma mcppiOneStepUpdate_def [Fintype I_θ] (studentLoss : EuclideanSpace ℝ I_θ → (Fin K → Φ) → ℝ)
    (θ : EuclideanSpace ℝ I_θ) (η_S : ℝ) (φ : Fin K → Φ) :
    mcppiOneStepUpdate studentLoss θ η_S φ = θ - η_S • gradient (fun ϑ ↦ studentLoss ϑ φ) θ := rfl

end MetaLearning

section CrossEntropyAndReinforce

variable {E ι : Type*}

/-- Pointwise cross-entropy `-log (p y)` between target label `y` and probabilities `p`. -/
noncomputable def pointCrossEntropy (y : ι) (p : ι → ℝ) : ℝ := -Real.log (p y)

/-- Definitional expansion of `pointCrossEntropy`. -/
lemma pointCrossEntropy_def (y : ι) (p : ι → ℝ) : pointCrossEntropy y p = -Real.log (p y) := rfl

/-- Expected categorical cross-entropy `-∑ j, q j * log (p j)` on a finite label set `ι`. -/
noncomputable def crossEntropy [Fintype ι] (q p : ι → ℝ) : ℝ := -∑ j : ι, q j * Real.log (p j)

/-- Definitional expansion of `crossEntropy`. -/
lemma crossEntropy_def [Fintype ι] (q p : ι → ℝ) :
    crossEntropy q p = -∑ j : ι, q j * Real.log (p j) := rfl

/-- Expectation of `pointCrossEntropy y p` over `y ~ q` equals `crossEntropy q p`. -/
theorem expectedPointCrossEntropy_eq_crossEntropy [Fintype ι] (q p : ι → ℝ) :
    ∑ y : ι, q y * pointCrossEntropy y p = crossEntropy q p := by
  simp [pointCrossEntropy_def, crossEntropy_def, mul_neg, Finset.sum_neg_distrib]

private lemma hasFDerivAt_pointCrossEntropy [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ι → ℝ} {φ₀ : E} {y : ι} (hp_diff : DifferentiableAt ℝ (fun φ ↦ p φ y) φ₀)
    (hp_pos : 0 < p φ₀ y) : HasFDerivAt (fun φ ↦ pointCrossEntropy y (p φ))
      (-((p φ₀ y)⁻¹ • fderiv ℝ (fun φ ↦ p φ y) φ₀)) φ₀ := by
  simpa [pointCrossEntropy_def] using (hp_diff.hasFDerivAt.log hp_pos.ne').fun_neg

private lemma fderiv_pointCrossEntropy [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ι → ℝ} {φ₀ : E} {y : ι} (hp_diff : DifferentiableAt ℝ (fun φ ↦ p φ y) φ₀)
    (hp_pos : 0 < p φ₀ y) : fderiv ℝ (fun φ ↦ pointCrossEntropy y (p φ)) φ₀ =
      -((p φ₀ y)⁻¹ • fderiv ℝ (fun φ ↦ p φ y) φ₀) :=
  (hasFDerivAt_pointCrossEntropy hp_diff hp_pos).fderiv

/-- Exact score-function / REINFORCE Fréchet-derivative identity. -/
theorem hasFDerivAt_sum_mul_eq_neg_sum_mul_fderiv_pointCrossEntropy [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {p : E → ι → ℝ} {g : ι → ℝ} {φ₀ : E}
    (hp_diff : ∀ y : ι, DifferentiableAt ℝ (fun φ ↦ p φ y) φ₀) (hp_pos : ∀ y : ι, 0 < p φ₀ y) :
    HasFDerivAt (fun φ ↦ ∑ y : ι, p φ y * g y)
      (-∑ y : ι, (p φ₀ y * g y) • fderiv ℝ (fun φ ↦ pointCrossEntropy y (p φ)) φ₀) φ₀ := by
  have hsum : HasFDerivAt (fun φ ↦ ∑ y : ι, p φ y * g y)
      (∑ y : ι, g y • fderiv ℝ (fun φ ↦ p φ y) φ₀) φ₀ :=
    HasFDerivAt.fun_sum fun y _ ↦ ((hp_diff y).hasFDerivAt.mul_const (g y))
  have heq : -∑ y : ι, (p φ₀ y * g y) • fderiv ℝ (fun φ ↦ pointCrossEntropy y (p φ)) φ₀ =
      ∑ y : ι, g y • fderiv ℝ (fun φ ↦ p φ y) φ₀ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fderiv_pointCrossEntropy (hp_diff y) (hp_pos y), smul_neg, neg_neg, smul_smul,
      mul_comm (p φ₀ y) (g y), mul_assoc, mul_inv_cancel₀ (hp_pos y).ne', mul_one]
  rwa [heq]

/-- Gradient version of the score-function / REINFORCE identity in a real Hilbert space. -/
theorem hasGradientAt_sum_mul_eq_neg_sum_mul_gradient_pointCrossEntropy [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {p : E → ι → ℝ} {g : ι → ℝ} {φ₀ : E}
    (hp_diff : ∀ y : ι, DifferentiableAt ℝ (fun φ ↦ p φ y) φ₀) (hp_pos : ∀ y : ι, 0 < p φ₀ y) :
    HasGradientAt (fun φ ↦ ∑ y : ι, p φ y * g y)
      (-∑ y : ι, (p φ₀ y * g y) • gradient (fun φ ↦ pointCrossEntropy y (p φ)) φ₀) φ₀ := by
  have hf := hasFDerivAt_sum_mul_eq_neg_sum_mul_fderiv_pointCrossEntropy (g := g) hp_diff hp_pos
  rw [hasGradientAt_iff_hasFDerivAt]; convert hf using 1; simp [map_neg, map_sum, map_smul]

/-- Explicit `gradient` equality for the score-function / REINFORCE identity. -/
theorem gradient_sum_mul_eq_neg_sum_mul_gradient_pointCrossEntropy [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {p : E → ι → ℝ} {g : ι → ℝ} {φ₀ : E}
    (hp_diff : ∀ y : ι, DifferentiableAt ℝ (fun φ ↦ p φ y) φ₀) (hp_pos : ∀ y : ι, 0 < p φ₀ y) :
    gradient (fun φ ↦ ∑ y : ι, p φ y * g y) φ₀ =
      -∑ y : ι, (p φ₀ y * g y) • gradient (fun φ ↦ pointCrossEntropy y (p φ)) φ₀ :=
  (hasGradientAt_sum_mul_eq_neg_sum_mul_gradient_pointCrossEntropy hp_diff hp_pos).gradient

end CrossEntropyAndReinforce

section BatchMCPPI

variable {K M_u M_l M_v : ℕ} {𝒳 ι I_θ I_φ : Type*}

/-- Finite-batch conditional expectation of the MCPPI student cross-entropy loss. -/
noncomputable def mcppiBatchStudentLoss [Fintype ι] (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ)
    (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ) (lam : ℝ) (X_u : Fin M_u → 𝒳)
    (X_l : Fin K → Fin M_l → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ)
    (φ : Fin K → EuclideanSpace ℝ I_φ) : ℝ :=
  lam * ∑ k : Fin K, (M_u : ℝ)⁻¹ * ∑ i : Fin M_u, ∑ y : ι, f k (φ k) (X_u i) y *
      pointCrossEntropy y (S θ (X_u i)) - ∑ k : Fin K, (M_l : ℝ)⁻¹ * ∑ j : Fin M_l,
    (lam * ∑ y : ι, f k (φ k) (X_l k j).1 y * pointCrossEntropy y (S θ (X_l k j).1) -
      pointCrossEntropy (X_l k j).2 (S θ (X_l k j).1))

/-- Definitional expansion of `mcppiBatchStudentLoss`. -/
lemma mcppiBatchStudentLoss_def [Fintype ι] (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ)
    (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ) (lam : ℝ) (X_u : Fin M_u → 𝒳)
    (X_l : Fin K → Fin M_l → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ)
    (φ : Fin K → EuclideanSpace ℝ I_φ) :
    mcppiBatchStudentLoss S f lam X_u X_l θ φ = lam * ∑ k : Fin K, (M_u : ℝ)⁻¹ * ∑ i : Fin M_u,
        ∑ y : ι, f k (φ k) (X_u i) y * pointCrossEntropy y (S θ (X_u i)) - ∑ k : Fin K,
      (M_l : ℝ)⁻¹ * ∑ j : Fin M_l, (lam * ∑ y : ι, f k (φ k) (X_l k j).1 y *
        pointCrossEntropy y (S θ (X_l k j).1) - pointCrossEntropy (X_l k j).2 (S θ (X_l k j).1)) :=
  rfl

/-- Expressing `mcppiBatchStudentLoss` via `crossEntropy` and `pointCrossEntropy`. -/
lemma mcppiBatchStudentLoss_eq_crossEntropy [Fintype ι] (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ)
    (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ) (lam : ℝ) (X_u : Fin M_u → 𝒳)
    (X_l : Fin K → Fin M_l → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ)
    (φ : Fin K → EuclideanSpace ℝ I_φ) :
    mcppiBatchStudentLoss S f lam X_u X_l θ φ = lam * ∑ k : Fin K, (M_u : ℝ)⁻¹ * ∑ i : Fin M_u,
        crossEntropy (f k (φ k) (X_u i)) (S θ (X_u i)) - ∑ k : Fin K, (M_l : ℝ)⁻¹ * ∑ j : Fin M_l,
      (lam * crossEntropy (f k (φ k) (X_l k j).1) (S θ (X_l k j).1) -
        pointCrossEntropy (X_l k j).2 (S θ (X_l k j).1)) := by
  simp [mcppiBatchStudentLoss_def, expectedPointCrossEntropy_eq_crossEntropy]

/-- One-step student parameter `θ'(φ) = θ - η_S • ∇_θ L_batch^{MCP}(θ, φ)`. -/
noncomputable def mcppiBatchOneStepParam [Fintype ι] [Fintype I_θ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) : EuclideanSpace ℝ I_θ :=
  mcppiOneStepUpdate (mcppiBatchStudentLoss S f lam X_u X_l) θ η_S φ

/-- Definitional expansion of `mcppiBatchOneStepParam`. -/
lemma mcppiBatchOneStepParam_def [Fintype ι] [Fintype I_θ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) :
    mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ =
      θ - η_S • gradient (fun ϑ ↦ mcppiBatchStudentLoss S f lam X_u X_l ϑ φ) θ := rfl

/-- Batch feedback objective `M_v⁻¹ ∑_r CE(Y_r, S_{θ'(φ)}(X_r))`. -/
noncomputable def mcppiBatchFeedbackObj [Fintype ι] [Fintype I_θ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) : ℝ :=
  (M_v : ℝ)⁻¹ * ∑ r : Fin M_v,
    pointCrossEntropy (X_val r).2 (S (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ) (X_val r).1)

/-- Definitional expansion of `mcppiBatchFeedbackObj`. -/
lemma mcppiBatchFeedbackObj_def [Fintype ι] [Fintype I_θ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) :
    mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ φ = (M_v : ℝ)⁻¹ * ∑ r : Fin M_v,
      pointCrossEntropy (X_val r).2
        (S (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ) (X_val r).1) := rfl

/-- Single-sample REINFORCE estimator for teacher `k`'s feedback gradient `J_k`. -/
noncomputable def mcppiReinforceEstimator [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f_k : EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (θ θ' : EuclideanSpace ℝ I_θ) (φ_k : EuclideanSpace ℝ I_φ)
    (x_val : 𝒳) (y_val : ι) (x_u x_l : 𝒳) (y_u y_l : ι) : EuclideanSpace ℝ I_φ :=
  (lam * η_S * ⟪gradient (fun ϑ ↦ pointCrossEntropy y_val (S ϑ x_val)) θ', gradient (fun ϑ ↦
      pointCrossEntropy y_u (S ϑ x_u)) θ⟫) • gradient (fun ψ ↦ pointCrossEntropy y_u (f_k ψ x_u))
    φ_k - (lam * η_S * ⟪gradient (fun ϑ ↦ pointCrossEntropy y_val (S ϑ x_val)) θ', gradient (fun ϑ
      ↦ pointCrossEntropy y_l (S ϑ x_l)) θ⟫) • gradient (fun ψ ↦ pointCrossEntropy y_l
    (f_k ψ x_l)) φ_k

/-- Definitional expansion of `mcppiReinforceEstimator`. -/
lemma mcppiReinforceEstimator_def [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f_k : EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (θ θ' : EuclideanSpace ℝ I_θ) (φ_k : EuclideanSpace ℝ I_φ)
    (x_val : 𝒳) (y_val : ι) (x_u x_l : 𝒳) (y_u y_l : ι) :
    mcppiReinforceEstimator S f_k lam η_S θ θ' φ_k x_val y_val x_u x_l y_u y_l =
      (lam * η_S * ⟪gradient (fun ϑ ↦ pointCrossEntropy y_val (S ϑ x_val)) θ',
          gradient (fun ϑ ↦ pointCrossEntropy y_u (S ϑ x_u)) θ⟫) •
        gradient (fun ψ ↦ pointCrossEntropy y_u (f_k ψ x_u)) φ_k -
      (lam * η_S * ⟪gradient (fun ϑ ↦ pointCrossEntropy y_val (S ϑ x_val)) θ',
          gradient (fun ϑ ↦ pointCrossEntropy y_l (S ϑ x_l)) θ⟫) •
        gradient (fun ψ ↦ pointCrossEntropy y_l (f_k ψ x_l)) φ_k := rfl

/-- Exact expectation of `mcppiReinforceEstimator` over mini-batches and pseudo-labels. -/
noncomputable def mcppiExpectedReinforce [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι) (X_val : Fin M_v → 𝒳 × ι)
    (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) (k : Fin K) :
    EuclideanSpace ℝ I_φ :=
  let θ' := mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ
  (M_v : ℝ)⁻¹ • ∑ r : Fin M_v, (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, (M_l : ℝ)⁻¹ • ∑ j : Fin M_l,
    ∑ y_u : ι, f k (φ k) (X_u i) y_u • ∑ y_l : ι, f k (φ k) (X_l k j).1 y_l •
      mcppiReinforceEstimator S (f k) lam η_S θ θ' (φ k) (X_val r).1 (X_val r).2 (X_u i)
        (X_l k j).1 y_u y_l

/-- Definitional expansion of `mcppiExpectedReinforce`. -/
lemma mcppiExpectedReinforce_def [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι) (X_val : Fin M_v → 𝒳 × ι)
    (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) (k : Fin K) :
    mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k =
      let θ' := mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ
      (M_v : ℝ)⁻¹ • ∑ r : Fin M_v, (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, (M_l : ℝ)⁻¹ • ∑ j : Fin M_l,
        ∑ y_u : ι, f k (φ k) (X_u i) y_u • ∑ y_l : ι, f k (φ k) (X_l k j).1 y_l •
          mcppiReinforceEstimator S (f k) lam η_S θ θ' (φ k) (X_val r).1 (X_val r).2 (X_u i)
            (X_l k j).1 y_u y_l := rfl

private lemma hasFDerivAt_pointCrossEntropy_euclid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : E → ι → ℝ} {θ₀ : E} {y : ι}
    (hp_diff : DifferentiableAt ℝ (fun ϑ ↦ p ϑ y) θ₀) (hp_pos : 0 < p θ₀ y) :
    HasFDerivAt (fun ϑ ↦ pointCrossEntropy y (p ϑ))
      (toDual ℝ E (gradient (fun ϑ ↦ pointCrossEntropy y (p ϑ)) θ₀)) θ₀ :=
  (hasFDerivAt_pointCrossEntropy hp_diff hp_pos).differentiableAt.hasGradientAt.hasFDerivAt

private lemma gradient_mcppiBatchStudentLoss_eq [Fintype ι] [Fintype I_θ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ)
    (φ : Fin K → EuclideanSpace ℝ I_φ)
    (hSu_diff : ∀ i y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_u i) y) θ)
    (hSu_pos : ∀ i y, 0 < S θ (X_u i) y)
    (hSl_diff : ∀ j m y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_l j m).1 y) θ)
    (hSl_pos : ∀ j m y, 0 < S θ (X_l j m).1 y) :
    gradient (fun ϑ ↦ mcppiBatchStudentLoss S f lam X_u X_l ϑ φ) θ =
      lam • ∑ j : Fin K, (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, ∑ y : ι,
          f j (φ j) (X_u i) y • gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_u i))) θ -
        ∑ j : Fin K, (M_l : ℝ)⁻¹ • ∑ m : Fin M_l,
          (lam • ∑ y : ι, f j (φ j) (X_l j m).1 y •
              gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_l j m).1)) θ -
            gradient (fun ϑ ↦ pointCrossEntropy (X_l j m).2 (S ϑ (X_l j m).1)) θ) := by
  have hu : HasFDerivAt (fun ϑ ↦ lam * ∑ j : Fin K, (M_u : ℝ)⁻¹ * ∑ i : Fin M_u,
        ∑ y : ι, f j (φ j) (X_u i) y * pointCrossEntropy y (S ϑ (X_u i)))
      (toDual ℝ (EuclideanSpace ℝ I_θ) (lam • ∑ j : Fin K, (M_u : ℝ)⁻¹ • ∑ i : Fin M_u,
        ∑ y : ι, f j (φ j) (X_u i) y • gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_u i))) θ))
      θ := by
    simp only [map_smul, map_sum]
    exact (HasFDerivAt.fun_sum fun j _ ↦ (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum
      fun y _ ↦ (hasFDerivAt_pointCrossEntropy_euclid (hSu_diff i y) (hSu_pos i y)).const_mul
        (f j (φ j) (X_u i) y)).const_mul (M_u : ℝ)⁻¹).const_mul lam
  have hl : HasFDerivAt (fun ϑ ↦ ∑ j : Fin K, (M_l : ℝ)⁻¹ * ∑ m : Fin M_l,
        (lam * ∑ y : ι, f j (φ j) (X_l j m).1 y * pointCrossEntropy y (S ϑ (X_l j m).1) -
          pointCrossEntropy (X_l j m).2 (S ϑ (X_l j m).1)))
      (toDual ℝ (EuclideanSpace ℝ I_θ) (∑ j : Fin K, (M_l : ℝ)⁻¹ • ∑ m : Fin M_l,
        (lam • ∑ y : ι, f j (φ j) (X_l j m).1 y • gradient (fun ϑ ↦ pointCrossEntropy y
          (S ϑ (X_l j m).1)) θ - gradient (fun ϑ ↦ pointCrossEntropy (X_l j m).2
          (S ϑ (X_l j m).1)) θ))) θ := by
    simp only [map_sum, map_smul, map_sub]
    exact HasFDerivAt.fun_sum fun j _ ↦ (HasFDerivAt.fun_sum fun m _ ↦ ((HasFDerivAt.fun_sum
      fun y _ ↦ (hasFDerivAt_pointCrossEntropy_euclid (hSl_diff j m y) (hSl_pos j m y)).const_mul
        (f j (φ j) (X_l j m).1 y)).const_mul lam).fun_sub (hasFDerivAt_pointCrossEntropy_euclid
      (hSl_diff j m (X_l j m).2) (hSl_pos j m (X_l j m).2))).const_mul (M_l : ℝ)⁻¹
  simpa only [← mcppiBatchStudentLoss_def, ← map_sub,
    LinearIsometryEquiv.symm_apply_apply] using (hu.fun_sub hl).hasGradientAt.gradient

private lemma toDual_comp_sum_sum_smulRight {E F α β : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : E) (s : Finset α) (t : Finset β) (ℓ : α → β → StrongDual ℝ F) (v : α → β → E) :
    (toDual ℝ E w).comp (∑ i ∈ s, ∑ j ∈ t, (ℓ i j).smulRight (v i j)) =
      ∑ i ∈ s, ∑ j ∈ t, ⟪w, v i j⟫ • ℓ i j := by
  ext h; simp [sum_apply, ContinuousLinearMap.smulRight_apply, mul_comm]

private lemma toDual_fderiv_eq_neg_mul_toDual_ce {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : E → ι → ℝ} {φ₀ : E} {y : ι}
    (hp_diff : DifferentiableAt ℝ (fun ψ ↦ p ψ y) φ₀) (hp_pos : 0 < p φ₀ y) :
    fderiv ℝ (fun ψ ↦ p ψ y) φ₀ =
      -(p φ₀ y • toDual ℝ E (gradient (fun ψ ↦ pointCrossEntropy y (p ψ)) φ₀)) := by
  rw [toDual_gradient, fderiv_pointCrossEntropy hp_diff hp_pos, smul_neg, smul_smul,
    mul_inv_cancel₀ hp_pos.ne', one_smul, neg_neg]

private lemma pull_val_avg {E₁ E₂ α β : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (s₁ : Finset α) (s₂ : Finset β)
    (M_v : ℕ) (lam η_S : ℝ) (g : Fin M_v → E₁) (w : α → β → ℝ) (v : α → β → E₁) (u : α → β → E₂) :
    (M_v : ℝ)⁻¹ • ∑ r : Fin M_v, ∑ i ∈ s₁, ∑ y ∈ s₂, (lam * η_S * w i y * ⟪g r, v i y⟫) • u i y =
      ∑ i ∈ s₁, ∑ y ∈ s₂,
        (lam * η_S * w i y * ⟪(M_v : ℝ)⁻¹ • ∑ r : Fin M_v, g r, v i y⟫) • u i y := by
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; simp_rw [smul_smul]; rw [← Finset.sum_smul]; congr 1
  simp_rw [sum_inner, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma expectedReinforce_expand [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ)
    (k : Fin K) (hMu : 0 < M_u) (hMl : 0 < M_l)
    (hfu_sum : ∀ i : Fin M_u, ∑ y : ι, f k (φ k) (X_u i) y = 1)
    (hfl_sum : ∀ m : Fin M_l, ∑ y : ι, f k (φ k) (X_l k m).1 y = 1) :
    let θ' := mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ
    let g_val := (M_v : ℝ)⁻¹ • ∑ r : Fin M_v,
      gradient (fun ϑ ↦ pointCrossEntropy (X_val r).2 (S ϑ (X_val r).1)) θ'
    mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k =
      (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, ∑ y_u : ι, (lam * η_S * f k (φ k) (X_u i) y_u *
          ⟪g_val, gradient (fun ϑ ↦ pointCrossEntropy y_u (S ϑ (X_u i))) θ⟫) •
          gradient (fun ψ ↦ pointCrossEntropy y_u (f k ψ (X_u i))) (φ k) -
        (M_l : ℝ)⁻¹ • ∑ m : Fin M_l, ∑ y_l : ι, (lam * η_S * f k (φ k) (X_l k m).1 y_l *
          ⟪g_val, gradient (fun ϑ ↦ pointCrossEntropy y_l (S ϑ (X_l k m).1)) θ⟫) •
          gradient (fun ψ ↦ pointCrossEntropy y_l (f k ψ (X_l k m).1)) (φ k) := by
  intro θ' g_val
  have hMu_ne : (M_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMu.ne'
  have hMl_ne : (M_l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMl.ne'
  let gv r := gradient (fun ϑ ↦ pointCrossEntropy (X_val r).2 (S ϑ (X_val r).1)) θ'
  let vu i y := gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_u i))) θ
  let wu i y := gradient (fun ψ ↦ pointCrossEntropy y (f k ψ (X_u i))) (φ k)
  let vl j y := gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_l k j).1)) θ
  let wl j y := gradient (fun ψ ↦ pointCrossEntropy y (f k ψ (X_l k j).1)) (φ k)
  have hsplit r i j : ∑ y_u : ι, f k (φ k) (X_u i) y_u • ∑ y_l : ι, f k (φ k) (X_l k j).1 y_l •
        mcppiReinforceEstimator S (f k) lam η_S θ θ' (φ k) (X_val r).1 (X_val r).2 (X_u i)
          (X_l k j).1 y_u y_l =
      ∑ y_u : ι, (lam * η_S * f k (φ k) (X_u i) y_u * ⟪gv r, vu i y_u⟫) • wu i y_u -
        ∑ y_l : ι, (lam * η_S * f k (φ k) (X_l k j).1 y_l * ⟪gv r, vl j y_l⟫) • wl j y_l := by
    have hin y_u : ∑ y_l : ι, f k (φ k) (X_l k j).1 y_l • mcppiReinforceEstimator S (f k) lam
          η_S θ θ' (φ k) (X_val r).1 (X_val r).2 (X_u i) (X_l k j).1 y_u y_l =
        (lam * η_S * ⟪gv r, vu i y_u⟫) • wu i y_u -
          ∑ y_l : ι, (lam * η_S * f k (φ k) (X_l k j).1 y_l * ⟪gv r, vl j y_l⟫) • wl j y_l := by
      simp_rw [mcppiReinforceEstimator_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hfl_sum j, one_smul]
      congr 1; refine Finset.sum_congr rfl fun y_l _ ↦ ?_; rw [smul_smul]; congr 1; ring
    simp_rw [hin, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hfu_sum i, one_smul]
    congr 1; refine Finset.sum_congr rfl fun y_u _ ↦ ?_; rw [smul_smul]; congr 1; ring
  have hcol r : (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, (M_l : ℝ)⁻¹ • ∑ j : Fin M_l, ∑ y_u : ι,
        f k (φ k) (X_u i) y_u • ∑ y_l : ι, f k (φ k) (X_l k j).1 y_l • mcppiReinforceEstimator S
          (f k) lam η_S θ θ' (φ k) (X_val r).1 (X_val r).2 (X_u i) (X_l k j).1 y_u y_l =
      (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, ∑ y_u : ι, (lam * η_S * f k (φ k) (X_u i) y_u * ⟪gv r,
          vu i y_u⟫) • wu i y_u - (M_l : ℝ)⁻¹ • ∑ j : Fin M_l, ∑ y_l : ι, (lam * η_S *
          f k (φ k) (X_l k j).1 y_l * ⟪gv r, vl j y_l⟫) • wl j y_l := by
    simp only [hsplit r, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hMl_ne, one_smul]
    congr 1; rw [← mul_assoc, inv_mul_cancel₀ hMu_ne, one_mul]
  rw [mcppiExpectedReinforce_def]
  change (M_v : ℝ)⁻¹ • ∑ r : Fin M_v, (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, (M_l : ℝ)⁻¹ • ∑ j : Fin M_l,
      ∑ y_u : ι, f k (φ k) (X_u i) y_u • ∑ y_l : ι, f k (φ k) (X_l k j).1 y_l •
        mcppiReinforceEstimator S (f k) lam η_S θ θ' (φ k) (X_val r).1 (X_val r).2 (X_u i)
          (X_l k j).1 y_u y_l = _
  simp_rw [hcol, Finset.sum_sub_distrib, smul_sub]; congr 1
  · rw [← Finset.smul_sum, smul_comm (M_v : ℝ)⁻¹ (M_u : ℝ)⁻¹]
    exact congrArg ((M_u : ℝ)⁻¹ • ·) (pull_val_avg univ univ M_v lam η_S gv
      (fun i y_u ↦ f k (φ k) (X_u i) y_u) vu wu)
  · rw [← Finset.smul_sum, smul_comm (M_v : ℝ)⁻¹ (M_l : ℝ)⁻¹]
    exact congrArg ((M_l : ℝ)⁻¹ • ·) (pull_val_avg univ univ M_v lam η_S gv
      (fun m y_l ↦ f k (φ k) (X_l k m).1 y_l) vl wl)

private lemma sum_sum_smul_fderiv_ce {M : ℕ} [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (g_val : EuclideanSpace ℝ I_θ) (f_k : EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (φ_k : EuclideanSpace ℝ I_φ) (X : Fin M → 𝒳) (v : Fin M → ι → EuclideanSpace ℝ I_θ)
    (lam η_S : ℝ) (hf_diff : ∀ i y, DifferentiableAt ℝ (fun ψ ↦ f_k ψ (X i) y) φ_k)
    (hf_pos : ∀ i y, 0 < f_k φ_k (X i) y) :
    (η_S * lam * (M : ℝ)⁻¹) • ∑ i : Fin M, ∑ y : ι, ⟪g_val, v i y⟫ •
        fderiv ℝ (fun ψ ↦ f_k ψ (X i) y) φ_k =
      -((M : ℝ)⁻¹ • ∑ i : Fin M, ∑ y : ι, (lam * η_S * f_k φ_k (X i) y * ⟪g_val, v i y⟫) •
        toDual ℝ (EuclideanSpace ℝ I_φ) (gradient (fun ψ ↦ pointCrossEntropy y (f_k ψ (X i)))
          φ_k)) := by
  simp only [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toDual_fderiv_eq_neg_mul_toDual_ce (hf_diff i y) (hf_pos i y)]
  simp only [smul_neg, smul_smul]; congr 2; ring

private lemma sum_update_erase {E F : Type*} [AddCommMonoid F]
    (k : Fin K) (u : Fin K → E → F) (φ : Fin K → E) (ψ : E) :
    ∑ j : Fin K, u j (Function.update φ k ψ j) = u k ψ + ∑ j ∈ Finset.univ.erase k, u j (φ j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

/-- Exact Fréchet derivative of `mcppiBatchFeedbackObj` with respect to teacher `k`'s
parameter `φ^k`: its dual vector is `mcppiExpectedReinforce`. -/
theorem hasFDerivAt_mcppiBatchFeedbackObj [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ)
    (k : Fin K) (hMu : 0 < M_u) (hMl : 0 < M_l)
    (hSu_diff : ∀ i y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_u i) y) θ)
    (hSu_pos : ∀ i y, 0 < S θ (X_u i) y)
    (hSl_diff : ∀ j m y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_l j m).1 y) θ)
    (hSl_pos : ∀ j m y, 0 < S θ (X_l j m).1 y)
    (hfu_diff : ∀ i y, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_u i) y) (φ k))
    (hfl_diff : ∀ m y, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_l k m).1 y) (φ k))
    (hfu_pos : ∀ i y, 0 < f k (φ k) (X_u i) y) (hfl_pos : ∀ m y, 0 < f k (φ k) (X_l k m).1 y)
    (hfu_sum : ∀ i : Fin M_u, ∑ y : ι, f k (φ k) (X_u i) y = 1)
    (hfl_sum : ∀ m : Fin M_l, ∑ y : ι, f k (φ k) (X_l k m).1 y = 1)
    (hSv_diff : ∀ r : Fin M_v, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_val r).1 (X_val r).2)
      (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ))
    (hSv_pos : ∀ r : Fin M_v,
      0 < S (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ) (X_val r).1 (X_val r).2) :
    HasFDerivAt
      (fun ψ ↦ mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ (Function.update φ k ψ))
      (toDual ℝ (EuclideanSpace ℝ I_φ)
        (mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k)) (φ k) := by
  let θ' := mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ
  let g_val := (M_v : ℝ)⁻¹ • ∑ r : Fin M_v,
    gradient (fun ϑ ↦ pointCrossEntropy (X_val r).2 (S ϑ (X_val r).1)) θ'
  let v_u i y := gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_u i))) θ
  let v_l j m y := gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ (X_l j m).1)) θ
  let v_true j m := gradient (fun ϑ ↦ pointCrossEntropy (X_l j m).2 (S ϑ (X_l j m).1)) θ
  let rest_u := ∑ j ∈ univ.erase k, (M_u : ℝ)⁻¹ • ∑ i, ∑ y, f j (φ j) (X_u i) y • v_u i y
  let rest_l := ∑ j ∈ univ.erase k, (M_l : ℝ)⁻¹ • ∑ m,
    (lam • ∑ y, f j (φ j) (X_l j m).1 y • v_l j m y - v_true j m)
  let c_const := θ - η_S • (lam • rest_u - rest_l) + η_S • (M_l : ℝ)⁻¹ • ∑ m, -v_true k m
  let θ'_alt (ψ : EuclideanSpace ℝ I_φ) := c_const - (η_S * lam * (M_u : ℝ)⁻¹) • ∑ i, ∑ y,
    f k ψ (X_u i) y • v_u i y + (η_S * lam * (M_l : ℝ)⁻¹) • ∑ m, ∑ y,
    f k ψ (X_l k m).1 y • v_l k m y
  have hθ'_eq ψ : mcppiBatchOneStepParam S f lam η_S X_u X_l θ (Function.update φ k ψ) =
      θ'_alt ψ := by
    rw [mcppiBatchOneStepParam_def, gradient_mcppiBatchStudentLoss_eq S f lam X_u X_l θ
      (Function.update φ k ψ) hSu_diff hSu_pos hSl_diff hSl_pos, sum_update_erase k (fun j w ↦
      (M_u : ℝ)⁻¹ • ∑ i, ∑ y, f j w (X_u i) y • v_u i y) φ ψ, sum_update_erase k (fun j w ↦
      (M_l : ℝ)⁻¹ • ∑ m, (lam • ∑ y, f j w (X_l j m).1 y • v_l j m y - v_true j m)) φ ψ]
    have hlk : (M_l : ℝ)⁻¹ • ∑ m, (lam • ∑ y, f k ψ (X_l k m).1 y • v_l k m y - v_true k m) =
        (lam * (M_l : ℝ)⁻¹) • ∑ m, ∑ y, f k ψ (X_l k m).1 y • v_l k m y + (M_l : ℝ)⁻¹ • ∑ m,
          (-v_true k m) := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_smul]
      rw [mul_comm (M_l : ℝ)⁻¹ lam]
    rw [hlk]; simp only [θ'_alt, c_const, rest_u, rest_l, smul_add, smul_sub, smul_smul,
      mul_assoc]; abel
  have hθ'_deriv : HasFDerivAt θ'_alt (-(η_S * lam * (M_u : ℝ)⁻¹) • ∑ i : Fin M_u, ∑ y : ι,
      (fderiv ℝ (fun ψ ↦ f k ψ (X_u i) y) (φ k)).smulRight (v_u i y) + (η_S * lam * (M_l : ℝ)⁻¹) •
      ∑ m : Fin M_l, ∑ y : ι, (fderiv ℝ (fun ψ ↦ f k ψ (X_l k m).1 y) (φ k)).smulRight (v_l k m y))
      (φ k) := by
    refine HasFDerivAt.fun_add ?_ (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun m _ ↦
      HasFDerivAt.fun_sum fun y _ ↦ (hfl_diff m y).hasFDerivAt.smul_const (v_l k m y)) _)
    simpa only [zero_sub, neg_smul] using (hasFDerivAt_const c_const (φ k)).fun_sub
      (HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun y _ ↦
        (hfu_diff i y).hasFDerivAt.smul_const (v_u i y)) _)
  have houter : HasFDerivAt (fun ϑ ↦ (M_v : ℝ)⁻¹ * ∑ r : Fin M_v, pointCrossEntropy (X_val r).2
      (S ϑ (X_val r).1)) (toDual ℝ (EuclideanSpace ℝ I_θ) g_val) θ' := by
    simp only [g_val, map_smul, map_sum]
    exact (HasFDerivAt.fun_sum fun r _ ↦
      hasFDerivAt_pointCrossEntropy_euclid (hSv_diff r) (hSv_pos r)).const_mul (M_v : ℝ)⁻¹
  have hcomp : HasFDerivAt (fun ψ ↦ (M_v : ℝ)⁻¹ * ∑ r : Fin M_v, pointCrossEntropy (X_val r).2
        (S (θ'_alt ψ) (X_val r).1)) ((toDual ℝ (EuclideanSpace ℝ I_θ) g_val).comp
      (-(η_S * lam * (M_u : ℝ)⁻¹) • ∑ i : Fin M_u, ∑ y : ι, (fderiv ℝ (fun ψ ↦
          f k ψ (X_u i) y) (φ k)).smulRight (v_u i y) + (η_S * lam * (M_l : ℝ)⁻¹) • ∑ m : Fin M_l,
        ∑ y : ι, (fderiv ℝ (fun ψ ↦ f k ψ (X_l k m).1 y) (φ k)).smulRight (v_l k m y))) (φ k) :=
    ((show θ'_alt (φ k) = θ' by rw [← hθ'_eq (φ k), Function.update_eq_self]) ▸ houter).comp
      (φ k) hθ'_deriv
  rw [show (fun ψ ↦ mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ (Function.update φ k ψ)) =
      fun ψ ↦ (M_v : ℝ)⁻¹ * ∑ r : Fin M_v, pointCrossEntropy (X_val r).2
        (S (θ'_alt ψ) (X_val r).1) from funext fun ψ ↦ by simp only [mcppiBatchFeedbackObj_def,
          hθ'_eq]]
  convert hcomp using 1
  rw [expectedReinforce_expand S f lam η_S X_u X_l X_val θ φ k hMu hMl hfu_sum hfl_sum]
  change toDual ℝ (EuclideanSpace ℝ I_φ) ((M_u : ℝ)⁻¹ • ∑ i, ∑ y, (lam * η_S * f k (φ k) (X_u i) y
      * ⟪g_val, v_u i y⟫) • gradient (fun ψ ↦ pointCrossEntropy y (f k ψ (X_u i))) (φ k) -
      (M_l : ℝ)⁻¹ • ∑ m, ∑ y, (lam * η_S * f k (φ k) (X_l k m).1 y * ⟪g_val, v_l k m y⟫) •
        gradient (fun ψ ↦ pointCrossEntropy y (f k ψ (X_l k m).1)) (φ k)) = _
  simp only [map_sub, map_smul, map_sum, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, toDual_comp_sum_sum_smulRight]
  rw [sub_eq_add_neg]; congr 1
  · rw [neg_smul, sum_sum_smul_fderiv_ce g_val (f k) (φ k) X_u v_u lam η_S hfu_diff hfu_pos,
      neg_neg]
  · exact (sum_sum_smul_fderiv_ce g_val (f k) (φ k) (fun m ↦ (X_l k m).1) (v_l k) lam η_S
      hfl_diff hfl_pos).symm

/-- Exact gradient identity for the 1-step MCPPI teacher feedback objective: the gradient of
`mcppiBatchFeedbackObj` with respect to teacher `k`'s parameters `φ^k` equals
`mcppiExpectedReinforce`. -/
theorem gradient_mcppiBatchFeedbackObj_eq_expected_reinforce [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ)
    (k : Fin K) (hMu : 0 < M_u) (hMl : 0 < M_l)
    (hSu_diff : ∀ i y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_u i) y) θ)
    (hSu_pos : ∀ i y, 0 < S θ (X_u i) y)
    (hSl_diff : ∀ j m y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_l j m).1 y) θ)
    (hSl_pos : ∀ j m y, 0 < S θ (X_l j m).1 y)
    (hfu_diff : ∀ i y, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_u i) y) (φ k))
    (hfl_diff : ∀ m y, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_l k m).1 y) (φ k))
    (hfu_pos : ∀ i y, 0 < f k (φ k) (X_u i) y) (hfl_pos : ∀ m y, 0 < f k (φ k) (X_l k m).1 y)
    (hfu_sum : ∀ i : Fin M_u, ∑ y : ι, f k (φ k) (X_u i) y = 1)
    (hfl_sum : ∀ m : Fin M_l, ∑ y : ι, f k (φ k) (X_l k m).1 y = 1)
    (hSv_diff : ∀ r : Fin M_v, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_val r).1 (X_val r).2)
      (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ))
    (hSv_pos : ∀ r : Fin M_v,
      0 < S (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ) (X_val r).1 (X_val r).2) :
    gradient (fun ψ ↦ mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ (Function.update φ k ψ))
        (φ k) = mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k :=
  (by simpa only [LinearIsometryEquiv.symm_apply_apply] using (hasFDerivAt_mcppiBatchFeedbackObj S f
    lam η_S X_u X_l X_val θ φ k hMu hMl hSu_diff hSu_pos hSl_diff hSl_pos hfu_diff hfl_diff hfu_pos
    hfl_pos hfu_sum hfl_sum hSv_diff hSv_pos).hasGradientAt : HasGradientAt (fun ψ ↦
      mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ (Function.update φ k ψ))
    (mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k) (φ k)).gradient

/-- Sampled mini-batch MCPPI student cross-entropy loss with pseudo-labels `y_u` and `y_l`. -/
noncomputable def mcppiSampledStudentLoss (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (lam : ℝ)
    (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι) (y_u : Fin K → Fin M_u → ι)
    (y_l : Fin K → Fin M_l → ι) (θ : EuclideanSpace ℝ I_θ) : ℝ :=
  lam * ∑ k : Fin K, (M_u : ℝ)⁻¹ * ∑ i : Fin M_u, pointCrossEntropy (y_u k i) (S θ (X_u i)) -
    ∑ k : Fin K, (M_l : ℝ)⁻¹ * ∑ j : Fin M_l, (lam * pointCrossEntropy (y_l k j) (S θ (X_l k j).1) -
      pointCrossEntropy (X_l k j).2 (S θ (X_l k j).1))

/-- Teacher `k` ERM cross-entropy gradient on labeled batch `X_val`. -/
noncomputable def mcppiTeacherErmGrad [Fintype I_φ] (f_k : EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (X_val : Fin M_v → 𝒳 × ι) (φ_k : EuclideanSpace ℝ I_φ) : EuclideanSpace ℝ I_φ :=
  (M_v : ℝ)⁻¹ • ∑ r : Fin M_v,
    gradient (fun ψ ↦ pointCrossEntropy (X_val r).2 (f_k ψ (X_val r).1)) φ_k

/-- Batch-averaged Monte Carlo REINFORCE gradient estimator for teacher `k`. -/
noncomputable def mcppiBatchReinforceGrad [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f_k : EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l_k : Fin M_l → 𝒳 × ι) (X_val : Fin M_v → 𝒳 × ι)
    (θ θ' : EuclideanSpace ℝ I_θ) (φ_k : EuclideanSpace ℝ I_φ)
    (y_u_k : Fin M_u → ι) (y_l_k : Fin M_l → ι) : EuclideanSpace ℝ I_φ :=
  (M_v : ℝ)⁻¹ • ∑ r : Fin M_v, (M_u : ℝ)⁻¹ • ∑ i : Fin M_u, (M_l : ℝ)⁻¹ • ∑ j : Fin M_l,
    mcppiReinforceEstimator S f_k lam η_S θ θ' φ_k
      (X_val r).1 (X_val r).2 (X_u i) (X_l_k j).1 (y_u_k i) (y_l_k j)

/-- Batch MCPPI teacher objective combining ERM cross-entropy and `mcppiBatchFeedbackObj`. -/
noncomputable def mcppiBatchTeacherObj [Fintype ι] [Fintype I_θ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ)
    (k : Fin K) : ℝ :=
  (M_v : ℝ)⁻¹ * ∑ r : Fin M_v, pointCrossEntropy (X_val r).2 (f k (φ k) (X_val r).1) +
    mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ φ

/-- Exact gradient of `mcppiBatchTeacherObj` with respect to `φ^k` equals
`mcppiTeacherErmGrad + mcppiExpectedReinforce`. -/
theorem gradient_mcppiBatchTeacherObj_eq [Fintype ι] [Fintype I_θ] [Fintype I_φ]
    (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ) (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ)
    (lam η_S : ℝ) (X_u : Fin M_u → 𝒳) (X_l : Fin K → Fin M_l → 𝒳 × ι)
    (X_val : Fin M_v → 𝒳 × ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ)
    (k : Fin K) (hMu : 0 < M_u) (hMl : 0 < M_l)
    (hSu_diff : ∀ i y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_u i) y) θ)
    (hSu_pos : ∀ i y, 0 < S θ (X_u i) y)
    (hSl_diff : ∀ j m y, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_l j m).1 y) θ)
    (hSl_pos : ∀ j m y, 0 < S θ (X_l j m).1 y)
    (hfu_diff : ∀ i y, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_u i) y) (φ k))
    (hfl_diff : ∀ m y, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_l k m).1 y) (φ k))
    (hfu_pos : ∀ i y, 0 < f k (φ k) (X_u i) y) (hfl_pos : ∀ m y, 0 < f k (φ k) (X_l k m).1 y)
    (hfu_sum : ∀ i : Fin M_u, ∑ y : ι, f k (φ k) (X_u i) y = 1)
    (hfl_sum : ∀ m : Fin M_l, ∑ y : ι, f k (φ k) (X_l k m).1 y = 1)
    (hfv_diff : ∀ r : Fin M_v, DifferentiableAt ℝ (fun ψ ↦ f k ψ (X_val r).1 (X_val r).2) (φ k))
    (hfv_pos : ∀ r : Fin M_v, 0 < f k (φ k) (X_val r).1 (X_val r).2)
    (hSv_diff : ∀ r : Fin M_v, DifferentiableAt ℝ (fun ϑ ↦ S ϑ (X_val r).1 (X_val r).2)
      (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ))
    (hSv_pos : ∀ r : Fin M_v,
      0 < S (mcppiBatchOneStepParam S f lam η_S X_u X_l θ φ) (X_val r).1 (X_val r).2) :
    gradient (fun ψ ↦ mcppiBatchTeacherObj S f lam η_S X_u X_l X_val θ (Function.update φ k ψ) k)
        (φ k) = mcppiTeacherErmGrad (f k) X_val (φ k) +
      mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k := by
  have herm : HasFDerivAt (fun ψ ↦ (M_v : ℝ)⁻¹ * ∑ r : Fin M_v, pointCrossEntropy (X_val r).2
      (f k ψ (X_val r).1)) (toDual ℝ (EuclideanSpace ℝ I_φ) (mcppiTeacherErmGrad (f k) X_val (φ k)))
      (φ k) := by
    simp only [mcppiTeacherErmGrad, map_smul, map_sum]
    exact (HasFDerivAt.fun_sum fun r _ ↦
      hasFDerivAt_pointCrossEntropy_euclid (hfv_diff r) (hfv_pos r)).const_mul (M_v : ℝ)⁻¹
  have hfb := hasFDerivAt_mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ φ k hMu hMl hSu_diff
    hSu_pos hSl_diff hSl_pos hfu_diff hfl_diff hfu_pos hfl_pos hfu_sum hfl_sum hSv_diff hSv_pos
  have htot : HasFDerivAt (fun ψ ↦ mcppiBatchTeacherObj S f lam η_S X_u X_l X_val θ
        (Function.update φ k ψ) k) (toDual ℝ (EuclideanSpace ℝ I_φ) (mcppiTeacherErmGrad (f k)
      X_val (φ k) + mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k)) (φ k) := by
    simpa only [mcppiBatchTeacherObj, Function.update_self, map_add] using herm.fun_add hfb
  simpa only [LinearIsometryEquiv.symm_apply_apply] using htot.hasGradientAt.gradient

/-- One iteration of Algorithm 2 (MCPPI): updates student `θ` and each teacher `φ k`. -/
noncomputable def mcppiStep [Fintype I_θ] [Fintype I_φ] (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ)
    (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ) (lam η_S η_T : ℝ) (X_u : Fin M_u → 𝒳)
    (X_l : Fin K → Fin M_l → 𝒳 × ι) (X_val : Fin M_v → 𝒳 × ι) (y_u : Fin K → Fin M_u → ι)
    (y_l : Fin K → Fin M_l → ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) :
    EuclideanSpace ℝ I_θ × (Fin K → EuclideanSpace ℝ I_φ) :=
  let θ' := mplOneStepUpdate θ η_S (gradient (mcppiSampledStudentLoss S lam X_u X_l y_u y_l) θ)
  (θ', fun k ↦ φ k - η_T • (mcppiTeacherErmGrad (f k) X_val (φ k) +
    mcppiBatchReinforceGrad S (f k) lam η_S X_u (X_l k) X_val θ θ' (φ k) (y_u k) (y_l k)))

/-- Student parameter output of `mcppiStep`. -/
lemma mcppiStep_fst [Fintype I_θ] [Fintype I_φ] (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ)
    (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ) (lam η_S η_T : ℝ) (X_u : Fin M_u → 𝒳)
    (X_l : Fin K → Fin M_l → 𝒳 × ι) (X_val : Fin M_v → 𝒳 × ι) (y_u : Fin K → Fin M_u → ι)
    (y_l : Fin K → Fin M_l → ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ) :
    (mcppiStep S f lam η_S η_T X_u X_l X_val y_u y_l θ φ).1 =
      mplOneStepUpdate θ η_S (gradient (mcppiSampledStudentLoss S lam X_u X_l y_u y_l) θ) := rfl

/-- Teacher parameter output of `mcppiStep` for fold `k`. -/
lemma mcppiStep_snd [Fintype I_θ] [Fintype I_φ] (S : EuclideanSpace ℝ I_θ → 𝒳 → ι → ℝ)
    (f : Fin K → EuclideanSpace ℝ I_φ → 𝒳 → ι → ℝ) (lam η_S η_T : ℝ) (X_u : Fin M_u → 𝒳)
    (X_l : Fin K → Fin M_l → 𝒳 × ι) (X_val : Fin M_v → 𝒳 × ι) (y_u : Fin K → Fin M_u → ι)
    (y_l : Fin K → Fin M_l → ι) (θ : EuclideanSpace ℝ I_θ) (φ : Fin K → EuclideanSpace ℝ I_φ)
    (k : Fin K) : (mcppiStep S f lam η_S η_T X_u X_l X_val y_u y_l θ φ).2 k = φ k - η_T •
      (mcppiTeacherErmGrad (f k) X_val (φ k) + mcppiBatchReinforceGrad S (f k) lam η_S X_u (X_l k)
        X_val θ (mcppiStep S f lam η_S η_T X_u X_l X_val y_u y_l θ φ).1 (φ k) (y_u k) (y_l k)) :=
  rfl

end BatchMCPPI

section SoftmaxWitness

private noncomputable def softmax2CE (x : ℝ) (y : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pointCrossEntropy y ((Finset.univ : Finset (Fin 2)).softmax (fun j ↦ θ j * x))

private lemma differentiableAt_softmax_linear {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ₀ : EuclideanSpace ℝ ι) (c : ℝ) (y : ι) : DifferentiableAt ℝ
      (fun θ : EuclideanSpace ℝ ι ↦ (Finset.univ : Finset ι).softmax (fun j ↦ θ j * c) y) θ₀ := by
  simp_rw [Finset.softmax_apply, div_eq_mul_inv]
  refine DifferentiableAt.fun_mul ((PiLp.hasFDerivAt_apply 2 _ y).differentiableAt.mul_const c).exp
    (DifferentiableAt.fun_inv (DifferentiableAt.fun_sum fun j _ ↦ ((PiLp.hasFDerivAt_apply 2 _
      j).differentiableAt.mul_const c).exp) (Finset.sum_exp_pos Finset.univ_nonempty _).ne')

private lemma hasDerivAt_softmax_zero_line (x : ℝ) (y : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ softmax2CE x y (t • EuclideanSpace.single 0 (1 : ℝ)))
      (if y = 0 then -(x / 2) else x / 2) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp (t * x) + 1))
      ((Real.exp ((0 : ℝ) * x) * x) / (Real.exp ((0 : ℝ) * x) + 1)) 0 := HasDerivAt.log
    (by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).exp).add_const (1 : ℝ)) (by positivity)
  fin_cases y
  · change HasDerivAt (fun t : ℝ ↦ softmax2CE x 0 (t • e₀)) (-(x / 2)) 0
    have hrew : (fun t : ℝ ↦ softmax2CE x 0 (t • e₀)) =
        fun t : ℝ ↦ Real.log (Real.exp (t * x) + 1) - t * x := by
      ext t; simp [softmax2CE, pointCrossEntropy_def, Finset.log_softmax Finset.univ_nonempty,
        Finset.logSumExp_def, Fin.sum_univ_two, e₀]
    rw [hrew]; convert hlog.sub ((hasDerivAt_id (0 : ℝ)).mul_const x) using 1
    · ext t; simp
    · norm_num; ring
  · change HasDerivAt (fun t : ℝ ↦ softmax2CE x 1 (t • e₀)) (x / 2) 0
    have hrew : (fun t : ℝ ↦ softmax2CE x 1 (t • e₀)) =
        fun t : ℝ ↦ Real.log (Real.exp (t * x) + 1) - 0 := by
      ext t; simp [softmax2CE, pointCrossEntropy_def, Finset.log_softmax Finset.univ_nonempty,
        Finset.logSumExp_def, Fin.sum_univ_two, e₀]
    rw [hrew]; convert hlog.sub (hasDerivAt_const (0 : ℝ) (0 : ℝ)) using 1; norm_num

private lemma gradient_softmax_zero_eq_smul (x : ℝ) (y : Fin 2) :
    gradient (softmax2CE x y) 0 = (if y = 0 then -(x / 2) else x / 2) •
      (EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let d := e₀ + e₁; let g := gradient (softmax2CE x y) 0
  have hdiff : DifferentiableAt ℝ (softmax2CE x y) 0 := ((differentiableAt_softmax_linear 0 x y).log
    (Finset.softmax_pos Finset.univ_nonempty _ y).ne').fun_neg
  have hg0 : ⟪g, e₀⟫ = if y = 0 then -(x / 2) else x / 2 := by
    have hf := (by simpa [zero_smul] using hdiff.hasFDerivAt : HasFDerivAt (softmax2CE x y)
      (fderiv ℝ (softmax2CE x y) 0) ((0 : ℝ) • e₀)).comp_hasDerivAt (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀)
    rw [← toDual_gradient, toDual_apply_apply] at hf
    exact hf.unique (hasDerivAt_softmax_zero_line x y)
  have hdiag : HasDerivAt (fun t : ℝ ↦ softmax2CE x y (t • d)) 0 0 := by
    have hc : (fun t : ℝ ↦ softmax2CE x y (t • d)) = fun _ ↦ -Real.log ((2 : ℝ)⁻¹) := by
      ext t; have hfn : (fun j : Fin 2 ↦ (t • d) j * x) = fun _ ↦ t * x := by
        ext j; fin_cases j <;> simp [d, e₀, e₁]
      rw [softmax2CE, pointCrossEntropy_def, hfn,
        Finset.softmax_const Finset.univ_nonempty (t * x) y, Finset.card_fin]; norm_num
    rw [hc]; exact hasDerivAt_const 0 _
  have hsum : ⟪g, d⟫ = 0 := by
    have hf := (by simpa [zero_smul] using hdiff.hasFDerivAt : HasFDerivAt (softmax2CE x y)
      (fderiv ℝ (softmax2CE x y) 0) ((0 : ℝ) • d)).comp_hasDerivAt (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const d)
    rw [← toDual_gradient, toDual_apply_apply] at hf; exact hf.unique hdiag
  have hg1 : ⟪g, e₁⟫ = -⟪g, e₀⟫ := by dsimp only [d] at hsum; rw [inner_add_right] at hsum; linarith
  have hc0 : g 0 = ⟪g, e₀⟫ := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hc1 : g 1 = ⟪g, e₁⟫ := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  ext j; change g j = _; fin_cases j <;> fin_cases y <;> simp [hc0, hc1, hg1, hg0, e₀, e₁]

/-- Concrete 2-class softmax teacher-student witness verifying positivity, unit-sum simplex
normalization, `gradient_mcppiBatchFeedbackObj_eq_expected_reinforce`, and non-vanishing of
both the hyperparameters (`lam`, `η_S`) and the expected REINFORCE feedback gradient. -/
theorem exists_mcppi_reinforce_witness :
    let S : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ :=
      fun θ x ↦ (Finset.univ : Finset (Fin 2)).softmax (fun y ↦ θ y * x)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ :=
      fun k φ x ↦ (Finset.univ : Finset (Fin 2)).softmax (fun y ↦ φ y * (x + (k : ℝ)))
    ∃ (X_u : Fin 2 → ℝ) (X_l : Fin 2 → Fin 2 → ℝ × Fin 2) (X_val : Fin 1 → ℝ × Fin 2)
      (lam η_S : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (k : Fin 2), lam ≠ 0 ∧ η_S ≠ 0 ∧
      (∀ ϑ x y, 0 < S ϑ x y) ∧ (∀ ϑ x, ∑ y : Fin 2, S ϑ x y = 1) ∧
      (∀ j ψ x y, 0 < f j ψ x y) ∧ (∀ j ψ x, ∑ y : Fin 2, f j ψ x y = 1) ∧
      gradient (fun ψ ↦ mcppiBatchFeedbackObj S f lam η_S X_u X_l X_val θ (Function.update φ k ψ))
          (φ k) = mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k ∧
      mcppiExpectedReinforce S f lam η_S X_u X_l X_val θ φ k ≠ 0 := by
  intro S f; refine ⟨fun _ ↦ 1, fun _ _ ↦ (0, 0), fun _ ↦ (1, 0), 1, 1, 0, fun _ ↦ 0, 0, ?_⟩
  have hSp : ∀ ϑ x y, 0 < S ϑ x y := fun _ _ y ↦ Finset.softmax_pos Finset.univ_nonempty _ y
  have hSs : ∀ ϑ x, ∑ y : Fin 2, S ϑ x y = 1 := fun _ _ ↦ Finset.sum_softmax Finset.univ_nonempty _
  have hfp : ∀ j ψ x y, 0 < f j ψ x y := fun _ _ _ y ↦ Finset.softmax_pos Finset.univ_nonempty _ y
  have hfs j ψ x : ∑ y : Fin 2, f j ψ x y = 1 := Finset.sum_softmax Finset.univ_nonempty _
  have hSd ϑ x y : DifferentiableAt ℝ (fun w ↦ S w x y) ϑ := differentiableAt_softmax_linear ϑ x y
  have hfd := @differentiableAt_softmax_linear (Fin 2) _ _ 0
  have hgrad := @gradient_mcppiBatchFeedbackObj_eq_expected_reinforce 2 2 2 1 _ _ _ _ _ _ _
    S f 1 1 (fun _ ↦ 1) (fun _ _ ↦ (0, 0)) (fun _ ↦ (1, 0)) 0 (fun _ ↦ 0) 0 (by decide)
    (by decide) (fun _ ↦ hSd 0 1) (fun _ ↦ hSp 0 1) (fun _ _ ↦ hSd 0 0) (fun _ _ ↦ hSp 0 0)
    (fun _ ↦ hfd _) (fun _ ↦ hfd _) (fun _ ↦ hfp 0 0 1) (fun _ ↦ hfp 0 0 0)
    (fun _ ↦ hfs 0 0 1) (fun _ ↦ hfs 0 0 0) (fun _ ↦ hSd _ 1 0) (fun _ ↦ hSp _ 1 0)
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  have hvu y : gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ 1)) 0 =
      (if y = 0 then -((1 : ℝ) / 2) else (1 : ℝ) / 2) • e := gradient_softmax_zero_eq_smul 1 y
  have hvl (y : Fin 2) : gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ 0)) 0 = 0 := by simp [S]
  have hf_0 j c (y : Fin 2) : f j (0 : EuclideanSpace ℝ (Fin 2)) c y = (2 : ℝ)⁻¹ := by
    simpa [f] using Finset.softmax_const Finset.univ_nonempty (0 : ℝ) y
  have hθ' : @mcppiBatchOneStepParam 2 2 2 ℝ (Fin 2) (Fin 2) (Fin 2) _ _ S f 1 1
      (fun _ ↦ 1) (fun _ _ ↦ (0, 0)) 0 (fun _ ↦ 0) = 0 := by
    rw [mcppiBatchOneStepParam_def, gradient_mcppiBatchStudentLoss_eq S f 1 (fun _ ↦ 1)
      (fun _ _ ↦ (0, 0)) 0 (fun _ ↦ 0) (fun _ ↦ hSd 0 1) (fun _ ↦ hSp 0 1)
      (fun _ _ ↦ hSd 0 0) (fun _ _ ↦ hSp 0 0)]
    simp [hvl, hf_0, hvu, Fin.sum_univ_two]
  have hne : @mcppiExpectedReinforce 2 2 2 1 ℝ (Fin 2) (Fin 2) (Fin 2) _ _ _ S f 1 1
      (fun _ ↦ 1) (fun _ _ ↦ (0, 0)) (fun _ ↦ (1, 0)) 0 (fun _ ↦ 0) 0 ≠ 0 := by
    intro heq; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [PiLp.zero_apply] at hc
    have hvf y : gradient (fun ψ ↦ pointCrossEntropy y (f 0 ψ 1)) 0 =
        gradient (fun ϑ ↦ pointCrossEntropy y (S ϑ 1)) 0 := by
      congr 1; ext ψ; simp [f, S]
    have hei : ⟪e, e⟫ = 2 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e]
    rw [mcppiExpectedReinforce_def] at hc; dsimp only at hc; rw [hθ'] at hc
    simp only [mcppiReinforceEstimator_def, hvl, inner_zero_right, mul_zero, zero_smul, sub_zero,
      hvf, hvu, hf_0 0 1, hf_0 0 0, Fin.sum_univ_two, Finset.sum_const, Finset.card_fin, one_mul,
      inner_smul_left, inner_smul_right, hei, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
    norm_num [e] at hc
  exact ⟨one_ne_zero, one_ne_zero, hSp, hSs, hfp, hfs, hgrad, hne⟩

end SoftmaxWitness

end Papers.arxiv_2405_15415
