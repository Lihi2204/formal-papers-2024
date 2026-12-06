module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_09663.VirtualSystem
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Conditional Observation Factorization and Bayes' Rule for the Virtual System

This module derives the conditional observation likelihood factorization, marginal observation
evidence positivity (`virtualObsMarginalPDF_pos`), and regular conditional Bayes posterior kernels
(`virtualBayesPosteriorKernel`, `condDistrib_virtualNoise_given_obs_eq`,
`condDistrib_virtualStateProcess_given_obs_eq`) for the virtual auxiliary system formalized in
[`VirtualSystem.lean`](Papers/arxiv_2410_09663/VirtualSystem.lean).
-/

public section

namespace Papers.arxiv_2410_09663

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal Kronecker Matrix Papers.arxiv_2410_09663

/-! ### Conditional Observation Factorization, Joint Density, and Bayes' Rule -/

section VirtualBayes

private lemma measurable_pi_eval {ι β : Type*} [MeasurableSpace β] (i : ι) :
    Measurable (fun f : ι → β ↦ f i) :=
  measurable_pi_apply i

private lemma measurable_matrix_add {α ι κ : Type*} [MeasurableSpace α]
    {f g : α → Matrix ι κ ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a + g a :=
  Measurable.of_eval_matrix _ fun i j ↦
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hf).add
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hg)

/-- Single-step virtual observation likelihood factor
`p(X^{ref} | X_t) * p(U^{ref} | U_t)` evaluated at `y_t = [y_X; y_U]`. -/
noncomputable def virtualObsSingleDensity {n l m : ℕ}
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ)
    (y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) : ℝ :=
  matrixNormalPDFReal X SigmaVX PsiVX (y.submatrix Sum.inl id) *
    matrixNormalPDFReal U SigmaVU PsiVU (y.submatrix Sum.inr id)

/-- Full horizon observation likelihood `p(Ȳ_{0:H} | W) = ∏_{t=0}^H p(Ȳ_t | X̄_t)`. -/
noncomputable def virtualObsLikelihood {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) : ℝ :=
  ∏ t : Fin (H + 1),
    virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
      (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) (y t)

/-- Prior process-noise density `p(W) = ∏_{s=0}^{H-1} p(W_s)`. -/
noncomputable def virtualPriorPDF {l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  ∏ s : Fin H, matrixNormalPDFReal 0 SigmaW PsiW (w s)

/-- Joint density `p(W, Ȳ_{0:H}) = p(W) * p(Ȳ_{0:H} | W)`. -/
noncomputable def virtualJointPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) : ℝ :=
  virtualPriorPDF SigmaW PsiW w *
    virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y

/-- Marginal evidence density `p(Ȳ_{0:H}) = ∫ p(w, Ȳ_{0:H}) dw`. -/
noncomputable def virtualObsMarginalPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) : ℝ :=
  ∫ w, virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y

/-- Exact Bayes posterior density `p(W | Ȳ_{0:H}) = p(W, Ȳ_{0:H}) / p(Ȳ_{0:H})`. -/
noncomputable def virtualBayesPosteriorPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) : ℝ :=
  virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y /
    virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y

lemma virtualObsSingleDensity_def {n l m : ℕ}
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ)
    (y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU X U y =
      matrixNormalPDFReal X SigmaVX PsiVX (y.submatrix Sum.inl id) *
        matrixNormalPDFReal U SigmaVU PsiVU (y.submatrix Sum.inr id) := by rfl

lemma virtualObsLikelihood_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y =
      ∏ t : Fin (H + 1),
        virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
          (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) (y t) := by rfl

lemma virtualPriorPDF_def {l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualPriorPDF SigmaW PsiW w =
      ∏ s : Fin H, matrixNormalPDFReal 0 SigmaW PsiW (w s) := by rfl

lemma virtualJointPDF_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y =
      virtualPriorPDF SigmaW PsiW w *
        virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y := by rfl

lemma virtualObsMarginalPDF_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y =
      ∫ w, virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y := by rfl

lemma virtualBayesPosteriorPDF_def {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y =
      virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y /
        virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y := by rfl

lemma virtualObsSingleDensity_nonneg {n l m : ℕ}
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ)
    (y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 ≤ virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU X U y :=
  mul_nonneg (matrixNormalPDFReal_nonneg _ _ _ _) (matrixNormalPDFReal_nonneg _ _ _ _)

lemma virtualObsSingleDensity_pos {n l m : ℕ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (X : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin l) (Fin m) ℝ)
    (y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 < virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU X U y :=
  mul_pos (matrixNormalPDFReal_pos _ _ hSigmaVX hPsiVX)
    (matrixNormalPDFReal_pos _ _ hSigmaVU hPsiVU)

lemma virtualObsLikelihood_nonneg {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 ≤ virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y :=
  Finset.prod_nonneg fun _ _ ↦ virtualObsSingleDensity_nonneg _ _ _ _ _ _ _

lemma virtualObsLikelihood_pos {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 < virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y :=
  Finset.prod_pos fun _ _ ↦ virtualObsSingleDensity_pos hSigmaVX hPsiVX hSigmaVU hPsiVU _ _ _

lemma virtualPriorPDF_nonneg {l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    0 ≤ virtualPriorPDF SigmaW PsiW w :=
  Finset.prod_nonneg fun _ _ ↦ matrixNormalPDFReal_nonneg _ _ _ _

lemma virtualPriorPDF_pos {l m H : ℕ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    0 < virtualPriorPDF SigmaW PsiW w :=
  Finset.prod_pos fun _ _ ↦ matrixNormalPDFReal_pos _ _ hSigmaW hPsiW

lemma virtualJointPDF_nonneg {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 ≤ virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y :=
  mul_nonneg (virtualPriorPDF_nonneg _ _ _) (virtualObsLikelihood_nonneg _ _ _ _ _ _ _ _ _)

lemma virtualJointPDF_pos {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 < virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y :=
  mul_pos (virtualPriorPDF_pos hSigmaW hPsiW w)
    (virtualObsLikelihood_pos Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU w y)

lemma measurable_virtualObsSingleDensity {n l m : ℕ}
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun p : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ) ×
        Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦
      virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU p.1.1 p.1.2 p.2 := by
  have hsubX : Measurable fun y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦ y.submatrix Sum.inl id :=
    Measurable.of_eval_matrix _ fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply _)
  have hsubU : Measurable fun y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦ y.submatrix Sum.inr id :=
    Measurable.of_eval_matrix _ fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply _)
  have hmX : Measurable fun p : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ) ×
      Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦
      matrixNormalPDFReal p.1.1 SigmaVX PsiVX (p.2.submatrix Sum.inl id) :=
    (measurable_matrixNormalPDFReal_uncurry SigmaVX PsiVX).comp
      ((measurable_fst.comp measurable_fst).prodMk (hsubX.comp measurable_snd))
  have hmU : Measurable fun p : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ) ×
      Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦
      matrixNormalPDFReal p.1.2 SigmaVU PsiVU (p.2.submatrix Sum.inr id) :=
    (measurable_matrixNormalPDFReal_uncurry SigmaVU PsiVU).comp
      ((measurable_snd.comp measurable_fst).prodMk (hsubU.comp measurable_snd))
  exact hmX.mul hmU

lemma measurable_virtualObsLikelihood {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun p : (Fin H → Matrix (Fin l) (Fin m) ℝ) ×
        (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ↦
      virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU p.1 p.2 := by
  refine Finset.measurable_prod Finset.univ fun t _ ↦ ?_
  have harg : Measurable fun p : (Fin H → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ↦
      ((rolloutState Θ X₀ U₀ p.1 t, rolloutControl U₀ p.1 t), p.2 t) :=
    (((measurable_rolloutState Θ hact X₀ U₀ t).comp measurable_fst).prodMk
      ((measurable_rolloutControl U₀ t).comp measurable_fst)).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  exact (measurable_virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU).comp harg

lemma measurable_virtualPriorPDF {l m H : ℕ}
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (virtualPriorPDF (H := H) SigmaW PsiW) := by
  refine Finset.measurable_prod Finset.univ fun s _ ↦ ?_
  exact (measurable_matrixNormalPDFReal 0 SigmaW PsiW).comp (measurable_pi_apply s)

lemma measurable_virtualJointPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun p : (Fin H → Matrix (Fin l) (Fin m) ℝ) ×
        (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ↦
      virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.1 p.2 :=
  ((measurable_virtualPriorPDF SigmaW PsiW).comp measurable_fst).mul
    (measurable_virtualObsLikelihood Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU)

theorem map_processNoise_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX0 : ∃ SigmaVX PsiVX,
      HasLaw (fun ω ↦ VX ω 0) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    P.map W = volume.withDensity fun w ↦ ENNReal.ofReal (virtualPriorPDF SigmaW PsiW w) := by
  rw [(hasLaw_processNoise hW hVX0 hind).map_eq]
  have heq : (fun _ : Fin H ↦ matrixNormalMeasure 0 SigmaW PsiW) =
      fun _ ↦ (volume : Measure (Matrix (Fin l) (Fin m) ℝ)).withDensity
        (matrixNormalPDF 0 SigmaW PsiW) := by
    funext _; exact matrixNormalMeasure_eq_withDensity 0 hSigmaW hPsiW
  rw [heq]
  have : SigmaFinite ((volume : Measure (Matrix (Fin l) (Fin m) ℝ)).withDensity
      (matrixNormalPDF 0 SigmaW PsiW)) := by
    rw [← matrixNormalMeasure_eq_withDensity 0 hSigmaW hPsiW]; infer_instance
  have hpi := pi_volume_withDensity_fin
    (fun _ : Fin H ↦ matrixNormalPDF (0 : Matrix (Fin l) (Fin m) ℝ) SigmaW PsiW)
    (fun _ ↦ measurable_matrixNormalPDF 0 SigmaW PsiW)
  rw [hpi]
  congr 1
  ext w
  simp only [virtualPriorPDF, matrixNormalPDF_eq_ofReal]
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ matrixNormalPDFReal_nonneg _ _ _ _).symm

theorem integrable_virtualPriorPDF {l m H : ℕ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef) :
    Integrable (virtualPriorPDF (H := H) SigmaW PsiW) := by
  have : SigmaFinite ((volume : Measure (Matrix (Fin l) (Fin m) ℝ)).withDensity
      (matrixNormalPDF 0 SigmaW PsiW)) := by
    rw [← matrixNormalMeasure_eq_withDensity 0 hSigmaW hPsiW]; infer_instance
  have hpi : (Measure.pi fun _ : Fin H ↦ matrixNormalMeasure 0 SigmaW PsiW) =
      volume.withDensity fun w ↦ ENNReal.ofReal (virtualPriorPDF SigmaW PsiW w) := by
    have heq : (fun _ : Fin H ↦ matrixNormalMeasure 0 SigmaW PsiW) =
        fun _ ↦ (volume : Measure (Matrix (Fin l) (Fin m) ℝ)).withDensity
          (matrixNormalPDF 0 SigmaW PsiW) := by
      funext _; exact matrixNormalMeasure_eq_withDensity 0 hSigmaW hPsiW
    rw [heq, pi_volume_withDensity_fin _ (fun _ ↦ measurable_matrixNormalPDF 0 SigmaW PsiW)]
    congr 1; ext w
    simp only [virtualPriorPDF, matrixNormalPDF_eq_ofReal]
    exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ matrixNormalPDFReal_nonneg _ _ _ _).symm
  have huniv : ∫⁻ w : Fin H → Matrix (Fin l) (Fin m) ℝ,
      ENNReal.ofReal (virtualPriorPDF SigmaW PsiW w) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hpi]
    simp
  refine ⟨(measurable_virtualPriorPDF SigmaW PsiW).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦ virtualPriorPDF_nonneg _ _ w), huniv]
  exact ENNReal.one_lt_top

lemma virtualObsLikelihood_le_const {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y ≤
      (matrixNormalPDFReal 0 SigmaVX PsiVX 0 * matrixNormalPDFReal 0 SigmaVU PsiVU 0) ^
        (H + 1) := by
  have hsingle (t : Fin (H + 1)) :
      virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
        (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) (y t) ≤
        matrixNormalPDFReal 0 SigmaVX PsiVX 0 * matrixNormalPDFReal 0 SigmaVU PsiVU 0 := by
    have hX := matrixNormalPDFReal_le_self (rolloutState Θ X₀ U₀ w t) (y t |>.submatrix Sum.inl id)
      hSigmaVX hPsiVX
    have hU := matrixNormalPDFReal_le_self (rolloutControl U₀ w t) (y t |>.submatrix Sum.inr id)
      hSigmaVU hPsiVU
    rw [matrixNormalPDFReal_self_of_posDef _ hSigmaVX hPsiVX,
      ← matrixNormalPDFReal_self_of_posDef 0 hSigmaVX hPsiVX] at hX
    rw [matrixNormalPDFReal_self_of_posDef _ hSigmaVU hPsiVU,
      ← matrixNormalPDFReal_self_of_posDef 0 hSigmaVU hPsiVU] at hU
    exact mul_le_mul hX hU (matrixNormalPDFReal_nonneg _ _ _ _)
      (matrixNormalPDFReal_nonneg _ _ _ _)
  calc
    virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y
        ≤ ∏ _t : Fin (H + 1),
            (matrixNormalPDFReal 0 SigmaVX PsiVX 0 * matrixNormalPDFReal 0 SigmaVU PsiVU 0) :=
          Finset.prod_le_prod₀ (fun t _ ↦ virtualObsSingleDensity_nonneg _ _ _ _ _ _ _)
            fun t _ ↦ hsingle t
    _ = _ := by simp

theorem integrable_virtualJointPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    Integrable fun w ↦ virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y := by
  let C := (matrixNormalPDFReal 0 SigmaVX PsiVX 0 * matrixNormalPDFReal 0 SigmaVU PsiVU 0) ^
    (H + 1)
  have hint : Integrable fun w ↦ C * virtualPriorPDF (H := H) SigmaW PsiW w :=
    (integrable_virtualPriorPDF hSigmaW hPsiW).const_mul C
  refine hint.mono' ?_ (ae_of_all _ fun w ↦ ?_)
  · exact ((measurable_virtualJointPDF Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (virtualJointPDF_nonneg _ _ _ _ _ _ _ _ _ _ _)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (virtualObsLikelihood_le_const Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU w y)
      (virtualPriorPDF_nonneg _ _ _)

theorem virtualObsMarginalPDF_pos {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    0 < virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y := by
  have hint := integrable_virtualJointPDF Θ hact X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU
    hSigmaW hPsiW y
  have hmeas_enn : Measurable fun w ↦
      ENNReal.ofReal (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y) :=
    ((measurable_virtualJointPDF Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hsupp : Function.support (fun w ↦
      ENNReal.ofReal (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y)) =
      Set.univ := by
    ext w
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ,
      iff_true]
    exact virtualJointPDF_pos Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW w y
  have hpos_lint : 0 < ∫⁻ w,
      ENNReal.ofReal (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y) := by
    rw [lintegral_pos_iff_support hmeas_enn, hsupp]
    exact pos_iff_ne_zero.mpr (volume_univ_pi_matrix_ne_zero H l m)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun w ↦ virtualJointPDF_nonneg _ _ _ _ _ _ _ _ _ _ _)] at hpos_lint
  exact ENNReal.ofReal_pos.mp hpos_lint

/-- Conditional likelihood kernel `w ↦ p(Ȳ_{0:H} | W = w)` relative to product Lebesgue measure. -/
noncomputable def virtualObsLikelihoodKernel {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (Fin H → Matrix (Fin l) (Fin m) ℝ)
      (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :=
  Kernel.withDensity (Kernel.const _ volume)
    (fun w y ↦ ENNReal.ofReal (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y))

/-- Exact Bayes posterior Markov kernel `y ↦ p(W | Ȳ_{0:H} = y)` on control increments `W`. -/
noncomputable def virtualBayesPosteriorKernel {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
      (Fin H → Matrix (Fin l) (Fin m) ℝ) :=
  Kernel.withDensity (Kernel.const _ volume)
    (fun y w ↦ ENNReal.ofReal
      (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y))

lemma measurable_virtualObsMarginalPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Measurable
      (virtualObsMarginalPDF (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW) :=
  ((measurable_virtualJointPDF (H := H) Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
    SigmaW PsiW).stronglyMeasurable.integral_prod_left).measurable

lemma measurable_virtualBayesPosteriorPDF_uncurry {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun p : (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ×
        (Fin H → Matrix (Fin l) (Fin m) ℝ) ↦
      virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.2 p.1 := by
  have hnum := (measurable_virtualJointPDF (H := H) Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
    SigmaW PsiW).comp measurable_swap
  have hden : Measurable fun p : (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ×
      (Fin H → Matrix (Fin l) (Fin m) ℝ) ↦
      virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.1 :=
    (measurable_virtualObsMarginalPDF (H := H) Θ hact X₀ U₀ SigmaVX PsiVX
      SigmaVU PsiVU SigmaW PsiW).comp measurable_fst
  exact hnum.div hden

theorem virtualBayesPosteriorKernel_apply {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y =
      volume.withDensity fun w ↦ ENNReal.ofReal
        (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y) := by
  exact Kernel.withDensity_apply _
    (measurable_virtualBayesPosteriorPDF_uncurry Θ hact X₀ U₀
      SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).ennreal_ofReal y

theorem isMarkovKernel_virtualBayesPosteriorKernel {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef) :
    IsMarkovKernel
      (virtualBayesPosteriorKernel (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [virtualBayesPosteriorKernel_apply Θ hact, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have hint := integrable_virtualJointPDF Θ hact X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU
    hSigmaW hPsiW y
  have hpos := virtualObsMarginalPDF_pos Θ hact X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU
    hSigmaW hPsiW y
  have hint_div : Integrable fun w ↦
      virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y :=
    hint.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun w ↦ div_nonneg
    (virtualJointPDF_nonneg _ _ _ _ _ _ _ _ _ _ _) hpos.le)]
  simp only [virtualBayesPosteriorPDF, integral_div]
  change ENNReal.ofReal
    (virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y /
      virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y) = 1
  rw [div_self hpos.ne', ENNReal.ofReal_one]

private theorem virtualObsLikelihoodKernel_apply {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    virtualObsLikelihoodKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w =
      volume.withDensity fun y ↦ ENNReal.ofReal
        (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y) :=
  Kernel.withDensity_apply _
    (measurable_virtualObsLikelihood Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU).ennreal_ofReal w

private theorem map_obsSlice_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    P.map (fun ω t ↦ Matrix.fromRows (rolloutState Θ X₀ U₀ w t + VX ω t)
        (rolloutControl U₀ w t + VU ω t)) =
      volume.withDensity fun y ↦ ENNReal.ofReal
        (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y) := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  let φ : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ →
      Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
    fun t q ↦ Matrix.fromRows (rolloutState Θ X₀ U₀ w t + q.1) (rolloutControl U₀ w t + q.2)
  have hmeas_fromRows : Measurable (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)) :=
    (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)).measurable
  have hcomp_φ (t : Fin (H + 1)) :
      φ t = (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)) ∘
        fun q ↦ (rolloutState Θ X₀ U₀ w t + q.1, rolloutControl U₀ w t + q.2) := by
    ext q i j; simp [φ]
  have hmeas_φ (t : Fin (H + 1)) : Measurable (φ t) := by
    rw [hcomp_φ t]
    exact hmeas_fromRows.comp
      ((measurable_matrix_add measurable_const measurable_fst).prodMk
        (measurable_matrix_add measurable_const measurable_snd))
  have hindXVU := indepFun_obsStateNoise_obsControlNoise hW hVX hVU hind
  have hlaw_X := hasLaw_obsStateNoise hVX hind
  have hlaw_U := hasLaw_obsControlNoise hVU hind
  have hlaw_pair : HasLaw (fun ω t ↦ (VX ω t, VU ω t))
      (Measure.pi fun _ : Fin (H + 1) ↦
        (matrixNormalMeasure 0 SigmaVX PsiVX).prod (matrixNormalMeasure 0 SigmaVU PsiVU)) P := by
    have hprod := hindXVU.hasLaw_prod hlaw_X hlaw_U
    let e := MeasurableEquiv.arrowProdEquivProdArrow
      (Matrix (Fin n) (Fin m) ℝ) (Matrix (Fin l) (Fin m) ℝ) (Fin (H + 1))
    have he : MeasurePreserving e.symm
        ((Measure.pi fun _ : Fin (H + 1) ↦ matrixNormalMeasure 0 SigmaVX PsiVX).prod
          (Measure.pi fun _ : Fin (H + 1) ↦ matrixNormalMeasure 0 SigmaVU PsiVU))
        (Measure.pi fun _ : Fin (H + 1) ↦
          (matrixNormalMeasure 0 SigmaVX PsiVX).prod (matrixNormalMeasure 0 SigmaVU PsiVU)) :=
      (measurePreserving_arrowProdEquivProdArrow _ _ _
        (fun _ ↦ matrixNormalMeasure 0 SigmaVX PsiVX)
        (fun _ ↦ matrixNormalMeasure 0 SigmaVU PsiVU)).symm
    have hcomp := he.measurable.comp_aemeasurable hprod.aemeasurable
    refine ⟨hcomp, ?_⟩
    change P.map (e.symm ∘ fun ω ↦ (VX ω, VU ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hprod.aemeasurable,
      hprod.map_eq, he.map_eq]
  have hslice_eq :
      (fun ω t ↦ Matrix.fromRows (rolloutState Θ X₀ U₀ w t + VX ω t)
        (rolloutControl U₀ w t + VU ω t)) =
      (fun q t ↦ φ t (q t)) ∘ (fun ω t ↦ (VX ω t, VU ω t)) := rfl
  have hmeas_pi_φ : Measurable fun (q : Fin (H + 1) →
      Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ) t ↦ φ t (q t) :=
    measurable_pi_iff.mpr fun t ↦ (hmeas_φ t).comp (measurable_pi_apply t)
  rw [hslice_eq, ← AEMeasurable.map_map_of_aemeasurable hmeas_pi_φ.aemeasurable
    hlaw_pair.aemeasurable, hlaw_pair.map_eq]
  have hmp : ∀ t : Fin (H + 1),
      MeasurePreserving (φ t)
        ((matrixNormalMeasure 0 SigmaVX PsiVX).prod (matrixNormalMeasure 0 SigmaVU PsiVU))
        (volume.withDensity fun y ↦ ENNReal.ofReal
          (virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
            (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) y)) := by
    intro t
    refine ⟨hmeas_φ t, ?_⟩
    have h_add_mp : MeasurePreserving
        (fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦
          (rolloutState Θ X₀ U₀ w t + q.1, rolloutControl U₀ w t + q.2))
        ((matrixNormalMeasure 0 SigmaVX PsiVX).prod (matrixNormalMeasure 0 SigmaVU PsiVU))
        ((matrixNormalMeasure (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX).prod
          (matrixNormalMeasure (rolloutControl U₀ w t) SigmaVU PsiVU)) := by
      have h1 : MeasurePreserving (fun v ↦ rolloutState Θ X₀ U₀ w t + v)
          (matrixNormalMeasure 0 SigmaVX PsiVX)
          (matrixNormalMeasure (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX) := by
        refine ⟨measurable_matrix_add measurable_const measurable_id, ?_⟩
        have hf : (fun v : Matrix (Fin n) (Fin m) ℝ ↦ rolloutState Θ X₀ U₀ w t + v) =
            fun v ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * v * (1 : Matrix (Fin m) (Fin m) ℝ) +
              rolloutState Θ X₀ U₀ w t := by
          funext v; simp [add_comm]
        rw [hf, map_mul_mul_add_matrixNormalMeasure 0 hSigmaVX.posSemidef hPsiVX.posSemidef
          (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)]
        simp
      have h2 : MeasurePreserving (fun v ↦ rolloutControl U₀ w t + v)
          (matrixNormalMeasure 0 SigmaVU PsiVU)
          (matrixNormalMeasure (rolloutControl U₀ w t) SigmaVU PsiVU) := by
        refine ⟨measurable_matrix_add measurable_const measurable_id, ?_⟩
        have hf : (fun v : Matrix (Fin l) (Fin m) ℝ ↦ rolloutControl U₀ w t + v) =
            fun v ↦ (1 : Matrix (Fin l) (Fin l) ℝ) * v * (1 : Matrix (Fin m) (Fin m) ℝ) +
              rolloutControl U₀ w t := by
          funext v; simp [add_comm]
        rw [hf, map_mul_mul_add_matrixNormalMeasure 0 hSigmaVU.posSemidef hPsiVU.posSemidef
          (1 : Matrix (Fin l) (Fin l) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)]
        simp
      exact h1.prod h2
    have hf_prod :
        (fun z : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ ↦
          matrixNormalPDF (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX z.1 *
            matrixNormalPDF (rolloutControl U₀ w t) SigmaVU PsiVU z.2) =
        (matrixNormalPDF (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX ∘ Prod.fst) *
          (matrixNormalPDF (rolloutControl U₀ w t) SigmaVU PsiVU ∘ Prod.snd) := rfl
    have hf_meas : Measurable
        ((matrixNormalPDF (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX ∘ Prod.fst) *
          (matrixNormalPDF (rolloutControl U₀ w t) SigmaVU PsiVU ∘ Prod.snd)) :=
      ((measurable_matrixNormalPDF (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX).comp
        measurable_fst).mul
        ((measurable_matrixNormalPDF (rolloutControl U₀ w t) SigmaVU PsiVU).comp measurable_snd)
    rw [hcomp_φ t, ← Measure.map_map hmeas_fromRows h_add_mp.measurable, h_add_mp.map_eq,
      matrixNormalMeasure_eq_withDensity _ hSigmaVX hPsiVX,
      matrixNormalMeasure_eq_withDensity _ hSigmaVU hPsiVU,
      prod_withDensity (measurable_matrixNormalPDF _ _ _) (measurable_matrixNormalPDF _ _ _),
      hf_prod]
    change Measure.map (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m))
        ((volume : Measure (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin l) (Fin m) ℝ)).withDensity
          ((matrixNormalPDF (rolloutState Θ X₀ U₀ w t) SigmaVX PsiVX ∘ Prod.fst) *
            (matrixNormalPDF (rolloutControl U₀ w t) SigmaVU PsiVU ∘ Prod.snd))) = _
    rw [map_withDensity_equiv (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m))
      (volumePreserving_fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)) hf_meas]
    congr 1; ext y
    simp only [fromRowsMeasurableEquiv_symm_apply, matrixNormalPDF_eq_ofReal,
      virtualObsSingleDensity]
    exact (ENNReal.ofReal_mul (matrixNormalPDFReal_nonneg _ _ _ _)).symm
  let g : Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ → ℝ≥0∞ :=
    fun t y ↦ ENNReal.ofReal (virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
      (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) y)
  have hg : ∀ t : Fin (H + 1), Measurable (g t) := by
    intro t
    have hpair_meas : Measurable fun y : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ ↦
        ((rolloutState Θ X₀ U₀ w t, rolloutControl U₀ w t), y) :=
      measurable_const.prodMk measurable_id
    exact ((measurable_virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU).comp
      hpair_meas).ennreal_ofReal
  have hpi_fin : ∀ t : Fin (H + 1),
      SigmaFinite ((volume : Measure (Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)).withDensity (g t)) := by
    intro t
    change SigmaFinite ((volume : Measure (Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)).withDensity fun y ↦
      ENNReal.ofReal (virtualObsSingleDensity SigmaVX PsiVX SigmaVU PsiVU
        (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) y))
    rw [← (hmp t).map_eq]
    infer_instance
  rw [(measurePreserving_pi _ _ hmp).map_eq,
    @pi_volume_withDensity_fin _ _ _ (H + 1) g hg hpi_fin]
  congr 1; ext y
  simp only [g, virtualObsLikelihood]
  exact (ENNReal.ofReal_prod_of_nonneg fun t _ ↦ virtualObsSingleDensity_nonneg _ _ _ _ _ _ _).symm

theorem map_processNoise_virtualObsProcess_eq_compProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    P.map (fun ω ↦ (W ω, virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω)) =
      (P.map W) ⊗ₘ virtualObsLikelihoodKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  let obsFromNoises : (Fin H → Matrix (Fin l) (Fin m) ℝ) →
      (Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) × (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) →
      (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :=
    fun w q t ↦ fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)
      (rolloutState Θ X₀ U₀ w t + q.1 t, rolloutControl U₀ w t + q.2 t)
  have hmeas_obsFrom : Measurable fun p : (Fin H → Matrix (Fin l) (Fin m) ℝ) ×
      ((Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ) × (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)) ↦
      (p.1, obsFromNoises p.1 p.2) := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun t ↦ ?_)
    exact (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)).measurable.comp
      ((measurable_matrix_add
        ((measurable_rolloutState Θ hact X₀ U₀ t).comp measurable_fst)
        ((measurable_pi_eval t).comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_matrix_add
          ((measurable_rolloutControl U₀ t).comp measurable_fst)
          ((measurable_pi_eval t).comp (measurable_snd.comp measurable_snd))))
  have hindWV := indepFun_processNoise_obsNoise hW hVX hVU hind
  have hmeasW : AEMeasurable W P := aemeasurable_of_hasLaw_W hW
  have hmeasV : AEMeasurable (fun ω ↦ (VX ω, VU ω)) P :=
    (aemeasurable_pi_iff.mpr fun t ↦ (hVX t).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun t ↦ (hVU t).aemeasurable)
  have hpair : (fun ω ↦ (W ω, virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω)) =
      (fun p ↦ (p.1, obsFromNoises p.1 p.2)) ∘ (fun ω ↦ (W ω, (VX ω, VU ω))) := by
    funext ω
    refine Prod.ext rfl ?_
    ext t i j
    simp [obsFromNoises, virtualObsProcess_eq, fromRowsMeasurableEquiv_apply]
  have hprod : P.map (fun ω ↦ (W ω, (VX ω, VU ω))) =
      (P.map W).prod (P.map fun ω ↦ (VX ω, VU ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmeasW hmeasV).mp hindWV
  rw [hpair, ← AEMeasurable.map_map_of_aemeasurable hmeas_obsFrom.aemeasurable
    (hmeasW.prodMk hmeasV), hprod]
  have hprobV : IsProbabilityMeasure (P.map fun ω ↦ (VX ω, VU ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmeasV).mpr inferInstance
  have hprobW : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hmeasW).mpr inferInstance
  have : IsSFiniteKernel
      (virtualObsLikelihoodKernel (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  ext A hA
  rw [Measure.map_apply hmeas_obsFrom hA, Measure.prod_apply (hA.preimage hmeas_obsFrom),
    Measure.compProd_apply hA]
  refine lintegral_congr fun w ↦ ?_
  have hmeas_slice : Measurable (obsFromNoises w) := by
    rw [measurable_pi_iff]
    intro t
    exact (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)).measurable.comp
      ((measurable_matrix_add measurable_const
        ((measurable_pi_eval t).comp measurable_fst)).prodMk
        (measurable_matrix_add measurable_const
          ((measurable_pi_eval t).comp measurable_snd)))
  have hmap_slice : (P.map fun ω ↦ (VX ω, VU ω)).map (obsFromNoises w) =
      virtualObsLikelihoodKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w := by
    rw [AEMeasurable.map_map_of_aemeasurable hmeas_slice.aemeasurable hmeasV,
      virtualObsLikelihoodKernel_apply Θ hact]
    have hobs_eq : obsFromNoises w ∘ (fun ω ↦ (VX ω, VU ω)) =
        fun ω t ↦ Matrix.fromRows (rolloutState Θ X₀ U₀ w t + VX ω t)
          (rolloutControl U₀ w t + VU ω t) := by
      ext ω t i j; simp [obsFromNoises, fromRowsMeasurableEquiv_apply]
    rw [hobs_eq]
    exact map_obsSlice_eq_withDensity Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU hW hVX hVU hind w
  change (P.map fun ω ↦ (VX ω, VU ω)) (obsFromNoises w ⁻¹' (Prod.mk w ⁻¹' A)) = _
  rw [← Measure.map_apply hmeas_slice (measurable_prodMk_left hA), hmap_slice]

private lemma aemeasurable_virtualObsProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P) :
    AEMeasurable (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P := by
  have hmeasW : AEMeasurable W P := aemeasurable_of_hasLaw_W hW
  refine aemeasurable_pi_iff.mpr fun t ↦ ?_
  have hfun : (fun ω ↦ virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω t) =
      fun ω ↦ fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)
        (rolloutState Θ X₀ U₀ (W ω) t + VX ω t, rolloutControl U₀ (W ω) t + VU ω t) := by
    ext ω i j; simp [virtualObsProcess_eq, fromRowsMeasurableEquiv_apply]
  rw [hfun]
  exact (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)).measurable.comp_aemeasurable <|
    (aemeasurable_matrix_add
      ((measurable_rolloutState Θ hact X₀ U₀ t).comp_aemeasurable hmeasW)
      (hVX t).aemeasurable).prodMk
      (aemeasurable_matrix_add
        ((measurable_rolloutControl U₀ t).comp_aemeasurable hmeasW) (hVU t).aemeasurable)

/-- **Conditional observation factorization**: conditional on the process-noise sequence `W`, the
virtual observation trajectory `Ȳ_{0:H}` has density `virtualObsLikelihood w` relative to product
Lebesgue measure. -/
theorem condDistrib_virtualObsProcess_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    condDistrib (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) W P =ᵐ[P.map W]
      virtualObsLikelihoodKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  have hmeasW : AEMeasurable W P := aemeasurable_of_hasLaw_W hW
  have hmeasY : AEMeasurable (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P :=
    aemeasurable_virtualObsProcess Θ hact X₀ U₀ dU₀ hW hVX hVU
  have hfinK : IsFiniteKernel
      (virtualObsLikelihoodKernel (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU) := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun w ↦ ?_⟩⟩
    rw [virtualObsLikelihoodKernel_apply Θ hact,
      ← map_obsSlice_eq_withDensity Θ X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU hW hVX hVU hind w]
    exact le_of_eq (by
      have hslice_fun : (fun ω t ↦
          Matrix.fromRows (rolloutState Θ X₀ U₀ w t + VX ω t)
            (rolloutControl U₀ w t + VU ω t)) =
          fun ω t ↦ fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)
            (rolloutState Θ X₀ U₀ w t + VX ω t, rolloutControl U₀ w t + VU ω t) := by
        ext ω t i j; simp [fromRowsMeasurableEquiv_apply]
      rw [hslice_fun]
      have hmeas_slice : AEMeasurable (fun ω t ↦
          fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)
            (rolloutState Θ X₀ U₀ w t + VX ω t, rolloutControl U₀ w t + VU ω t)) P :=
        aemeasurable_pi_iff.mpr fun t ↦
          (fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)).measurable.comp_aemeasurable
            ((aemeasurable_matrix_add aemeasurable_const (hVX t).aemeasurable).prodMk
              (aemeasurable_matrix_add aemeasurable_const (hVU t).aemeasurable))
      have hm : IsProbabilityMeasure (P.map fun ω t ↦
          fromRowsMeasurableEquiv (Fin n) (Fin l) (Fin m)
            (rolloutState Θ X₀ U₀ w t + VX ω t, rolloutControl U₀ w t + VU ω t)) :=
        (Measure.isProbabilityMeasure_map_iff hmeas_slice).mpr inferInstance
      simp)
  exact condDistrib_ae_eq_of_measure_eq_compProd hmeasW hmeasY
    (map_processNoise_virtualObsProcess_eq_compProd Θ hact X₀ U₀ dU₀
      hSigmaVX hPsiVX hSigmaVU hPsiVU hW hVX hVU hind)

private lemma measurable_ennreal_virtualJointPDF {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (SigmaVX : Matrix (Fin n) (Fin n) ℝ) (PsiVX : Matrix (Fin m) (Fin m) ℝ)
    (SigmaVU : Matrix (Fin l) (Fin l) ℝ) (PsiVU : Matrix (Fin m) (Fin m) ℝ)
    (SigmaW : Matrix (Fin l) (Fin l) ℝ) (PsiW : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun p : (Fin H → Matrix (Fin l) (Fin m) ℝ) ×
        (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ↦
      ENNReal.ofReal
        (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.1 p.2) :=
  (measurable_virtualJointPDF (H := H) Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
    SigmaW PsiW).ennreal_ofReal

theorem map_processNoise_virtualObsProcess_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    P.map (fun ω ↦ (W ω, virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω)) =
      volume.withDensity fun p ↦ ENNReal.ofReal
        (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.1 p.2) := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  rw [map_processNoise_virtualObsProcess_eq_compProd Θ hact X₀ U₀ dU₀
      hSigmaVX hPsiVX hSigmaVU hPsiVU hW hVX hVU hind,
    map_processNoise_eq_withDensity hSigmaW hPsiW hW ⟨SigmaVX, PsiVX, hVX 0⟩ hind]
  have : IsSFiniteKernel
      (virtualObsLikelihoodKernel (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top
  ext A hA
  rw [Measure.compProd_apply hA, withDensity_apply _ hA]
  have hmeas_pr : Measurable fun w ↦ ENNReal.ofReal (virtualPriorPDF (H := H) SigmaW PsiW w) :=
    (measurable_virtualPriorPDF SigmaW PsiW).ennreal_ofReal
  have hmeas_lik : Measurable fun p : (Fin H → Matrix (Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ↦
      ENNReal.ofReal (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU p.1 p.2) :=
    (measurable_virtualObsLikelihood Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU).ennreal_ofReal
  have hmeas_j := measurable_ennreal_virtualJointPDF (H := H) Θ hact X₀ U₀
    SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
  have hind_eq : ∀ w y,
      (Prod.mk w ⁻¹' A).indicator
        (fun y ↦ ENNReal.ofReal (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y)) y =
      A.indicator
        (fun p ↦ ENNReal.ofReal
          (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU p.1 p.2)) (w, y) := by
    intro w y; by_cases hp : (w, y) ∈ A <;> simp [hp]
  have hlhs : ∫⁻ w, virtualObsLikelihoodKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w
      (Prod.mk w ⁻¹' A)
      ∂(volume.withDensity fun w ↦ ENNReal.ofReal (virtualPriorPDF SigmaW PsiW w)) =
      ∫⁻ w, ENNReal.ofReal (virtualPriorPDF SigmaW PsiW w) *
        ∫⁻ y, (Prod.mk w ⁻¹' A).indicator
          (fun y ↦ ENNReal.ofReal (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y))
          y ∂volume ∂volume := by
    have hmeas_rhs : Measurable fun w ↦
        virtualObsLikelihoodKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w (Prod.mk w ⁻¹' A) := by
      simp_rw [virtualObsLikelihoodKernel_apply Θ hact,
        withDensity_apply _ (measurable_prodMk_left hA),
        ← lintegral_indicator (measurable_prodMk_left hA), hind_eq]
      exact (hmeas_lik.indicator hA).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_pr hmeas_rhs]
    refine lintegral_congr fun w ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [virtualObsLikelihoodKernel_apply Θ hact,
      withDensity_apply _ (measurable_prodMk_left hA),
      ← lintegral_indicator (measurable_prodMk_left hA)]
  rw [hlhs]
  have hrhs : ∫⁻ p in A, ENNReal.ofReal
      (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.1 p.2) ∂volume =
      ∫⁻ w, ∫⁻ y, A.indicator
        (fun p ↦ ENNReal.ofReal (virtualPriorPDF SigmaW PsiW p.1) *
          ENNReal.ofReal (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU p.1 p.2))
        (w, y) ∂volume ∂volume := by
    rw [← lintegral_indicator hA]
    change ∫⁻ p, A.indicator _ p ∂(volume.prod volume) = _
    rw [lintegral_prod _ (hmeas_j.indicator hA).aemeasurable]
    refine lintegral_congr fun w ↦ lintegral_congr fun y ↦ ?_
    by_cases hp : (w, y) ∈ A
    · simp [hp, virtualJointPDF, ENNReal.ofReal_mul (virtualPriorPDF_nonneg _ _ _)]
    · simp [hp]
  rw [hrhs]
  refine lintegral_congr fun w ↦ ?_
  have hmeas_slice_lik : Measurable fun y ↦
      (Prod.mk w ⁻¹' A).indicator
        (fun y ↦ ENNReal.ofReal (virtualObsLikelihood Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU w y))
        y :=
    (hmeas_lik.comp (measurable_const.prodMk measurable_id)).indicator (measurable_prodMk_left hA)
  rw [← lintegral_const_mul _ hmeas_slice_lik]
  refine lintegral_congr fun y ↦ ?_
  by_cases hp : (w, y) ∈ A <;> simp [hp]

theorem map_virtualObsProcess_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) =
      volume.withDensity fun y ↦ ENNReal.ofReal
        (virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y) := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  have hjoint := map_processNoise_virtualObsProcess_eq_withDensity Θ hact X₀ U₀ dU₀
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind
  have hmeasW : AEMeasurable W P := aemeasurable_of_hasLaw_W hW
  have hmeasY : AEMeasurable (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P :=
    aemeasurable_virtualObsProcess Θ hact X₀ U₀ dU₀ hW hVX hVU
  have hmap_snd : P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) =
      (P.map fun ω ↦ (W ω, virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω)).map Prod.snd := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hmeasW.prodMk hmeasY)]
    rfl
  rw [hmap_snd, hjoint]
  ext B hB
  rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (hB.preimage measurable_snd),
    withDensity_apply _ hB]
  have hmeas_j := measurable_ennreal_virtualJointPDF (H := H) Θ hact X₀ U₀
    SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
  rw [← lintegral_indicator (hB.preimage measurable_snd)]
  change ∫⁻ p, (Prod.snd ⁻¹' B).indicator _ p ∂(volume.prod volume) = _
  rw [lintegral_prod_symm _ (hmeas_j.indicator (hB.preimage measurable_snd)).aemeasurable,
    ← lintegral_indicator hB]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, virtualObsMarginalPDF_def]
    have hint := integrable_virtualJointPDF Θ hact X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU
      hSigmaW hPsiW y
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun w ↦ virtualJointPDF_nonneg _ _ _ _ _ _ _ _ _ _ _)]
    refine lintegral_congr fun w ↦ ?_
    exact Set.indicator_of_mem (show (w, y) ∈ Prod.snd ⁻¹' B from hy) _
  · rw [Set.indicator_of_notMem hy]
    trans ∫⁻ _ : Fin H → Matrix (Fin l) (Fin m) ℝ, 0
    · refine lintegral_congr fun w ↦ ?_
      exact Set.indicator_of_notMem (show (w, y) ∉ Prod.snd ⁻¹' B from hy) _
    · simp

/-- **Bayes' rule for process-noise inference**: conditional on `Ȳ_{0:H}`, the process noise
trajectory `W` has regular conditional distribution `virtualBayesPosteriorKernel` with density
`p(W, Ȳ_{0:H}) / p(Ȳ_{0:H})`. -/
theorem condDistrib_virtualNoise_given_obs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    condDistrib W (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P =ᵐ[
      P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU)]
      virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  have : IsMarkovKernel
      (virtualBayesPosteriorKernel (H := H) Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW) :=
    isMarkovKernel_virtualBayesPosteriorKernel Θ hact X₀ U₀
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW
  have hmeasW : AEMeasurable W P := aemeasurable_of_hasLaw_W hW
  have hmeasY : AEMeasurable (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P :=
    aemeasurable_virtualObsProcess Θ hact X₀ U₀ dU₀ hW hVX hVU
  refine condDistrib_ae_eq_of_measure_eq_compProd hmeasY hmeasW ?_
  have hswap : P.map (fun ω ↦ (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω, W ω)) =
      (P.map fun ω ↦ (W ω, virtualObsProcess Θ X₀ U₀ dU₀ W VX VU ω)).map Prod.swap := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      (hmeasW.prodMk hmeasY)]
    rfl
  rw [hswap,
    map_processNoise_virtualObsProcess_eq_withDensity Θ hact X₀ U₀ dU₀
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind,
    map_virtualObsProcess_eq_withDensity Θ hact X₀ U₀ dU₀
      hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind]
  ext C hC
  rw [Measure.map_apply measurable_swap hC, withDensity_apply _ (hC.preimage measurable_swap),
    Measure.compProd_apply hC]
  have hmeas_j := measurable_ennreal_virtualJointPDF (H := H) Θ hact X₀ U₀
    SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW
  have hmeas_marg : Measurable fun y ↦
      ENNReal.ofReal
        (virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y) :=
    (measurable_virtualObsMarginalPDF (H := H) Θ hact X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
      SigmaW PsiW).ennreal_ofReal
  have hmeas_post : Measurable fun p : (Fin (H + 1) → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) ×
      (Fin H → Matrix (Fin l) (Fin m) ℝ) ↦
      ENNReal.ofReal
        (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.2 p.1) :=
    (measurable_virtualBayesPosteriorPDF_uncurry (H := H) Θ hact X₀ U₀
      SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).ennreal_ofReal
  have hlhs : ∫⁻ p in Prod.swap ⁻¹' C, ENNReal.ofReal
      (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.1 p.2) ∂volume =
      ∫⁻ y, ∫⁻ w, C.indicator
        (fun p ↦ ENNReal.ofReal
          (virtualJointPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.2 p.1))
        (y, w) ∂volume ∂volume := by
    rw [← lintegral_indicator (hC.preimage measurable_swap)]
    change ∫⁻ p, (Prod.swap ⁻¹' C).indicator _ p ∂(volume.prod volume) = _
    rw [lintegral_prod_symm _ (hmeas_j.indicator (hC.preimage measurable_swap)).aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun w ↦ ?_
    by_cases hmem : (y, w) ∈ C <;> simp [hmem]
  have hind_post_eq : ∀ y w,
      (Prod.mk y ⁻¹' C).indicator
        (fun w ↦ ENNReal.ofReal
          (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW w y)) w =
      C.indicator
        (fun p ↦ ENNReal.ofReal
          (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.2 p.1))
        (y, w) := by
    intro y w; by_cases hmem : (y, w) ∈ C <;> simp [hmem]
  have hrhs : ∫⁻ y, (virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU
      SigmaW PsiW y) (Prod.mk y ⁻¹' C) ∂(volume.withDensity fun y ↦ ENNReal.ofReal
        (virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y)) =
      ∫⁻ y, ENNReal.ofReal
        (virtualObsMarginalPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y) *
        ∫⁻ w, C.indicator
          (fun p ↦ ENNReal.ofReal
            (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.2 p.1))
          (y, w) ∂volume ∂volume := by
    have hmeas_sec : Measurable fun y ↦ (virtualBayesPosteriorKernel Θ X₀ U₀
        SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW y) (Prod.mk y ⁻¹' C) := by
      simp_rw [virtualBayesPosteriorKernel_apply Θ hact,
        withDensity_apply _ (measurable_prodMk_left hC),
        ← lintegral_indicator (measurable_prodMk_left hC), hind_post_eq]
      exact (hmeas_post.indicator hC).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_marg hmeas_sec]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [virtualBayesPosteriorKernel_apply Θ hact,
      withDensity_apply _ (measurable_prodMk_left hC),
      ← lintegral_indicator (measurable_prodMk_left hC)]
    congr 1
  rw [hlhs, hrhs]
  refine lintegral_congr fun y ↦ ?_
  have hpos := virtualObsMarginalPDF_pos Θ hact X₀ U₀ hSigmaVX hPsiVX hSigmaVU hPsiVU
    hSigmaW hPsiW y
  have hmeas_sec_post : Measurable fun w ↦
      C.indicator
        (fun p ↦ ENNReal.ofReal
          (virtualBayesPosteriorPDF Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW p.2 p.1))
        (y, w) :=
    (hmeas_post.indicator hC).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hmeas_sec_post]
  refine lintegral_congr fun w ↦ ?_
  by_cases hmem : (y, w) ∈ C
  · simp only [Set.indicator_of_mem hmem, virtualBayesPosteriorPDF]
    rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  · simp [hmem]

/-- **Bayes' rule for the full virtual state trajectory `X̄_{0:H}`**: conditional on `Ȳ_{0:H}`,
`X̄_{0:H}` is the pushforward of `virtualBayesPosteriorKernel` along `rolloutVirtualTrajectory`. -/
theorem condDistrib_virtualStateProcess_given_obs_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (hact : Measurable Θ.act)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {W : Ω → Fin H → Matrix (Fin l) (Fin m) ℝ}
    {VX : Ω → Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ}
    {VU : Ω → Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ}
    {SigmaVX : Matrix (Fin n) (Fin n) ℝ} {PsiVX : Matrix (Fin m) (Fin m) ℝ}
    {SigmaVU : Matrix (Fin l) (Fin l) ℝ} {PsiVU : Matrix (Fin m) (Fin m) ℝ}
    {SigmaW : Matrix (Fin l) (Fin l) ℝ} {PsiW : Matrix (Fin m) (Fin m) ℝ}
    (hSigmaVX : SigmaVX.PosDef) (hPsiVX : PsiVX.PosDef)
    (hSigmaVU : SigmaVU.PosDef) (hPsiVU : PsiVU.PosDef)
    (hSigmaW : SigmaW.PosDef) (hPsiW : PsiW.PosDef)
    (hW : ∀ s : Fin H, HasLaw (fun ω ↦ W ω s) (matrixNormalMeasure 0 SigmaW PsiW) P)
    (hVX : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VX ω t) (matrixNormalMeasure 0 SigmaVX PsiVX) P)
    (hVU : ∀ t : Fin (H + 1), HasLaw (fun ω ↦ VU ω t) (matrixNormalMeasure 0 SigmaVU PsiVU) P)
    (hind : iIndepFun (virtualNoiseFamily W VX VU) P) :
    condDistrib (virtualStateProcess Θ X₀ U₀ dU₀ W)
        (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P =ᵐ[
      P.map (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU)]
      (virtualBayesPosteriorKernel Θ X₀ U₀ SigmaVX PsiVX SigmaVU PsiVU SigmaW PsiW).map
        (rolloutVirtualTrajectory Θ X₀ U₀ dU₀) := by
  have : IsProbabilityMeasure P := (hVX 0).isProbabilityMeasure
  have hmeasW : AEMeasurable W P := aemeasurable_of_hasLaw_W hW
  have hmeasY : AEMeasurable (virtualObsProcess Θ X₀ U₀ dU₀ W VX VU) P :=
    aemeasurable_virtualObsProcess Θ hact X₀ U₀ dU₀ hW hVX hVU
  have hcomp : virtualStateProcess Θ X₀ U₀ dU₀ W =
      rolloutVirtualTrajectory Θ X₀ U₀ dU₀ ∘ W :=
    funext (virtualStateProcess_def Θ X₀ U₀ dU₀ W)
  rw [hcomp]
  have hmap_cond := condDistrib_comp hmeasY hmeasW
    (measurable_rolloutVirtualTrajectory Θ hact X₀ U₀ dU₀)
  have hpost := condDistrib_virtualNoise_given_obs_eq Θ hact X₀ U₀ dU₀
    hSigmaVX hPsiVX hSigmaVU hPsiVU hSigmaW hPsiW hW hVX hVU hind
  filter_upwards [hmap_cond, hpost] with y hy1 hy2
  rw [hy1, Kernel.map_apply _ (measurable_rolloutVirtualTrajectory Θ hact X₀ U₀ dU₀), hy2,
    Kernel.map_apply _ (measurable_rolloutVirtualTrajectory Θ hact X₀ U₀ dU₀)]

end VirtualBayes

end Papers.arxiv_2410_09663
