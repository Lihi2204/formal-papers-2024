module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2408_07914.GaussianModel

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Test Error, Signal/Noise Component Decomposition, and Asymptotics under Sequence I

This module formalizes in Lean under standard Lean axioms the exact finite-sample test-error
formulas, interpolation blow-up, large-$d$ asymptotics, and overparameterized signal/noise
component decomposition under Sequence I (adding Gaussian predictors) from Sections 3.2 and 3.3 of
Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear regression models*
(`arXiv:2408.07914v1`, `JASA-v3.tex`):

1. **Null model ($d = 0$)**: `testErrorSeq1_zero` and `testErrorENNRealSeq1_zero` evaluate the
   unconditional test error at $d = 0$ to $\sigma^2 + \|\boldsymbol{\beta}_0\|^2$.
2. **Exact Sequence I test error across all three regimes**:
   * Underparameterized OLS regime ($d + 2 \le n_0$): `integrable_condTestErrorSeq1_of_le`,
     `testErrorSeq1_of_le`, and `testErrorENNRealSeq1_of_le`.
   * Interpolation blow-up regime ($d \in \{n_0 - 1, n_0, n_0 + 1\}$, $1 \le n_0$, $1 \le d$,
     $\sigma \ne 0$): `testErrorENNRealSeq1_eq_top`.
   * Overparameterized minimum-norm OLS regime ($n_0 + 2 \le d$):
     `integrable_condTestErrorSeq1_of_ge`, `testErrorSeq1_of_ge`, and
     `testErrorENNRealSeq1_of_ge`.
3. **Sequence I large-$d$ test-error asymptote**: `isBigO_testErrorSeq1_sub` and
   `tendsto_testErrorSeq1_atTop` establish
   $R^{(d)} = \sigma^2 + \|\boldsymbol{\beta}_0\|^2 + O(d^{-1})$ as $d \to \infty$.
4. **Overparameterized signal and noise component decomposition**: `testErrorSeq1SignalComp`,
   `testErrorSeq1NoiseComp`, `testErrorSeq1_eq_signalComp_add_noiseComp`, and
   `erratum1_printed_noise_trace_counterexample`.

## Main declarations

* `Papers.«arxiv-2408.07914».testErrorSeq1_zero`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq1_zero`.
* `Papers.«arxiv-2408.07914».integrable_condTestErrorSeq1_of_le`,
  `Papers.«arxiv-2408.07914».testErrorSeq1_of_le`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq1_of_le`.
* `Papers.«arxiv-2408.07914».testErrorENNRealSeq1_eq_top`.
* `Papers.«arxiv-2408.07914».integrable_condTestErrorSeq1_of_ge`,
  `Papers.«arxiv-2408.07914».testErrorSeq1_of_ge`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq1_of_ge`.
* `Papers.«arxiv-2408.07914».isBigO_testErrorSeq1_sub`,
  `Papers.«arxiv-2408.07914».tendsto_testErrorSeq1_atTop`.
* `Papers.«arxiv-2408.07914».testErrorSeq1SignalComp`,
  `Papers.«arxiv-2408.07914».testErrorSeq1NoiseComp`,
  `Papers.«arxiv-2408.07914».testErrorSeq1_eq_signalComp_add_noiseComp`,
  `Papers.«arxiv-2408.07914».erratum1_printed_noise_trace_counterexample`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.2
  (`\label{thrm_seq1}`, `\label{eq:thm4.1}`, lines 484–527) and Section 3.3
  (`\label{thrm_asmpt_test}`, lines 566–574).

## Formalization notes

In `JASA-v3.tex` line 526 (`arXiv:2408.07914v1`), the noise-predictor variance contribution in the
decomposition of $R^{(d)}$ for $d > \max(n_0, d_0)$ is printed as
$\sigma^2 \mathbb{E}\,\mathrm{tr}\{\mathbf{Z}(\mathbf{X}\mathbf{X}^T +
\mathbf{Z}\mathbf{Z}^T)^{-2}\}$ rather than
$\sigma^2 \mathbb{E}\,\mathrm{tr}\{\mathbf{Z}\mathbf{Z}^T(\mathbf{X}\mathbf{X}^T +
\mathbf{Z}\mathbf{Z}^T)^{-2}\}$. For general $d - d_0 \ne n_0$ the matrix product is rectangular,
and even when $d - d_0 = n_0$ (where it is square and integrable for $d_0 \ge 5$ at $n_0 = 1$), odd
symmetry $\mathbf{Z} \mapsto -\mathbf{Z}$ forces its expectation to vanish while the true noise
component is strictly positive (`erratum1_printed_noise_trace_counterexample`). The repaired
component `testErrorSeq1NoiseComp` uses $\mathbf{Z}\mathbf{Z}^T$
(`testErrorSeq1_eq_signalComp_add_noiseComp`).
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Measurability, Tonelli/Fubini reduction, and Wishart moment helpers -/

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integral_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg

private lemma integrable_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : β → ℝ} {φ : α → β}
    (hf : Measurable f) (hf_int : Integrable f ν) (hφ : MeasurePreserving φ μ ν) :
    Integrable (fun x ↦ f (φ x)) μ :=
  (integrable_map_measure hf.aestronglyMeasurable hφ.measurable.aemeasurable).mp
    (by rwa [hφ.map_eq])

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : β → ℝ} {φ : α → β}
    (hf : Measurable f) (hφ : MeasurePreserving φ μ ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable]

private def designEstMat {n₀ d : ℕ} (D : Matrix (Fin n₀) (Fin d) ℝ) : Matrix (Fin d) (Fin n₀) ℝ :=
  if d ≤ n₀ then (Dᵀ * D)⁻¹ * Dᵀ else Dᵀ * (D * Dᵀ)⁻¹

private lemma estimatorMatrixSeq1_eq_designEstMat {n₀ d₀ d : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (Z : Matrix (Fin n₀) (Fin (d - d₀)) ℝ) :
    estimatorMatrixSeq1 X Z = designEstMat (designSeq1 X Z) := by
  rw [estimatorMatrixSeq1_def, designEstMat]

private lemma trace_gram_designEstMat_of_le {n₀ d : ℕ} {D : Matrix (Fin n₀) (Fin d) ℝ}
    (hd : d ≤ n₀) (hD : (Dᵀ * D).PosDef) :
    ((designEstMat D)ᵀ * designEstMat D).trace = ((Dᵀ * D)⁻¹).trace := by
  have hunit : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hsymm : ((Dᵀ * D)⁻¹)ᵀ = (Dᵀ * D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD.isHermitian.isSymm.eq]
  have hM : designEstMat D = (Dᵀ * D)⁻¹ * Dᵀ := by simp [designEstMat, hd]
  rw [Matrix.trace_mul_comm, hM, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
    Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ D, ← Matrix.mul_assoc ((Dᵀ * D)⁻¹) (Dᵀ * D),
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private lemma trace_gram_designEstMat_of_gt {n₀ d : ℕ} {D : Matrix (Fin n₀) (Fin d) ℝ}
    (hd : n₀ < d) (hD : (D * Dᵀ).PosDef) :
    ((designEstMat D)ᵀ * designEstMat D).trace = ((D * Dᵀ)⁻¹).trace := by
  have hunit : IsUnit (D * Dᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hsymm : ((D * Dᵀ)⁻¹)ᵀ = (D * Dᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD.isHermitian.isSymm.eq]
  have hM : designEstMat D = Dᵀ * (D * Dᵀ)⁻¹ := by simp [designEstMat, not_le.mpr hd]
  rw [hM, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc,
    ← Matrix.mul_assoc D Dᵀ, ← Matrix.mul_assoc ((D * Dᵀ)⁻¹) (D * Dᵀ),
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private def partlyCondSeq1 {n₀ d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (D : Matrix (Fin n₀) (Fin d) ℝ) : ℝ :=
  (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2) * (1 + ((designEstMat D)ᵀ * designEstMat D).trace) +
    ‖betaPad β₀ d - (designEstMat D).toEuclideanLin (D.toEuclideanLin (betaPad β₀ d))‖ ^ 2

private lemma partlyCondSeq1_nonneg {n₀ d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (D : Matrix (Fin n₀) (Fin d) ℝ) :
    0 ≤ partlyCondSeq1 β₀ σ D := by
  have htr := TauCeti.Probability.trace_transpose_mul_nonneg (designEstMat D)
  dsimp only [partlyCondSeq1]; positivity

private lemma measurable_matrix_inv {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹) := by
  have hdet : Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.det⁻¹) :=
    (continuous_id.matrix_det.measurable).inv
  have hadj : Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.adjugate) :=
    continuous_id.matrix_adjugate.measurable
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have heq : (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹ i j) = fun M ↦ M.det⁻¹ * M.adjugate i j := by
    funext M; simp [Matrix.inv_def]
  rw [heq]
  exact hdet.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hadj)

private lemma measurable_matrix_add {α l m : Type*} [MeasurableSpace α]
    {A B : α → Matrix l m ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x + B x) :=
  Matrix.measurable_iff.mpr fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).add
      ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

private lemma measurable_matrix_sub {α l m : Type*} [MeasurableSpace α]
    {A B : α → Matrix l m ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Matrix.measurable_iff.mpr fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

private lemma measurable_matrix_mul {α l m r : Type*} [MeasurableSpace α] [Fintype m]
    {A : α → Matrix l m ℝ} {B : α → Matrix m r ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x * B x) :=
  Matrix.measurable_iff.mpr fun i k ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((Matrix.measurable_apply (i := j) (j := k)).comp hB)

private lemma measurable_matrix_transpose {α l m : Type*} [MeasurableSpace α]
    {A : α → Matrix l m ℝ} (hA : Measurable A) :
    Measurable (fun x ↦ (A x)ᵀ) :=
  Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hA

private lemma measurable_matrix_trace {α k : Type*} [MeasurableSpace α] [Fintype k]
    {A : α → Matrix k k ℝ} (hA : Measurable A) :
    Measurable (fun x ↦ (A x).trace) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ (Matrix.measurable_apply (i := i) (j := i)).comp hA

private lemma measurable_toEuclideanLin {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {A : α → Matrix (Fin m) (Fin n) ℝ} {v : α → EuclideanSpace ℝ (Fin n)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun x ↦ (A x).toEuclideanLin (v x)) :=
  (WithLp.measurable_toLp 2 _).comp <| measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
        ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hv))

private lemma measurable_designEstMat {n₀ d : ℕ} :
    Measurable (designEstMat (n₀ := n₀) (d := d)) := by
  unfold designEstMat
  split_ifs
  · exact measurable_matrix_mul
      (measurable_matrix_inv.comp
        (measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_id))
      (measurable_matrix_transpose measurable_id)
  · exact measurable_matrix_mul (measurable_matrix_transpose measurable_id)
      (measurable_matrix_inv.comp
        (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id)))

private lemma measurableSet_posDef_mul_transpose (k m : ℕ) :
    MeasurableSet {G : Matrix (Fin k) (Fin m) ℝ | (G * Gᵀ).PosDef} := by
  have hpre : {G : Matrix (Fin k) (Fin m) ℝ | (G * Gᵀ).PosDef} =
      TauCeti.Probability.gramSym ⁻¹' {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef} := by
    ext G; simp [TauCeti.Probability.coe_gramSym]
  rw [hpre]
  exact (isOpen_posDefMatrix k).measurableSet.preimage
    (TauCeti.Probability.measurable_gramSym k m)

private lemma inner_toEuclideanLin_right {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  change (∑ i : Fin m, (M *ᵥ v.ofLp) i * u.ofLp i) = ∑ j : Fin n, v.ofLp j * (Mᵀ *ᵥ u.ofLp) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrable_and_integral_norm_sub_sq_noiseVecMeasure {n₀ d : ℕ} (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin n₀) ℝ) :
    Integrable (fun e ↦ ‖u - M.toEuclideanLin e‖ ^ 2) (noiseVecMeasure n₀ σ) ∧
      ∫ e, ‖u - M.toEuclideanLin e‖ ^ 2 ∂noiseVecMeasure n₀ σ =
        ‖u‖ ^ 2 + σ ^ 2 * (Mᵀ * M).trace := by
  have hexp : (fun e : EuclideanSpace ℝ (Fin n₀) ↦ ‖u - M.toEuclideanLin e‖ ^ 2) =
      fun e ↦ (‖u‖ ^ 2 - 2 * ⟪Mᵀ.toEuclideanLin u, e⟫_ℝ) + ‖M.toEuclideanLin e‖ ^ 2 := by
    funext e; rw [norm_sub_sq_real, inner_toEuclideanLin_right]
  have hint1 : Integrable (fun e ↦ ‖u‖ ^ 2 - 2 * ⟪Mᵀ.toEuclideanLin u, e⟫_ℝ)
      (noiseVecMeasure n₀ σ) :=
    (integrable_const _).sub ((integrable_inner_noiseVecMeasure σ _).const_mul 2)
  have hint2 := integrable_norm_toEuclideanLin_sq_noiseVecMeasure σ M
  rw [hexp]
  refine ⟨integrable_fun_add hint1 hint2, ?_⟩
  rw [integral_fun_add hint1 hint2, integral_sub (integrable_const _)
    ((integrable_inner_noiseVecMeasure σ _).const_mul 2), integral_const,
    integral_const_mul, integral_inner_noiseVecMeasure,
    integral_norm_toEuclideanLin_sq_noiseVecMeasure]
  simp

private def seq1DesignNoiseMeas (n₀ d₀ d : ℕ) (σ : ℝ) :=
  ((TauCeti.Probability.stdGaussianMatrix n₀ d).prod
    (TauCeti.Probability.stdGaussianMatrix n₀ (d₀ - d))).prod (noiseVecMeasure n₀ σ)

private lemma measurePreserving_trainToDesignNoise (n₀ d₀ d : ℕ) (σ : ℝ) :
    MeasurePreserving
      (fun ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ×
          EuclideanSpace ℝ (Fin n₀) ↦
        ((designSeq1 ω.1 ω.2.1, designOmittedSeq1 ω.1 d), ω.2.2))
      (trainMeasureSeq1 n₀ d₀ d σ) (seq1DesignNoiseMeas n₀ d₀ d σ) := by
  rw [trainMeasureSeq1_def]
  have hassoc : MeasurePreserving MeasurableEquiv.prodAssoc
      (((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀))).prod (noiseVecMeasure n₀ σ))
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)).prod (noiseVecMeasure n₀ σ))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  exact ((measurePreserving_designSeq1 n₀ d₀ d).prod
    (MeasurePreserving.id (noiseVecMeasure n₀ σ))).comp (hassoc.symm MeasurableEquiv.prodAssoc)

private def seq1FullIntegrand {n₀ d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (q : (Matrix (Fin n₀) (Fin d) ℝ × Matrix (Fin n₀) (Fin (d₀ - d)) ℝ) ×
      EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2 +
    ‖betaPad β₀ d - (designEstMat q.1.1).toEuclideanLin
      (q.1.1.toEuclideanLin (betaPad β₀ d) +
        q.1.2.toEuclideanLin (betaOmitted β₀ d) + q.2)‖ ^ 2

private lemma condTestErrorSeq1_eq_seq1FullIntegrand {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ×
      EuclideanSpace ℝ (Fin n₀)) :
    condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)) =
      seq1FullIntegrand β₀ σ ((designSeq1 ω.1 ω.2.1, designOmittedSeq1 ω.1 d), ω.2.2) := by
  rw [condTestErrorSeq1_eq, estimatorSeq1_def, estimatorMatrixSeq1_eq_designEstMat,
    responseVec_def, X_toEuclideanLin_eq_designSeq1_add ω.1 ω.2.1 β₀]; rfl

private lemma measurable_seq1FullIntegrand {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Measurable (seq1FullIntegrand (n₀ := n₀) (d₀ := d₀) (d := d) β₀ σ) := by
  unfold seq1FullIntegrand
  have hD : Measurable (fun q : (Matrix (Fin n₀) (Fin d) ℝ ×
      Matrix (Fin n₀) (Fin (d₀ - d)) ℝ) × EuclideanSpace ℝ (Fin n₀) ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have hXom : Measurable (fun q : (Matrix (Fin n₀) (Fin d) ℝ ×
      Matrix (Fin n₀) (Fin (d₀ - d)) ℝ) × EuclideanSpace ℝ (Fin n₀) ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  have hy : Measurable (fun q : (Matrix (Fin n₀) (Fin d) ℝ ×
      Matrix (Fin n₀) (Fin (d₀ - d)) ℝ) × EuclideanSpace ℝ (Fin n₀) ↦
      q.1.1.toEuclideanLin (betaPad β₀ d) +
        q.1.2.toEuclideanLin (betaOmitted β₀ d) + q.2) :=
    ((measurable_toEuclideanLin hD measurable_const).add
      (measurable_toEuclideanLin hXom measurable_const)).add measurable_snd
  have herr : Measurable (fun q : (Matrix (Fin n₀) (Fin d) ℝ ×
      Matrix (Fin n₀) (Fin (d₀ - d)) ℝ) × EuclideanSpace ℝ (Fin n₀) ↦
      betaPad β₀ d - (designEstMat q.1.1).toEuclideanLin
        (q.1.1.toEuclideanLin (betaPad β₀ d) +
          q.1.2.toEuclideanLin (betaOmitted β₀ d) + q.2)) :=
    measurable_const.sub (measurable_toEuclideanLin (measurable_designEstMat.comp hD) hy)
  exact measurable_const.add ((herr.norm).pow_const 2)

private lemma measurable_condTestErrorSeq1_train {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Measurable (fun ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ×
        EuclideanSpace ℝ (Fin n₀) ↦
      condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))) := by
  have heq : (fun ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ×
        EuclideanSpace ℝ (Fin n₀) ↦
      condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))) =
      seq1FullIntegrand β₀ σ ∘
        fun ω ↦ ((designSeq1 ω.1 ω.2.1, designOmittedSeq1 ω.1 d), ω.2.2) :=
    funext (condTestErrorSeq1_eq_seq1FullIntegrand β₀ σ)
  rw [heq]
  exact (measurable_seq1FullIntegrand β₀ σ).comp
    (measurePreserving_trainToDesignNoise n₀ d₀ d σ).measurable

private lemma testErrorENNRealSeq1_eq_lintegral_partlyCond (n₀ d₀ d : ℕ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq1 n₀ d₀ d β₀ σ =
      ∫⁻ D, ENNReal.ofReal (partlyCondSeq1 β₀ σ D) ∂TauCeti.Probability.stdGaussianMatrix n₀ d := by
  have hmp := measurePreserving_trainToDesignNoise n₀ d₀ d σ
  have hm_full := measurable_seq1FullIntegrand (n₀ := n₀) (d₀ := d₀) (d := d) β₀ σ
  rw [testErrorENNRealSeq1_def]
  simp_rw [condTestErrorSeq1_eq_seq1FullIntegrand]
  have hmap : ∫⁻ ω, ENNReal.ofReal
        (seq1FullIntegrand β₀ σ ((designSeq1 ω.1 ω.2.1, designOmittedSeq1 ω.1 d), ω.2.2))
        ∂trainMeasureSeq1 n₀ d₀ d σ =
      ∫⁻ q, ENNReal.ofReal (seq1FullIntegrand β₀ σ q) ∂seq1DesignNoiseMeas n₀ d₀ d σ := by
    rw [← hmp.map_eq, lintegral_map hm_full.ennreal_ofReal hmp.measurable]
  rw [hmap]
  unfold seq1DesignNoiseMeas
  rw [lintegral_prod _ hm_full.ennreal_ofReal.aemeasurable]
  let midFun : Matrix (Fin n₀) (Fin d) ℝ × Matrix (Fin n₀) (Fin (d₀ - d)) ℝ → ℝ := fun p ↦
    (σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2 * ((designEstMat p.1)ᵀ * designEstMat p.1).trace) +
      ‖(betaPad β₀ d - (designEstMat p.1).toEuclideanLin (p.1.toEuclideanLin (betaPad β₀ d))) -
        (designEstMat p.1).toEuclideanLin (p.2.toEuclideanLin (betaOmitted β₀ d))‖ ^ 2
  have hinner_e : ∀ p : Matrix (Fin n₀) (Fin d) ℝ × Matrix (Fin n₀) (Fin (d₀ - d)) ℝ,
      ∫⁻ e, ENNReal.ofReal (seq1FullIntegrand β₀ σ (p, e)) ∂noiseVecMeasure n₀ σ =
        ENNReal.ofReal (midFun p) := fun p ↦ by
    set u := (betaPad β₀ d -
        (designEstMat p.1).toEuclideanLin (p.1.toEuclideanLin (betaPad β₀ d))) -
      (designEstMat p.1).toEuclideanLin (p.2.toEuclideanLin (betaOmitted β₀ d))
    have hpt : ∀ e, seq1FullIntegrand β₀ σ (p, e) =
        (σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2) + ‖u - (designEstMat p.1).toEuclideanLin e‖ ^ 2 :=
      fun e ↦ by unfold seq1FullIntegrand; congr 2; simp only [u, map_add, sub_sub]
    simp_rw [hpt]
    have hint_u := integrable_and_integral_norm_sub_sq_noiseVecMeasure σ u (designEstMat p.1)
    have hint := integrable_fun_add (integrable_const (σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2)) hint_u.1
    have hnn : 0 ≤ᵐ[noiseVecMeasure n₀ σ] fun e ↦
        (σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2) + ‖u - (designEstMat p.1).toEuclideanLin e‖ ^ 2 :=
      ae_of_all _ fun _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_fun_add (integrable_const _) hint_u.1, integral_const, hint_u.2]
    simp only [probReal_univ, one_smul, midFun, u]; congr 1; ring
  simp_rw [hinner_e]
  have hm_mid : Measurable midFun := by
    have htr : Measurable (fun p : Matrix (Fin n₀) (Fin d) ℝ ×
        Matrix (Fin n₀) (Fin (d₀ - d)) ℝ ↦ ((designEstMat p.1)ᵀ * designEstMat p.1).trace) :=
      measurable_matrix_trace (measurable_matrix_mul
        (measurable_matrix_transpose (measurable_designEstMat.comp measurable_fst))
        (measurable_designEstMat.comp measurable_fst))
    have hb1 : Measurable (fun p : Matrix (Fin n₀) (Fin d) ℝ ×
        Matrix (Fin n₀) (Fin (d₀ - d)) ℝ ↦
        betaPad β₀ d - (designEstMat p.1).toEuclideanLin (p.1.toEuclideanLin (betaPad β₀ d))) :=
      measurable_const.sub (measurable_toEuclideanLin
        (measurable_designEstMat.comp measurable_fst)
        (measurable_toEuclideanLin measurable_fst measurable_const))
    have hb2 : Measurable (fun p : Matrix (Fin n₀) (Fin d) ℝ ×
        Matrix (Fin n₀) (Fin (d₀ - d)) ℝ ↦
        (designEstMat p.1).toEuclideanLin (p.2.toEuclideanLin (betaOmitted β₀ d))) :=
      measurable_toEuclideanLin (measurable_designEstMat.comp measurable_fst)
        (measurable_toEuclideanLin measurable_snd measurable_const)
    exact (measurable_const.add (measurable_const.mul htr)).add (((hb1.sub hb2).norm).pow_const 2)
  rw [lintegral_prod _ hm_mid.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun D ↦ ?_
  set b := betaPad β₀ d - (designEstMat D).toEuclideanLin (D.toEuclideanLin (betaPad β₀ d))
  set c := σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2 * ((designEstMat D)ᵀ * designEstMat D).trace
  have hlaw := map_toEuclideanLin_stdGaussianMatrix n₀ (d₀ - d) (betaOmitted β₀ d)
  have hm_proj : Measurable (fun Q : Matrix (Fin n₀) (Fin (d₀ - d)) ℝ ↦
      Q.toEuclideanLin (betaOmitted β₀ d)) :=
    measurable_toEuclideanLin measurable_id measurable_const
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n₀) ↦
      c + ‖b - (designEstMat D).toEuclideanLin z‖ ^ 2) :=
    measurable_const.add (((measurable_const.sub
      (measurable_toEuclideanLin measurable_const measurable_id)).norm).pow_const 2)
  have hpull : ∫⁻ Q, ENNReal.ofReal (midFun (D, Q))
        ∂TauCeti.Probability.stdGaussianMatrix n₀ (d₀ - d) =
      ∫⁻ z, ENNReal.ofReal (c + ‖b - (designEstMat D).toEuclideanLin z‖ ^ 2)
        ∂noiseVecMeasure n₀ ‖betaOmitted β₀ d‖ := by
    rw [← hlaw, lintegral_map hg_meas.ennreal_ofReal hm_proj]
  rw [hpull]
  have hc_nn : 0 ≤ c := by
    have htr := TauCeti.Probability.trace_transpose_mul_nonneg (designEstMat D)
    dsimp only [c]; positivity
  have hint_b := integrable_and_integral_norm_sub_sq_noiseVecMeasure
    ‖betaOmitted β₀ d‖ b (designEstMat D)
  have hint_z := integrable_fun_add (integrable_const c) hint_b.1
  have hnn_z : 0 ≤ᵐ[noiseVecMeasure n₀ ‖betaOmitted β₀ d‖] fun z ↦
      c + ‖b - (designEstMat D).toEuclideanLin z‖ ^ 2 :=
    ae_of_all _ fun _ ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_z hnn_z,
    integral_fun_add (integrable_const c) hint_b.1, integral_const, hint_b.2]
  simp only [probReal_univ, one_smul, c, b, partlyCondSeq1]; congr 1; ring

private lemma testErrorSeq1_eq_of_integrable_partlyCond {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (hint : Integrable (partlyCondSeq1 β₀ σ) (TauCeti.Probability.stdGaussianMatrix n₀ d)) :
    Integrable
        (fun ω ↦ condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq1 n₀ d₀ d σ) ∧
      testErrorSeq1 n₀ d₀ d β₀ σ =
        ∫ D, partlyCondSeq1 β₀ σ D ∂TauCeti.Probability.stdGaussianMatrix n₀ d ∧
      testErrorENNRealSeq1 n₀ d₀ d β₀ σ = ENNReal.ofReal (testErrorSeq1 n₀ d₀ d β₀ σ) := by
  have hm := measurable_condTestErrorSeq1_train (n₀ := n₀) (d₀ := d₀) (d := d) β₀ σ
  have hnn_p : 0 ≤ᵐ[TauCeti.Probability.stdGaussianMatrix n₀ d] partlyCondSeq1 β₀ σ :=
    ae_of_all _ (partlyCondSeq1_nonneg β₀ σ)
  have henn_val : testErrorENNRealSeq1 n₀ d₀ d β₀ σ =
      ENNReal.ofReal (∫ D, partlyCondSeq1 β₀ σ D ∂TauCeti.Probability.stdGaussianMatrix n₀ d) := by
    rw [testErrorENNRealSeq1_eq_lintegral_partlyCond,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn_p]
  have hnn_full : 0 ≤ᵐ[trainMeasureSeq1 n₀ d₀ d σ]
      fun ω ↦ condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)) :=
    ae_of_all _ fun _ ↦ condTestErrorSeq1_nonneg β₀ σ _
  have hint_full : Integrable
      (fun ω ↦ condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq1 n₀ d₀ d σ) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn_full, ← testErrorENNRealSeq1_def, henn_val]
    exact ENNReal.ofReal_lt_top
  have hval : testErrorSeq1 n₀ d₀ d β₀ σ =
      ∫ D, partlyCondSeq1 β₀ σ D ∂TauCeti.Probability.stdGaussianMatrix n₀ d := by
    rw [testErrorSeq1_def, integral_eq_lintegral_of_nonneg_ae hnn_full hm.aestronglyMeasurable,
      ← testErrorENNRealSeq1_def, henn_val,
      ENNReal.toReal_ofReal (integral_nonneg (partlyCondSeq1_nonneg β₀ σ))]
  rw [← hval] at henn_val
  exact ⟨hint_full, hval, henn_val⟩

private lemma integrable_and_integral_trace_inv_mul_transpose {k m : ℕ} (hkm : k + 2 ≤ m) :
    Integrable (fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace)
        (TauCeti.Probability.stdGaussianMatrix k m) ∧
      ∫ D : Matrix (Fin k) (Fin m) ℝ, ((D * Dᵀ)⁻¹).trace
          ∂TauCeti.Probability.stdGaussianMatrix k m =
        (k : ℝ) / ((m : ℝ) - 1 - (k : ℝ)) := by
  set p : ℕ := m - k
  have hp : 2 ≤ p := by omega
  have hm_eq : (m : ℝ) = (k : ℝ) + (p : ℝ) := by exact_mod_cast (by omega : m = k + p)
  have hn : (k : ℝ) + 1 < (k : ℝ) + (p : ℝ) := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  let trL : SymMat k →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ (SymMat k).subtype).toContinuousLinearMap
  have hint_iw : Integrable trL (TauCeti.Probability.inverseWishartMeasure ((k : ℝ) + p) 1) :=
    trL.integrable_comp (TauCeti.Probability.integrable_id_inverseWishartMeasure
      (S := (1 : Matrix (Fin k) (Fin k) ℝ)) Matrix.PosDef.one hn)
  have hint_nw : Integrable (fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      (TauCeti.Probability.nonsingularWishartMeasure ((k : ℝ) + p) 1) := by
    rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one,
      integrable_map_measure trL.continuous.aestronglyMeasurable
        TauCeti.measurable_symmetricInv.aemeasurable] at hint_iw
    exact hint_iw.congr (ae_of_all _ fun W ↦ by simp [trL, TauCeti.coe_symmetricInv])
  have hmap := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := k) (n := m) (by omega)
  rw [hm_eq] at hmap
  have hmeas_tr_sym : Measurable (fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) := by
    simpa [Function.comp_def, trL, TauCeti.coe_symmetricInv] using
      trL.continuous.measurable.comp TauCeti.measurable_symmetricInv
  have hint_D : Integrable (fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace)
      (TauCeti.Probability.stdGaussianMatrix k m) := by
    rw [← hmap, integrable_map_measure hmeas_tr_sym.aestronglyMeasurable
      (TauCeti.Probability.measurable_gramSym k m).aemeasurable] at hint_nw
    exact hint_nw.congr (ae_of_all _ fun D ↦ by simp [TauCeti.Probability.coe_gramSym])
  refine ⟨hint_D, ?_⟩
  have hint_eq : ∫ D : Matrix (Fin k) (Fin m) ℝ, ((D * Dᵀ)⁻¹).trace
        ∂TauCeti.Probability.stdGaussianMatrix k m =
      ∫ W : SymMat k, (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace
        ∂TauCeti.Probability.nonsingularWishartMeasure ((k : ℝ) + p) 1 := by
    rw [← hmap, integral_map (TauCeti.Probability.measurable_gramSym k m).aemeasurable
      hmeas_tr_sym.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun D ↦ by simp [TauCeti.Probability.coe_gramSym])
  rw [hint_eq, TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one k hp, hm_eq]
  congr 1; ring

private lemma abs_apply_le_trace_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (i j : Fin k) :
    |M i j| ≤ M.trace := by
  have hdiag : ∀ r : Fin k, 0 ≤ M r r := fun r ↦ hM.posSemidef.diag_nonneg
  have hle_tr : ∀ r : Fin k, M r r ≤ M.trace := fun r ↦
    Finset.single_le_sum (fun s _ ↦ hdiag s) (Finset.mem_univ r)
  have hsymm : M j i = M i j := congr_fun (congr_fun hM.isHermitian.isSymm.eq i) j
  let u : Fin k → ℝ := Pi.single i 1 + Pi.single j 1
  let w : Fin k → ℝ := Pi.single i 1 - Pi.single j 1
  have hu : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u
  have hw : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg w
  have hu_eq : u ⬝ᵥ (M *ᵥ u) = M i i + M j j + 2 * M i j := by
    simp only [u, Matrix.mulVec_add, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      add_dotProduct, dotProduct_add, single_dotProduct, one_mul, Matrix.col_apply, hsymm]
    ring
  have hw_eq : w ⬝ᵥ (M *ᵥ w) = M i i + M j j - 2 * M i j := by
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      sub_dotProduct, dotProduct_sub, single_dotProduct, one_mul, Matrix.col_apply, hsymm]
    ring
  rw [hu_eq] at hu; rw [hw_eq] at hw
  exact abs_le.mpr ⟨by linarith [hle_tr i, hle_tr j], by linarith [hle_tr i, hle_tr j]⟩

private lemma not_integrable_trace_inv_mul_transpose {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ k + 1) :
    ¬ Integrable (fun G : Matrix (Fin k) (Fin m) ℝ ↦ ((G * Gᵀ)⁻¹).trace)
      (TauCeti.Probability.stdGaussianMatrix k m) := by
  intro hint
  let trFun : SymMat k → ℝ := fun B ↦ (B : Matrix (Fin k) (Fin k) ℝ).trace
  have htr_meas : Measurable trFun :=
    Finset.measurable_sum Finset.univ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  have hmap_w := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hkm
  have hmap_iw : (TauCeti.Probability.stdGaussianMatrix k m).map
        (TauCeti.symmetricInv ∘ TauCeti.Probability.gramSym) =
      TauCeti.Probability.inverseWishartMeasure (m : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [← Measure.map_map TauCeti.measurable_symmetricInv
      (TauCeti.Probability.measurable_gramSym k m), hmap_w,
      TauCeti.Probability.inverseWishartMeasure_def, inv_one]
  have hint_tr : Integrable trFun
      (TauCeti.Probability.inverseWishartMeasure (m : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [← hmap_iw, integrable_map_measure htr_meas.aestronglyMeasurable
      (TauCeti.measurable_symmetricInv.comp
        (TauCeti.Probability.measurable_gramSym k m)).aemeasurable]
    exact hint.congr (ae_of_all _ fun G ↦ by
      simp [trFun, TauCeti.coe_symmetricInv, TauCeti.Probability.coe_gramSym])
  have hint_id : Integrable (fun B : SymMat k ↦ B)
      (TauCeti.Probability.inverseWishartMeasure (m : ℝ) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [TauCeti.integrable_iff_integrable_coe_apply]
    intro i j
    refine hint_tr.mono' (selfAdjoint.measurable_coe_apply i j).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_posDef_inverseWishartMeasure (m : ℝ)
      (1 : Matrix (Fin k) (Fin k) ℝ)] with B hB
    rw [Real.norm_eq_abs]
    exact abs_apply_le_trace_of_posDef hB i j
  have hm_gt : (k : ℝ) - 1 < (m : ℝ) := by
    have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith
  have hm_le : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hmk
  exact TauCeti.Probability.not_integrable_id_inverseWishartMeasure
    (by omega : 0 < k) Matrix.PosDef.one hm_gt hm_le hint_id

/-! ### 2. Orthogonal projection expectation in the overparameterized regime -/

private def orthProjCompl {n₀ d : ℕ} (D : Matrix (Fin n₀) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Dᵀ * (D * Dᵀ)⁻¹ * D

private lemma orthProjCompl_props_of_posDef {n₀ d : ℕ} {D : Matrix (Fin n₀) (Fin d) ℝ}
    (hD : (D * Dᵀ).PosDef) :
    (orthProjCompl D)ᵀ = orthProjCompl D ∧
      orthProjCompl D * orthProjCompl D = orthProjCompl D ∧
      (∀ j k : Fin d, |orthProjCompl D j k| ≤ 1) ∧
      (orthProjCompl D).trace = (d : ℝ) - (n₀ : ℝ) := by
  set W := D * Dᵀ
  have hW_unit : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hWinv_symm : (W⁻¹)ᵀ = W⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD.isHermitian.isSymm.eq]
  set P : Matrix (Fin d) (Fin d) ℝ := Dᵀ * W⁻¹ * D
  have hP_symm : Pᵀ = P := by
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, hWinv_symm, Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    have h1 : P * P = Dᵀ * (W⁻¹ * (D * Dᵀ)) * W⁻¹ * D := by simp only [P, W, Matrix.mul_assoc]
    rw [h1, show D * Dᵀ = W from rfl, Matrix.nonsing_inv_mul _ hW_unit, Matrix.mul_one]
  have hQ_symm : (orthProjCompl D)ᵀ = orthProjCompl D := by
    change (1 - P)ᵀ = 1 - P
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
  have hQ_idem : orthProjCompl D * orthProjCompl D = orthProjCompl D := by
    change (1 - P) * (1 - P) = 1 - P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, sub_zero]
  have hQ_bdd : ∀ j k : Fin d, |orthProjCompl D j k| ≤ 1 := fun j k ↦ by
    have hP_diag : 0 ≤ P j j := by
      have hPj : P j j = ∑ r : Fin d, (P j r) ^ 2 := by
        calc P j j = (P * P) j j := by rw [hP_idem]
          _ = (P * Pᵀ) j j := by rw [hP_symm]
          _ = ∑ r : Fin d, (P j r) ^ 2 := by simp [Matrix.mul_apply, sq]
      rw [hPj]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQ_diag_eq : orthProjCompl D j j = ∑ r : Fin d, (orthProjCompl D j r) ^ 2 := by
      calc orthProjCompl D j j = (orthProjCompl D * orthProjCompl D) j j := by rw [hQ_idem]
        _ = (orthProjCompl D * (orthProjCompl D)ᵀ) j j := by rw [hQ_symm]
        _ = ∑ r : Fin d, (orthProjCompl D j r) ^ 2 := by simp [Matrix.mul_apply, sq]
    have hQ_le_one : orthProjCompl D j j ≤ 1 := by
      change (1 - P) j j ≤ 1
      simp only [Matrix.sub_apply, Matrix.one_apply_eq]; linarith
    have hsq : (orthProjCompl D j k) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun r ↦ (orthProjCompl D j r) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hQ_diag_eq.symm.le.trans hQ_le_one)
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  have hQ_trace : (orthProjCompl D).trace = (d : ℝ) - (n₀ : ℝ) := by
    change (1 - P).trace = (d : ℝ) - (n₀ : ℝ)
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    congr 1
    calc (Dᵀ * W⁻¹ * D).trace = (D * (Dᵀ * W⁻¹)).trace := Matrix.trace_mul_comm _ D
      _ = (W * W⁻¹).trace := by rw [← Matrix.mul_assoc]
      _ = (1 : Matrix (Fin n₀) (Fin n₀) ℝ).trace := by rw [Matrix.mul_nonsing_inv _ hW_unit]
      _ = (n₀ : ℝ) := by simp
  exact ⟨hQ_symm, hQ_idem, hQ_bdd, hQ_trace⟩

private lemma orthProjCompl_mul_right {n₀ d : ℕ} (D : Matrix (Fin n₀) (Fin d) ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    orthProjCompl (D * R) = Rᵀ * orthProjCompl D * R := by
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hgram : (D * R) * (D * R)ᵀ = D * Dᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc D R, ← Matrix.mul_assoc R Rᵀ, hRRt, Matrix.one_mul]
  unfold orthProjCompl
  rw [hgram, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR]
  simp only [Matrix.mul_assoc]

private lemma integrable_and_integral_orthProjCompl_norm_sq {n₀ d : ℕ}
    (hn₀d : n₀ ≤ d) (hd_pos : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦ ‖(orthProjCompl D).toEuclideanLin u‖ ^ 2)
        (TauCeti.Probability.stdGaussianMatrix n₀ d) ∧
      ∫ D : Matrix (Fin n₀) (Fin d) ℝ, ‖(orthProjCompl D).toEuclideanLin u‖ ^ 2
          ∂TauCeti.Probability.stdGaussianMatrix n₀ d =
        ‖u‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) := by
  let μ := TauCeti.Probability.stdGaussianMatrix n₀ d
  have hae_pos : ∀ᵐ D ∂μ, (D * Dᵀ).PosDef :=
    TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hn₀d
  have hQ_meas : Measurable (orthProjCompl (n₀ := n₀) (d := d)) :=
    measurable_matrix_sub measurable_const (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_transpose measurable_id)
        (measurable_matrix_inv.comp
          (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id))))
      measurable_id)
  have hent_meas : ∀ j k : Fin d, Measurable (fun D ↦ orthProjCompl D j k) :=
    fun j k ↦ (Matrix.measurable_apply (i := j) (j := k)).comp hQ_meas
  have hent_int : ∀ j k : Fin d, Integrable (fun D ↦ orthProjCompl D j k) μ := fun j k ↦ by
    refine (integrable_const (1 : ℝ)).mono' (hent_meas j k).aestronglyMeasurable ?_
    filter_upwards [hae_pos] with D hD
    rw [Real.norm_eq_abs]; exact (orthProjCompl_props_of_posDef hD).2.2.1 j k
  have hoff : ∀ j k : Fin d, j ≠ k → ∫ D, orthProjCompl D j k ∂μ = 0 := fun j k hjk ↦ by
    let R : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun r ↦ if r = k then -1 else 1
    have hR : Rᵀ * R = 1 := by
      ext a b
      simp only [R, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; by_cases hak : a = k <;> simp [hak]
      · simp [hab]
    have hmp : MeasurePreserving (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦ D * R) μ μ :=
      TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n₀) hR
    have hflip : ∀ D : Matrix (Fin n₀) (Fin d) ℝ,
        orthProjCompl (D * R) j k = -orthProjCompl D j k := fun D ↦ by
      rw [orthProjCompl_mul_right D hR]
      simp [R, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal, hjk]
    have him := (integral_comp_measurePreserving (hent_meas j k) hmp).symm
    simp_rw [hflip, integral_neg] at him; linarith
  have hdiag_eq : ∀ j j₀ : Fin d, ∫ D, orthProjCompl D j j ∂μ = ∫ D, orthProjCompl D j₀ j₀ ∂μ :=
      fun j j₀ ↦ by
    let σ := Equiv.swap j j₀
    let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦ if r = σ s then 1 else 0
    have hR : Rᵀ * R = 1 := by
      ext a b
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ a)]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab, σ.injective.ne hab]
      · intro r _ hr; simp [hr]
      · simp
    have hmp : MeasurePreserving (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦ D * R) μ μ :=
      TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n₀) hR
    have hswap : ∀ D : Matrix (Fin n₀) (Fin d) ℝ,
        orthProjCompl (D * R) j₀ j₀ = orthProjCompl D j j := fun D ↦ by
      rw [orthProjCompl_mul_right D hR]
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp [σ, Equiv.swap_apply_right]
        · intro r _ hr; simp [σ, Equiv.swap_apply_right, hr]
        · simp
      · intro s _ hs; exact Finset.sum_eq_zero fun r _ ↦ by simp [σ, Equiv.swap_apply_right, hs]
      · simp
    have him := (integral_comp_measurePreserving (hent_meas j₀ j₀) hmp).symm
    simp_rw [hswap] at him; exact him.symm
  let j₀ : Fin d := ⟨0, hd_pos⟩
  have hdiag_val : ∀ j : Fin d, ∫ D, orthProjCompl D j j ∂μ = 1 - (n₀ : ℝ) / (d : ℝ) := fun j ↦ by
    have hsum : ∑ r : Fin d, ∫ D, orthProjCompl D r r ∂μ = (d : ℝ) - (n₀ : ℝ) := by
      rw [← integral_finsetSum Finset.univ fun r _ ↦ hent_int r r]
      have htr_ae : (fun D ↦ ∑ r : Fin d, orthProjCompl D r r) =ᵐ[μ]
          fun _ ↦ (d : ℝ) - (n₀ : ℝ) := by
        filter_upwards [hae_pos] with D hD; exact (orthProjCompl_props_of_posDef hD).2.2.2
      rw [integral_congr_ae htr_ae, integral_const]; simp [μ]
    simp_rw [hdiag_eq _ j₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hdiag_eq j j₀]
    apply mul_left_cancel₀ hd_ne
    linarith [mul_sub (d : ℝ) 1 ((n₀ : ℝ) / (d : ℝ)), mul_div_cancel₀ (n₀ : ℝ) hd_ne]
  let quadFun : Matrix (Fin n₀) (Fin d) ℝ → ℝ :=
    fun D ↦ ∑ j : Fin d, ∑ k : Fin d, (u j * u k) * orthProjCompl D j k
  have hquad_int : Integrable quadFun μ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hent_int j k).const_mul (u j * u k)
  have hae_eq : quadFun =ᵐ[μ] fun D ↦ ‖(orthProjCompl D).toEuclideanLin u‖ ^ 2 := by
    filter_upwards [hae_pos] with D hD
    obtain ⟨hQ_symm, hQ_idem, -, -⟩ := orthProjCompl_props_of_posDef hD
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, hQ_symm]
    have hidem_vec : (orthProjCompl D).toEuclideanLin ((orthProjCompl D).toEuclideanLin u) =
        (orthProjCompl D).toEuclideanLin u := by
      ext j
      change ((orthProjCompl D) *ᵥ ((orthProjCompl D) *ᵥ u.ofLp)) j =
        ((orthProjCompl D) *ᵥ u.ofLp) j
      rw [Matrix.mulVec_mulVec, hQ_idem]
    rw [hidem_vec, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, quadFun]
    change (∑ j : Fin d, ∑ k : Fin d, (u j * u k) * orthProjCompl D j k) =
      ∑ j : Fin d, ((orthProjCompl D) *ᵥ u.ofLp) j * u.ofLp j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨hquad_int.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq]
  simp only [quadFun]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ (hent_int j k).const_mul (u j * u k)]
  have hrow : ∀ j : Fin d,
      ∫ D, (∑ k : Fin d, (u j * u k) * orthProjCompl D j k) ∂μ =
        (u j) ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) := fun j ↦ by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hent_int j k).const_mul (u j * u k),
      Finset.sum_eq_single j]
    · rw [integral_const_mul, hdiag_val j, sq]
    · intro k _ hkj; rw [integral_const_mul, hoff j k hkj.symm, mul_zero]
    · simp
  simp_rw [hrow, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  exact congrArg (· * _) (Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-! ### 3. Null model ($d = 0$) -/

private lemma condTestErrorSeq1_zero_eq (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (0 - d₀)) ℝ ×
      EuclideanSpace ℝ (Fin n₀)) :
    condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)) =
      σ ^ 2 + ‖β₀‖ ^ 2 := by
  rw [condTestErrorSeq1_eq, norm_betaOmitted_zero]
  have hzero : betaPad β₀ 0 - estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2) = 0 := by
    ext j; exact Fin.elim0 j
  rw [hzero, norm_zero, zero_pow two_ne_zero, add_zero]

/-- At $d = 0$, the real-valued unconditional Sequence I test error equals the null-model risk
$\sigma^2 + \|\boldsymbol{\beta}_0\|^2$. -/
theorem testErrorSeq1_zero (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorSeq1 n₀ d₀ 0 β₀ σ = σ ^ 2 + ‖β₀‖ ^ 2 := by
  rw [testErrorSeq1_def]
  simp_rw [condTestErrorSeq1_zero_eq, integral_const, probReal_univ, one_smul]

/-- At $d = 0$, the extended-nonnegative unconditional Sequence I test error equals
`ENNReal.ofReal (σ ^ 2 + ‖β₀‖ ^ 2)`. -/
theorem testErrorENNRealSeq1_zero (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq1 n₀ d₀ 0 β₀ σ = ENNReal.ofReal (σ ^ 2 + ‖β₀‖ ^ 2) := by
  rw [testErrorENNRealSeq1_def]
  simp_rw [condTestErrorSeq1_zero_eq, lintegral_const, measure_univ, mul_one]

/-! ### 4. Finite-sample Sequence I test error across all three regimes -/

private lemma ae_posDef_transpose_mul_stdGaussianMatrix {n₀ d : ℕ} (hd : d ≤ n₀) :
    ∀ᵐ D ∂TauCeti.Probability.stdGaussianMatrix n₀ d, (Dᵀ * D).PosDef := by
  have hmp : MeasurePreserving Matrix.transpose
      (TauCeti.Probability.stdGaussianMatrix n₀ d)
      (TauCeti.Probability.stdGaussianMatrix d n₀) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix n₀ d⟩
  have hae := TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd
  rw [← hmp.map_eq] at hae
  have hae' := (ae_map_iff hmp.measurable.aemeasurable
    (measurableSet_posDef_mul_transpose d n₀)).mp hae
  exact hae'.mono fun D hD ↦ by simpa [Matrix.transpose_transpose] using hD

private lemma partlyCondSeq1_ols_ae_and_integral {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : d + 2 ≤ n₀) :
    Integrable (partlyCondSeq1 (n₀ := n₀) (d₀ := d₀) (d := d) β₀ σ)
        (TauCeti.Probability.stdGaussianMatrix n₀ d) ∧
      ∫ D, partlyCondSeq1 β₀ σ D ∂TauCeti.Probability.stdGaussianMatrix n₀ d =
        (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2) * (1 + (d : ℝ) / ((n₀ : ℝ) - 1 - (d : ℝ))) := by
  have hd_le : d ≤ n₀ := by omega
  have hmp : MeasurePreserving Matrix.transpose
      (TauCeti.Probability.stdGaussianMatrix n₀ d)
      (TauCeti.Probability.stdGaussianMatrix d n₀) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix n₀ d⟩
  have htrG_meas : Measurable (fun G : Matrix (Fin d) (Fin n₀) ℝ ↦ ((G * Gᵀ)⁻¹).trace) :=
    measurable_matrix_trace (measurable_matrix_inv.comp
      (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id)))
  obtain ⟨hint_G, hval_G⟩ := integrable_and_integral_trace_inv_mul_transpose hd
  have hint_tr : Integrable (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦ ((Dᵀ * D)⁻¹).trace)
      (TauCeti.Probability.stdGaussianMatrix n₀ d) := by
    simpa [Matrix.transpose_transpose] using
      integrable_comp_measurePreserving htrG_meas hint_G hmp
  have hval_tr : ∫ D : Matrix (Fin n₀) (Fin d) ℝ, ((Dᵀ * D)⁻¹).trace
        ∂TauCeti.Probability.stdGaussianMatrix n₀ d =
      (d : ℝ) / ((n₀ : ℝ) - 1 - (d : ℝ)) := by
    simpa [Matrix.transpose_transpose, hval_G] using
      integral_comp_measurePreserving htrG_meas hmp
  let rhsFun : Matrix (Fin n₀) (Fin d) ℝ → ℝ :=
    fun D ↦ (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2) * (1 + ((Dᵀ * D)⁻¹).trace)
  have hrhs_int : Integrable rhsFun (TauCeti.Probability.stdGaussianMatrix n₀ d) :=
    (integrable_fun_add (integrable_const 1) hint_tr).const_mul (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2)
  have hae_eq : rhsFun =ᵐ[TauCeti.Probability.stdGaussianMatrix n₀ d] partlyCondSeq1 β₀ σ := by
    filter_upwards [ae_posDef_transpose_mul_stdGaussianMatrix hd_le] with D hD
    have hunit : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
    have hMD : designEstMat D * D = 1 := by
      simp only [designEstMat, hd_le, ↓reduceIte]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
    have hbias : betaPad β₀ d - (designEstMat D).toEuclideanLin (D.toEuclideanLin (betaPad β₀ d)) =
        0 := by
      have hmul : (designEstMat D).toEuclideanLin (D.toEuclideanLin (betaPad β₀ d)) =
          (designEstMat D * D).toEuclideanLin (betaPad β₀ d) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hmul, hMD]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simp [partlyCondSeq1, rhsFun, hbias, trace_gram_designEstMat_of_le hd_le hD]
  refine ⟨hrhs_int.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq]
  simp only [rhsFun]
  rw [integral_const_mul, integral_fun_add (integrable_const 1) hint_tr, integral_const, hval_tr]
  simp

/-- In the underparameterized OLS regime $d + 2 \le n_0$, the conditional Sequence I test error is
integrable against `trainMeasureSeq1 n₀ d₀ d σ`. -/
theorem integrable_condTestErrorSeq1_of_le {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : d + 2 ≤ n₀) :
    Integrable
      (fun ω ↦ condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq1 n₀ d₀ d σ) :=
  (testErrorSeq1_eq_of_integrable_partlyCond β₀ σ
    (partlyCondSeq1_ols_ae_and_integral β₀ σ hd).1).1

/-- In the underparameterized OLS regime $d + 2 \le n_0$, the unconditional Sequence I test error
equals $(\|\tilde{\boldsymbol{\beta}}_0^{(d)}\|^2 + \sigma^2)(1 + d / (n_0 - 1 - d))$. -/
theorem testErrorSeq1_of_le {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : d + 2 ≤ n₀) :
    testErrorSeq1 n₀ d₀ d β₀ σ =
      (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2) * (1 + (d : ℝ) / ((n₀ : ℝ) - 1 - (d : ℝ))) := by
  obtain ⟨hint, hval⟩ := partlyCondSeq1_ols_ae_and_integral (n₀ := n₀) β₀ σ hd
  rw [(testErrorSeq1_eq_of_integrable_partlyCond β₀ σ hint).2.1, hval]

/-- In the underparameterized OLS regime $d + 2 \le n_0$, the extended-nonnegative Sequence I test
error agrees with `ENNReal.ofReal (testErrorSeq1 n₀ d₀ d β₀ σ)`. -/
theorem testErrorENNRealSeq1_of_le {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : d + 2 ≤ n₀) :
    testErrorENNRealSeq1 n₀ d₀ d β₀ σ = ENNReal.ofReal (testErrorSeq1 n₀ d₀ d β₀ σ) :=
  (testErrorSeq1_eq_of_integrable_partlyCond β₀ σ
    (partlyCondSeq1_ols_ae_and_integral β₀ σ hd).1).2.2

/-- At and adjacent to the interpolation threshold ($d \in \{n_0 - 1, n_0, n_0 + 1\}$) with
$1 \le n_0$, $1 \le d$, and $\sigma \ne 0$, the unconditional Sequence I test error diverges to
$\infty$. -/
theorem testErrorENNRealSeq1_eq_top {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) {σ : ℝ}
    (hn₀ : 1 ≤ n₀) (hd_pos : 1 ≤ d) (hσ : σ ≠ 0) (hd : n₀ - 1 ≤ d ∧ d ≤ n₀ + 1) :
    testErrorENNRealSeq1 n₀ d₀ d β₀ σ = ⊤ := by
  let lowFun : Matrix (Fin n₀) (Fin d) ℝ → ℝ :=
    fun D ↦ σ ^ 2 * ((designEstMat D)ᵀ * designEstMat D).trace
  have hlow_meas : Measurable lowFun :=
    measurable_const.mul (measurable_matrix_trace
      (measurable_matrix_mul (measurable_matrix_transpose measurable_designEstMat)
        measurable_designEstMat))
  have hlow_nn : 0 ≤ᵐ[TauCeti.Probability.stdGaussianMatrix n₀ d] lowFun :=
    ae_of_all _ fun D ↦ mul_nonneg (sq_nonneg σ)
      (TauCeti.Probability.trace_transpose_mul_nonneg (designEstMat D))
  have hlow_le : ∀ D : Matrix (Fin n₀) (Fin d) ℝ, lowFun D ≤ partlyCondSeq1 β₀ σ D := fun D ↦ by
    have htr := TauCeti.Probability.trace_transpose_mul_nonneg (designEstMat D)
    dsimp only [lowFun, partlyCondSeq1]
    nlinarith [sq_nonneg ‖betaOmitted β₀ d‖, sq_nonneg σ,
      sq_nonneg ‖betaPad β₀ d - (designEstMat D).toEuclideanLin (D.toEuclideanLin (betaPad β₀ d))‖]
  have hnot_int : ¬ Integrable lowFun (TauCeti.Probability.stdGaussianMatrix n₀ d) := by
    intro hint_low
    have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hint_tr : Integrable (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦
        ((designEstMat D)ᵀ * designEstMat D).trace)
        (TauCeti.Probability.stdGaussianMatrix n₀ d) :=
      (hint_low.const_mul (σ ^ 2)⁻¹).congr
        (ae_of_all _ fun D ↦ by dsimp [lowFun]; field_simp [hσ_pos.ne'])
    rcases le_or_gt d n₀ with hd_le | hd_gt
    · have hint_DtD := hint_tr.congr
        ((ae_posDef_transpose_mul_stdGaussianMatrix hd_le).mono
          fun D hD ↦ trace_gram_designEstMat_of_le hd_le hD)
      have hmp : MeasurePreserving Matrix.transpose
          (TauCeti.Probability.stdGaussianMatrix d n₀)
          (TauCeti.Probability.stdGaussianMatrix n₀ d) :=
        ⟨measurable_matrix_transpose measurable_id,
          TauCeti.Probability.map_transpose_stdGaussianMatrix d n₀⟩
      have hDtD_meas : Measurable (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦ ((Dᵀ * D)⁻¹).trace) :=
        measurable_matrix_trace (measurable_matrix_inv.comp
          (measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_id))
      have hint_GGt : Integrable (fun G : Matrix (Fin d) (Fin n₀) ℝ ↦ ((G * Gᵀ)⁻¹).trace)
          (TauCeti.Probability.stdGaussianMatrix d n₀) := by
        simpa [Matrix.transpose_transpose] using
          integrable_comp_measurePreserving hDtD_meas hint_DtD hmp
      exact not_integrable_trace_inv_mul_transpose hd_pos hd_le (by omega) hint_GGt
    · have hint_DDt := hint_tr.congr
        ((TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd_gt.le).mono
          fun D hD ↦ trace_gram_designEstMat_of_gt hd_gt hD)
      exact not_integrable_trace_inv_mul_transpose hn₀ hd_gt.le hd.2 hint_DDt
  rw [testErrorENNRealSeq1_eq_lintegral_partlyCond]
  refine top_unique ?_
  rw [← lintegral_ofReal_eq_top_of_not_integrable hlow_meas.aestronglyMeasurable hlow_nn hnot_int]
  exact lintegral_mono fun D ↦ ENNReal.ofReal_le_ofReal (hlow_le D)

private lemma partlyCondSeq1_overparam_ae_and_integral {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : n₀ + 2 ≤ d) :
    Integrable (partlyCondSeq1 (n₀ := n₀) (d₀ := d₀) (d := d) β₀ σ)
        (TauCeti.Probability.stdGaussianMatrix n₀ d) ∧
      ∫ D, partlyCondSeq1 β₀ σ D ∂TauCeti.Probability.stdGaussianMatrix n₀ d =
        (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2) * (1 + (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) +
          ‖betaActive β₀ d‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) := by
  have hd_gt : n₀ < d := by omega
  have hd_pos : 1 ≤ d := by omega
  obtain ⟨hint_tr, hval_tr⟩ := integrable_and_integral_trace_inv_mul_transpose hd
  obtain ⟨hint_proj, hval_proj⟩ := integrable_and_integral_orthProjCompl_norm_sq
    hd_gt.le hd_pos (betaPad β₀ d)
  let c₀ := ‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2
  let rhsFun : Matrix (Fin n₀) (Fin d) ℝ → ℝ :=
    fun D ↦ c₀ * (1 + ((D * Dᵀ)⁻¹).trace) + ‖(orthProjCompl D).toEuclideanLin (betaPad β₀ d)‖ ^ 2
  have hint_left : Integrable (fun D ↦ c₀ * (1 + ((D * Dᵀ)⁻¹).trace))
      (TauCeti.Probability.stdGaussianMatrix n₀ d) :=
    (integrable_fun_add (integrable_const 1) hint_tr).const_mul c₀
  have hrhs_int : Integrable rhsFun (TauCeti.Probability.stdGaussianMatrix n₀ d) :=
    integrable_fun_add hint_left hint_proj
  have hae_eq : rhsFun =ᵐ[TauCeti.Probability.stdGaussianMatrix n₀ d] partlyCondSeq1 β₀ σ := by
    filter_upwards [TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd_gt.le]
      with D hD
    have hM : designEstMat D = Dᵀ * (D * Dᵀ)⁻¹ := by simp [designEstMat, not_le.mpr hd_gt]
    have hbias : betaPad β₀ d - (designEstMat D).toEuclideanLin (D.toEuclideanLin (betaPad β₀ d)) =
        (orthProjCompl D).toEuclideanLin (betaPad β₀ d) := by
      rw [hM]; ext j
      change (betaPad β₀ d).ofLp j - ((Dᵀ * (D * Dᵀ)⁻¹) *ᵥ (D *ᵥ (betaPad β₀ d).ofLp)) j =
        ((1 - Dᵀ * (D * Dᵀ)⁻¹ * D) *ᵥ (betaPad β₀ d).ofLp) j
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; rfl
    simp [partlyCondSeq1, rhsFun, c₀, hbias, trace_gram_designEstMat_of_gt hd_gt hD]
  refine ⟨hrhs_int.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq]
  simp only [rhsFun]
  rw [integral_fun_add hint_left hint_proj, integral_const_mul,
    integral_fun_add (integrable_const 1) hint_tr, integral_const, hval_tr, hval_proj,
    norm_betaPad_eq_norm_betaActive]
  simp [c₀]

/-- In the overparameterized minimum-norm OLS regime $n_0 + 2 \le d$, the conditional Sequence I
test error is integrable against `trainMeasureSeq1 n₀ d₀ d σ`. -/
theorem integrable_condTestErrorSeq1_of_ge {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : n₀ + 2 ≤ d) :
    Integrable
      (fun ω ↦ condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq1 n₀ d₀ d σ) :=
  (testErrorSeq1_eq_of_integrable_partlyCond β₀ σ
    (partlyCondSeq1_overparam_ae_and_integral β₀ σ hd).1).1

/-- In the overparameterized minimum-norm OLS regime $n_0 + 2 \le d$, the unconditional Sequence I
test error equals
$(\|\tilde{\boldsymbol{\beta}}_0^{(d)}\|^2 + \sigma^2)(1 + n_0 / (d - 1 - n_0)) +
\|\boldsymbol{\beta}_0^{(d)}\|^2 (1 - n_0 / d)$. -/
theorem testErrorSeq1_of_ge {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : n₀ + 2 ≤ d) :
    testErrorSeq1 n₀ d₀ d β₀ σ =
      (‖betaOmitted β₀ d‖ ^ 2 + σ ^ 2) * (1 + (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) +
        ‖betaActive β₀ d‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) := by
  obtain ⟨hint, hval⟩ := partlyCondSeq1_overparam_ae_and_integral (n₀ := n₀) β₀ σ hd
  rw [(testErrorSeq1_eq_of_integrable_partlyCond β₀ σ hint).2.1, hval]

/-- In the overparameterized minimum-norm OLS regime $n_0 + 2 \le d$, the extended-nonnegative
Sequence I test error agrees with `ENNReal.ofReal (testErrorSeq1 n₀ d₀ d β₀ σ)`. -/
theorem testErrorENNRealSeq1_of_ge {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : n₀ + 2 ≤ d) :
    testErrorENNRealSeq1 n₀ d₀ d β₀ σ = ENNReal.ofReal (testErrorSeq1 n₀ d₀ d β₀ σ) :=
  (testErrorSeq1_eq_of_integrable_partlyCond β₀ σ
    (partlyCondSeq1_overparam_ae_and_integral β₀ σ hd).1).2.2

/-! ### 5. Large-$d$ test-error asymptote under Sequence I -/

/-- Under Sequence I, as $d \to \infty$ with $n_0$ and $d_0$ fixed,
$R^{(d)} - (\sigma^2 + \|\boldsymbol{\beta}_0\|^2) = O(d^{-1})$. -/
theorem isBigO_testErrorSeq1_sub (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    (fun d : ℕ ↦ testErrorSeq1 n₀ d₀ d β₀ σ - (σ ^ 2 + ‖β₀‖ ^ 2)) =O[Filter.atTop]
      (fun d : ℕ ↦ ((d : ℝ))⁻¹) := by
  refine Asymptotics.IsBigO.of_bound ((2 * σ ^ 2 + ‖β₀‖ ^ 2) * (n₀ : ℝ)) ?_
  refine Filter.eventually_atTop.mpr ⟨max d₀ (2 * (n₀ + 2)), fun d hd ↦ ?_⟩
  have hd₀ : d₀ ≤ d := (le_max_left _ _).trans hd
  have hd2 : 2 * (n₀ + 2) ≤ d := (le_max_right _ _).trans hd
  have hge : n₀ + 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden_ge : (d : ℝ) / 2 ≤ (d : ℝ) - 1 - (n₀ : ℝ) := by
    have hR : 2 * (n₀ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 * n₀ + 2 ≤ d)
    linarith
  have hden_pos : 0 < (d : ℝ) - 1 - (n₀ : ℝ) := by linarith
  rw [testErrorSeq1_of_ge β₀ σ hge, betaOmitted_eq_zero_of_ge β₀ hd₀, norm_zero,
    zero_pow two_ne_zero, zero_add, norm_betaActive_of_ge β₀ hd₀]
  have hdiff : σ ^ 2 * (1 + (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) +
        ‖β₀‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) - (σ ^ 2 + ‖β₀‖ ^ 2) =
      σ ^ 2 * ((n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) - ‖β₀‖ ^ 2 * ((n₀ : ℝ) / (d : ℝ)) := by ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
  have hdiv_le : (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ)) ≤ 2 * (n₀ : ℝ) * (d : ℝ)⁻¹ := by
    have hinv : ((d : ℝ) - 1 - (n₀ : ℝ))⁻¹ ≤ 2 * (d : ℝ)⁻¹ := by
      rw [← one_div, inv_eq_one_div, show (2 : ℝ) * (1 / (d : ℝ)) = 1 / ((d : ℝ) / 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) hden_ge
    calc (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))
        = (n₀ : ℝ) * ((d : ℝ) - 1 - (n₀ : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (n₀ : ℝ) * (2 * (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg n₀)
      _ = 2 * (n₀ : ℝ) * (d : ℝ)⁻¹ := by ring
  have hterm1 : 0 ≤ σ ^ 2 * ((n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) := by positivity
  have hterm2 : 0 ≤ ‖β₀‖ ^ 2 * ((n₀ : ℝ) / (d : ℝ)) := by positivity
  calc |σ ^ 2 * ((n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) - ‖β₀‖ ^ 2 * ((n₀ : ℝ) / (d : ℝ))|
      ≤ σ ^ 2 * ((n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) + ‖β₀‖ ^ 2 * ((n₀ : ℝ) / (d : ℝ)) := by
        refine (abs_sub _ _).trans_eq ?_; rw [abs_of_nonneg hterm1, abs_of_nonneg hterm2]
    _ ≤ σ ^ 2 * (2 * (n₀ : ℝ) * (d : ℝ)⁻¹) + ‖β₀‖ ^ 2 * ((n₀ : ℝ) * (d : ℝ)⁻¹) := by
        rw [div_eq_mul_inv (n₀ : ℝ) (d : ℝ)]; gcongr
    _ = ((2 * σ ^ 2 + ‖β₀‖ ^ 2) * (n₀ : ℝ)) * (d : ℝ)⁻¹ := by ring

/-- Under Sequence I, $R^{(d)}$ converges to the null-model test error
$\sigma^2 + \|\boldsymbol{\beta}_0\|^2$ as $d \to \infty$. -/
theorem tendsto_testErrorSeq1_atTop (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Tendsto (fun d : ℕ ↦ testErrorSeq1 n₀ d₀ d β₀ σ) Filter.atTop (nhds (σ ^ 2 + ‖β₀‖ ^ 2)) := by
  have hinv : Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hadd := ((isBigO_testErrorSeq1_sub n₀ d₀ β₀ σ).trans_tendsto hinv).add_const
    (σ ^ 2 + ‖β₀‖ ^ 2)
  rw [zero_add] at hadd
  exact hadd.congr fun d ↦ sub_add_cancel _ _

/-! ### 6. Overparameterized signal/noise component decomposition and Erratum 1 -/

/-- Signal-coordinate component of the unconditional Sequence I test error in the augmented
overparameterized regime:
$\sigma^2 + \mathbb{E}\|(\mathbf{X}^T(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-1}
\mathbf{X} - \mathbf{I}_{d_0})\boldsymbol{\beta}_0\|^2 +
\sigma^2 \mathbb{E}\,\mathrm{tr}\{\mathbf{X}\mathbf{X}^T
(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-2}\}$. -/
def testErrorSeq1SignalComp (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ :=
  σ ^ 2 +
    (∫ p, ‖(p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1 - 1).toEuclideanLin β₀‖ ^ 2
      ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))) +
    σ ^ 2 *
      (∫ p, (p.1 * p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
        ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
          (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀))))

/-- Definitional unfolding of `testErrorSeq1SignalComp`. -/
theorem testErrorSeq1SignalComp_def (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorSeq1SignalComp n₀ d₀ d β₀ σ =
      σ ^ 2 +
        (∫ p, ‖(p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1 - 1).toEuclideanLin β₀‖ ^ 2
          ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
            (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))) +
        σ ^ 2 *
          (∫ p, (p.1 * p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
            ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
              (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))) := by rfl

/-- Noise-predictor component of the unconditional Sequence I test error in the augmented
overparameterized regime:
$\mathbb{E}\|\mathbf{Z}^T(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-1}
\mathbf{X}\boldsymbol{\beta}_0\|^2 +
\sigma^2 \mathbb{E}\,\mathrm{tr}\{\mathbf{Z}\mathbf{Z}^T
(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-2}\}$. -/
def testErrorSeq1NoiseComp (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ :=
  (∫ p, ‖(p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1).toEuclideanLin β₀‖ ^ 2
    ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))) +
  σ ^ 2 *
    (∫ p, (p.2 * p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
      ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀))))

/-- Definitional unfolding of `testErrorSeq1NoiseComp`. -/
theorem testErrorSeq1NoiseComp_def (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorSeq1NoiseComp n₀ d₀ d β₀ σ =
      (∫ p, ‖(p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1).toEuclideanLin β₀‖ ^ 2
        ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
          (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))) +
      σ ^ 2 *
        (∫ p, (p.2 * p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
          ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
            (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))) := by rfl

private lemma trace_mul_transpose_mul_inv_sq_nonneg {n₀ m : ℕ}
    (A : Matrix (Fin n₀) (Fin m) ℝ) {S : Matrix (Fin n₀) (Fin n₀) ℝ} (hS : Sᵀ = S) :
    0 ≤ (A * Aᵀ * S⁻¹ ^ 2).trace := by
  have hSinv : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS]
  have heq : (A * Aᵀ * S⁻¹ ^ 2).trace = ((Aᵀ * S⁻¹)ᵀ * (Aᵀ * S⁻¹)).trace := by
    rw [sq, ← Matrix.mul_assoc (A * Aᵀ), Matrix.trace_mul_comm _ S⁻¹]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSinv, Matrix.mul_assoc]
  rw [heq]; exact TauCeti.Probability.trace_transpose_mul_nonneg (Aᵀ * S⁻¹)

/-- For $d > \max(n_0, d_0)$ and $n_0 + 2 \le d$, all four bias and variance integrands in
`testErrorSeq1SignalComp` and `testErrorSeq1NoiseComp` are integrable on the product standard
Gaussian matrix law, and `testErrorSeq1 n₀ d₀ d β₀ σ` decomposes as the sum of the signal and
noise components. -/
theorem testErrorSeq1_eq_signalComp_add_noiseComp {n₀ d₀ d : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hd : max n₀ d₀ < d) (hd2 : n₀ + 2 ≤ d) :
    let μ := (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀))
    Integrable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        ‖(p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1 - 1).toEuclideanLin β₀‖ ^ 2) μ ∧
      Integrable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        (p.1 * p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace) μ ∧
      Integrable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        ‖(p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1).toEuclideanLin β₀‖ ^ 2) μ ∧
      Integrable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        (p.2 * p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace) μ ∧
      testErrorSeq1 n₀ d₀ d β₀ σ =
        testErrorSeq1SignalComp n₀ d₀ d β₀ σ + testErrorSeq1NoiseComp n₀ d₀ d β₀ σ := by
  intro μ
  have hn₀ : n₀ < d := (le_max_left n₀ d₀).trans_lt hd
  have hd₀ : d₀ ≤ d := ((le_max_right n₀ d₀).trans_lt hd).le
  have hd_max' : max d₀ n₀ < d := by rwa [max_comm]
  have hd_pos : 1 ≤ d := by omega
  have hmp_D : MeasurePreserving
      (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        designSeq1 p.1 p.2) μ (TauCeti.Probability.stdGaussianMatrix n₀ d) :=
    MeasureTheory.measurePreserving_fst.comp (measurePreserving_designSeq1 n₀ d₀ d)
  let sigBias : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ → ℝ :=
    fun p ↦ ‖(p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1 - 1).toEuclideanLin β₀‖ ^ 2
  let noiBias : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ → ℝ :=
    fun p ↦ ‖(p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1).toEuclideanLin β₀‖ ^ 2
  let sigTr : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ → ℝ :=
    fun p ↦ (p.1 * p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
  let noiTr : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ → ℝ :=
    fun p ↦ (p.2 * p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
  have hS_meas : Measurable
      (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹) :=
    measurable_matrix_inv.comp (measurable_matrix_add
      (measurable_matrix_mul measurable_fst (measurable_matrix_transpose measurable_fst))
      (measurable_matrix_mul measurable_snd (measurable_matrix_transpose measurable_snd)))
  have hsigBias_meas : Measurable sigBias :=
    (((measurable_toEuclideanLin (measurable_matrix_sub
      (measurable_matrix_mul (measurable_matrix_mul
        (measurable_matrix_transpose measurable_fst) hS_meas) measurable_fst) measurable_const)
      measurable_const).norm).pow_const 2)
  have hnoiBias_meas : Measurable noiBias :=
    (((measurable_toEuclideanLin
      (measurable_matrix_mul (measurable_matrix_mul
        (measurable_matrix_transpose measurable_snd) hS_meas) measurable_fst)
      measurable_const).norm).pow_const 2)
  have hsigTr_meas : Measurable sigTr :=
    measurable_matrix_trace (measurable_matrix_mul
      (measurable_matrix_mul measurable_fst (measurable_matrix_transpose measurable_fst))
      (by simpa [sq] using measurable_matrix_mul hS_meas hS_meas))
  have hnoiTr_meas : Measurable noiTr :=
    measurable_matrix_trace (measurable_matrix_mul
      (measurable_matrix_mul measurable_snd (measurable_matrix_transpose measurable_snd))
      (by simpa [sq] using measurable_matrix_mul hS_meas hS_meas))
  have hbias_sum : ∀ p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ,
      ‖(orthProjCompl (designSeq1 p.1 p.2)).toEuclideanLin (betaPad β₀ d)‖ ^ 2 =
        sigBias p + noiBias p := fun p ↦ by
    let y := p.1.toEuclideanLin β₀
    have hy : y = (designSeq1 p.1 p.2).toEuclideanLin (betaPad β₀ d) := by
      have hsplit := X_toEuclideanLin_eq_designSeq1_add p.1 p.2 β₀
      rw [betaOmitted_eq_zero_of_ge β₀ hd₀, map_zero, add_zero] at hsplit; exact hsplit
    have hest : betaPad β₀ d - estimatorSeq1 p.1 p.2 y =
        (orthProjCompl (designSeq1 p.1 p.2)).toEuclideanLin (betaPad β₀ d) := by
      rw [estimatorSeq1_def, estimatorMatrixSeq1_of_gt p.1 p.2 hn₀, hy]; ext j
      change (betaPad β₀ d).ofLp j -
        (((designSeq1 p.1 p.2)ᵀ * (designSeq1 p.1 p.2 * (designSeq1 p.1 p.2)ᵀ)⁻¹) *ᵥ
          (designSeq1 p.1 p.2 *ᵥ (betaPad β₀ d).ofLp)) j =
        ((1 - (designSeq1 p.1 p.2)ᵀ * (designSeq1 p.1 p.2 * (designSeq1 p.1 p.2)ᵀ)⁻¹ *
          designSeq1 p.1 p.2) *ᵥ (betaPad β₀ d).ofLp) j
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; rfl
    rw [← hest, norm_sq_betaPad_sub_estimatorSeq1_eq p.1 p.2 β₀ y hd₀,
      estimatorSeq1Signal_eq_of_gt p.1 p.2 y hd_max',
      estimatorSeq1Noise_eq_of_gt p.1 p.2 y hd_max']
    congr 1
    · rw [norm_sub_rev]; congr 2; ext j
      change (((p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹) *ᵥ (p.1 *ᵥ β₀.ofLp)) j - β₀.ofLp j) =
        (((p.1ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1 - 1) *ᵥ β₀.ofLp) j)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; rfl
    · congr 2; ext j
      change (((p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹) *ᵥ (p.1 *ᵥ β₀.ofLp)) j) =
        (((p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1) *ᵥ β₀.ofLp) j)
      rw [Matrix.mulVec_mulVec]
  have hprojD_meas : Measurable (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦
      ‖(orthProjCompl D).toEuclideanLin (betaPad β₀ d)‖ ^ 2) :=
    (((measurable_toEuclideanLin
      (measurable_matrix_sub measurable_const (measurable_matrix_mul
        (measurable_matrix_mul (measurable_matrix_transpose measurable_id)
          (measurable_matrix_inv.comp
            (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id))))
        measurable_id))
      measurable_const).norm).pow_const 2)
  obtain ⟨hint_proj_D, hval_proj_D⟩ := integrable_and_integral_orthProjCompl_norm_sq
    hn₀.le hd_pos (betaPad β₀ d)
  have hint_totBias := integrable_comp_measurePreserving hprojD_meas hint_proj_D hmp_D
  have hval_totBias : ∫ p,
        ‖(orthProjCompl (designSeq1 p.1 p.2)).toEuclideanLin (betaPad β₀ d)‖ ^ 2 ∂μ =
      ‖β₀‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) := by
    rw [integral_comp_measurePreserving hprojD_meas hmp_D, hval_proj_D, norm_betaPad_of_ge β₀ hd₀]
  have hsigBias_int : Integrable sigBias μ := by
    refine hint_totBias.mono' hsigBias_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hbias_sum p]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hnoiBias_int : Integrable noiBias μ := by
    refine hint_totBias.mono' hnoiBias_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hbias_sum p]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have htrD_meas : Measurable (fun D : Matrix (Fin n₀) (Fin d) ℝ ↦ ((D * Dᵀ)⁻¹).trace) :=
    measurable_matrix_trace (measurable_matrix_inv.comp
      (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id)))
  obtain ⟨hint_tr_D, hval_tr_D⟩ := integrable_and_integral_trace_inv_mul_transpose hd2
  have hint_totTr := integrable_comp_measurePreserving htrD_meas hint_tr_D hmp_D
  have hval_totTr : ∫ p, ((designSeq1 p.1 p.2 * (designSeq1 p.1 p.2)ᵀ)⁻¹).trace ∂μ =
      (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ)) := by
    rw [integral_comp_measurePreserving htrD_meas hmp_D, hval_tr_D]
  have hae_pos_XZ : ∀ᵐ p ∂μ, (designSeq1 p.1 p.2 * (designSeq1 p.1 p.2)ᵀ).PosDef := by
    have hae := TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hn₀.le
    rw [← hmp_D.map_eq] at hae
    exact (ae_map_iff hmp_D.measurable.aemeasurable
      (measurableSet_posDef_mul_transpose n₀ d)).mp hae
  have hae_tr_sum : (fun p ↦ sigTr p + noiTr p) =ᵐ[μ]
      fun p ↦ ((designSeq1 p.1 p.2 * (designSeq1 p.1 p.2)ᵀ)⁻¹).trace := by
    filter_upwards [hae_pos_XZ] with p hp
    rw [designSeq1_mul_transpose_of_ge p.1 p.2 hd₀] at hp ⊢
    have hunit : IsUnit (p.1 * p.1ᵀ + p.2 * p.2ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
    dsimp only [sigTr, noiTr]
    rw [← Matrix.trace_add, ← Matrix.add_mul, sq,
      ← Matrix.mul_assoc (p.1 * p.1ᵀ + p.2 * p.2ᵀ), Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hS_symm : ∀ p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ,
      (p.1 * p.1ᵀ + p.2 * p.2ᵀ)ᵀ = p.1 * p.1ᵀ + p.2 * p.2ᵀ := fun p ↦ by
    simp [Matrix.transpose_add, Matrix.transpose_mul]
  have hsigTr_nn : ∀ p, 0 ≤ sigTr p := fun p ↦
    trace_mul_transpose_mul_inv_sq_nonneg p.1 (hS_symm p)
  have hnoiTr_nn : ∀ p, 0 ≤ noiTr p := fun p ↦
    trace_mul_transpose_mul_inv_sq_nonneg p.2 (hS_symm p)
  have hsigTr_int : Integrable sigTr μ := by
    refine hint_totTr.mono' hsigTr_meas.aestronglyMeasurable ?_
    filter_upwards [hae_tr_sum] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hsigTr_nn p), ← hp]
    exact le_add_of_nonneg_right (hnoiTr_nn p)
  have hnoiTr_int : Integrable noiTr μ := by
    refine hint_totTr.mono' hnoiTr_meas.aestronglyMeasurable ?_
    filter_upwards [hae_tr_sum] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hnoiTr_nn p), ← hp]
    exact le_add_of_nonneg_left (hsigTr_nn p)
  refine ⟨hsigBias_int, hsigTr_int, hnoiBias_int, hnoiTr_int, ?_⟩
  have hbias_int_eq : ∫ p, sigBias p ∂μ + ∫ p, noiBias p ∂μ =
      ‖β₀‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) := by
    rw [← integral_fun_add hsigBias_int hnoiBias_int, ← hval_totBias]
    exact integral_congr_ae (ae_of_all _ fun p ↦ (hbias_sum p).symm)
  have htr_int_eq : ∫ p, sigTr p ∂μ + ∫ p, noiTr p ∂μ =
      (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ)) := by
    rw [← integral_fun_add hsigTr_int hnoiTr_int, ← hval_totTr]
    exact integral_congr_ae hae_tr_sum
  rw [testErrorSeq1_of_ge β₀ σ hd2, betaOmitted_eq_zero_of_ge β₀ hd₀, norm_zero,
    zero_pow two_ne_zero, zero_add, norm_betaActive_of_ge β₀ hd₀,
    testErrorSeq1SignalComp_def, testErrorSeq1NoiseComp_def]
  change σ ^ 2 * (1 + (n₀ : ℝ) / ((d : ℝ) - 1 - (n₀ : ℝ))) +
      ‖β₀‖ ^ 2 * (1 - (n₀ : ℝ) / (d : ℝ)) =
    (σ ^ 2 + ∫ p, sigBias p ∂μ + σ ^ 2 * ∫ p, sigTr p ∂μ) +
      (∫ p, noiBias p ∂μ + σ ^ 2 * ∫ p, noiTr p ∂μ)
  linarith [hbias_int_eq, congrArg (σ ^ 2 * ·) htr_int_eq]

private lemma fin_one_inv_apply (A : Matrix (Fin 1) (Fin 1) ℝ) : A⁻¹ 0 0 = (A 0 0)⁻¹ := by simp

private lemma fin_one_trace_mul_inv_sq (B S : Matrix (Fin 1) (Fin 1) ℝ) :
    (B * S⁻¹ ^ 2).trace = B 0 0 / (S 0 0) ^ 2 := by
  have hS2 : (S⁻¹ ^ 2) 0 0 = (S 0 0)⁻¹ ^ 2 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_one, fin_one_inv_apply, sq]
  rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_one, hS2, inv_pow, div_eq_mul_inv]

/-- Counterexample on genuine Gaussian carriers at $(n_0, d_0, d) = (1, 5, 6)$,
$\boldsymbol{\beta}_0 = \mathbf{0}$, and $\sigma = 1$ ($\max(n_0, d_0) < d$, $n_0 + 2 \le d$, and
$d - d_0 = 1 = n_0$ so $\mathbf{Z}$ is $1 \times 1$): the printed noise-trace integrand
$\mathrm{tr}\{\mathbf{Z}(\mathbf{X}\mathbf{X}^T + \mathbf{Z}\mathbf{Z}^T)^{-2}\}$ is integrable
with expectation $0$, whereas `testErrorSeq1NoiseComp 1 5 6 0 1 > 0`, refuting the literal printed
decomposition formula. -/
theorem erratum1_printed_noise_trace_counterexample :
    let μ := (TauCeti.Probability.stdGaussianMatrix 1 5).prod
      (TauCeti.Probability.stdGaussianMatrix 1 (6 - 5))
    let printedNoiseTrace : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin (6 - 5)) ℝ → ℝ :=
      fun p ↦ (p.2 * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
    Integrable printedNoiseTrace μ ∧
      (∫ p, printedNoiseTrace p ∂μ = 0) ∧
      0 < testErrorSeq1NoiseComp 1 5 6 0 1 ∧
      testErrorSeq1 1 5 6 0 1 ≠
        testErrorSeq1SignalComp 1 5 6 0 1 +
          ((∫ p, ‖(p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ * p.1).toEuclideanLin
              (0 : EuclideanSpace ℝ (Fin 5))‖ ^ 2 ∂μ) +
            (1 : ℝ) ^ 2 * ∫ p, printedNoiseTrace p ∂μ) := by
  intro μ printedNoiseTrace
  have hS_meas : Measurable
      (fun p : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹) :=
    measurable_matrix_inv.comp (measurable_matrix_add
      (measurable_matrix_mul measurable_fst (measurable_matrix_transpose measurable_fst))
      (measurable_matrix_mul measurable_snd (measurable_matrix_transpose measurable_snd)))
  have hprint_meas : Measurable printedNoiseTrace :=
    measurable_matrix_trace (measurable_matrix_mul measurable_snd
      (by simpa [sq] using measurable_matrix_mul hS_meas hS_meas))
  have hprint_scalar : ∀ p : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      printedNoiseTrace p = p.2 0 0 / ((p.1 * p.1ᵀ) 0 0 + (p.2 0 0) ^ 2) ^ 2 := fun p ↦ by
    dsimp only [printedNoiseTrace]
    rw [fin_one_trace_mul_inv_sq]
    congr 2; simp [Matrix.add_apply, Matrix.mul_apply, sq]
  have hint_s_inv : Integrable (fun X : Matrix (Fin 1) (Fin 5) ℝ ↦ ((X * Xᵀ)⁻¹).trace)
      (TauCeti.Probability.stdGaussianMatrix 1 5) :=
    (integrable_and_integral_trace_inv_mul_transpose (by decide : 1 + 2 ≤ 5)).1
  have hint_s_inv_sq : Integrable (fun X : Matrix (Fin 1) (Fin 5) ℝ ↦ (((X * Xᵀ)⁻¹).trace) ^ 2)
      (TauCeti.Probability.stdGaussianMatrix 1 5) := by
    have hm : Measurable (fun X : Matrix (Fin 1) (Fin 5) ℝ ↦ (((X * Xᵀ)⁻¹).trace) ^ 2) :=
      (measurable_matrix_trace (measurable_matrix_inv.comp
        (measurable_matrix_mul measurable_id
          (measurable_matrix_transpose measurable_id)))).pow_const 2
    have hnn : 0 ≤ᵐ[TauCeti.Probability.stdGaussianMatrix 1 5]
        fun X ↦ (((X * Xᵀ)⁻¹).trace) ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    have hmap := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
      (k := 1) (n := 5) (by decide)
    have hmom := TauCeti.Probability.lintegral_trace_inv_rpow_nonsingularWishartMeasure_le
      (k := 1) (p := 4) (by decide) (by decide)
    have hm_sym : Measurable (fun W : SymMat 1 ↦
        ENNReal.ofReal ((((W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace)) ^ 2)) := by
      have h1 : Measurable (fun B : SymMat 1 ↦ (B : Matrix (Fin 1) (Fin 1) ℝ).trace) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
      have htr : Measurable (fun W : SymMat 1 ↦ (W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace) := by
        simpa [Function.comp_def, TauCeti.coe_symmetricInv] using
          h1.comp TauCeti.measurable_symmetricInv
      exact (htr.pow_const 2).ennreal_ofReal
    have hpull : ∫⁻ X : Matrix (Fin 1) (Fin 5) ℝ,
          ENNReal.ofReal ((((X * Xᵀ)⁻¹).trace) ^ 2)
          ∂TauCeti.Probability.stdGaussianMatrix 1 5 =
        ∫⁻ W : SymMat 1, ENNReal.ofReal ((((W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace)) ^ 2)
          ∂TauCeti.Probability.nonsingularWishartMeasure (((1 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) 1 := by
      rw [show ((1 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← hmap,
        lintegral_map hm_sym (TauCeti.Probability.measurable_gramSym 1 5)]
      exact lintegral_congr fun X ↦ by simp [TauCeti.Probability.coe_gramSym]
    rw [hpull]
    have hrpow : ∀ W : SymMat 1,
        (((W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace)) ^ 2 =
          (((W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace)) ^ (((4 : ℕ) : ℝ) / 2) := fun W ↦ by
      rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [hrpow]
    exact lt_of_le_of_lt hmom ENNReal.ofReal_lt_top
  have hdom : Integrable (fun p : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      (1 / 2 : ℝ) * (((p.1 * p.1ᵀ)⁻¹).trace) ^ 2 + (1 / 2 : ℝ) * ((p.1 * p.1ᵀ)⁻¹).trace) μ :=
    (integrable_fun_add (hint_s_inv_sq.const_mul (1 / 2)) (hint_s_inv.const_mul (1 / 2))).comp_fst _
  have hae_pos_X : ∀ᵐ p : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ ∂μ,
      0 < (p.1 * p.1ᵀ) 0 0 := by
    have hae1 := TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix
      (k := 1) (n := 5) (by decide)
    have hae_prod : ∀ᵐ p : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ ∂μ,
        (p.1 * p.1ᵀ).PosDef := Measure.quasiMeasurePreserving_fst.ae hae1
    filter_upwards [hae_prod] with p hp
    have hne : (1 : Fin 1 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hp.dotProduct_mulVec_pos hne
  have hint_print : Integrable printedNoiseTrace μ := by
    refine hdom.mono' hprint_meas.aestronglyMeasurable ?_
    filter_upwards [hae_pos_X] with p hs
    have htr_s : ((p.1 * p.1ᵀ)⁻¹).trace = ((p.1 * p.1ᵀ) 0 0)⁻¹ := by
      rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, fin_one_inv_apply]
    rw [hprint_scalar p, htr_s]
    set s := (p.1 * p.1ᵀ) 0 0
    set z := p.2 0 0
    have hsz_pos : 0 < s + z ^ 2 := by positivity
    have hden_pos : 0 < (s + z ^ 2) ^ 2 := sq_pos_of_pos hsz_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hz_le : 2 * |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    have hsz : s ≤ s + z ^ 2 := le_add_of_nonneg_right (sq_nonneg z)
    calc |z| / (s + z ^ 2) ^ 2
        ≤ ((1 + z ^ 2) / 2) / (s + z ^ 2) ^ 2 := by gcongr; linarith
      _ = (1 / 2) * (1 / (s + z ^ 2) ^ 2) + (1 / 2) * (z ^ 2 / (s + z ^ 2) ^ 2) := by ring
      _ ≤ (1 / 2) * (1 / s ^ 2) + (1 / 2) * ((s + z ^ 2) / (s + z ^ 2) ^ 2) := by
          gcongr; exact le_add_of_nonneg_left hs.le
      _ = (1 / 2) * s⁻¹ ^ 2 + (1 / 2) * (s + z ^ 2)⁻¹ := by
          congr 1
          · field_simp [hs.ne']
          · field_simp [hsz_pos.ne']
      _ ≤ (1 / 2) * s⁻¹ ^ 2 + (1 / 2) * s⁻¹ := by gcongr
  have hzero_print : ∫ p, printedNoiseTrace p ∂μ = 0 := by
    let negMap : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ →
        Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ :=
      Prod.map id fun Z ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ) * Z
    have hneg_orth : (-1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (-1) = 1 := by simp
    have hmp_neg : MeasurePreserving negMap μ μ :=
      (MeasurePreserving.id _).prod
        (TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix hneg_orth)
    have hodd : ∀ p, printedNoiseTrace (negMap p) = -printedNoiseTrace p := fun p ↦ by
      rw [hprint_scalar (negMap p), hprint_scalar p]
      have hz_neg : (negMap p).2 0 0 = -p.2 0 0 := by simp [negMap]
      have hx_eq : (negMap p).1 = p.1 := rfl
      rw [hx_eq, hz_neg, neg_sq, neg_div]
    have him := (integral_comp_measurePreserving hprint_meas hmp_neg).symm
    simp_rw [hodd, integral_neg] at him; linarith
  obtain ⟨_, _, _, hnoiTr_int, hdecomp⟩ :=
    testErrorSeq1_eq_signalComp_add_noiseComp (n₀ := 1) (d₀ := 5) (d := 6)
      (0 : EuclideanSpace ℝ (Fin 5)) 1 (by decide) (by decide)
  let trueNoiseTr : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
    fun p ↦ (p.2 * p.2ᵀ * (p.1 * p.1ᵀ + p.2 * p.2ᵀ)⁻¹ ^ 2).trace
  have htrue_scalar : ∀ p : Matrix (Fin 1) (Fin 5) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      trueNoiseTr p = (p.2 0 0) ^ 2 / ((p.1 * p.1ᵀ) 0 0 + (p.2 0 0) ^ 2) ^ 2 := fun p ↦ by
    dsimp only [trueNoiseTr]
    rw [fin_one_trace_mul_inv_sq]
    simp [Matrix.add_apply, Matrix.mul_apply, sq]
  have htrue_nn : 0 ≤ᵐ[μ] trueNoiseTr := ae_of_all _ fun p ↦ by rw [htrue_scalar p]; positivity
  have hpos_noise : 0 < testErrorSeq1NoiseComp 1 5 6 0 1 := by
    rw [testErrorSeq1NoiseComp_def]
    simp only [map_zero, norm_zero, zero_pow two_ne_zero, integral_zero, zero_add, one_pow,
      one_mul]
    rw [integral_pos_iff_support_of_nonneg_ae htrue_nn hnoiTr_int]
    have hsub : Set.univ ×ˢ {Z : Matrix (Fin 1) (Fin 1) ℝ | Z 0 0 ≠ 0} ⊆
        Function.support trueNoiseTr := by
      rintro ⟨X, Z⟩ ⟨-, hZ⟩
      rw [Function.mem_support, htrue_scalar]
      have hs_nn : 0 ≤ (X * Xᵀ) 0 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hz_pos : 0 < (Z 0 0) ^ 2 := sq_pos_of_ne_zero hZ
      exact (div_pos hz_pos (sq_pos_of_pos (add_pos_of_nonneg_of_pos hs_nn hz_pos))).ne'
    by_contra hnot_pos
    have hmu0 : μ (Function.support trueNoiseTr) = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
    have hrect0 : μ (Set.univ ×ˢ {Z : Matrix (Fin 1) (Fin 1) ℝ | Z 0 0 ≠ 0}) = 0 :=
      measure_mono_null hsub hmu0
    rw [Measure.prod_prod, measure_univ, one_mul] at hrect0
    have hae_Z0 : (fun Z : Matrix (Fin 1) (Fin 1) ℝ ↦ (Z * Zᵀ) 0 0) =ᵐ[
        TauCeti.Probability.stdGaussianMatrix 1 1] fun _ ↦ (0 : ℝ) := by
      have hae_compl : ∀ᵐ Z ∂TauCeti.Probability.stdGaussianMatrix 1 1, Z 0 0 = 0 := by
        rw [ae_iff]; simpa using hrect0
      filter_upwards [hae_compl] with Z hZ
      simp [Matrix.mul_apply, hZ]
    have hint1 := TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix 1 1 0 0
    rw [integral_congr_ae hae_Z0, integral_const] at hint1
    norm_num at hint1
  refine ⟨hint_print, hzero_print, hpos_noise, ?_⟩
  rw [hdecomp, hzero_print]
  simp only [map_zero, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero, add_zero]
  linarith

end Papers.arxiv_2408_07914
