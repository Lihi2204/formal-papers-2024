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
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_07914.TestError
import Papers.arxiv_2408_07914.TestErrorSeq2
import Papers.arxiv_2408_07914.TestErrorSeq2Schur
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Test Error under Sequence II: Augmented OLS Regime

Formalizes Section 3.2 (augmented underparameterized OLS regime, $n_0 \le n$ and $d_0 + 2 \le n$)
of Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear regression models*
(`arXiv:2408.07914v1`, `JASA-v3.tex`, lines 551–557):

* `testErrorENNRealSeq2_eq_ols_of_gt`: exact extended-nonnegative Sequence II test-error formula for
  $n_0 \le n$ and $d_0 < n$.
* `integrable_ols_trace_of_ge`, `integrable_ols_bias_of_ge`,
  `integrable_condTestErrorSeq2_of_ge_n0_of_ge`, `testErrorSeq2_eq_ols_of_ge`,
  `testErrorENNRealSeq2_of_ge_n0_of_ge` (`\label{thrm_seq2}`, `\label{eq:thm4.2}`, lines 551–557):
  integrability and real-valued identity for $n_0 \le n$ and $d_0 + 2 \le n$.

(The large-$n$ Sequence II asymptotics and equal-endpoints / blow-up summary appear in
`Papers.«arxiv-2408.07914».TestErrorAsymptotics`.)

## Main declarations

* `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_eq_ols_of_gt`,
  `Papers.«arxiv-2408.07914».integrable_ols_trace_of_ge`,
  `Papers.«arxiv-2408.07914».integrable_ols_bias_of_ge`,
  `Papers.«arxiv-2408.07914».integrable_condTestErrorSeq2_of_ge_n0_of_ge`,
  `Papers.«arxiv-2408.07914».testErrorSeq2_eq_ols_of_ge`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_of_ge_n0_of_ge`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.2
  (`\label{thrm_seq2}`, `\label{eq:thm4.2}`, lines 551–557).
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Measurability, noise reduction, orthogonal maps, and spectral bounds -/

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
private abbrev GaussMat (m r : ℕ) := TauCeti.Probability.stdGaussianMatrix m r
private abbrev DesignPair (n₀ d₀ n : ℕ) :=
  Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ
private abbrev designProdMeasureSeq2 (n₀ d₀ n : ℕ) : Measure (DesignPair n₀ d₀ n) :=
  (GaussMat n₀ d₀).prod (GaussMat (n - n₀) d₀)

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integral_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ} (hg : Integrable g ν)
    (hmp : MeasurePreserving f μ ν) : Integrable (fun x ↦ g (f x)) μ := by
  have hg' : Integrable g (μ.map f) := by rwa [hmp.map_eq]
  exact (integrable_map_measure hg'.aestronglyMeasurable hmp.measurable.aemeasurable).mp hg'

private lemma toEuclideanLin_mul {l m r : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_one {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma posDef_trace_inv_nonneg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    0 ≤ (S⁻¹).trace := Finset.sum_nonneg fun _ _ ↦ hS.inv.posSemidef.diag_nonneg

private lemma gram_posSemidef {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma row_gram_nonneg {m : ℕ} (G : Matrix (Fin 1) (Fin m) ℝ) : 0 ≤ (G * Gᵀ) 0 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma measurable_matrix_inv {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹ i j) = fun M ↦ M.det⁻¹ * M.adjugate i j by
    funext M; simp [Matrix.inv_def]]
  exact continuous_id.matrix_det.measurable.inv.mul
    ((Matrix.measurable_apply (i := i) (j := j)).comp continuous_id.matrix_adjugate.measurable)

private lemma measurable_matrix_add {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A B : α → Matrix (Fin m) (Fin r) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x + B x) := Matrix.measurable_iff.mpr fun _ _ ↦
  (Matrix.measurable_apply.comp hA).add (Matrix.measurable_apply.comp hB)

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A B : α → Matrix (Fin m) (Fin r) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) := Matrix.measurable_iff.mpr fun _ _ ↦
  (Matrix.measurable_apply.comp hA).sub (Matrix.measurable_apply.comp hB)

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {l m r : ℕ}
    {A : α → Matrix (Fin l) (Fin m) ℝ} {B : α → Matrix (Fin m) (Fin r) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x * B x) :=
  Matrix.measurable_iff.mpr fun i k ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((Matrix.measurable_apply (i := j) (j := k)).comp hB)

private lemma measurable_matrix_transpose {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A : α → Matrix (Fin m) (Fin r) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x)ᵀ) :=
  Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hA

private lemma measurable_matrix_trace {α : Type*} [MeasurableSpace α] {k : ℕ}
    {A : α → Matrix (Fin k) (Fin k) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x).trace) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ (Matrix.measurable_apply (i := i) (j := i)).comp hA

private lemma measurable_gram {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {A : α → Matrix (Fin m) (Fin k) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x)ᵀ * A x) :=
  measurable_matrix_mul (measurable_matrix_transpose hA) hA

private lemma measurable_gramT {α : Type*} [MeasurableSpace α] {k m : ℕ}
    {A : α → Matrix (Fin k) (Fin m) ℝ} (hA : Measurable A) : Measurable (fun x ↦ A x * (A x)ᵀ) :=
  measurable_matrix_mul hA (measurable_matrix_transpose hA)

private lemma measurable_trace_inv_gram {m k : ℕ} :
    Measurable (fun W : Matrix (Fin m) (Fin k) ℝ ↦ ((Wᵀ * W)⁻¹).trace) :=
  measurable_matrix_trace (measurable_matrix_inv.comp (measurable_gram measurable_id))

private lemma measurable_trace_inv_gramT {k m : ℕ} :
    Measurable (fun A : Matrix (Fin k) (Fin m) ℝ ↦ ((A * Aᵀ)⁻¹).trace) :=
  measurable_matrix_trace (measurable_matrix_inv.comp (measurable_gramT measurable_id))

private lemma mp_transpose (m k : ℕ) :
    MeasurePreserving Matrix.transpose (GaussMat m k) (GaussMat k m) :=
  ⟨measurable_matrix_transpose measurable_id,
    TauCeti.Probability.map_transpose_stdGaussianMatrix m k⟩

private lemma measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A : α → Matrix (Fin m) (Fin r) ℝ} {v : α → EuclideanSpace ℝ (Fin r)}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x ↦ (A x).toEuclideanLin (v x)) := by
  rw [show (fun x ↦ (A x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ ∑ j : Fin r, A x i j * (v x).ofLp j by
    funext x; ext i; change ((A x) *ᵥ (v x).ofLp) i = _; simp [Matrix.mulVec, dotProduct]]
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp
      hA).mul ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hv)))

private lemma measurable_designSeq2 {n₀ d₀ n : ℕ} :
    Measurable (fun p : DesignPair n₀ d₀ n ↦ designSeq2 p.1 p.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_; by_cases hi : i.1 < n₀
  · convert (Matrix.measurable_apply (m := Fin n₀) (i := ⟨i.1, hi⟩) (j := j)).comp measurable_fst
      using 1
    funext p; simp [hi]
  · convert (Matrix.measurable_apply (m := Fin (n - n₀)) (i := ⟨i.1 - n₀, by omega⟩) (j := j)).comp
      measurable_snd using 1
    funext p; simp [hi]

private lemma measurable_estimatorMatrixSeq2 {n₀ d₀ n : ℕ} :
    Measurable (fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2 p.1 p.2) := by
  have hD := measurable_designSeq2 (n₀ := n₀) (d₀ := d₀) (n := n)
  have hDt := measurable_matrix_transpose hD; by_cases hn : n ≤ d₀
  · rw [show (fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2 p.1 p.2) = fun p ↦
      (designSeq2 p.1 p.2)ᵀ * (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ)⁻¹ *
        rowProjectSeq2 n₀ n from funext fun p ↦ estimatorMatrixSeq2_of_le p.1 p.2 hn]
    exact measurable_matrix_mul (B := fun _ ↦ rowProjectSeq2 n₀ n)
      (measurable_matrix_mul hDt (measurable_matrix_inv.comp (measurable_gramT hD)))
      measurable_const
  · rw [show (fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2 p.1 p.2) = fun p ↦
      ((designSeq2 p.1 p.2)ᵀ * designSeq2 p.1 p.2)⁻¹ * (designSeq2 p.1 p.2)ᵀ *
        rowProjectSeq2 n₀ n from funext fun p ↦ estimatorMatrixSeq2_of_gt' p.1 p.2 (by omega)]
    exact measurable_matrix_mul (B := fun _ ↦ rowProjectSeq2 n₀ n)
      (measurable_matrix_mul (measurable_matrix_inv.comp (measurable_gram hD)) hDt) measurable_const

private def partlyCondSeq2 {n₀ d₀ n : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (p : DesignPair n₀ d₀ n) : ℝ :=
  let M := estimatorMatrixSeq2 p.1 p.2
  σ ^ 2 + ‖(M * p.1 - 1).toEuclideanLin β₀‖ ^ 2 + σ ^ 2 * (Mᵀ * M).trace

private lemma inner_toEuclideanLin_right {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin r)) :
    ⟪v, M.toEuclideanLin e⟫_ℝ = ⟪Mᵀ.toEuclideanLin v, e⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]; change (M *ᵥ e.ofLp) ⬝ᵥ v.ofLp = e.ofLp ⬝ᵥ (Mᵀ *ᵥ v.ofLp)
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma integrable_and_integral_condTestErrorSeq2_noise {n₀ d₀ n : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Integrable (fun e ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 X W (responseVec X β₀ e)))
        (noiseVecMeasure n₀ σ) ∧
      ∫ e, condTestErrorSeq2 β₀ σ (estimatorSeq2 X W (responseVec X β₀ e))
          ∂noiseVecMeasure n₀ σ = partlyCondSeq2 β₀ σ (X, W) := by
  let M := estimatorMatrixSeq2 X W; let v := (M * X - 1).toEuclideanLin β₀
  have heq : (fun e ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 X W (responseVec X β₀ e))) =
      fun e ↦ ((σ ^ 2 + ‖v‖ ^ 2) + 2 * ⟪Mᵀ.toEuclideanLin v, e⟫_ℝ) + ‖M.toEuclideanLin e‖ ^ 2 := by
    funext e; rw [condTestErrorSeq2_eq, estimatorSeq2_def, responseVec_def, map_add]
    have hsub : β₀ - (M.toEuclideanLin (X.toEuclideanLin β₀) + M.toEuclideanLin e) =
        -(v + M.toEuclideanLin e) := by
      rw [← toEuclideanLin_mul, show v = (M * X).toEuclideanLin β₀ - β₀ by
        dsimp only [v]; rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one]]; abel
    rw [hsub, norm_neg, norm_add_sq_real, inner_toEuclideanLin_right]; ring
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin n₀) ↦ σ ^ 2 + ‖v‖ ^ 2)
      (noiseVecMeasure n₀ σ) := integrable_const _
  have h2 := (integrable_inner_noiseVecMeasure σ (Mᵀ.toEuclideanLin v)).const_mul 2
  have h3 := integrable_norm_toEuclideanLin_sq_noiseVecMeasure σ M
  refine ⟨by rw [heq]; exact integrable_fun_add (integrable_fun_add h1 h2) h3, ?_⟩
  rw [heq, integral_fun_add (integrable_fun_add h1 h2) h3, integral_fun_add h1 h2, integral_const,
    integral_const_mul, integral_inner_noiseVecMeasure,
    integral_norm_toEuclideanLin_sq_noiseVecMeasure]
  simp [partlyCondSeq2, M, v]

private lemma measurable_fullIntegrandSeq2 {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Measurable (fun ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ×
        EuclideanSpace ℝ (Fin n₀) ↦
      condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))) := by
  let Ω₃ := Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ×
    EuclideanSpace ℝ (Fin n₀)
  simp_rw [condTestErrorSeq2_eq, estimatorSeq2_def, responseVec_def]
  have hest := measurable_toEuclideanLin_apply (measurable_estimatorMatrixSeq2.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    ((measurable_toEuclideanLin_apply (A := fun ω : Ω₃ ↦ ω.1) (v := fun _ ↦ β₀)
      measurable_fst measurable_const).add (measurable_snd.comp measurable_snd))
  exact measurable_const.add
    ((continuous_norm.measurable.comp (measurable_const.sub hest)).pow_const 2)

private lemma testErrorENNRealSeq2_eq_lintegral_partlyCond (n₀ d₀ n : ℕ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ =
      ∫⁻ p, ENNReal.ofReal (partlyCondSeq2 β₀ σ p) ∂designProdMeasureSeq2 n₀ d₀ n := by
  rw [testErrorENNRealSeq2_def]
  have hmp : MeasurePreserving
      (fun q : DesignPair n₀ d₀ n × EuclideanSpace ℝ (Fin n₀) ↦ (q.1.1, q.1.2, q.2))
      ((designProdMeasureSeq2 n₀ d₀ n).prod (noiseVecMeasure n₀ σ))
      (trainMeasureSeq2 n₀ d₀ n σ) := by
    rw [trainMeasureSeq2_def]; exact MeasureTheory.measurePreserving_prodAssoc _ _ _
  have hm := (measurable_fullIntegrandSeq2 (n₀ := n₀) (d₀ := d₀) (n := n) β₀ σ).ennreal_ofReal
  rw [← hmp.map_eq, lintegral_map hm hmp.measurable]
  dsimp only
  rw [lintegral_prod _ (by simpa [Function.comp_def] using (hm.comp hmp.measurable).aemeasurable)]
  refine lintegral_congr fun p ↦ ?_
  have h := integrable_and_integral_condTestErrorSeq2_noise p.1 p.2 β₀ σ
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all _ fun _ ↦ condTestErrorSeq2_nonneg β₀ σ _), h.2]

private lemma testErrorENNRealSeq2_eq_split (n₀ d₀ n : ℕ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (σ ^ 2) +
        (∫⁻ p, ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)
          ∂designProdMeasureSeq2 n₀ d₀ n) +
        ENNReal.ofReal (σ ^ 2) * ∫⁻ p, ENNReal.ofReal
            (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace)
            ∂designProdMeasureSeq2 n₀ d₀ n := by
  rw [testErrorENNRealSeq2_eq_lintegral_partlyCond]; let Ω := DesignPair n₀ d₀ n
  have hM := measurable_estimatorMatrixSeq2 (n₀ := n₀) (d₀ := d₀) (n := n)
  have hf₂ : Measurable (fun p : Ω ↦
      ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)) :=
    ((continuous_norm.measurable.comp (measurable_toEuclideanLin_apply (v := fun _ ↦ β₀)
      (measurable_matrix_sub (B := fun _ ↦ (1 : Matrix (Fin d₀) (Fin d₀) ℝ))
        (measurable_matrix_mul (B := fun p : Ω ↦ p.1) hM measurable_fst) measurable_const)
      measurable_const)).pow_const 2).ennreal_ofReal
  have hf₃ : Measurable (fun p : Ω ↦ ENNReal.ofReal
      (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace)) :=
    (measurable_matrix_trace (measurable_gram hM)).ennreal_ofReal
  have hpt : ∀ p : Ω, ENNReal.ofReal (partlyCondSeq2 β₀ σ p) = (ENNReal.ofReal (σ ^ 2) +
        ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)) +
      ENNReal.ofReal (σ ^ 2) * ENNReal.ofReal
        (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace) := fun p ↦ by
    dsimp only [partlyCondSeq2]
    have := TauCeti.Probability.trace_transpose_mul_nonneg (estimatorMatrixSeq2 p.1 p.2)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (sq_nonneg σ) (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg σ)]
  have hf12 : Measurable (fun p : Ω ↦ ENNReal.ofReal (σ ^ 2) +
      ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)) :=
    measurable_const.fun_add hf₂
  simp_rw [hpt]
  rw [lintegral_add_left hf12,
    lintegral_add_left (f := fun _ : Ω ↦ ENNReal.ofReal (σ ^ 2)) measurable_const,
    lintegral_const_mul _ hf₃, lintegral_const]; simp [Ω]

private lemma testErrorSeq2_eq_of_integrable_partlyCond {n₀ d₀ n : ℕ}
    {β₀ : EuclideanSpace ℝ (Fin d₀)} {σ : ℝ}
    (hint : Integrable (partlyCondSeq2 β₀ σ) (designProdMeasureSeq2 n₀ d₀ n)) :
    Integrable (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq2 n₀ d₀ n σ) ∧
      testErrorSeq2 n₀ d₀ n β₀ σ = ∫ p, partlyCondSeq2 β₀ σ p ∂designProdMeasureSeq2 n₀ d₀ n := by
  have hmp : MeasurePreserving
      (fun q : DesignPair n₀ d₀ n × EuclideanSpace ℝ (Fin n₀) ↦ (q.1.1, q.1.2, q.2))
      ((designProdMeasureSeq2 n₀ d₀ n).prod (noiseVecMeasure n₀ σ))
      (trainMeasureSeq2 n₀ d₀ n σ) := by
    rw [trainMeasureSeq2_def]; exact MeasureTheory.measurePreserving_prodAssoc _ _ _
  have hm := measurable_fullIntegrandSeq2 (n₀ := n₀) (d₀ := d₀) (n := n) β₀ σ
  have hnn : ∀ p : DesignPair n₀ d₀ n, 0 ≤ partlyCondSeq2 β₀ σ p := fun p ↦ by
    dsimp only [partlyCondSeq2]
    have := TauCeti.Probability.trace_transpose_mul_nonneg (estimatorMatrixSeq2 p.1 p.2); positivity
  have hlt_top : testErrorENNRealSeq2 n₀ d₀ n β₀ σ < ⊤ := by
    rw [testErrorENNRealSeq2_eq_lintegral_partlyCond,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]; exact ENNReal.ofReal_lt_top
  have hint_full : Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ) := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ condTestErrorSeq2_nonneg β₀ σ _),
      ← testErrorENNRealSeq2_def]; exact hlt_top⟩
  refine ⟨hint_full, ?_⟩
  rw [testErrorSeq2_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ (integrable_comp_mp hint_full hmp)]
  exact integral_congr_ae (ae_of_all _ fun p ↦
    (integrable_and_integral_condTestErrorSeq2_noise p.1 p.2 β₀ σ).2)

private lemma integrable_and_integral_trace_inv_mul_transpose {k m : ℕ} (hkm : k + 2 ≤ m) :
    Integrable (fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace) (GaussMat k m) ∧
      ∫ D : Matrix (Fin k) (Fin m) ℝ, ((D * Dᵀ)⁻¹).trace ∂GaussMat k m =
        (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1) := by
  set p : ℕ := m - k; have hp : 2 ≤ p := by omega
  have hm_eq : (m : ℝ) = (k : ℝ) + (p : ℝ) := by exact_mod_cast (by omega : m = k + p)
  let trL : SymMat k →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin k) ℝ ℝ ∘ₗ (SymMat k).subtype).toContinuousLinearMap
  have hint_iw : Integrable trL (TauCeti.Probability.inverseWishartMeasure ((k : ℝ) + p) 1) :=
    trL.integrable_comp (TauCeti.Probability.integrable_id_inverseWishartMeasure
      (S := (1 : Matrix (Fin k) (Fin k) ℝ)) Matrix.PosDef.one
      (by exact_mod_cast (by omega : k + 1 < k + p)))
  have hint_nw : Integrable (fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace)
      (TauCeti.Probability.nonsingularWishartMeasure ((k : ℝ) + p) 1) := by
    rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one, integrable_map_measure
      trL.continuous.aestronglyMeasurable TauCeti.measurable_symmetricInv.aemeasurable] at hint_iw
    exact hint_iw.congr (ae_of_all _ fun W ↦ by simp [trL, TauCeti.coe_symmetricInv])
  have hmap := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := k) (n := m) (by omega)
  rw [hm_eq] at hmap
  have hm_tr : Measurable (fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace) := by
    simpa [Function.comp_def, trL, TauCeti.coe_symmetricInv] using
      trL.continuous.measurable.comp TauCeti.measurable_symmetricInv
  refine ⟨?_, ?_⟩
  · rw [← hmap, integrable_map_measure hm_tr.aestronglyMeasurable
      (TauCeti.Probability.measurable_gramSym k m).aemeasurable] at hint_nw
    exact hint_nw.congr (ae_of_all _ fun D ↦ by simp [TauCeti.Probability.coe_gramSym])
  · rw [show ∫ D : Matrix (Fin k) (Fin m) ℝ, ((D * Dᵀ)⁻¹).trace ∂GaussMat k m =
          ∫ W : SymMat k, (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace
            ∂TauCeti.Probability.nonsingularWishartMeasure ((k : ℝ) + p) 1 by
        rw [← hmap, integral_map (TauCeti.Probability.measurable_gramSym k m).aemeasurable
          hm_tr.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun D ↦ by simp [TauCeti.Probability.coe_gramSym]),
      TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one k hp, hm_eq]; ring

private lemma integrable_and_integral_trace_inv_transpose_mul {m k : ℕ} (hkm : k + 2 ≤ m) :
    Integrable (fun D : Matrix (Fin m) (Fin k) ℝ ↦ ((Dᵀ * D)⁻¹).trace) (GaussMat m k) ∧
      ∫ D : Matrix (Fin m) (Fin k) ℝ, ((Dᵀ * D)⁻¹).trace ∂GaussMat m k =
        (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1) := by
  have h := integrable_and_integral_trace_inv_mul_transpose hkm; have hmp := mp_transpose m k
  refine ⟨by simpa [Function.comp_def] using integrable_comp_mp h.1 hmp, ?_⟩
  rw [← h.2, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_trace_inv_gramT (k := k) (m := m)).aestronglyMeasurable]
  simp only [Matrix.transpose_transpose]

private lemma ae_posDef_transpose_mul_stdGaussianMatrix {n d₀ : ℕ} (hd₀ : d₀ ≤ n) :
    ∀ᵐ D ∂GaussMat n d₀, (Dᵀ * D).PosDef := by
  simpa using (mp_transpose n d₀).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd₀)

private lemma exists_unit_orthogonal_map {N : ℕ} (u w : EuclideanSpace ℝ (Fin N))
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : Matrix (Fin N) (Fin N) ℝ, Rᵀ * R = 1 ∧ R.toEuclideanLin w = u := by
  by_cases h : u = w
  · subst h; exact ⟨1, by simp, toEuclideanLin_one _⟩
  · let z : EuclideanSpace ℝ (Fin N) := u - w
    have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hsum_z : ∑ k : Fin N, (z k) ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hzw : ⟪z, w⟫_ℝ = -(‖z‖ ^ 2 / 2) := by
      have h1 : ‖z + w‖ ^ 2 = 1 := by simp [z, sub_add_cancel, hu]
      rw [norm_add_sq_real, hw] at h1; linarith
    let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ z i * z j
    have hPt : Pᵀ = P := by ext i j; simp [P, mul_comm]
    have hPP : P * P = (‖z‖ ^ 2) • P := by
      ext i j; simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hsum_z, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    let c : ℝ := 2 / ‖z‖ ^ 2; let R : Matrix (Fin N) (Fin N) ℝ := 1 - c • P; refine ⟨R, ?_, ?_⟩
    · rw [show Rᵀ = R by simp [R, hPt]]; dsimp only [R]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hPP, smul_smul,
        show c * c * ‖z‖ ^ 2 = 2 * c by dsimp [c]; field_simp [hz_ne], two_mul, add_smul]; abel
    · ext i; change (R *ᵥ w.ofLp) i = u i
      have hRw : (R *ᵥ w.ofLp) i = w i - c * (z i * ⟪z, w⟫_ℝ) := by
        simp only [R, P, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hRw, show c * (z i * ⟪z, w⟫_ℝ) = -z i by rw [hzw]; dsimp [c]; field_simp [hz_ne]]
      simp [z]

private lemma posSemidef_spectral_repr {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin k)) :
    A.toEuclideanLin v = ∑ i : Fin k, (hA.isHermitian.eigenvalues i *
      ⟪hA.isHermitian.eigenvectorBasis i, v⟫_ℝ) • hA.isHermitian.eigenvectorBasis i := by
  let b := hA.isHermitian.eigenvectorBasis; conv_lhs => rw [← b.sum_repr' v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, show A.toEuclideanLin (b i) = hA.isHermitian.eigenvalues i • b i by
    ext r; change (A *ᵥ (b i).ofLp) r = _; rw [hA.isHermitian.mulVec_eigenvectorBasis]; rfl,
    smul_smul, mul_comm]

private lemma posSemidef_inner_le_trace_mul_norm_sq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ A.trace * ‖v‖ ^ 2 := by
  let b := hA.isHermitian.eigenvectorBasis
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ =
      ∑ i : Fin k, hA.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [posSemidef_spectral_repr hA v, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, real_inner_comm, sq]; ring
  rw [hinner, hA.isHermitian.trace_eq_sum_eigenvalues, ← b.sum_sq_inner_right v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)) (sq_nonneg _)

private lemma posSemidef_norm_toEuclideanLin_le_trace_mul_norm {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin v‖ ≤ A.trace * ‖v‖ := by
  let b := hA.isHermitian.eigenvectorBasis; let μ := hA.isHermitian.eigenvalues
  have hnorm_Av : ‖A.toEuclideanLin v‖ ^ 2 = ∑ i : Fin k, (μ i * ⟪b i, v⟫_ℝ) ^ 2 := by
    rw [← b.sum_sq_inner_right (A.toEuclideanLin v)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [posSemidef_spectral_repr hA v, inner_sum, Finset.sum_eq_single j]
    · dsimp only [b, μ]; rw [real_inner_smul_right, b.inner_eq_ite]; simp
    · intro i _ hij; dsimp only [b]; rw [real_inner_smul_right, b.inner_eq_zero hij.symm, mul_zero]
    · simp
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (A.trace * ‖v‖) ^ 2 := by
    rw [hnorm_Av, mul_pow, hA.isHermitian.trace_eq_sum_eigenvalues, ← b.sum_sq_inner_right v,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hA.eigenvalues_nonneg i)
      (Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)) 2)
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA.trace_nonneg (norm_nonneg _))).mp hsq

private lemma euclidean_sum_apply {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) : (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mul_transpose_eq_one_of_equiv {m k : ℕ} (e : Fin k ≃ Fin m)
    {A : Matrix (Fin m) (Fin k) ℝ} (hAtA : Aᵀ * A = 1) : A * Aᵀ = 1 := by
  let A' : Matrix (Fin m) (Fin m) ℝ := A.submatrix id e.symm
  have h1 : A'ᵀ * A' = 1 := by
    ext i j; simpa [A', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.symm.injective.eq_iff] using
      congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M (e.symm i) (e.symm j)) hAtA
  ext i j; have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) (mul_eq_one_comm.mp h1)
  simp only [A', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at h
  rw [Matrix.mul_apply, ← e.symm.sum_comp]; simpa [Matrix.transpose_apply] using h

private lemma exists_symm_idem_gaussian_split {d r : ℕ} (hr : r ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (hQtr : Q.trace = (r : ℝ)) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin d) (Fin (d - r)) ℝ),
      U * Uᵀ = Q ∧ V * Vᵀ = 1 - Q ∧
      (∀ m : ℕ, MeasurePreserving (fun X : Matrix (Fin m) (Fin d) ℝ ↦ (X * U, X * V))
        (GaussMat m d) ((GaussMat m r).prod (GaussMat m (d - r)))) := by
  have hQ : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQt
  let b := hQ.eigenvectorBasis; let μ := hQ.eigenvalues
  have hμ01 : ∀ i : Fin d, μ i = 0 ∨ μ i = 1 := fun i ↦ by
    have hm1 := hQ.mulVec_eigenvectorBasis i
    have hmul : (μ i * μ i - μ i) • (b i).ofLp = 0 := by
      have h2 : (Q * Q) *ᵥ (b i).ofLp = (μ i * μ i) • (b i).ofLp := by
        rw [← Matrix.mulVec_mulVec, hm1, Matrix.mulVec_smul, hm1, smul_smul]
      rw [sub_smul, ← h2, hQQ, hm1, sub_self]
    rcases smul_eq_zero.mp hmul with h | h
    · exact (mul_eq_zero.mp (by linarith : μ i * (μ i - 1) = 0)).imp_right fun _ ↦ by linarith
    · exact absurd h fun h0 ↦ by
        have hn := b.norm_eq_one i; have hb0 : b i = 0 := by ext k; exact congr_fun h0 k
        rw [hb0, norm_zero] at hn; exact zero_ne_one hn
  let S : Finset (Fin d) := Finset.univ.filter (fun i ↦ μ i = 1)
  let Sc : Finset (Fin d) := Finset.univ.filter (fun i ↦ μ i ≠ 1)
  have hScard : S.card = r := by
    have h1 : ∑ i ∈ S, μ i = (S.card : ℝ) :=
      (Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2).trans (by simp [S])
    have h0 : ∑ i ∈ Sc, μ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (hμ01 i).resolve_right (Finset.mem_filter.mp hi).2
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ i = 1) μ
    rw [show Finset.univ.filter (fun i ↦ μ i = 1) = S from rfl,
      show Finset.univ.filter (fun i ↦ ¬μ i = 1) = Sc from rfl, h1, h0, add_zero] at hsum
    have htr := hQ.trace_eq_sum_eigenvalues; change Q.trace = ∑ i, μ i at htr
    exact Nat.cast_injective (by linarith : (S.card : ℝ) = r)
  have hSccard : Sc.card = d - r := by
    have hdisj : Disjoint S Sc :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [Finset.filter_union_filter_not_eq (fun i ↦ μ i = 1) _,
      Finset.card_univ, Fintype.card_fin, hScard] at hcard; omega
  let e₁ : Fin r ≃ S := (S.equivFinOfCardEq hScard).symm
  let e₂ : Fin (d - r) ≃ Sc := (Sc.equivFinOfCardEq hSccard).symm
  let eSum : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    { toFun := Sum.elim (fun a ↦ (e₁ a).1) (fun c ↦ (e₂ c).1)
      invFun := fun i ↦ if hi : μ i = 1 then
        Sum.inl (e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        else Sum.inr (e₂.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      left_inv := by
        rintro (a | c)
        · simp [(Finset.mem_filter.mp (e₁ a).2).2]
        · simp [(Finset.mem_filter.mp (e₂ c).2).2]
      right_inv := fun i ↦ by by_cases hi : μ i = 1 <;> simp [hi] }
  let σ : Fin (r + (d - r)) ≃ Fin d := finSumFinEquiv.symm.trans eSum
  let RP : Matrix (Fin d) (Fin (r + (d - r))) ℝ := Matrix.of fun i k ↦ b (σ k) i
  have hRP_orth : RPᵀ * RP = 1 := by
    ext a c
    simp only [RP, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [show ∑ i : Fin d, b (σ a) i * b (σ c) i = ⟪b (σ a), b (σ c)⟫_ℝ from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [star_trivial, mul_comm], b.inner_eq_ite]
    simp [σ.injective.eq_iff]
  have hRPRPt : RP * RPᵀ = 1 := mul_transpose_eq_one_of_equiv (finCongr (by omega)) hRP_orth
  let U : Matrix (Fin d) (Fin r) ℝ := RP.submatrix id (Fin.castAdd (d - r))
  let V : Matrix (Fin d) (Fin (d - r)) ℝ := RP.submatrix id (Fin.natAdd r)
  have hUV_sum : U * Uᵀ + V * Vᵀ = 1 := by
    ext i k; simpa [U, V, RP, Matrix.mul_apply, Fin.sum_univ_add] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i k) hRPRPt
  have hUUt : U * Uᵀ = Q := by
    ext i l; let el : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single l 1
    have hQi : Q i l = (Q.toEuclideanLin el) i := by
      change _ = (Q *ᵥ el.ofLp) i; simp [el, Matrix.mulVec, dotProduct]
    have hspec : Q.toEuclideanLin el = ∑ j : Fin d, (b j l * μ j) • b j := by
      conv_lhs => rw [← b.sum_repr' el, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hel : ⟪b j, el⟫_ℝ = b j l := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; change el.ofLp ⬝ᵥ star (b j).ofLp = _
        simp [el, dotProduct]
      rw [hel, map_smul, show Q.toEuclideanLin (b j) = μ j • b j by
        ext t; change (Q *ᵥ (b j).ofLp) t = _; rw [hQ.mulVec_eigenvectorBasis]; rfl, smul_smul]
    rw [hQi, hspec, euclidean_sum_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ μ j = 1)]
    have hS : ∑ j ∈ S, ((b j l * μ j) • b j) i = (U * Uᵀ) i l := by
      calc ∑ j ∈ S, ((b j l * μ j) • b j) i = ∑ j ∈ S, b j i * b j l :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2, mul_comm]
        _ = ∑ a : Fin r, b (e₁ a).1 i * b (e₁ a).1 l := by
            rw [← Finset.sum_coe_sort S, ← e₁.sum_comp]
        _ = (U * Uᵀ) i l := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.transpose_apply]
            simp [U, RP, σ, eSum]
    have hSc : ∑ j ∈ Sc, ((b j l * μ j) • b j) i = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp [(hμ01 j).resolve_right (Finset.mem_filter.mp hj).2]
    exact ((congrArg₂ (· + ·) hS hSc).trans (add_zero _)).symm
  refine ⟨U, V, hUUt, by rw [← hUUt]; exact eq_sub_of_add_eq' hUV_sum, fun m ↦ ?_⟩
  convert ((mp_transpose r m).prod (mp_transpose (d - r) m)).comp
    ((TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix r (d - r) m).comp
      ((mp_transpose m (r + (d - r))).comp
        (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m) hRP_orth)))
    using 1
  funext X; refine Prod.ext ?_ ?_ <;> ext i k <;> simp [U, V, RP, Matrix.mul_apply]

private lemma trace_mul_transpose_mul_inv_sq_nonneg {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : Sᵀ = S) :
    0 ≤ ((Aᵀ * A) * S⁻¹ ^ 2).trace := by
  have heq : ((Aᵀ * A) * S⁻¹ ^ 2).trace = ((A * S⁻¹)ᵀ * (A * S⁻¹)).trace := by
    rw [sq, ← Matrix.mul_assoc (Aᵀ * A) S⁻¹ S⁻¹, Matrix.trace_mul_comm (Aᵀ * A * S⁻¹) S⁻¹,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS]; simp only [Matrix.mul_assoc]
  rw [heq]; exact TauCeti.Probability.trace_transpose_mul_nonneg (A * S⁻¹)

private lemma rayleigh_inv_add_le {k : ℕ} {C B : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) (hB : B.PosDef) : (C + B).PosDef ∧
      (∀ u : EuclideanSpace ℝ (Fin k),
        ⟪u, (C + B)⁻¹.toEuclideanLin u⟫_ℝ ≤ ⟪u, B⁻¹.toEuclideanLin u⟫_ℝ) ∧
      ((C + B)⁻¹).trace ≤ (B⁻¹).trace := by
  have hA_pos : (C + B).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (hC.isHermitian.add hB.isHermitian) fun x hx ↦ by
      have := hC.dotProduct_mulVec_nonneg x; have := hB.dotProduct_mulVec_pos hx
      rw [Matrix.add_mulVec, dotProduct_add]; linarith
  have hA_unit : IsUnit (C + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hA_pos.isUnit
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hray : ∀ u : EuclideanSpace ℝ (Fin k),
      ⟪u, (C + B)⁻¹.toEuclideanLin u⟫_ℝ ≤ ⟪u, B⁻¹.toEuclideanLin u⟫_ℝ := fun u ↦ by
    let x := (C + B)⁻¹ *ᵥ u.ofLp; let y := B⁻¹ *ᵥ u.ofLp
    have hAx : (C + B) *ᵥ x = u.ofLp := by
      dsimp only [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    have hBy : B *ᵥ y = u.ofLp := by
      dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mulVec]
    have hyBx : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.isHermitian.isSymm.eq, dotProduct_comm]
    have hBnn : 0 ≤ (y - x) ⬝ᵥ (B *ᵥ (y - x)) := by
      simpa [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (y - x)
    have hCnn : 0 ≤ x ⬝ᵥ (C *ᵥ x) := by simpa [star_trivial] using hC.dotProduct_mulVec_nonneg x
    have hid : (y - x) ⬝ᵥ (B *ᵥ (y - x)) + x ⬝ᵥ (C *ᵥ x) = u.ofLp ⬝ᵥ y - u.ofLp ⬝ᵥ x := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hyBx, hBy]
      have hCxBx : x ⬝ᵥ (C *ᵥ x) + x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ u.ofLp := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, hAx]
      rw [dotProduct_comm u.ofLp y, dotProduct_comm u.ofLp x]; linarith
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]; change x ⬝ᵥ u.ofLp ≤ y ⬝ᵥ u.ofLp
    rw [dotProduct_comm _ u.ofLp, dotProduct_comm _ u.ofLp]; linarith
  refine ⟨hA_pos, hray, ?_⟩; rw [Matrix.trace, Matrix.trace]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let ei : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
  have hdiag : ∀ M : Matrix (Fin k) (Fin k) ℝ, ⟪ei, M.toEuclideanLin ei⟫_ℝ = M i i := fun M ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; change (M *ᵥ ei.ofLp) ⬝ᵥ star ei.ofLp = M i i
    simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa only [Matrix.diag_apply, hdiag] using hray ei

/-! ### 2. Augmented underparameterized OLS regime ($n_0 \le n$ and $d_0 + 2 \le n$) -/

private lemma ols_estimator_trace_eq {n₀ d₀ n : ℕ} (X : Matrix (Fin n₀) (Fin d₀) ℝ)
    (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ < n) :
    ((estimatorMatrixSeq2 X W)ᵀ * estimatorMatrixSeq2 X W).trace =
      ((Xᵀ * X) * (Xᵀ * X + Wᵀ * W)⁻¹ ^ 2).trace := by
  let A := Xᵀ * X + Wᵀ * W
  have hAt : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]; simp [A, Matrix.transpose_add, Matrix.transpose_mul]
  rw [estimatorMatrixSeq2_of_gt X W hn₀ hd₀, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
  change (X * A⁻¹ * (A⁻¹ * Xᵀ)).trace = ((Xᵀ * X) * A⁻¹ ^ 2).trace
  rw [Matrix.mul_assoc X A⁻¹ (A⁻¹ * Xᵀ), ← Matrix.mul_assoc A⁻¹ A⁻¹ Xᵀ, ← sq A⁻¹,
    Matrix.trace_mul_comm X (A⁻¹ ^ 2 * Xᵀ), Matrix.mul_assoc (A⁻¹ ^ 2) Xᵀ X,
    Matrix.trace_mul_comm (A⁻¹ ^ 2) (Xᵀ * X)]

/-- Exact extended-nonnegative Sequence II test-error formula (`\ref{eq:thm4.2}`) in the
augmented underparameterized OLS regime $n_0 \le n$ and $d_0 < n$. -/
theorem testErrorENNRealSeq2_eq_ols_of_gt {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ < n) :
    let μ₂ := (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (σ ^ 2) +
        (∫⁻ p, ENNReal.ofReal
          (‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin β₀‖ ^ 2) ∂μ₂) +
        ENNReal.ofReal (σ ^ 2) * (∫⁻ p, ENNReal.ofReal
          (((p.1ᵀ * p.1) * (p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ ^ 2).trace) ∂μ₂) := by
  intro μ₂; rw [testErrorENNRealSeq2_eq_split]
  simp_rw [fun p : DesignPair n₀ d₀ n ↦ ols_estimator_trace_eq p.1 p.2 hn₀ hd₀,
    fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2_of_gt p.1 p.2 hn₀ hd₀]; rfl

/-- Integrability of the OLS variance trace integrand in the augmented underparameterized regime
$n_0 \le n$ and $d_0 + 2 \le n$. -/
theorem integrable_ols_trace_of_ge {n₀ d₀ n : ℕ} (hn₀ : n₀ ≤ n) (hd₀ : d₀ + 2 ≤ n) :
    Integrable
      (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦
        ((p.1ᵀ * p.1) * (p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ ^ 2).trace)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)) := by
  have hmp := measurePreserving_designSeq2 n₀ d₀ n
  have hdom : Integrable (fun p : DesignPair n₀ d₀ n ↦
      (((designSeq2 p.1 p.2)ᵀ * designSeq2 p.1 p.2)⁻¹).trace) (designProdMeasureSeq2 n₀ d₀ n) :=
    integrable_comp_mp (g := fun D : Matrix (Fin n) (Fin d₀) ℝ ↦ ((Dᵀ * D)⁻¹).trace)
      (integrable_and_integral_trace_inv_transpose_mul (m := n) (k := d₀) hd₀).1 hmp
  have hC := measurable_gram (measurable_fst : Measurable fun p : DesignPair n₀ d₀ n ↦ p.1)
  have hAinv := measurable_matrix_inv.comp
    (measurable_matrix_add hC (measurable_gram measurable_snd))
  have hAinv2 : Measurable (fun p : DesignPair n₀ d₀ n ↦ (p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ ^ 2) := by
    simp_rw [sq]; exact measurable_matrix_mul hAinv hAinv
  refine hdom.mono' (measurable_matrix_trace (measurable_matrix_mul hC hAinv2)).aestronglyMeasurable
    ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (ae_posDef_transpose_mul_stdGaussianMatrix (by omega))] with p hD
  rw [transpose_designSeq2_mul_self_of_ge p.1 p.2 hn₀] at hD ⊢; let A := p.1ᵀ * p.1 + p.2ᵀ * p.2
  have hAt : Aᵀ = A := by simp [A, Matrix.transpose_add, Matrix.transpose_mul]
  have hAunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hX_nn := trace_mul_transpose_mul_inv_sq_nonneg p.1 hAt
  have hW_nn := trace_mul_transpose_mul_inv_sq_nonneg p.2 hAt
  have hsum : A⁻¹.trace = ((p.1ᵀ * p.1) * A⁻¹ ^ 2).trace + ((p.2ᵀ * p.2) * A⁻¹ ^ 2).trace := by
    conv_lhs => rw [show A⁻¹ = A * A⁻¹ ^ 2 from by
      rw [sq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAunit, Matrix.one_mul]]
    simp only [A, Matrix.add_mul, Matrix.trace_add]
  rw [Real.norm_of_nonneg hX_nn]; change ((p.1ᵀ * p.1) * A⁻¹ ^ 2).trace ≤ A⁻¹.trace; linarith

private lemma symm_idem_dotProduct_eq_inner {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = ⟪Q.toEuclideanLin u, Q.toEuclideanLin v⟫_ℝ := by
  have h1 : ⟪Q.toEuclideanLin u, Q.toEuclideanLin v⟫_ℝ = ⟪u, Q.toEuclideanLin v⟫_ℝ := by
    conv_lhs => rw [← hQt, ← inner_toEuclideanLin_right, ← toEuclideanLin_mul, hQt, hQQ]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct_comm]; rfl

private lemma orthProjComplCol_props {n k : ℕ} {D₁ : Matrix (Fin n) (Fin k) ℝ}
    (hD₁ : (D₁ᵀ * D₁).PosDef) :
    let P₁ := D₁ * (D₁ᵀ * D₁)⁻¹ * D₁ᵀ; let Q₁ := 1 - P₁
    Q₁ᵀ = Q₁ ∧ Q₁ * Q₁ = Q₁ ∧ Q₁.trace = (n - k : ℕ) ∧ Q₁ * D₁ = 0 ∧ P₁ᵀ = P₁ ∧ P₁ * P₁ = P₁ ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ ^ 2 = ‖P₁.toEuclideanLin v‖ ^ 2 + ‖Q₁.toEuclideanLin v‖ ^ 2) := by
  intro P₁ Q₁
  have hunit : IsUnit (D₁ᵀ * D₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hD₁.isUnit
  have hinv_t : ((D₁ᵀ * D₁)⁻¹)ᵀ = (D₁ᵀ * D₁)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD₁.isHermitian.isSymm.eq]
  have hPt : P₁ᵀ = P₁ := by simp [P₁, Matrix.transpose_mul, hinv_t, Matrix.mul_assoc]
  have hPP : P₁ * P₁ = P₁ := by
    dsimp only [P₁]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D₁ᵀ D₁ _, ← Matrix.mul_assoc (D₁ᵀ * D₁)⁻¹ (D₁ᵀ * D₁) _,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul, ← Matrix.mul_assoc]
  have hQt : Q₁ᵀ = Q₁ := by simp [Q₁, hPt]
  have hQQ : Q₁ * Q₁ = Q₁ := by
    change (1 - P₁) * (1 - P₁) = 1 - P₁
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP]; abel
  have hQD : Q₁ * D₁ = 0 := by
    change (1 - P₁) * D₁ = 0; rw [Matrix.sub_mul, Matrix.one_mul]; dsimp only [P₁]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one, sub_self]
  have hkn : k ≤ n := by_contra fun hlt ↦ by
    have hni : ¬Function.Injective D₁.mulVecLin := fun h ↦ by
      have := LinearMap.finrank_le_finrank_of_injective h; simp at this; omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hni; push Not at hni
    rcases hni with ⟨v, hv, hne⟩; have hp := hD₁.dotProduct_mulVec_pos hne
    rw [← Matrix.mulVec_mulVec, show D₁ *ᵥ v = 0 from hv, Matrix.mulVec_zero, dotProduct_zero] at hp
    simp at hp
  have hQtr : Q₁.trace = ((n - k : ℕ) : ℝ) := by
    dsimp only [Q₁, P₁]; rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm (D₁ * (D₁ᵀ * D₁)⁻¹) D₁ᵀ, ← Matrix.mul_assoc D₁ᵀ D₁,
      Matrix.mul_nonsing_inv _ hunit, Matrix.trace_one, Fintype.card_fin, Nat.cast_sub hkn]
  refine ⟨hQt, hQQ, hQtr, hQD, hPt, hPP, fun v ↦ ?_⟩
  have hsum : P₁.toEuclideanLin v + Q₁.toEuclideanLin v = v := by
    rw [← LinearMap.add_apply, ← map_add, show P₁ + Q₁ = 1 by simp [Q₁], toEuclideanLin_one]
  have horth : ⟪P₁.toEuclideanLin v, Q₁.toEuclideanLin v⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_right, hQt, ← toEuclideanLin_mul, show Q₁ * P₁ = 0 by
      change (1 - P₁) * P₁ = 0; rw [Matrix.sub_mul, Matrix.one_mul, hPP]; abel]
    simp [Matrix.toEuclideanLin]
  conv_lhs => rw [← hsum]
  rw [norm_add_sq_real, horth]; ring

private def joinFirstCol {n k : ℕ} (c_mat : Matrix (Fin n) (Fin 1) ℝ)
    (D₁ : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin (1 + k)) ℝ :=
  Matrix.of fun i j ↦ if h : j.1 = 0 then c_mat i 0
    else D₁ i ⟨j.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h) j.2⟩

private lemma joinFirstCol_zero {n k : ℕ} (c_mat : Matrix (Fin n) (Fin 1) ℝ)
    (D₁ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) : joinFirstCol c_mat D₁ i 0 = c_mat i 0 := by
  simp [joinFirstCol]

private lemma joinFirstCol_natAdd {n k : ℕ} (c_mat : Matrix (Fin n) (Fin 1) ℝ)
    (D₁ : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    joinFirstCol c_mat D₁ i (Fin.natAdd 1 j) = D₁ i j := by
  simp only [joinFirstCol, Matrix.of_apply, show (Fin.natAdd 1 j).1 ≠ 0 by simp, ↓reduceDIte]
  exact congrArg (fun idx ↦ D₁ i idx) (Fin.ext (by simp))

private lemma joinFirstCol_mulVec {n k : ℕ} (c_mat : Matrix (Fin n) (Fin 1) ℝ)
    (D₁ : Matrix (Fin n) (Fin k) ℝ) (v : Fin (1 + k) → ℝ) :
    joinFirstCol c_mat D₁ *ᵥ v =
      v 0 • (fun i ↦ c_mat i 0) + D₁ *ᵥ (fun j ↦ v (Fin.natAdd 1 j)) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_add, Fin.sum_univ_one]; congr 1
  · rw [show Fin.castAdd k (0 : Fin 1) = (0 : Fin (1 + k)) from rfl, joinFirstCol_zero, mul_comm]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [joinFirstCol_natAdd]

private lemma ols_bias_e0_pointwise_bound {n₀ k n : ℕ}
    {c_mat : Matrix (Fin n) (Fin 1) ℝ} {D₁ : Matrix (Fin n) (Fin k) ℝ} (hD₁ : (D₁ᵀ * D₁).PosDef)
    (hs₁_pos : 0 < ‖(1 - D₁ * (D₁ᵀ * D₁)⁻¹ * D₁ᵀ).toEuclideanLin
      (WithLp.toLp 2 fun i ↦ c_mat i 0)‖ ^ 2) :
    let D := joinFirstCol c_mat D₁
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ c_mat i 0
    let y₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i.1 < n₀ then c_mat i 0 else 0
    let P₁ := D₁ * (D₁ᵀ * D₁)⁻¹ * D₁ᵀ; let Q₁ := 1 - P₁
    let s₁ := ‖Q₁.toEuclideanLin c‖ ^ 2; let s₂ := ‖P₁.toEuclideanLin c‖ ^ 2
    let γ := ((Dᵀ * D)⁻¹ * Dᵀ).toEuclideanLin y₀
    let e₀ : EuclideanSpace ℝ (Fin (1 + k)) := EuclideanSpace.single 0 1
    ‖γ - e₀‖ ^ 2 ≤
      (4 + 2 * s₂ * s₁⁻¹) + ((D₁ᵀ * D₁)⁻¹).trace * (4 * s₁ + 6 * s₂ + 2 * s₂ ^ 2 * s₁⁻¹) := by
  intro D c y₀ P₁ Q₁ s₁ s₂ γ e₀
  obtain ⟨hQt, hQQ, _, hQD, _, _, hpyth⟩ := orthProjComplCol_props hD₁
  have hD_pos : (Dᵀ * D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])) fun v hv ↦ ?_
    simp only [star_trivial]; rw [show v ⬝ᵥ ((Dᵀ * D) *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]]
    refine lt_of_le_of_ne (dotProduct_self_star_nonneg _) fun h0 ↦ hv ?_
    have hDv : D *ᵥ v = 0 := dotProduct_self_eq_zero.mp h0.symm
    let v₀ : ℝ := v 0; let v₁ : Fin k → ℝ := fun j ↦ v (Fin.natAdd 1 j)
    have hsplit : D *ᵥ v = v₀ • c.ofLp + D₁ *ᵥ v₁ := joinFirstCol_mulVec c_mat D₁ v
    have hQmul : Q₁ *ᵥ (D *ᵥ v) = v₀ • (Q₁ *ᵥ c.ofLp) := by
      rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQD,
        Matrix.zero_mulVec, add_zero]
    have hv₀ : v₀ = 0 := by
      have hdot := congrArg (fun w : Fin n → ℝ ↦ (Q₁ *ᵥ c.ofLp) ⬝ᵥ w)
        (hQmul.symm.trans (by rw [hDv, Matrix.mulVec_zero]))
      rw [dotProduct_zero, dotProduct_smul, smul_eq_mul,
        show (Q₁ *ᵥ c.ofLp) ⬝ᵥ (Q₁ *ᵥ c.ofLp) = s₁ from by
          dsimp only [s₁]; rw [← real_inner_self_eq_norm_sq,
            EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]; rfl] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hs₁_pos.ne'
    rw [hv₀, zero_smul, zero_add] at hsplit
    have hv₁ : v₁ = 0 := by_contra fun hne ↦ by
      have hp := hD₁.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp
      rw [← Matrix.mulVec_mulVec, hsplit.symm.trans hDv, Matrix.mulVec_zero, dotProduct_zero] at hp
      linarith
    ext j; rcases Nat.eq_zero_or_pos j.1 with hj0 | _
    · rw [show j = 0 from Fin.ext hj0]; exact hv₀
    · rw [show j = Fin.natAdd 1 ⟨j.1 - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact congrFun hv₁ ⟨j.1 - 1, by omega⟩
  have hDunit : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD_pos.isUnit
  have hD₁unit : IsUnit (D₁ᵀ * D₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hD₁.isUnit
  let γ₀ : ℝ := γ 0; let γ₁ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j ↦ γ (Fin.natAdd 1 j)
  have hγ_norm : ‖γ - e₀‖ ^ 2 = (γ₀ - 1) ^ 2 + ‖γ₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Fin.sum_univ_add, Fin.sum_univ_one]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : Fin.natAdd 1 j ≠ (0 : Fin (1 + k)) := fun h ↦ by simpa using congrArg Fin.val h
    simp [e₀, γ₁, hne]
  have hDγ_split : D *ᵥ γ.ofLp = γ₀ • c.ofLp + D₁ *ᵥ γ₁.ofLp := joinFirstCol_mulVec c_mat D₁ γ.ofLp
  have hnorm_eq : Dᵀ *ᵥ (D *ᵥ γ.ofLp - y₀.ofLp) = 0 := by
    have h1 : (Dᵀ * D) *ᵥ γ.ofLp = Dᵀ *ᵥ y₀.ofLp := by
      change (Dᵀ * D) *ᵥ (((Dᵀ * D)⁻¹ * Dᵀ) *ᵥ y₀.ofLp) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (Dᵀ * D), Matrix.mul_nonsing_inv _ hDunit,
        Matrix.one_mul]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, sub_self]
  have hγ₁_eq : γ₁ = ((D₁ᵀ * D₁)⁻¹ * D₁ᵀ).toEuclideanLin (y₀ - γ₀ • c) := by
    have hD₁r : D₁ᵀ *ᵥ (D *ᵥ γ.ofLp - y₀.ofLp) = 0 := by
      ext j; simpa only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        joinFirstCol_natAdd] using congrFun hnorm_eq (Fin.natAdd 1 j)
    rw [show D *ᵥ γ.ofLp - y₀.ofLp = D₁ *ᵥ γ₁.ofLp - (y₀.ofLp - γ₀ • c.ofLp) by
      rw [hDγ_split]; abel, Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec] at hD₁r
    ext j; change γ₁.ofLp j = (((D₁ᵀ * D₁)⁻¹ * D₁ᵀ) *ᵥ (y₀.ofLp - γ₀ • c.ofLp)) j
    have h3 := congrArg (fun w ↦ ((D₁ᵀ * D₁)⁻¹ *ᵥ w) j) hD₁r
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD₁unit, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at h3
  have hres_eq : D *ᵥ γ.ofLp - y₀.ofLp = γ₀ • (Q₁ *ᵥ c.ofLp) - Q₁ *ᵥ y₀.ofLp := by
    have hP₁ : D₁ *ᵥ γ₁.ofLp = P₁ *ᵥ (y₀.ofLp - γ₀ • c.ofLp) := by
      rw [hγ₁_eq]; change D₁ *ᵥ (((D₁ᵀ * D₁)⁻¹ * D₁ᵀ) *ᵥ (y₀.ofLp - γ₀ • c.ofLp)) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [hDγ_split, hP₁, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Q₁, Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub]; abel
  have hγ₀_eq : γ₀ * s₁ = ⟪Q₁.toEuclideanLin c, Q₁.toEuclideanLin y₀⟫_ℝ := by
    have hc_dot : c.ofLp ⬝ᵥ (D *ᵥ γ.ofLp - y₀.ofLp) = 0 := by
      simpa only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        joinFirstCol_zero] using congrFun hnorm_eq 0
    rw [hres_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      symm_idem_dotProduct_eq_inner hQt hQQ c c, real_inner_self_eq_norm_sq,
      symm_idem_dotProduct_eq_inner hQt hQQ c y₀] at hc_dot
    change γ₀ * s₁ - ⟪Q₁.toEuclideanLin c, Q₁.toEuclideanLin y₀⟫_ℝ = 0 at hc_dot; linarith
  have hc_norm_sq : ‖c‖ ^ 2 = s₁ + s₂ := by rw [hpyth c, add_comm]
  have hy₀_norm_le : ‖y₀‖ ^ 2 ≤ s₁ + s₂ := by
    rw [← hc_norm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [y₀, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp [c, sq_nonneg]
  have hQy₀_norm_le : ‖Q₁.toEuclideanLin y₀‖ ^ 2 ≤ s₁ + s₂ :=
    le_trans (by linarith [hpyth y₀, sq_nonneg ‖P₁.toEuclideanLin y₀‖]) hy₀_norm_le
  have hγ₀_sq : γ₀ ^ 2 ≤ 1 + s₂ * s₁⁻¹ := by
    have h1 : (γ₀ * s₁) ^ 2 ≤ (‖Q₁.toEuclideanLin c‖ * ‖Q₁.toEuclideanLin y₀‖) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hγ₀_eq]
      exact abs_real_inner_le_norm _ _
    rw [mul_pow, mul_pow] at h1
    have hsq : γ₀ ^ 2 * s₁ ^ 2 ≤ s₁ * (s₁ + s₂) :=
      h1.trans (mul_le_mul_of_nonneg_left hQy₀_norm_le (by positivity))
    calc γ₀ ^ 2 = (γ₀ ^ 2 * s₁ ^ 2) * (s₁⁻¹) ^ 2 := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hs₁_pos.ne', one_pow, mul_one]
      _ ≤ (s₁ * (s₁ + s₂)) * (s₁⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = 1 + s₂ * s₁⁻¹ := by
          rw [show (s₁ * (s₁ + s₂)) * (s₁⁻¹) ^ 2 = (s₁ * s₁⁻¹) * (s₁ * s₁⁻¹ + s₂ * s₁⁻¹) by ring,
            mul_inv_cancel₀ hs₁_pos.ne', one_mul]
  have hγ₀_sub : (γ₀ - 1) ^ 2 ≤ 4 + 2 * s₂ * s₁⁻¹ := by linarith [sq_nonneg (γ₀ + 1), hγ₀_sq]
  have hγ₁_norm : ‖γ₁‖ ^ 2 ≤ ((D₁ᵀ * D₁)⁻¹).trace * ‖y₀ - γ₀ • c‖ ^ 2 := by
    let M₁ := (D₁ᵀ * D₁)⁻¹ * D₁ᵀ
    have hM₁_tr : (M₁ᵀ * M₁).trace = ((D₁ᵀ * D₁)⁻¹).trace := by
      have hinvt : ((D₁ᵀ * D₁)⁻¹)ᵀ = (D₁ᵀ * D₁)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hD₁.isHermitian.isSymm.eq]
      rw [Matrix.trace_mul_comm M₁ᵀ M₁]; dsimp only [M₁]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinvt, Matrix.mul_assoc ((D₁ᵀ * D₁)⁻¹)
        D₁ᵀ _, ← Matrix.mul_assoc D₁ᵀ D₁ _, Matrix.mul_nonsing_inv _ hD₁unit, Matrix.mul_one]
    rw [hγ₁_eq, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, ← toEuclideanLin_mul,
      real_inner_comm, ← hM₁_tr]
    exact posSemidef_inner_le_trace_mul_norm_sq (gram_posSemidef M₁) _
  have hres_norm : ‖y₀ - γ₀ • c‖ ^ 2 ≤ 4 * s₁ + 6 * s₂ + 2 * s₂ ^ 2 * s₁⁻¹ := by
    have h1 : ‖y₀ - γ₀ • c‖ ^ 2 ≤ 2 * ‖y₀‖ ^ 2 + 2 * ‖γ₀ • c‖ ^ 2 := by
      linarith [norm_add_sq_real y₀ (γ₀ • c), norm_sub_sq_real y₀ (γ₀ • c),
        sq_nonneg ‖y₀ + γ₀ • c‖]
    have h2 : ‖γ₀ • c‖ ^ 2 ≤ (1 + s₂ * s₁⁻¹) * (s₁ + s₂) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc_norm_sq]
      exact mul_le_mul_of_nonneg_right hγ₀_sq (by positivity)
    have h3 : 2 * (s₁ + s₂) + 2 * ((1 + s₂ * s₁⁻¹) * (s₁ + s₂)) =
        4 * s₁ + 6 * s₂ + 2 * s₂ ^ 2 * s₁⁻¹ := by
      rw [add_mul (1 : ℝ) (s₂ * s₁⁻¹) (s₁ + s₂), one_mul, mul_add (s₂ * s₁⁻¹) s₁ s₂,
        mul_assoc s₂ s₁⁻¹ s₁, inv_mul_cancel₀ hs₁_pos.ne', mul_one]; ring
    linarith
  have hT₁_nn := posDef_trace_inv_nonneg hD₁; rw [hγ_norm]
  linarith [hγ₁_norm.trans (mul_le_mul_of_nonneg_left hres_norm hT₁_nn)]

private lemma integrable_row_sq_sq_stdGaussianMatrix (m : ℕ) :
    Integrable (fun G : Matrix (Fin 1) (Fin m) ℝ ↦ ((G * Gᵀ) 0 0) ^ 2) (GaussMat 1 m) := by
  have hent (j : Fin m) : MemLp (fun G : Matrix (Fin 1) (Fin m) ℝ ↦ G 0 j) 4 (GaussMat 1 m) := by
    simpa [TauCeti.Probability.stdGaussianMatrix_def] using
      TauCeti.Probability.memLp_apply_matrixNormalMeasure (0 : Matrix (Fin 1) (Fin m) ℝ) 1 1 0 j 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hmem2 : MemLp (fun G : Matrix (Fin 1) (Fin m) ℝ ↦ (G * Gᵀ) 0 0) 2 (GaussMat 1 m) := by
    rw [show (fun G : Matrix (Fin 1) (Fin m) ℝ ↦ (G * Gᵀ) 0 0) =
        fun G ↦ ∑ j : Fin m, G 0 j * G 0 j by funext G; simp [Matrix.mul_apply]]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hent j).fun_mul (hent j)
  exact hmem2.integrable_sq

private lemma integrable_row_sq_stdGaussianMatrix (m : ℕ) :
    Integrable (fun G : Matrix (Fin 1) (Fin m) ℝ ↦ (G * Gᵀ) 0 0) (GaussMat 1 m) := by
  have hm : Measurable (fun G : Matrix (Fin 1) (Fin m) ℝ ↦ (G * Gᵀ) 0 0) :=
    Matrix.measurable_apply.comp (measurable_gramT measurable_id)
  refine ((integrable_const (1 : ℝ)).add (integrable_row_sq_sq_stdGaussianMatrix m)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with G; rw [Real.norm_of_nonneg (row_gram_nonneg G)]
  change (G * Gᵀ) 0 0 ≤ 1 + ((G * Gᵀ) 0 0) ^ 2; linarith [sq_nonneg ((G * Gᵀ) 0 0 - 1 / 2)]

private def olsBiasSliceG₁ (r n : ℕ)
    (q : Matrix (Fin 1) (Fin r) ℝ × Matrix (Fin 1) (Fin (n - r)) ℝ) : ℝ :=
  4 + 2 * (q.2 * q.2ᵀ) 0 0 * ((q.1 * q.1ᵀ)⁻¹).trace

private def olsBiasSliceG₂ (r n : ℕ)
    (q : Matrix (Fin 1) (Fin r) ℝ × Matrix (Fin 1) (Fin (n - r)) ℝ) : ℝ :=
  4 * (q.1 * q.1ᵀ) 0 0 + 6 * (q.2 * q.2ᵀ) 0 0 +
    2 * ((q.2 * q.2ᵀ) 0 0) ^ 2 * ((q.1 * q.1ᵀ)⁻¹).trace

private lemma ols_bias_e0_slice_lintegral_le {n₀ k n : ℕ} (hk : (1 + k) + 2 ≤ n)
    {D₁ : Matrix (Fin n) (Fin k) ℝ} (hD₁ : (D₁ᵀ * D₁).PosDef) :
    let r : ℕ := n - k; let μz := (GaussMat 1 r).prod (GaussMat 1 (n - r))
    0 ≤ ∫ q, olsBiasSliceG₁ r n q ∂μz ∧ 0 ≤ ∫ q, olsBiasSliceG₂ r n q ∂μz ∧
      ∫⁻ c_mat : Matrix (Fin n) (Fin 1) ℝ, ENNReal.ofReal
          (‖(((joinFirstCol c_mat D₁)ᵀ * joinFirstCol c_mat D₁)⁻¹ *
            (joinFirstCol c_mat D₁)ᵀ).toEuclideanLin
              (WithLp.toLp 2 fun i : Fin n ↦ if i.1 < n₀ then c_mat i 0 else 0) -
            EuclideanSpace.single (0 : Fin (1 + k)) 1‖ ^ 2) ∂GaussMat n 1 ≤
        ENNReal.ofReal ((∫ q, olsBiasSliceG₁ r n q ∂μz) +
          ((D₁ᵀ * D₁)⁻¹).trace * ∫ q, olsBiasSliceG₂ r n q ∂μz) := by
  intro r μz; have hr_ge : 1 + 2 ≤ r := by omega
  obtain ⟨hQt, hQQ, hQtr, _, hPt, hPP, _⟩ := orthProjComplCol_props hD₁
  let P₁ := D₁ * (D₁ᵀ * D₁)⁻¹ * D₁ᵀ; let Q₁ := 1 - P₁
  obtain ⟨U, V, hUUt, hVVt, hmp_split⟩ :=
    exists_symm_idem_gaussian_split (Nat.sub_le _ _) hQt hQQ hQtr
  have hVVt' : V * Vᵀ = D₁ * (D₁ᵀ * D₁)⁻¹ * D₁ᵀ := by rw [hVVt, sub_sub_cancel]
  have hmp_c : MeasurePreserving
      (fun c_mat : Matrix (Fin n) (Fin 1) ℝ ↦ (c_matᵀ * U, c_matᵀ * V)) (GaussMat n 1) μz :=
    (hmp_split 1).comp (mp_transpose n 1)
  have hinv₁ := (integrable_and_integral_trace_inv_mul_transpose hr_ge).1
  have hu₁ := integrable_row_sq_stdGaussianMatrix r
  have hu₂ := integrable_row_sq_stdGaussianMatrix (n - r)
  have hu₂_sq := integrable_row_sq_sq_stdGaussianMatrix (n - r)
  have hg₁_int : Integrable (olsBiasSliceG₁ r n) μz := (integrable_const 4).add
    (((hinv₁.mul_prod hu₂).const_mul 2).congr (ae_of_all _ fun q ↦ by ring))
  have hg₂_int : Integrable (olsBiasSliceG₂ r n) μz :=
    ((hu₁.const_mul 4).comp_fst _).add ((hu₂.const_mul 6).comp_snd _) |>.add
      (((hinv₁.mul_prod hu₂_sq).const_mul 2).congr (ae_of_all _ fun q ↦ by ring))
  have hT₁_nn := posDef_trace_inv_nonneg hD₁
  let Ωz := Matrix (Fin 1) (Fin r) ℝ × Matrix (Fin 1) (Fin (n - r)) ℝ
  have hae1 : ∀ᵐ q : Ωz ∂μz, (q.1 * q.1ᵀ).PosDef := Measure.quasiMeasurePreserving_fst.ae
    (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := 1) (n := r) (by omega))
  have hg₁_nn : ∀ᵐ q ∂μz, 0 ≤ olsBiasSliceG₁ r n q := hae1.mono fun q hq1 ↦ by
    have := posDef_trace_inv_nonneg hq1; have := row_gram_nonneg q.2
    dsimp only [olsBiasSliceG₁]; positivity
  have hg₂_nn : ∀ᵐ q ∂μz, 0 ≤ olsBiasSliceG₂ r n q := hae1.mono fun q hq1 ↦ by
    have := posDef_trace_inv_nonneg hq1; have := row_gram_nonneg q.1
    have := row_gram_nonneg q.2; dsimp only [olsBiasSliceG₂]; positivity
  refine ⟨integral_nonneg_of_ae hg₁_nn, integral_nonneg_of_ae hg₂_nn, ?_⟩
  have hg_int := hg₁_int.add (hg₂_int.const_mul (((D₁ᵀ * D₁)⁻¹).trace))
  have hg_nn : ∀ᵐ q ∂μz, 0 ≤ olsBiasSliceG₁ r n q + ((D₁ᵀ * D₁)⁻¹).trace * olsBiasSliceG₂ r n q :=
    by filter_upwards [hg₁_nn, hg₂_nn] with q h1 h2; positivity
  have hm_g : Measurable (fun q ↦
      olsBiasSliceG₁ r n q + ((D₁ᵀ * D₁)⁻¹).trace * olsBiasSliceG₂ r n q) := by
    have hm_u1 : Measurable (fun q : Ωz ↦ (q.1 * q.1ᵀ) 0 0) :=
      Matrix.measurable_apply.comp (measurable_gramT measurable_fst)
    have hm_w1 : Measurable (fun q : Ωz ↦ ((q.1 * q.1ᵀ)⁻¹).trace) :=
      measurable_trace_inv_gramT.comp measurable_fst
    have hm_u2 : Measurable (fun q : Ωz ↦ (q.2 * q.2ᵀ) 0 0) :=
      Matrix.measurable_apply.comp (measurable_gramT measurable_snd)
    exact (measurable_const.add ((measurable_const.mul hm_u2).mul hm_w1)).add
      (measurable_const.mul (((measurable_const.mul hm_u1).add (measurable_const.mul hm_u2)).add
        ((measurable_const.mul (hm_u2.pow_const 2)).mul hm_w1)))
  have hae_pos_c : ∀ᵐ c_mat : Matrix (Fin n) (Fin 1) ℝ ∂GaussMat n 1,
      ((c_matᵀ * U) * (c_matᵀ * U)ᵀ).PosDef := hmp_c.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := 1) (n := r) (by omega)))
  have hdot_quad : ∀ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (c_mat : Matrix (Fin n) (Fin 1) ℝ),
      (WithLp.toLp 2 fun i ↦ c_mat i 0 : EuclideanSpace ℝ (Fin n)).ofLp ⬝ᵥ
          ((A * Aᵀ) *ᵥ (WithLp.toLp 2 fun i ↦ c_mat i 0)) =
        ((c_matᵀ * A) * (c_matᵀ * A)ᵀ) 0 0 := fun m A c_mat ↦ by
    change (fun i ↦ c_mat i 0) ⬝ᵥ ((A * Aᵀ) *ᵥ fun i ↦ c_mat i 0) = _
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
    simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  calc ∫⁻ c_mat : Matrix (Fin n) (Fin 1) ℝ, _ ∂GaussMat n 1
      ≤ ∫⁻ c_mat : Matrix (Fin n) (Fin 1) ℝ, ENNReal.ofReal (olsBiasSliceG₁ r n
          (c_matᵀ * U, c_matᵀ * V) + ((D₁ᵀ * D₁)⁻¹).trace *
            olsBiasSliceG₂ r n (c_matᵀ * U, c_matᵀ * V)) ∂GaussMat n 1 := by
        refine lintegral_mono_ae ?_; filter_upwards [hae_pos_c] with c_mat hz₁
        let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ c_mat i 0
        have hs₁_eq : ‖Q₁.toEuclideanLin c‖ ^ 2 = ((c_matᵀ * U) * (c_matᵀ * U)ᵀ) 0 0 := by
          dsimp only [Q₁, P₁]; rw [← real_inner_self_eq_norm_sq,
            ← symm_idem_dotProduct_eq_inner hQt hQQ c c, ← hUUt]; exact hdot_quad r U c_mat
        have hs₂_eq : ‖P₁.toEuclideanLin c‖ ^ 2 = ((c_matᵀ * V) * (c_matᵀ * V)ᵀ) 0 0 := by
          dsimp only [P₁]; rw [← real_inner_self_eq_norm_sq,
            ← symm_idem_dotProduct_eq_inner hPt hPP c c, ← hVVt']; exact hdot_quad (n - r) V c_mat
        have hs₁_pos : 0 < ‖Q₁.toEuclideanLin c‖ ^ 2 := by
          rw [hs₁_eq]; have hne : (1 : Fin 1 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hz₁.dotProduct_mulVec_pos hne
        have htr₁_inv : (((c_matᵀ * U) * (c_matᵀ * U)ᵀ)⁻¹).trace =
            (‖Q₁.toEuclideanLin c‖ ^ 2)⁻¹ := by
          rw [hs₁_eq, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.inv_def]; simp
        have hpt := ols_bias_e0_pointwise_bound (n₀ := n₀) hD₁ hs₁_pos
        dsimp only [olsBiasSliceG₁, olsBiasSliceG₂]; rw [← hs₁_eq, ← hs₂_eq, htr₁_inv]
        dsimp only [Q₁, P₁, c] at *; exact ENNReal.ofReal_le_ofReal hpt
    _ = ∫⁻ q, ENNReal.ofReal (olsBiasSliceG₁ r n q +
          ((D₁ᵀ * D₁)⁻¹).trace * olsBiasSliceG₂ r n q) ∂μz := by
        rw [← hmp_c.map_eq, lintegral_map hm_g.ennreal_ofReal hmp_c.measurable]
    _ = ENNReal.ofReal (∫ q, (olsBiasSliceG₁ r n q +
          ((D₁ᵀ * D₁)⁻¹).trace * olsBiasSliceG₂ r n q) ∂μz) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm
    _ = ENNReal.ofReal ((∫ q, olsBiasSliceG₁ r n q ∂μz) +
          ((D₁ᵀ * D₁)⁻¹).trace * ∫ q, olsBiasSliceG₂ r n q ∂μz) := by
        rw [integral_add hg₁_int (hg₂_int.const_mul _), integral_const_mul]

private lemma integrable_ols_bias_e0 (n₀ k n : ℕ) (hn₀ : n₀ ≤ n) (hk : (1 + k) + 2 ≤ n) :
    Integrable (fun p : DesignPair n₀ (1 + k) n ↦
        ‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin
          (EuclideanSpace.single (0 : Fin (1 + k)) 1)‖ ^ 2)
      (designProdMeasureSeq2 n₀ (1 + k) n) := by
  let e₀ : EuclideanSpace ℝ (Fin (1 + k)) := EuclideanSpace.single 0 1
  let y₀ : Matrix (Fin n) (Fin (1 + k)) ℝ → EuclideanSpace ℝ (Fin n) :=
    fun D ↦ WithLp.toLp 2 fun i ↦ if i.1 < n₀ then D i 0 else 0
  let fD : Matrix (Fin n) (Fin (1 + k)) ℝ → ℝ :=
    fun D ↦ ‖((Dᵀ * D)⁻¹ * Dᵀ).toEuclideanLin (y₀ D) - e₀‖ ^ 2
  have hpair_eq : ∀ p : DesignPair n₀ (1 + k) n,
      ‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin
          (EuclideanSpace.single (0 : Fin (1 + k)) 1)‖ ^ 2 =
        fD (designSeq2 p.1 p.2) := fun p ↦ by
    let D := designSeq2 p.1 p.2; have hDtD := (transpose_designSeq2_mul_self_of_ge p.1 p.2 hn₀).symm
    have hXty : (p.1ᵀ * p.1).toEuclideanLin e₀ = Dᵀ.toEuclideanLin (y₀ D) := by
      ext j; change ((p.1ᵀ * p.1) *ᵥ e₀.ofLp) j = (Dᵀ *ᵥ (y₀ D).ofLp) j
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, e₀, y₀]
      have hL : ∑ x : Fin (1 + k), (∑ i : Fin n₀, p.1 i j * p.1 i x) *
          (EuclideanSpace.single (0 : Fin (1 + k)) (1 : ℝ)).ofLp x =
          ∑ i : Fin n₀, p.1 i j * p.1 i 0 :=
        (Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [hb]) (by simp)).trans (by simp)
      have hR : ∑ i : Fin n, D i j * (if i.1 < n₀ then D i 0 else 0) =
          ∑ i : Fin n₀, p.1 i j * p.1 i 0 := by
        rw [← (finCongr (by omega : n₀ + (n - n₀) = n)).sum_comp, Fin.sum_univ_add]
        refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          (Finset.sum_eq_zero fun i _ ↦ ?_)).trans (add_zero _)
        · simp [D, designSeq2_apply]
        · simp
      rw [hL, hR]
    dsimp only [fD]; rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one, Matrix.mul_assoc,
      toEuclideanLin_mul, hDtD, hXty, ← toEuclideanLin_mul]
  refine (integrable_comp_mp (g := fD) ?_ (measurePreserving_designSeq2 n₀ (1 + k) n)).congr
    (ae_of_all _ fun p ↦ (hpair_eq p).symm)
  let e_cols : Matrix (Fin n) (Fin (1 + k)) ℝ ≃ᵐ
      Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin k) ℝ :=
    { toFun := fun D ↦ (D.submatrix id (Fin.castAdd k), D.submatrix id (Fin.natAdd 1))
      invFun := fun q ↦ joinFirstCol q.1 q.2
      left_inv := fun D ↦ by
        ext i j; dsimp only; by_cases hj : j.1 = 0
        · rw [show j = 0 from Fin.ext hj, joinFirstCol_zero]; rfl
        · rw [show j = Fin.natAdd 1 ⟨j.1 - 1, by omega⟩ from Fin.ext (by dsimp; omega),
            joinFirstCol_natAdd]; rfl
      right_inv := fun ⟨c_mat, D₁⟩ ↦ Prod.ext
        (by ext i a; rw [Fin.eq_zero a]; exact joinFirstCol_zero c_mat D₁ i)
        (by ext i b; exact joinFirstCol_natAdd c_mat D₁ i b)
      measurable_toFun := (Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply).prodMk
        (Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply)
      measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦ by
        change Measurable fun q : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin k) ℝ ↦
          joinFirstCol q.1 q.2 i j
        by_cases hj : j.1 = 0
        · have hfun : (fun q : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin k) ℝ ↦
              joinFirstCol q.1 q.2 i j) = fun q ↦ q.1 i 0 := funext fun q ↦ by
            rw [show j = 0 from Fin.ext hj, joinFirstCol_zero]
          rw [hfun]; exact Matrix.measurable_apply.comp measurable_fst
        · have hfun : (fun q : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin k) ℝ ↦
              joinFirstCol q.1 q.2 i j) = fun q ↦
                q.2 i ⟨j.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hj) j.2⟩ :=
            funext fun q ↦ by
              dsimp only [joinFirstCol, Matrix.of_apply]; simp only [hj, ↓reduceDIte]
          rw [hfun]; exact Matrix.measurable_apply.comp measurable_snd }
  have hmp_split : MeasurePreserving e_cols (GaussMat n (1 + k))
      ((GaussMat n 1).prod (GaussMat n k)) := by
    convert ((mp_transpose 1 n).prod (mp_transpose k n)).comp
      ((TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 k n).comp
        (mp_transpose n (1 + k))) using 1; funext D; rfl
  have hmp_join := hmp_split.symm e_cols
  have hm_y₀ : Measurable y₀ := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.1 < n₀ <;> simp only [hi, ↓reduceIte]
    · exact Matrix.measurable_apply
    · exact measurable_const)
  have hm_fD : Measurable fD := by
    have hm_id :
        Measurable (id : Matrix (Fin n) (Fin (1 + k)) ℝ → Matrix (Fin n) (Fin (1 + k)) ℝ) :=
      measurable_id
    have hm_mat := measurable_matrix_mul
      (measurable_matrix_inv.comp (measurable_gram hm_id))
      (measurable_matrix_transpose hm_id)
    exact (continuous_norm.measurable.comp
      ((measurable_toEuclideanLin_apply hm_mat hm_y₀).sub measurable_const)).pow_const 2
  let r : ℕ := n - k; let μz := (GaussMat 1 r).prod (GaussMat 1 (n - r))
  let C₁ : ℝ := ∫ q, olsBiasSliceG₁ r n q ∂μz; let C₂ : ℝ := ∫ q, olsBiasSliceG₂ r n q ∂μz
  have hT₁_int : Integrable (fun D₁ : Matrix (Fin n) (Fin k) ℝ ↦ ((D₁ᵀ * D₁)⁻¹).trace)
      (GaussMat n k) := by
    by_cases hk0 : k = 0
    · subst hk0; simp [Matrix.trace]
    · exact (integrable_and_integral_trace_inv_transpose_mul (m := n) (k := k) (by omega)).1
  have houter_int : Integrable (fun D₁ : Matrix (Fin n) (Fin k) ℝ ↦ C₁ + ((D₁ᵀ * D₁)⁻¹).trace * C₂)
      (GaussMat n k) := (integrable_const C₁).add (hT₁_int.mul_const C₂)
  have hae_D₁ : ∀ᵐ D₁ : Matrix (Fin n) (Fin k) ℝ ∂GaussMat n k, (D₁ᵀ * D₁).PosDef :=
    ae_posDef_transpose_mul_stdGaussianMatrix (by omega)
  have hlin_lt : ∫⁻ D : Matrix (Fin n) (Fin (1 + k)) ℝ, ENNReal.ofReal (fD D) ∂GaussMat n (1 + k) <
      ⊤ := by
    rw [← hmp_join.map_eq, lintegral_map hm_fD.ennreal_ofReal hmp_join.measurable,
      lintegral_prod_symm (fun q : Matrix (Fin n) (Fin 1) ℝ × Matrix (Fin n) (Fin k) ℝ ↦
        ENNReal.ofReal (fD (e_cols.symm q)))
        (hm_fD.comp e_cols.symm.measurable).ennreal_ofReal.aemeasurable]
    have hslice : ∀ᵐ D₁ ∂GaussMat n k,
        ∫⁻ c_mat, ENNReal.ofReal (fD (e_cols.symm (c_mat, D₁))) ∂GaussMat n 1 ≤
          ENNReal.ofReal (C₁ + ((D₁ᵀ * D₁)⁻¹).trace * C₂) := by
      filter_upwards [hae_D₁] with D₁ hD₁
      have hs := (ols_bias_e0_slice_lintegral_le (n₀ := n₀) hk hD₁).2.2
      dsimp only [fD, e_cols, y₀] at hs ⊢; exact hs
    have hnn_outer : ∀ᵐ D₁ ∂GaussMat n k, 0 ≤ C₁ + ((D₁ᵀ * D₁)⁻¹).trace * C₂ := by
      filter_upwards [hae_D₁] with D₁ hD₁
      have := posDef_trace_inv_nonneg hD₁
      obtain ⟨hC₁, hC₂, _⟩ := ols_bias_e0_slice_lintegral_le (n₀ := n₀) hk hD₁; positivity
    calc ∫⁻ D₁, ∫⁻ c_mat, ENNReal.ofReal (fD (e_cols.symm (c_mat, D₁))) ∂GaussMat n 1 ∂GaussMat n k
        ≤ ∫⁻ D₁, ENNReal.ofReal (C₁ + ((D₁ᵀ * D₁)⁻¹).trace * C₂) ∂GaussMat n k :=
          lintegral_mono_ae hslice
      _ = ENNReal.ofReal (∫ D₁, (C₁ + ((D₁ᵀ * D₁)⁻¹).trace * C₂) ∂GaussMat n k) :=
          (ofReal_integral_eq_lintegral_ofReal houter_int hnn_outer).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hm_fD.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]; exact hlin_lt⟩

/-- Integrability of the OLS bias integrand in the augmented underparameterized regime
$n_0 \le n$ and $d_0 + 2 \le n$. -/
theorem integrable_ols_bias_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (hn₀ : n₀ ≤ n) (hd₀ : d₀ + 2 ≤ n) :
    Integrable
      (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦
        ‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin β₀‖ ^ 2)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)) := by
  by_cases hβ₀ : β₀ = 0
  · subst hβ₀; simp [Matrix.toEuclideanLin]
  · have hnorm_pos : 0 < ‖β₀‖ := norm_pos_iff.mpr hβ₀
    have hd₀_pos : 1 ≤ d₀ :=
      Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hβ₀ (Subsingleton.elim _ _)
    let k : ℕ := d₀ - 1; have hd₀_eq : d₀ = 1 + k := by omega
    let u₀ : EuclideanSpace ℝ (Fin d₀) := ‖β₀‖⁻¹ • β₀
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    let e₀' : EuclideanSpace ℝ (Fin d₀) := EuclideanSpace.single ⟨0, hd₀_pos⟩ 1
    obtain ⟨R, hRtR, hRe₀⟩ := exists_unit_orthogonal_map u₀ e₀' hu₀ (by simp [e₀'])
    let E : Matrix (Fin d₀) (Fin (1 + k)) ℝ := R.submatrix id (finCongr hd₀_eq.symm)
    have hEtE : Eᵀ * E = 1 := by
      ext a b; simpa [E, Matrix.mul_apply, Matrix.one_apply,
        (finCongr hd₀_eq.symm).injective.eq_iff] using congrArg
        (fun M : Matrix (Fin d₀) (Fin d₀) ℝ ↦ M (finCongr hd₀_eq.symm a) (finCongr hd₀_eq.symm b))
        hRtR
    have hEEt : E * Eᵀ = 1 := mul_transpose_eq_one_of_equiv (finCongr hd₀_eq.symm) hEtE
    let e₀ : EuclideanSpace ℝ (Fin (1 + k)) := EuclideanSpace.single 0 1
    have hEe₀ : E.toEuclideanLin e₀ = u₀ := by
      rw [← hRe₀]; ext i; change (E *ᵥ e₀.ofLp) i = (R *ᵥ e₀'.ofLp) i
      simp only [Matrix.mulVec, dotProduct, e₀, e₀', E]
      rw [Finset.sum_eq_single (0 : Fin (1 + k)) (fun _ _ hb ↦ by simp [hb]) (by simp),
        Finset.sum_eq_single ⟨0, hd₀_pos⟩ (fun _ _ hb ↦ by simp [hb]) (by simp)]
      congr 1
    let φ : DesignPair n₀ d₀ n → DesignPair n₀ (1 + k) n := fun p ↦ (p.1 * E, p.2 * E)
    have hmp_φ : MeasurePreserving φ (designProdMeasureSeq2 n₀ d₀ n)
        (designProdMeasureSeq2 n₀ (1 + k) n) :=
      (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n₀) hEtE).prod
        (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n - n₀) hEtE)
    have hpull := (integrable_comp_mp (integrable_ols_bias_e0 n₀ k n hn₀ (by omega))
      hmp_φ).const_mul (‖β₀‖ ^ 2)
    have hae_pos : ∀ᵐ p : DesignPair n₀ d₀ n ∂designProdMeasureSeq2 n₀ d₀ n,
        (p.1ᵀ * p.1 + p.2ᵀ * p.2).PosDef := by
      filter_upwards [(measurePreserving_designSeq2 n₀ d₀ n).quasiMeasurePreserving.ae
        (ae_posDef_transpose_mul_stdGaussianMatrix (by omega : d₀ ≤ n))] with p hD
      rwa [← transpose_designSeq2_mul_self_of_ge p.1 p.2 hn₀]
    refine hpull.congr ?_; filter_upwards [hae_pos] with p hA
    let A := p.1ᵀ * p.1 + p.2ᵀ * p.2
    have hA_conj : (p.1 * E)ᵀ * (p.1 * E) + (p.2 * E)ᵀ * (p.2 * E) = Eᵀ * A * E := by
      simp [A, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hA_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
    have hinv_conj : (Eᵀ * A * E)⁻¹ = Eᵀ * A⁻¹ * E := Matrix.inv_eq_right_inv <| by
      calc (Eᵀ * A * E) * (Eᵀ * A⁻¹ * E) = Eᵀ * (A * ((E * Eᵀ) * A⁻¹)) * E := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hEEt, Matrix.one_mul, Matrix.mul_nonsing_inv _ hA_unit, Matrix.mul_one, hEtE]
    have hmat_eq : ((p.1 * E)ᵀ * (p.1 * E) + (p.2 * E)ᵀ * (p.2 * E))⁻¹ * (p.1 * E)ᵀ * (p.1 * E) -
        1 = Eᵀ * (A⁻¹ * p.1ᵀ * p.1 - 1) * E := by
      rw [hA_conj, hinv_conj]
      calc (Eᵀ * A⁻¹ * E) * (p.1 * E)ᵀ * (p.1 * E) - 1
          = Eᵀ * (A⁻¹ * (E * Eᵀ) * p.1ᵀ * p.1) * E - Eᵀ * (1 : Matrix (Fin d₀) (Fin d₀) ℝ) * E :=
            by simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.one_mul, hEtE]
        _ = Eᵀ * (A⁻¹ * p.1ᵀ * p.1 - 1) * E := by
            rw [hEEt, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
    have hiso : ∀ w : EuclideanSpace ℝ (Fin d₀), ‖Eᵀ.toEuclideanLin w‖ = ‖w‖ := fun w ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, Matrix.transpose_transpose,
          ← toEuclideanLin_mul, hEEt, toEuclideanLin_one, real_inner_self_eq_norm_sq]
    have hvec_eq : ‖(((p.1 * E)ᵀ * (p.1 * E) + (p.2 * E)ᵀ * (p.2 * E))⁻¹ *
          (p.1 * E)ᵀ * (p.1 * E) - 1).toEuclideanLin e₀‖ =
        ‖(A⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin u₀‖ := by
      rw [hmat_eq, toEuclideanLin_mul, toEuclideanLin_mul, hiso, hEe₀]
    dsimp only [φ]; rw [hvec_eq, show u₀ = ‖β₀‖⁻¹ • β₀ from rfl, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'),
      one_mul]

private lemma ols_pair {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ + 2 ≤ n) :
    Integrable
        (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq2 n₀ d₀ n σ) ∧
      testErrorSeq2 n₀ d₀ n β₀ σ = σ ^ 2 +
          (∫ p, ‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin β₀‖ ^ 2
            ∂designProdMeasureSeq2 n₀ d₀ n) +
          σ ^ 2 * (∫ p, ((p.1ᵀ * p.1) * (p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ ^ 2).trace
            ∂designProdMeasureSeq2 n₀ d₀ n) := by
  have hbias := integrable_ols_bias_of_ge β₀ hn₀ hd₀
  have htr := integrable_ols_trace_of_ge (n₀ := n₀) (d₀ := d₀) (n := n) hn₀ hd₀
  have heq : (fun p : DesignPair n₀ d₀ n ↦ σ ^ 2 +
      ‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin β₀‖ ^ 2 +
      σ ^ 2 * ((p.1ᵀ * p.1) * (p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ ^ 2).trace) =
      partlyCondSeq2 β₀ σ := funext fun p ↦ by
    dsimp only [partlyCondSeq2]
    rw [ols_estimator_trace_eq p.1 p.2 hn₀ (by omega), estimatorMatrixSeq2_of_gt p.1 p.2 hn₀
      (by omega)]
  have hpartly : Integrable (partlyCondSeq2 (n₀ := n₀) (d₀ := d₀) (n := n) β₀ σ)
      (designProdMeasureSeq2 n₀ d₀ n) := by
    rw [← heq]; exact integrable_fun_add (integrable_fun_add (integrable_const _) hbias)
      (htr.const_mul _)
  have hmain := testErrorSeq2_eq_of_integrable_partlyCond hpartly; refine ⟨hmain.1, ?_⟩
  rw [hmain.2, ← heq, integral_fun_add (integrable_fun_add (integrable_const _) hbias)
      (htr.const_mul _),
    integral_fun_add (integrable_const _) hbias, integral_const, integral_const_mul]; simp

/-- Integrability of the conditional test error on `trainMeasureSeq2 n₀ d₀ n σ` in the augmented
underparameterized OLS regime $n_0 \le n$ and $d_0 + 2 \le n$. -/
theorem integrable_condTestErrorSeq2_of_ge_n0_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ + 2 ≤ n) :
    Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ) := (ols_pair β₀ σ hn₀ hd₀).1

/-- Exact real-valued Sequence II test-error formula (`\ref{eq:thm4.2}`) in the augmented
underparameterized OLS regime $n_0 \le n$ and $d_0 + 2 \le n$. -/
theorem testErrorSeq2_eq_ols_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ + 2 ≤ n) :
    let μ₂ := (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)
    testErrorSeq2 n₀ d₀ n β₀ σ = σ ^ 2 +
        (∫ p, ‖((p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ * p.1ᵀ * p.1 - 1).toEuclideanLin β₀‖ ^ 2 ∂μ₂) +
        σ ^ 2 * (∫ p, ((p.1ᵀ * p.1) * (p.1ᵀ * p.1 + p.2ᵀ * p.2)⁻¹ ^ 2).trace ∂μ₂) :=
  (ols_pair β₀ σ hn₀ hd₀).2

/-- Extended-nonnegative Sequence II test error agrees with `ENNReal.ofReal (testErrorSeq2 ...)` in
the augmented underparameterized OLS regime $n_0 \le n$ and $d_0 + 2 \le n$. -/
theorem testErrorENNRealSeq2_of_ge_n0_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : d₀ + 2 ≤ n) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (testErrorSeq2 n₀ d₀ n β₀ σ) := by
  rw [testErrorENNRealSeq2_def, testErrorSeq2_def]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_condTestErrorSeq2_of_ge_n0_of_ge β₀ σ hn₀ hd₀)
    (ae_of_all _ fun _ ↦ condTestErrorSeq2_nonneg β₀ σ _)).symm

end Papers.arxiv_2408_07914

end
