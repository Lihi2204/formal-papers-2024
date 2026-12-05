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

public import Papers.arxiv_2408_07914.GaussianModel

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Test Error under Sequence II: Augmented Overparameterized Schur-Complement Regime

This module formalizes in Lean under standard Lean axioms the augmented overparameterized
($n_0 \le n \le d_0$, integrable for $n + 2 \le d_0$) Schur-complement test-error formula under
Sequence II (adding zero-response Gaussian noise observations) from Section 3.2
of Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear regression models*
(`arXiv:2408.07914v1`, `JASA-v3.tex`, lines 538–543):

* `testErrorENNRealSeq2_eq_schur_of_ge_n0`: exact extended-nonnegative test-error identity for
  $n_0 \le n \le d_0$.
* `integrable_schur_trace_of_ge_n0`, `integrable_schur_bias_of_ge_n0`,
  `integrable_condTestErrorSeq2_of_ge_n0_of_le`: Bochner integrability for $n_0 \le n$ and
  $n + 2 \le d_0$.
* `testErrorSeq2_eq_schur_of_ge_n0`, `testErrorENNRealSeq2_of_ge_n0_of_le`: exact real-valued and
  extended-nonnegative identities for $n_0 \le n$ and $n + 2 \le d_0$.

## Main declarations

* `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_eq_schur_of_ge_n0`,
  `Papers.«arxiv-2408.07914».integrable_schur_trace_of_ge_n0`,
  `Papers.«arxiv-2408.07914».integrable_schur_bias_of_ge_n0`,
  `Papers.«arxiv-2408.07914».integrable_condTestErrorSeq2_of_ge_n0_of_le`,
  `Papers.«arxiv-2408.07914».testErrorSeq2_eq_schur_of_ge_n0`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_of_ge_n0_of_le`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.2
  (`\label{thrm_seq2}`, lines 538–543).

## Formalization notes

None in this module (under $n_0 \le n < d_0$, integrability requires $n + 2 \le d_0$ since at
$n \in \{d_0 - 1, d_0\}$ the inverse-Wishart trace expectation is infinite).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Measurability, noise reduction, spectral trace bounds, and Gaussian splitting -/

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
private abbrev GaussMat (m r : ℕ) := TauCeti.Probability.stdGaussianMatrix m r
private abbrev DesignPair (n₀ d₀ n : ℕ) :=
  Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ

private abbrev designProdMeasureSeq2 (n₀ d₀ n : ℕ) : Measure (DesignPair n₀ d₀ n) :=
  (GaussMat n₀ d₀).prod (GaussMat (n - n₀) d₀)

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integral_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hg : Integrable g ν) (hmp : MeasurePreserving f μ ν) :
    Integrable (fun x ↦ g (f x)) μ := by
  have hg' : Integrable g (μ.map f) := by rwa [hmp.map_eq]
  exact (integrable_map_measure hg'.aestronglyMeasurable hmp.measurable.aemeasurable).mp hg'

private lemma measurable_matrix_inv {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹ i j) = fun M ↦ M.det⁻¹ * M.adjugate i j by
    funext M; simp [Matrix.inv_def]]
  exact (continuous_id.matrix_det.measurable).inv.mul
    ((Matrix.measurable_apply (i := i) (j := j)).comp continuous_id.matrix_adjugate.measurable)

private lemma measurable_matrix_add {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A B : α → Matrix (Fin m) (Fin r) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x + B x) :=
  Matrix.measurable_iff.mpr fun i j ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp hA).add
    ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A B : α → Matrix (Fin m) (Fin r) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x - B x) :=
  Matrix.measurable_iff.mpr fun i j ↦ ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
    ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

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

private lemma measurable_toEuclideanLin_apply {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A : α → Matrix (Fin m) (Fin r) ℝ} {v : α → EuclideanSpace ℝ (Fin r)}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x ↦ (A x).toEuclideanLin (v x)) := by
  rw [show (fun x ↦ (A x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ ∑ j : Fin r, A x i j * (v x).ofLp j by
    funext x; ext i; change ((A x) *ᵥ (v x).ofLp) i = _; simp [Matrix.mulVec, dotProduct]]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hv))

private lemma measurable_designSeq2 {n₀ d₀ n : ℕ} :
    Measurable (fun p : DesignPair n₀ d₀ n ↦ designSeq2 p.1 p.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  by_cases hi : i.1 < n₀
  · rw [show (fun p : DesignPair n₀ d₀ n ↦ designSeq2 p.1 p.2 i j) = fun p ↦ p.1 ⟨i.1, hi⟩ j by
      funext p; simp [hi]]
    exact (Matrix.measurable_apply (i := (⟨i.1, hi⟩ : Fin n₀)) (j := j)).comp measurable_fst
  · rw [show (fun p : DesignPair n₀ d₀ n ↦ designSeq2 p.1 p.2 i j) =
      fun p ↦ p.2 ⟨i.1 - n₀, by omega⟩ j by funext p; simp [hi]]
    exact (Matrix.measurable_apply (i := (⟨i.1 - n₀, by omega⟩ : Fin (n - n₀))) (j := j)).comp
      measurable_snd

private lemma measurable_estimatorMatrixSeq2 {n₀ d₀ n : ℕ} :
    Measurable (fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2 p.1 p.2) := by
  have hD := measurable_designSeq2 (n₀ := n₀) (d₀ := d₀) (n := n)
  have hDt := measurable_matrix_transpose hD
  by_cases hn : n ≤ d₀
  · rw [show (fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2 p.1 p.2) = fun p ↦
      (designSeq2 p.1 p.2)ᵀ * (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ)⁻¹ *
        rowProjectSeq2 n₀ n from funext fun p ↦ estimatorMatrixSeq2_of_le p.1 p.2 hn]
    exact measurable_matrix_mul (B := fun _ ↦ rowProjectSeq2 n₀ n)
      (measurable_matrix_mul hDt (measurable_matrix_inv.comp (measurable_matrix_mul hD hDt)))
      measurable_const
  · rw [show (fun p : DesignPair n₀ d₀ n ↦ estimatorMatrixSeq2 p.1 p.2) = fun p ↦
      ((designSeq2 p.1 p.2)ᵀ * designSeq2 p.1 p.2)⁻¹ * (designSeq2 p.1 p.2)ᵀ *
        rowProjectSeq2 n₀ n from
      funext fun p ↦ estimatorMatrixSeq2_of_gt' p.1 p.2 (Nat.lt_of_not_ge hn)]
    exact measurable_matrix_mul (B := fun _ ↦ rowProjectSeq2 n₀ n)
      (measurable_matrix_mul (measurable_matrix_inv.comp (measurable_matrix_mul hDt hD)) hDt)
      measurable_const

private def partlyCondSeq2 {n₀ d₀ n : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (p : DesignPair n₀ d₀ n) : ℝ :=
  let M := estimatorMatrixSeq2 p.1 p.2
  σ ^ 2 + ‖(M * p.1 - 1).toEuclideanLin β₀‖ ^ 2 + σ ^ 2 * (Mᵀ * M).trace

private lemma partlyCondSeq2_nonneg {n₀ d₀ n : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (p : DesignPair n₀ d₀ n) : 0 ≤ partlyCondSeq2 β₀ σ p := by
  dsimp only [partlyCondSeq2]
  have := TauCeti.Probability.trace_transpose_mul_nonneg (estimatorMatrixSeq2 p.1 p.2); positivity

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
  let M := estimatorMatrixSeq2 X W
  let v := (M * X - 1).toEuclideanLin β₀
  have heq : (fun e ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 X W (responseVec X β₀ e))) =
      fun e ↦ ((σ ^ 2 + ‖v‖ ^ 2) + 2 * ⟪Mᵀ.toEuclideanLin v, e⟫_ℝ) + ‖M.toEuclideanLin e‖ ^ 2 := by
    funext e; rw [condTestErrorSeq2_eq, estimatorSeq2_def, responseVec_def, map_add]
    have hMX : M.toEuclideanLin (X.toEuclideanLin β₀) = (M * X).toEuclideanLin β₀ := by
      simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hsub : β₀ - (M.toEuclideanLin (X.toEuclideanLin β₀) + M.toEuclideanLin e) =
        -(v + M.toEuclideanLin e) := by
      rw [hMX, show v = (M * X).toEuclideanLin β₀ - β₀ by
        simp [v, M, Matrix.toEuclideanLin, Matrix.toLpLin_one]]; abel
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

private lemma measurePreserving_trainMeasureSeq2_assoc (n₀ d₀ n : ℕ) (σ : ℝ) :
    MeasurePreserving (fun q : DesignPair n₀ d₀ n × EuclideanSpace ℝ (Fin n₀) ↦ (q.1.1, q.1.2, q.2))
      ((designProdMeasureSeq2 n₀ d₀ n).prod (noiseVecMeasure n₀ σ))
      (trainMeasureSeq2 n₀ d₀ n σ) := by
  rw [trainMeasureSeq2_def]; exact MeasureTheory.measurePreserving_prodAssoc _ _ _

private lemma measurable_fullIntegrandSeq2 {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Measurable (fun ω : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ×
        EuclideanSpace ℝ (Fin n₀) ↦
      condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))) := by
  let Ω₃ := Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ×
    EuclideanSpace ℝ (Fin n₀)
  have hresp : Measurable (fun ω : Ω₃ ↦ responseVec ω.1 β₀ ω.2.2) := by
    rw [show (fun ω : Ω₃ ↦ responseVec ω.1 β₀ ω.2.2) = fun ω ↦ ω.1.toEuclideanLin β₀ + ω.2.2 from
      funext fun ω ↦ responseVec_def ω.1 β₀ ω.2.2]
    exact (measurable_toEuclideanLin_apply (A := fun ω : Ω₃ ↦ ω.1) (v := fun _ ↦ β₀)
      measurable_fst measurable_const).add (measurable_snd.comp measurable_snd)
  have hest : Measurable (fun ω : Ω₃ ↦ estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)) := by
    rw [show (fun ω : Ω₃ ↦ estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)) =
        fun ω ↦ (estimatorMatrixSeq2 ω.1 ω.2.1).toEuclideanLin (responseVec ω.1 β₀ ω.2.2) from
      funext fun ω ↦ estimatorSeq2_def ω.1 ω.2.1 _]
    exact measurable_toEuclideanLin_apply (measurable_estimatorMatrixSeq2.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hresp
  rw [show (fun ω : Ω₃ ↦
        condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))) =
      fun ω ↦ σ ^ 2 + ‖β₀ - estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)‖ ^ 2 from
    funext fun ω ↦ condTestErrorSeq2_eq β₀ σ _]
  exact measurable_const.add
    ((continuous_norm.measurable.comp (measurable_const.sub hest)).pow_const 2)

private lemma testErrorENNRealSeq2_eq_lintegral_partlyCond (n₀ d₀ n : ℕ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ =
      ∫⁻ p, ENNReal.ofReal (partlyCondSeq2 β₀ σ p) ∂designProdMeasureSeq2 n₀ d₀ n := by
  rw [testErrorENNRealSeq2_def]
  have hmp := measurePreserving_trainMeasureSeq2_assoc n₀ d₀ n σ
  have hm := (measurable_fullIntegrandSeq2 (n₀ := n₀) (d₀ := d₀) (n := n) β₀ σ).ennreal_ofReal
  rw [← hmp.map_eq, lintegral_map hm hmp.measurable]
  have hprod := lintegral_prod (μ := designProdMeasureSeq2 n₀ d₀ n) (ν := noiseVecMeasure n₀ σ)
    (f := fun q ↦ ENNReal.ofReal
      (condTestErrorSeq2 β₀ σ (estimatorSeq2 q.1.1 q.1.2 (responseVec q.1.1 β₀ q.2))))
    (hm.comp hmp.measurable).aemeasurable
  dsimp only at hprod ⊢; rw [hprod]
  refine lintegral_congr fun p ↦ ?_
  have hint := integrable_and_integral_condTestErrorSeq2_noise p.1 p.2 β₀ σ
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (ae_of_all _ fun _ ↦ condTestErrorSeq2_nonneg β₀ σ _), hint.2]

private lemma testErrorENNRealSeq2_eq_split (n₀ d₀ n : ℕ)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ =
      ENNReal.ofReal (σ ^ 2) +
        (∫⁻ p, ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)
          ∂designProdMeasureSeq2 n₀ d₀ n) +
        ENNReal.ofReal (σ ^ 2) *
          ∫⁻ p, ENNReal.ofReal
            (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace)
            ∂designProdMeasureSeq2 n₀ d₀ n := by
  rw [testErrorENNRealSeq2_eq_lintegral_partlyCond]
  let Ω := DesignPair n₀ d₀ n
  have hM := measurable_estimatorMatrixSeq2 (n₀ := n₀) (d₀ := d₀) (n := n)
  have hMX : Measurable (fun p : Ω ↦ estimatorMatrixSeq2 p.1 p.2 * p.1 - 1) :=
    measurable_matrix_sub (B := fun _ ↦ (1 : Matrix (Fin d₀) (Fin d₀) ℝ))
      (measurable_matrix_mul (B := fun p : Ω ↦ p.1) hM measurable_fst) measurable_const
  have hbias_m : Measurable (fun p : Ω ↦
      ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)) :=
    ((continuous_norm.measurable.comp
      (measurable_toEuclideanLin_apply (v := fun _ ↦ β₀) hMX measurable_const)).pow_const
      2).ennreal_ofReal
  have htr_m : Measurable (fun p : Ω ↦
      ENNReal.ofReal (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace)) :=
    (measurable_matrix_trace (measurable_matrix_mul (measurable_matrix_transpose hM)
      hM)).ennreal_ofReal
  have hpt : ∀ p : Ω, ENNReal.ofReal (partlyCondSeq2 β₀ σ p) =
      (ENNReal.ofReal (σ ^ 2) +
        ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)) +
        ENNReal.ofReal (σ ^ 2) *
          ENNReal.ofReal (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace) :=
    fun p ↦ by
      dsimp only [partlyCondSeq2]
      have := TauCeti.Probability.trace_transpose_mul_nonneg (estimatorMatrixSeq2 p.1 p.2)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (sq_nonneg σ) (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg σ)]
  have h12_m : Measurable (fun p : Ω ↦ ENNReal.ofReal (σ ^ 2) +
      ENNReal.ofReal (‖(estimatorMatrixSeq2 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)) :=
    measurable_const.add hbias_m
  simp_rw [hpt]
  rw [lintegral_add_left h12_m,
    lintegral_add_left (measurable_const (a := ENNReal.ofReal (σ ^ 2))),
    lintegral_const_mul _ htr_m, lintegral_const]; simp [Ω]

private lemma testErrorENNRealSeq2_eq_ofReal_of_integrable {n₀ d₀ n : ℕ}
    {β₀ : EuclideanSpace ℝ (Fin d₀)} {σ : ℝ}
    (hint : Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ)) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (testErrorSeq2 n₀ d₀ n β₀ σ) := by
  rw [testErrorENNRealSeq2_def, testErrorSeq2_def, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ condTestErrorSeq2_nonneg β₀ σ _)]

private lemma testErrorSeq2_eq_of_integrable_partlyCond {n₀ d₀ n : ℕ}
    {β₀ : EuclideanSpace ℝ (Fin d₀)} {σ : ℝ}
    (hint : Integrable (partlyCondSeq2 β₀ σ) (designProdMeasureSeq2 n₀ d₀ n)) :
    Integrable (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq2 n₀ d₀ n σ) ∧
      testErrorSeq2 n₀ d₀ n β₀ σ = ∫ p, partlyCondSeq2 β₀ σ p ∂designProdMeasureSeq2 n₀ d₀ n ∧
      testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (testErrorSeq2 n₀ d₀ n β₀ σ) := by
  have hmp := measurePreserving_trainMeasureSeq2_assoc n₀ d₀ n σ
  have hm := measurable_fullIntegrandSeq2 (n₀ := n₀) (d₀ := d₀) (n := n) β₀ σ
  have hlt_top : testErrorENNRealSeq2 n₀ d₀ n β₀ σ < ⊤ := by
    rw [testErrorENNRealSeq2_eq_lintegral_partlyCond,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (partlyCondSeq2_nonneg β₀ σ))]
    exact ENNReal.ofReal_lt_top
  have hint_full : Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ) := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ condTestErrorSeq2_nonneg β₀ σ _),
      ← testErrorENNRealSeq2_def]; exact hlt_top⟩
  have hint_prod := integrable_comp_mp
    (g := fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
    hint_full hmp
  refine ⟨hint_full, ?_, testErrorENNRealSeq2_eq_ofReal_of_integrable hint_full⟩
  rw [testErrorSeq2_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable, integral_prod _ hint_prod]
  exact integral_congr_ae (ae_of_all _ fun p ↦
    (integrable_and_integral_condTestErrorSeq2_noise p.1 p.2 β₀ σ).2)

private lemma integrable_and_integral_trace_inv_mul_transpose {k m : ℕ} (hkm : k + 2 ≤ m) :
    Integrable (fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace) (GaussMat k m) ∧
      ∫ D : Matrix (Fin k) (Fin m) ℝ, ((D * Dᵀ)⁻¹).trace ∂GaussMat k m =
        (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1) := by
  set p : ℕ := m - k
  have hp : 2 ≤ p := by omega
  have hm_eq : (m : ℝ) = (k : ℝ) + (p : ℝ) := by exact_mod_cast (by omega : m = k + p)
  have hn : (k : ℝ) + 1 < (k : ℝ) + (p : ℝ) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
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
      (GaussMat k m) := by
    rw [← hmap, integrable_map_measure hmeas_tr_sym.aestronglyMeasurable
      (TauCeti.Probability.measurable_gramSym k m).aemeasurable] at hint_nw
    exact hint_nw.congr (ae_of_all _ fun D ↦ by simp [TauCeti.Probability.coe_gramSym])
  refine ⟨hint_D, ?_⟩
  rw [show ∫ D : Matrix (Fin k) (Fin m) ℝ, ((D * Dᵀ)⁻¹).trace ∂GaussMat k m =
        ∫ W : SymMat k, (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace
          ∂TauCeti.Probability.nonsingularWishartMeasure ((k : ℝ) + p) 1 by
      rw [← hmap, integral_map (TauCeti.Probability.measurable_gramSym k m).aemeasurable
        hmeas_tr_sym.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun D ↦ by simp [TauCeti.Probability.coe_gramSym]),
    TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one k hp, hm_eq]; ring

private lemma posSemidef_inner_le_trace_mul_norm_sq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ A.trace * ‖v‖ ^ 2 := by
  let b := hA.isHermitian.eigenvectorBasis
  let μ := hA.isHermitian.eigenvalues
  have hμ_nn : ∀ i : Fin k, 0 ≤ μ i := fun i ↦ hA.eigenvalues_nonneg i
  have hAv : A.toEuclideanLin v = ∑ i : Fin k, (μ i * ⟪b i, v⟫_ℝ) • b i := by
    have hv : v = ∑ i : Fin k, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, show A.toEuclideanLin (b i) = μ i • b i by
      ext r; change (A *ᵥ (b i).ofLp) r = _; rw [hA.isHermitian.mulVec_eigenvectorBasis]; rfl,
      smul_smul, mul_comm]
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = ∑ i : Fin k, μ i * ⟪b i, v⟫_ℝ ^ 2 := by
    rw [hAv, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm, sq]; ring
  have htr : A.trace = ∑ i : Fin k, μ i := hA.isHermitian.trace_eq_sum_eigenvalues
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin k, ⟪b i, v⟫_ℝ ^ 2 := (b.sum_sq_inner_right v).symm
  rw [hinner, htr, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hμ_nn j) (Finset.mem_univ i)) (sq_nonneg ⟪b i, v⟫_ℝ)

private lemma symm_idem_colOrthogonal {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {m : ℕ} (σ : Fin m ≃ Fin d)
    (hm : m = d) :
    let RP : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i k ↦ b (σ k) i
    RPᵀ * RP = 1 ∧ RP * RPᵀ = 1 := by
  intro RP
  have hRP_orth : RPᵀ * RP = 1 := by
    ext a c
    simp only [RP, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin d, b (σ a) i * b (σ c) i = ⟪b (σ a), b (σ c)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_trivial]; exact mul_comm _ _
    rw [hinner, b.inner_eq_ite]; simp [σ.injective.eq_iff]
  refine ⟨hRP_orth, ?_⟩
  let RP' : Matrix (Fin d) (Fin d) ℝ := RP.submatrix id (finCongr hm.symm)
  have h1 : RP'ᵀ * RP' = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦
      M (finCongr hm.symm i) (finCongr hm.symm j)) hRP_orth
    simpa [RP', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      (finCongr hm.symm).injective.eq_iff] using h
  have h2 : RP' * RP'ᵀ = 1 := mul_eq_one_comm.mp h1
  ext i j
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) h2
  simp only [RP', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at h
  rw [Matrix.mul_apply, ← (finCongr hm.symm).sum_comp]
  simpa [Matrix.transpose_apply] using h

private lemma exists_symm_idem_factors {d r : ℕ} (hr : r ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (hQtr : Q.trace = (r : ℝ)) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin d) (Fin (d - r)) ℝ),
      U * Uᵀ = Q ∧ V * Vᵀ = 1 - Q ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Uᵀ * V = 0 := by
  have hQ : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQt
  let b := hQ.eigenvectorBasis
  let μ := hQ.eigenvalues
  have hb_inner : ∀ i j : Fin d, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := b.inner_eq_ite
  have hμ01 : ∀ i : Fin d, μ i = 0 ∨ μ i = 1 := fun i ↦ by
    have hmul : Q *ᵥ ⇑(b i) = μ i • ⇑(b i) := hQ.mulVec_eigenvectorBasis i
    have hmul2 : (Q * Q) *ᵥ ⇑(b i) = (μ i * μ i) • ⇑(b i) := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul]
    rw [hQQ, hmul] at hmul2
    have hne : (⇑(b i) : Fin d → ℝ) ≠ 0 := fun h ↦ by
      have hn := b.norm_eq_one i
      have h0 : b i = 0 := by ext k; exact congr_fun h k
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hsub : (μ i * μ i - μ i) • (⇑(b i) : Fin d → ℝ) = 0 := by
      rw [sub_smul, hmul2, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · exact (mul_eq_zero.mp (by linarith : μ i * (μ i - 1) = 0)).imp_right (fun h1 ↦ by linarith)
    · exact absurd h hne
  let S : Finset (Fin d) := Finset.univ.filter (fun i ↦ μ i = 1)
  let Sc : Finset (Fin d) := Finset.univ.filter (fun i ↦ μ i ≠ 1)
  have hScard : S.card = r := by
    have htr : Q.trace = ∑ i : Fin d, μ i := hQ.trace_eq_sum_eigenvalues
    have hsum : ∑ i : Fin d, μ i = (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ i = 1) μ]
      have h1 : ∑ i ∈ S, μ i = (S.card : ℝ) := by
        calc ∑ i ∈ S, μ i = ∑ _ ∈ S, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
          _ = (S.card : ℝ) := by simp
      have h0 : ∑ i ∈ Sc, μ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (hμ01 i).resolve_right (Finset.mem_filter.mp hi).2
      rw [h1, h0, add_zero]
    exact Nat.cast_injective (by linarith : ((S.card : ℕ) : ℝ) = (r : ℝ))
  have hSccard : Sc.card = d - r := by
    have hdisj : Disjoint S Sc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S ∪ Sc = Finset.univ := Finset.filter_union_filter_not_eq (fun i ↦ μ i = 1) _
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hScard] at this
    omega
  let e₁ : Fin r ≃ S := (S.equivFinOfCardEq hScard).symm
  let e₂ : Fin (d - r) ≃ Sc := (Sc.equivFinOfCardEq hSccard).symm
  let eSum : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    { toFun := Sum.elim (fun a ↦ (e₁ a).1) (fun c ↦ (e₂ c).1)
      invFun := fun i ↦ if hi : μ i = 1 then Sum.inl (e₁.symm ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hi⟩⟩)
        else Sum.inr (e₂.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      left_inv := by
        rintro (a | c)
        · simp [(Finset.mem_filter.mp (e₁ a).2).2]
        · simp [(Finset.mem_filter.mp (e₂ c).2).2]
      right_inv := fun i ↦ by by_cases hi : μ i = 1 <;> simp [hi] }
  let σ : Fin (r + (d - r)) ≃ Fin d := finSumFinEquiv.symm.trans eSum
  let RP : Matrix (Fin d) (Fin (r + (d - r))) ℝ := Matrix.of fun i k ↦ b (σ k) i
  obtain ⟨hRP_orth, hRPRPt⟩ := symm_idem_colOrthogonal b σ (by omega)
  let U : Matrix (Fin d) (Fin r) ℝ := RP.submatrix id (Fin.castAdd (d - r))
  let V : Matrix (Fin d) (Fin (d - r)) ℝ := RP.submatrix id (Fin.natAdd r)
  have hU_apply : ∀ i (a : Fin r), U i a = b (e₁ a).1 i := fun i a ↦ by simp [U, RP, σ, eSum]
  have hUtU : Uᵀ * U = 1 := by
    ext a c
    have h1 := congrArg (fun M : Matrix (Fin (r + (d - r))) (Fin (r + (d - r))) ℝ ↦
      M (Fin.castAdd (d - r) a) (Fin.castAdd (d - r) c)) hRP_orth
    simpa [U, RP, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h1
  have hVtV : Vᵀ * V = 1 := by
    ext a c
    have h1 := congrArg (fun M : Matrix (Fin (r + (d - r))) (Fin (r + (d - r))) ℝ ↦
      M (Fin.natAdd r a) (Fin.natAdd r c)) hRP_orth
    simpa [V, RP, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h1
  have hUtV : Uᵀ * V = 0 := by
    ext a c
    have h1 := congrArg (fun M : Matrix (Fin (r + (d - r))) (Fin (r + (d - r))) ℝ ↦
      M (Fin.castAdd (d - r) a) (Fin.natAdd r c)) hRP_orth
    have hne : Fin.castAdd (d - r) a ≠ Fin.natAdd r c := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simpa [U, V, RP, Matrix.mul_apply, Matrix.one_apply, hne] using h1
  have hUV_sum : U * Uᵀ + V * Vᵀ = 1 := by
    ext i k
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i k) hRPRPt
    simpa [U, V, RP, Matrix.mul_apply, Fin.sum_univ_add] using h
  have hUUt : U * Uᵀ = Q := by
    have hbasis : ∀ j : Fin d, (U * Uᵀ).toEuclideanLin (b j) = Q.toEuclideanLin (b j) := fun j ↦ by
      have hUtb : ∀ a : Fin r,
          Uᵀ.toEuclideanLin (b j) a = if (e₁ a).1 = j then 1 else 0 := fun a ↦ by
        change (Uᵀ *ᵥ (b j).ofLp) a = _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hU_apply]
        have hinner : ∑ i : Fin d, b (e₁ a).1 i * (b j).ofLp i = ⟪b (e₁ a).1, b j⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_trivial]; exact mul_comm _ _
        rw [hinner, hb_inner]
      have hQbj : Q.toEuclideanLin (b j) = μ j • b j := by
        ext i; change (Q *ᵥ (b j).ofLp) i = _; rw [hQ.mulVec_eigenvectorBasis]; rfl
      rw [hQbj, show (U * Uᵀ).toEuclideanLin (b j) = U.toEuclideanLin (Uᵀ.toEuclideanLin (b j)) by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
      by_cases hj : j ∈ S
      · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin r, (e₁ a₀).1 = j := ⟨e₁.symm ⟨j, hj⟩, by simp⟩
        rw [(Finset.mem_filter.mp hj).2, one_smul]
        ext i; change (U *ᵥ (Uᵀ.toEuclideanLin (b j)).ofLp) i = b j i
        simp only [Matrix.mulVec, dotProduct, hUtb]
        rw [Finset.sum_eq_single a₀]
        · simp [ha₀, hU_apply]
        · intro a _ ha
          simp [show (e₁ a).1 ≠ j from fun h ↦ ha (e₁.injective (Subtype.ext (h.trans ha₀.symm)))]
        · simp
      · have hμj : μ j = 0 :=
          (hμ01 j).resolve_right fun h1 ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        rw [hμj, zero_smul]
        ext i; change (U *ᵥ (Uᵀ.toEuclideanLin (b j)).ofLp) i = 0
        simp only [Matrix.mulVec, dotProduct, hUtb]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [show (e₁ a).1 ≠ j from fun h ↦ hj (h ▸ (e₁ a).2)]
    ext i k
    let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
    have hlin : (U * Uᵀ).toEuclideanLin ek = Q.toEuclideanLin ek := by
      rw [← b.sum_repr' ek, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, hbasis j]
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hlin
    have hcolL : ((U * Uᵀ).toEuclideanLin ek) i = (U * Uᵀ) i k := by
      change ((U * Uᵀ) *ᵥ ek.ofLp) i = _; simp [ek, Matrix.mulVec, dotProduct]
    have hcolR : (Q.toEuclideanLin ek) i = Q i k := by
      change (Q *ᵥ ek.ofLp) i = _; simp [ek, Matrix.mulVec, dotProduct]
    rwa [hcolL, hcolR] at hcol
  have hVVt : V * Vᵀ = 1 - Q := by
    rw [← hUUt]; exact eq_sub_of_add_eq' hUV_sum
  exact ⟨U, V, hUUt, hVVt, hUtU, hVtV, hUtV⟩

private lemma measurePreserving_split_ortho_cols {d r : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} {V : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hUtU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) (hUtV : Uᵀ * V = 0) (m : ℕ) :
    MeasurePreserving (fun X : Matrix (Fin m) (Fin d) ℝ ↦ (X * U, X * V))
      (GaussMat m d) ((GaussMat m r).prod (GaussMat m (d - r))) := by
  let RP : Matrix (Fin d) (Fin (r + (d - r))) ℝ :=
    Matrix.of fun i k ↦ if h : k.1 < r then U i ⟨k.1, h⟩ else V i ⟨k.1 - r, by omega⟩
  have hRP_orth : RPᵀ * RP = 1 := by
    ext a c
    simp only [RP, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases ha : a.1 < r <;> by_cases hc : c.1 < r
    · have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M ⟨a.1, ha⟩ ⟨c.1, hc⟩) hUtU
      simpa [Matrix.mul_apply, Matrix.one_apply, ha, hc, Fin.ext_iff] using h
    · have h := congrArg (fun M : Matrix (Fin r) (Fin (d - r)) ℝ ↦
        M ⟨a.1, ha⟩ ⟨c.1 - r, by omega⟩) hUtV
      have hne : a ≠ c := fun h' ↦ hc (h' ▸ ha)
      simpa [Matrix.mul_apply, ha, hc, hne] using h
    · have h := congrArg (fun M : Matrix (Fin r) (Fin (d - r)) ℝ ↦
        M ⟨c.1, hc⟩ ⟨a.1 - r, by omega⟩) hUtV
      have hne : a ≠ c := fun h' ↦ ha (h'.symm ▸ hc)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      simpa [ha, hc, hne, mul_comm] using h
    · have h := congrArg (fun M : Matrix (Fin (d - r)) (Fin (d - r)) ℝ ↦
        M ⟨a.1 - r, by omega⟩ ⟨c.1 - r, by omega⟩) hVtV
      have hfin : (⟨a.1 - r, by omega⟩ : Fin (d - r)) = ⟨c.1 - r, by omega⟩ ↔ a = c := by
        simp only [Fin.ext_iff]; omega
      simpa [Matrix.mul_apply, Matrix.one_apply, ha, hc, hfin] using h
  have h1 := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := m) hRP_orth
  have h2 : MeasurePreserving Matrix.transpose (GaussMat m (r + (d - r)))
      (GaussMat (r + (d - r)) m) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix m (r + (d - r))⟩
  have h3 := TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix r (d - r) m
  have h4a : MeasurePreserving
      (Matrix.transpose : Matrix (Fin r) (Fin m) ℝ → Matrix (Fin m) (Fin r) ℝ)
      (GaussMat r m) (GaussMat m r) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix r m⟩
  have h4b : MeasurePreserving
      (Matrix.transpose : Matrix (Fin (d - r)) (Fin m) ℝ → Matrix (Fin m) (Fin (d - r)) ℝ)
      (GaussMat (d - r) m) (GaussMat m (d - r)) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix (d - r) m⟩
  have hcomp := (h4a.prod h4b).comp (h3.comp (h2.comp h1))
  convert hcomp using 1
  funext X; refine Prod.ext ?_ ?_ <;> ext i k <;>
    simp [RP, Matrix.mul_apply, Matrix.submatrix_apply, show ¬ (r + k.1 < r) by omega]

private lemma exists_symm_idem_gaussian_split {d r : ℕ} (hr : r ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQt : Qᵀ = Q) (hQQ : Q * Q = Q) (hQtr : Q.trace = (r : ℝ)) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin d) (Fin (d - r)) ℝ),
      U * Uᵀ = Q ∧ V * Vᵀ = 1 - Q ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Uᵀ * V = 0 ∧
      (∀ m : ℕ, MeasurePreserving (fun X : Matrix (Fin m) (Fin d) ℝ ↦ (X * U, X * V))
        (GaussMat m d) ((GaussMat m r).prod (GaussMat m (d - r)))) := by
  obtain ⟨U, V, hUUt, hVVt, hUtU, hVtV, hUtV⟩ := exists_symm_idem_factors hr hQt hQQ hQtr
  exact ⟨U, V, hUUt, hVVt, hUtU, hVtV, hUtV,
    measurePreserving_split_ortho_cols hUtU hVtV hUtV⟩

/-! ### 2. Augmented Schur-complement overparameterized regime ($n_0 \le n$ and $n \le d_0$) -/

private def designSeq2SplitEquiv' (n₀ n : ℕ) (hn : n₀ ≤ n) : Fin n ≃ Fin n₀ ⊕ Fin (n - n₀) :=
  (finCongr (by omega : n = n₀ + (n - n₀))).trans finSumFinEquiv.symm

private lemma posDef_schur_blocks_of_posDef_designSeq2 {n₀ d₀ n : ℕ}
    {X : Matrix (Fin n₀) (Fin d₀) ℝ} {W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ} (hn₀ : n₀ ≤ n)
    (hD : (designSeq2 X W * (designSeq2 X W)ᵀ).PosDef) :
    IsUnit (W * Wᵀ).det ∧ IsUnit (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ).det := by
  let e := designSeq2SplitEquiv' n₀ n hn₀
  have he_inl : ∀ i : Fin n₀, (e.symm (Sum.inl i)).1 = i.1 := by
    intro i; simp [e, designSeq2SplitEquiv']
  have he_inr : ∀ i : Fin (n - n₀), (e.symm (Sum.inr i)).1 = n₀ + i.1 := by
    intro i; simp [e, designSeq2SplitEquiv']
  have hinl : ∀ i j, designSeq2 X W (e.symm (Sum.inl i)) j = X i j := fun i j ↦ by
    simp [designSeq2_apply, he_inl, i.2]
  have hinr : ∀ i j, designSeq2 X W (e.symm (Sum.inr i)) j = W i j := fun i j ↦ by
    have hnot : ¬ (n₀ + i.1 < n₀) := by omega
    rw [designSeq2_apply]
    simp only [he_inr, hnot, ↓reduceDIte]
    exact congrArg (fun idx ↦ W idx j) (Fin.ext (by dsimp; omega))
  have hblocks : (designSeq2 X W * (designSeq2 X W)ᵀ).submatrix e.symm e.symm =
      Matrix.fromBlocks (X * Xᵀ) (X * Wᵀ) (W * Xᵀ) (W * Wᵀ) := by
    ext (i | i) (k | k)
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₁₁, hinl]
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₁₂, hinl, hinr]
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₂₁, hinl, hinr]
    · simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₂₂, hinr]
  have hB_pos : (Matrix.fromBlocks (X * Xᵀ) (X * Wᵀ) (W * Xᵀ) (W * Wᵀ)).PosDef := by
    rw [← hblocks]; exact hD.submatrix e.symm.injective
  have hWW_pos : (W * Wᵀ).PosDef := by
    convert hB_pos.submatrix (Sum.inr_injective (α := Fin n₀) (β := Fin (n - n₀)))
    ext i j; simp
  have hWW_unit : IsUnit (W * Wᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hWW_pos.isUnit
  let : Invertible (W * Wᵀ) := Matrix.invertibleOfIsUnitDet _ hWW_unit
  have hB_det : IsUnit (Matrix.fromBlocks (X * Xᵀ) (X * Wᵀ) (W * Xᵀ) (W * Wᵀ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hB_pos.isUnit
  rw [Matrix.det_fromBlocks₂₂ (X * Xᵀ) (X * Wᵀ) (W * Xᵀ) (W * Wᵀ),
    Matrix.invOf_eq_nonsing_inv] at hB_det
  have hS_unit : IsUnit (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ).det := by
    simpa [Matrix.mul_assoc] using isUnit_of_mul_isUnit_right hB_det
  exact ⟨hWW_unit, hS_unit⟩

/-- Exact extended-nonnegative Sequence II test-error formula in the augmented overparameterized
regime $n_0 \le n \le d_0$ via the Schur-complement blocks `schurA11` and `schurA21`. -/
theorem testErrorENNRealSeq2_eq_schur_of_ge_n0 {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : n ≤ d₀) :
    let μ₂ := (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ =
      ENNReal.ofReal (σ ^ 2) +
        (∫⁻ p, ENNReal.ofReal (‖(p.1ᵀ * schurA11 p.1 p.2 * p.1 +
          p.2ᵀ * schurA21 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2) ∂μ₂) +
        ENNReal.ofReal (σ ^ 2) *
          (∫⁻ p, ENNReal.ofReal ((schurA11 p.1 p.2 * p.1 * p.1ᵀ * schurA11 p.1 p.2 +
            (schurA21 p.1 p.2)ᵀ * p.2 * p.1ᵀ * schurA11 p.1 p.2 +
            schurA11 p.1 p.2 * p.1 * p.2ᵀ * schurA21 p.1 p.2 +
            (schurA21 p.1 p.2)ᵀ * p.2 * p.2ᵀ * schurA21 p.1 p.2).trace) ∂μ₂) := by
  intro μ₂
  rw [testErrorENNRealSeq2_eq_split]
  have hmp := measurePreserving_designSeq2 n₀ d₀ n
  have hae_pos : ∀ᵐ p ∂μ₂, (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ).PosDef :=
    hmp.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd₀)
  congr 1
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos] with p hD
    obtain ⟨hWW, hS⟩ := posDef_schur_blocks_of_posDef_designSeq2 hn₀ hD
    rw [estimatorMatrixSeq2_eq_schur p.1 p.2 hn₀ hd₀ hWW hS, Matrix.add_mul]
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos] with p hD
    obtain ⟨hWW, hS⟩ := posDef_schur_blocks_of_posDef_designSeq2 hn₀ hD
    rw [estimatorMatrixSeq2_eq_schur p.1 p.2 hn₀ hd₀ hWW hS, (schur_gram_eq p.1 p.2 hWW hS).1]

private lemma ae_posDef_schur_blocks_of_ge_n0 {n₀ d₀ n : ℕ} (hn₀ : n₀ ≤ n) (hd₀ : n ≤ d₀) :
    ∀ᵐ p : DesignPair n₀ d₀ n ∂designProdMeasureSeq2 n₀ d₀ n,
      (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ).PosDef ∧
      (p.2 * p.2ᵀ).PosDef ∧
      IsUnit (p.2 * p.2ᵀ).det ∧
      IsUnit (p.1 * p.1ᵀ - p.1 * p.2ᵀ * (p.2 * p.2ᵀ)⁻¹ * p.2 * p.1ᵀ).det := by
  have hmp := measurePreserving_designSeq2 n₀ d₀ n
  have haeD := hmp.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd₀)
  have haeW : ∀ᵐ p : DesignPair n₀ d₀ n ∂designProdMeasureSeq2 n₀ d₀ n, (p.2 * p.2ᵀ).PosDef :=
    Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := n - n₀) (n := d₀)
        (by omega))
  filter_upwards [haeD, haeW] with p hD hW
  obtain ⟨hWW, hS⟩ := posDef_schur_blocks_of_posDef_designSeq2 hn₀ hD
  exact ⟨hD, hW, hWW, hS⟩

private lemma measurable_schurA11_pair {n₀ d₀ n : ℕ} :
    Measurable (fun p : DesignPair n₀ d₀ n ↦ schurA11 p.1 p.2) := by
  rw [show (fun p : DesignPair n₀ d₀ n ↦ schurA11 p.1 p.2) =
      fun p ↦ (p.1 * p.1ᵀ - p.1 * p.2ᵀ * (p.2 * p.2ᵀ)⁻¹ * p.2 * p.1ᵀ)⁻¹ from
    funext fun p ↦ schurA11_def p.1 p.2]
  have hX : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.1) := measurable_fst
  have hW : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.2) := measurable_snd
  have hXt := measurable_matrix_transpose hX
  have hWt := measurable_matrix_transpose hW
  have hWWinv := measurable_matrix_inv.comp (measurable_matrix_mul hW hWt)
  exact measurable_matrix_inv.comp (measurable_matrix_sub (measurable_matrix_mul hX hXt)
    (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_mul hX hWt) hWWinv) hW) hXt))

private lemma measurable_schurA21_pair {n₀ d₀ n : ℕ} :
    Measurable (fun p : DesignPair n₀ d₀ n ↦ schurA21 p.1 p.2) := by
  rw [show (fun p : DesignPair n₀ d₀ n ↦ schurA21 p.1 p.2) =
      fun p ↦ -(p.2 * p.2ᵀ)⁻¹ * p.2 * p.1ᵀ * schurA11 p.1 p.2 from
    funext fun p ↦ schurA21_def p.1 p.2]
  have hX : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.1) := measurable_fst
  have hW : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.2) := measurable_snd
  have hWWinv := measurable_matrix_inv.comp
    (measurable_matrix_mul hW (measurable_matrix_transpose hW))
  exact measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_mul hWWinv.neg hW) (measurable_matrix_transpose hX))
    measurable_schurA11_pair

/-- Integrability of the Schur-complement variance trace integrand in the augmented
overparameterized regime $n_0 \le n$ and $n + 2 \le d_0$. -/
theorem integrable_schur_trace_of_ge_n0 {n₀ d₀ n : ℕ} (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) :
    Integrable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦
        (schurA11 p.1 p.2 * p.1 * p.1ᵀ * schurA11 p.1 p.2 +
          (schurA21 p.1 p.2)ᵀ * p.2 * p.1ᵀ * schurA11 p.1 p.2 +
          schurA11 p.1 p.2 * p.1 * p.2ᵀ * schurA21 p.1 p.2 +
          (schurA21 p.1 p.2)ᵀ * p.2 * p.2ᵀ * schurA21 p.1 p.2).trace)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)) := by
  have hnd₀ : n ≤ d₀ := by omega
  have htr_D := integrable_and_integral_trace_inv_mul_transpose (k := n) (m := d₀) hd₀
  have htr_prod : Integrable (fun p : DesignPair n₀ d₀ n ↦
      ((designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ)⁻¹).trace) (designProdMeasureSeq2 n₀ d₀ n) :=
    integrable_comp_mp (g := fun D : Matrix (Fin n) (Fin d₀) ℝ ↦ ((D * Dᵀ)⁻¹).trace)
      htr_D.1 (measurePreserving_designSeq2 n₀ d₀ n)
  have hA11 := measurable_schurA11_pair (n₀ := n₀) (d₀ := d₀) (n := n)
  have hA21 := measurable_schurA21_pair (n₀ := n₀) (d₀ := d₀) (n := n)
  have hX : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.1) := measurable_fst
  have hW : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.2) := measurable_snd
  have hm : Measurable (fun p : DesignPair n₀ d₀ n ↦
      (schurA11 p.1 p.2 * p.1 * p.1ᵀ * schurA11 p.1 p.2 +
        (schurA21 p.1 p.2)ᵀ * p.2 * p.1ᵀ * schurA11 p.1 p.2 +
        schurA11 p.1 p.2 * p.1 * p.2ᵀ * schurA21 p.1 p.2 +
        (schurA21 p.1 p.2)ᵀ * p.2 * p.2ᵀ * schurA21 p.1 p.2).trace) := by
    have h1 := measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul hA11 hX)
      (measurable_matrix_transpose hX)) hA11
    have h2 := measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_transpose hA21) hW) (measurable_matrix_transpose hX)) hA11
    have h3 := measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul hA11 hX)
      (measurable_matrix_transpose hW)) hA21
    have h4 := measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_transpose hA21) hW) (measurable_matrix_transpose hW)) hA21
    exact measurable_matrix_trace (measurable_matrix_add (measurable_matrix_add
      (measurable_matrix_add h1 h2) h3) h4)
  refine htr_prod.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_posDef_schur_blocks_of_ge_n0 hn₀ hnd₀] with p ⟨hD, _, hWW, hS⟩
  have hM_nn : 0 ≤ ((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace :=
    TauCeti.Probability.trace_transpose_mul_nonneg _
  rw [← (schur_gram_eq p.1 p.2 hWW hS).1, ← estimatorMatrixSeq2_eq_schur p.1 p.2 hn₀ hnd₀ hWW hS,
    Real.norm_of_nonneg hM_nn]
  have hpinv := TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hD
  have hM_tr : ((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace =
      ((rowProjectSeq2 n₀ n)ᵀ * (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ)⁻¹ *
        rowProjectSeq2 n₀ n).trace := by
    rw [estimatorMatrixSeq2_of_le p.1 p.2 hnd₀, ← hpinv.2.1, Matrix.transpose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (designSeq2 p.1 p.2).pinvᵀ,
      hpinv.2.2.2, ← Matrix.mul_assoc]
  rw [hM_tr]
  set G := (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ)⁻¹
  have hG_nn : ∀ i : Fin n, 0 ≤ G i i := fun i ↦ hD.inv.posSemidef.diag_nonneg
  have htr_sub : ((rowProjectSeq2 n₀ n)ᵀ * G * rowProjectSeq2 n₀ n).trace =
      ∑ k : Fin n₀, G ⟨k.1, lt_of_lt_of_le k.2 hn₀⟩ ⟨k.1, lt_of_lt_of_le k.2 hn₀⟩ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, rowProjectSeq2_apply]
    rw [Finset.sum_eq_single ⟨k.1, lt_of_lt_of_le k.2 hn₀⟩]
    · rw [Finset.sum_eq_single ⟨k.1, lt_of_lt_of_le k.2 hn₀⟩]
      · simp
      · intro i _ hi; simp [show i.1 ≠ k.1 from fun h ↦ hi (Fin.ext h)]
      · simp
    · intro j _ hj; simp [show j.1 ≠ k.1 from fun h ↦ hj (Fin.ext h)]
    · simp
  rw [htr_sub]
  have hsum_eq : ∑ k : Fin n₀, G ⟨k.1, lt_of_lt_of_le k.2 hn₀⟩ ⟨k.1, lt_of_lt_of_le k.2 hn₀⟩ =
      ∑ i : Fin n, (if i.1 < n₀ then G i i else 0) := by
    let g : Fin n → ℝ := fun i ↦ if i.1 < n₀ then G i i else 0
    have hn_eq : n = n₀ + (n - n₀) := by omega
    rw [Fintype.sum_equiv (finCongr hn_eq) g (fun i ↦ g (Fin.cast hn_eq.symm i))
      (fun _ ↦ rfl), Fin.sum_univ_add]
    have htail : ∑ i : Fin (n - n₀), g (Fin.cast hn_eq.symm (Fin.natAdd n₀ i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [g, show ¬ (n₀ + i.1 < n₀) by omega]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g, Fin.val_cast, Fin.val_castAdd, k.2, ↓reduceIte]
    congr 1
  rw [hsum_eq, Matrix.trace]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hG_nn i

private lemma norm_transpose_toEuclideanLin_le_of_mul_eq_one {d k : ℕ}
    {A : Matrix (Fin d) (Fin k) ℝ} (hAtA : Aᵀ * A = 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Aᵀ.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hP : (1 - A * Aᵀ).PosSemidef := by
    have hAAt_idem : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := by
      calc (A * Aᵀ) * (A * Aᵀ) = A * (Aᵀ * A) * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = A * Aᵀ := by rw [hAtA, Matrix.mul_one]
    have hAAt_symm : (A * Aᵀ)ᵀ = A * Aᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have h1 : (1 - A * Aᵀ)ᵀ * (1 - A * Aᵀ) = 1 - A * Aᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hAAt_symm, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hAAt_idem]; abel
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (1 - A * Aᵀ)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, h1] at hpsd
  have h0 : 0 ≤ ⟪v, (1 - A * Aᵀ).toEuclideanLin v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change 0 ≤ ((1 - A * Aᵀ) *ᵥ v.ofLp) ⬝ᵥ v.ofLp
    simpa only [dotProduct_comm, star_trivial] using hP.dotProduct_mulVec_nonneg v.ofLp
  have hsub : (1 - A * Aᵀ).toEuclideanLin v = v - A.toEuclideanLin (Aᵀ.toEuclideanLin v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, Matrix.toLpLin_mul_same]
  have h1 : ⟪v, (1 - A * Aᵀ).toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 - ‖Aᵀ.toEuclideanLin v‖ ^ 2 := by
    rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq, inner_toEuclideanLin_right,
      real_inner_self_eq_norm_sq]
  linarith

private lemma schur_MXU_norm_sq_le {n₀ d₀ r : ℕ} {M : Matrix (Fin d₀) (Fin n₀) ℝ}
    {X₁ : Matrix (Fin n₀) (Fin r) ℝ} (hX₁ : (X₁ * X₁ᵀ).PosDef)
    (hgram : Mᵀ * M = (X₁ * X₁ᵀ)⁻¹) (w : EuclideanSpace ℝ (Fin r)) :
    ‖M.toEuclideanLin (X₁.toEuclideanLin w)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hMX1 : (M * X₁)ᵀ * (M * X₁) = X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc X₁ᵀ, ← Matrix.mul_assoc Mᵀ M X₁, hgram,
      Matrix.mul_assoc]
  have hP_id : (X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁) * (X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁) =
      X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁ := by
    calc _ = X₁ᵀ * ((X₁ * X₁ᵀ)⁻¹ * ((X₁ * X₁ᵀ) * (X₁ * X₁ᵀ)⁻¹)) * X₁ := by
          simp only [Matrix.mul_assoc]
      _ = X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX₁.isUnit),
            Matrix.mul_one]
  have hinvt : ((X₁ * X₁ᵀ)⁻¹)ᵀ = (X₁ * X₁ᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hX₁.isHermitian.isSymm.eq]
  have hP_symm : (X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁)ᵀ = X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁ := by
    simp [Matrix.transpose_mul, hinvt, Matrix.mul_assoc]
  let P := X₁ᵀ * (X₁ * X₁ᵀ)⁻¹ * X₁
  have hQ₁ : (1 - P).PosSemidef := by
    have hQp : (1 - P)ᵀ * (1 - P) = 1 - P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_id]; abel
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQp] at hpsd
  have hnn := hQ₁.dotProduct_mulVec_nonneg w.ofLp
  have hle : ⟪w, P.toEuclideanLin w⟫_ℝ ≤ ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hsub : ⟪w, (1 - P).toEuclideanLin w⟫_ℝ = ⟪w, w⟫_ℝ - ⟪w, P.toEuclideanLin w⟫_ℝ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, inner_sub_right]
    have h0 : 0 ≤ ⟪w, (1 - P).toEuclideanLin w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change 0 ≤ ((1 - P) *ᵥ w.ofLp) ⬝ᵥ w.ofLp
      simpa only [dotProduct_comm, star_trivial] using hnn
    linarith
  have hleft : ‖M.toEuclideanLin (X₁.toEuclideanLin w)‖ ^ 2 = ⟪w, P.toEuclideanLin w⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,
      show M.toEuclideanLin (X₁.toEuclideanLin w) = (M * X₁).toEuclideanLin w by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      inner_toEuclideanLin_right, real_inner_comm,
      show (M * X₁)ᵀ.toEuclideanLin ((M * X₁).toEuclideanLin w) =
        ((M * X₁)ᵀ * (M * X₁)).toEuclideanLin w by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      hMX1]
  rwa [hleft]

private lemma integrable_and_integral_norm_toEuclideanLin_sq_gaussMat (m k : ℕ)
    (v : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ ‖G.toEuclideanLin v‖ ^ 2) (GaussMat m k) ∧
      ∫ G : Matrix (Fin m) (Fin k) ℝ, ‖G.toEuclideanLin v‖ ^ 2 ∂GaussMat m k =
        ‖v‖ ^ 2 * (m : ℝ) := by
  have hlaw := map_toEuclideanLin_stdGaussianMatrix m k v
  have hm_lin : Measurable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ G.toEuclideanLin v) :=
    measurable_toEuclideanLin_apply measurable_id measurable_const
  have hm_sq : AEStronglyMeasurable (fun e : EuclideanSpace ℝ (Fin m) ↦ ‖e‖ ^ 2)
      (Measure.map (fun Q : Matrix (Fin m) (Fin k) ℝ ↦ Q.toEuclideanLin v) (GaussMat m k)) :=
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
  have hint_noise : Integrable (fun e : EuclideanSpace ℝ (Fin m) ↦ ‖e‖ ^ 2)
      (noiseVecMeasure m ‖v‖) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using
      integrable_norm_toEuclideanLin_sq_noiseVecMeasure (p := m) (n₀ := m) ‖v‖ 1
  rw [← hlaw] at hint_noise
  refine ⟨(integrable_map_measure hm_sq hm_lin.aemeasurable).mp hint_noise, ?_⟩
  rw [show ∫ G : Matrix (Fin m) (Fin k) ℝ, ‖G.toEuclideanLin v‖ ^ 2 ∂GaussMat m k =
      ∫ e : EuclideanSpace ℝ (Fin m), ‖e‖ ^ 2 ∂noiseVecMeasure m ‖v‖ by
    rw [← hlaw, integral_map hm_lin.aemeasurable hm_sq]]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using
    integral_norm_toEuclideanLin_sq_noiseVecMeasure (p := m) (n₀ := m) ‖v‖ 1

private lemma schur_pointwise_bound {n₀ d₀ n r : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀))
    {X : Matrix (Fin n₀) (Fin d₀) ℝ} {W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ}
    {U : Matrix (Fin d₀) (Fin r) ℝ} {V : Matrix (Fin d₀) (Fin (d₀ - r)) ℝ}
    (hWW_unit : IsUnit (W * Wᵀ).det)
    (hUUt : U * Uᵀ = 1 - Wᵀ * (W * Wᵀ)⁻¹ * W) (hVVt : V * Vᵀ = Wᵀ * (W * Wᵀ)⁻¹ * W)
    (hUtU : Uᵀ * U = 1) (hXU : ((X * U) * (X * U)ᵀ).PosDef) :
    ‖(Xᵀ * schurA11 X W * X + Wᵀ * schurA21 X W * X - 1).toEuclideanLin β₀‖ ^ 2 ≤
      6 * ‖β₀‖ ^ 2 +
        4 * (((X * U) * (X * U)ᵀ)⁻¹).trace *
          ‖(X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀)‖ ^ 2 := by
  let M := Xᵀ * schurA11 X W + Wᵀ * schurA21 X W
  have hschur_eq : X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ = (X * U) * (X * U)ᵀ := by
    calc X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ
        = X * (1 - Wᵀ * (W * Wᵀ)⁻¹ * W) * Xᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = X * (U * Uᵀ) * Xᵀ := by rw [hUUt]
      _ = (X * U) * (X * U)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hS_unit : IsUnit (X * Xᵀ - X * Wᵀ * (W * Wᵀ)⁻¹ * W * Xᵀ).det := by
    rw [hschur_eq]; exact (Matrix.isUnit_iff_isUnit_det _).mp hXU.isUnit
  have hgram : Mᵀ * M = ((X * U) * (X * U)ᵀ)⁻¹ := by
    rw [(schur_gram_eq X W hWW_unit hS_unit).2, schurA11_def, hschur_eq]
  have hMX_norm (y : EuclideanSpace ℝ (Fin n₀)) :
      ‖M.toEuclideanLin y‖ ^ 2 ≤ ((X * U) * (X * U)ᵀ)⁻¹.trace * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, real_inner_comm,
      show Mᵀ.toEuclideanLin (M.toEuclideanLin y) = (Mᵀ * M).toEuclideanLin y by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      hgram]
    exact posSemidef_inner_le_trace_mul_norm_sq hXU.inv.posSemidef y
  have hM_X_norm : ‖(M * X - 1).toEuclideanLin β₀‖ ^ 2 ≤
      2 * ‖β₀‖ ^ 2 + 2 * ‖M.toEuclideanLin (X.toEuclideanLin β₀)‖ ^ 2 := by
    have hsub : (M * X - 1).toEuclideanLin β₀ = M.toEuclideanLin (X.toEuclideanLin β₀) - β₀ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
    rw [hsub, norm_sub_sq_real]
    have hcs := (abs_le.mp (abs_real_inner_le_norm (M.toEuclideanLin (X.toEuclideanLin β₀)) β₀)).1
    nlinarith [sq_nonneg (‖M.toEuclideanLin (X.toEuclideanLin β₀)‖ - ‖β₀‖)]
  have hU_norm : ‖Uᵀ.toEuclideanLin β₀‖ ^ 2 ≤ ‖β₀‖ ^ 2 :=
    norm_transpose_toEuclideanLin_le_of_mul_eq_one hUtU β₀
  have hMXU_norm : ‖M.toEuclideanLin ((X * U).toEuclideanLin (Uᵀ.toEuclideanLin β₀))‖ ^ 2 ≤
      ‖Uᵀ.toEuclideanLin β₀‖ ^ 2 :=
    schur_MXU_norm_sq_le hXU hgram (Uᵀ.toEuclideanLin β₀)
  have hX_split_vec : X.toEuclideanLin β₀ =
      (X * U).toEuclideanLin (Uᵀ.toEuclideanLin β₀) +
        (X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀) := by
    have hmat : X = (X * U) * Uᵀ + (X * V) * Vᵀ := by
      calc X = X * (U * Uᵀ + V * Vᵀ) := by
            rw [hUUt, hVVt, sub_add_cancel, Matrix.mul_one]
        _ = (X * U) * Uᵀ + (X * V) * Vᵀ := by
            rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    conv_lhs => rw [hmat]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hMX_vec : ‖M.toEuclideanLin (X.toEuclideanLin β₀)‖ ^ 2 ≤
      2 * ‖β₀‖ ^ 2 + 2 * (((X * U) * (X * U)ᵀ)⁻¹).trace *
        ‖(X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀)‖ ^ 2 := by
    rw [hX_split_vec, map_add, norm_add_sq_real]
    have hcs := (abs_le.mp (abs_real_inner_le_norm
      (M.toEuclideanLin ((X * U).toEuclideanLin (Uᵀ.toEuclideanLin β₀)))
      (M.toEuclideanLin ((X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀))))).2
    have h2ab : 2 * ⟪M.toEuclideanLin ((X * U).toEuclideanLin (Uᵀ.toEuclideanLin β₀)),
        M.toEuclideanLin ((X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀))⟫_ℝ ≤
        ‖M.toEuclideanLin ((X * U).toEuclideanLin (Uᵀ.toEuclideanLin β₀))‖ ^ 2 +
          ‖M.toEuclideanLin ((X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀))‖ ^ 2 := by
      nlinarith [sq_nonneg (‖M.toEuclideanLin ((X * U).toEuclideanLin (Uᵀ.toEuclideanLin β₀))‖ -
        ‖M.toEuclideanLin ((X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀))‖)]
    have h2_bd := hMX_norm ((X * V).toEuclideanLin (Vᵀ.toEuclideanLin β₀))
    nlinarith [hMXU_norm, hU_norm, h2_bd]
  have hMX_eq : Xᵀ * schurA11 X W * X + Wᵀ * schurA21 X W * X - 1 = M * X - 1 := by
    simp [M, Matrix.add_mul]
  rw [hMX_eq]
  linarith

private lemma schur_slice_lintegral_le {n₀ d₀ n : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀))
    (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) {W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ}
    (hW : (W * Wᵀ).PosDef) :
    let r : ℕ := d₀ - (n - n₀)
    let C : ℝ := 6 * ‖β₀‖ ^ 2 +
      4 * ((n₀ : ℝ) / ((r : ℝ) - (n₀ : ℝ) - 1)) * (n₀ : ℝ) * ‖β₀‖ ^ 2
    ∫⁻ X : Matrix (Fin n₀) (Fin d₀) ℝ,
        ENNReal.ofReal (‖(Xᵀ * schurA11 X W * X +
          Wᵀ * schurA21 X W * X - 1).toEuclideanLin β₀‖ ^ 2) ∂GaussMat n₀ d₀ ≤
      ENNReal.ofReal C := by
  intro r C
  have hr_ge : n₀ + 2 ≤ r := by omega
  have hr_le : r ≤ d₀ := Nat.sub_le _ _
  have htr_fin := integrable_and_integral_trace_inv_mul_transpose (k := n₀) (m := r) hr_ge
  have hWW_unit : IsUnit (W * Wᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hWinv_symm : ((W * Wᵀ)⁻¹)ᵀ = (W * Wᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hW.isHermitian.isSymm.eq]
  let Q : Matrix (Fin d₀) (Fin d₀) ℝ := 1 - Wᵀ * (W * Wᵀ)⁻¹ * W
  have hQt : Qᵀ = Q := by
    simp [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hWinv_symm, Matrix.mul_assoc]
  have hQQ : Q * Q = Q := by
    have hP : (Wᵀ * (W * Wᵀ)⁻¹ * W) * (Wᵀ * (W * Wᵀ)⁻¹ * W) = Wᵀ * (W * Wᵀ)⁻¹ * W := by
      calc _ = Wᵀ * ((W * Wᵀ)⁻¹ * ((W * Wᵀ) * (W * Wᵀ)⁻¹)) * W := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hWW_unit, Matrix.mul_one]
    change (1 - Wᵀ * (W * Wᵀ)⁻¹ * W) * (1 - Wᵀ * (W * Wᵀ)⁻¹ * W) = 1 - Wᵀ * (W * Wᵀ)⁻¹ * W
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP]; abel
  have hQtr : Q.trace = (r : ℝ) := by
    dsimp only [Q]
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm (Wᵀ * (W * Wᵀ)⁻¹) W, ← Matrix.mul_assoc W Wᵀ,
      Matrix.mul_nonsing_inv _ hWW_unit, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast (by omega : (d₀ : ℤ) - (n - n₀ : ℕ) = r)
  obtain ⟨U, V, hUUt, hVVt, hUtU, hVtV, _, hmp_mat⟩ :=
    exists_symm_idem_gaussian_split hr_le hQt hQQ hQtr
  have hVVt' : V * Vᵀ = Wᵀ * (W * Wᵀ)⁻¹ * W := by
    rw [hVVt]; simp [Q]
  have hS_ae : ∀ᵐ X ∂GaussMat n₀ d₀, ((X * U) * (X * U)ᵀ).PosDef := by
    have hae1 : ∀ᵐ q : Matrix (Fin n₀) (Fin r) ℝ × Matrix (Fin n₀) (Fin (d₀ - r)) ℝ
        ∂((GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r))), (q.1 * q.1ᵀ).PosDef :=
      Measure.quasiMeasurePreserving_fst.ae
        (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := n₀) (n := r)
          (by omega))
    exact (hmp_mat n₀).quasiMeasurePreserving.ae hae1
  let f₁ : Matrix (Fin n₀) (Fin r) ℝ → ℝ := fun X₁ ↦ 4 * ((X₁ * X₁ᵀ)⁻¹).trace
  let f₂ : Matrix (Fin n₀) (Fin (d₀ - r)) ℝ → ℝ :=
    fun X₂ ↦ ‖X₂.toEuclideanLin (Vᵀ.toEuclideanLin β₀)‖ ^ 2
  let g_bnd : Matrix (Fin n₀) (Fin r) ℝ × Matrix (Fin n₀) (Fin (d₀ - r)) ℝ → ℝ :=
    fun q ↦ 6 * ‖β₀‖ ^ 2 + f₁ q.1 * f₂ q.2
  have hm1 : Measurable f₁ :=
    measurable_const.mul (measurable_matrix_trace (measurable_matrix_inv.comp
      (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id))))
  have hm2 : Measurable f₂ :=
    (continuous_norm.measurable.comp
      (measurable_toEuclideanLin_apply measurable_id measurable_const)).pow_const 2
  have hg_meas : Measurable g_bnd :=
    measurable_const.add ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd))
  have hV_norm : ‖Vᵀ.toEuclideanLin β₀‖ ^ 2 ≤ ‖β₀‖ ^ 2 :=
    norm_transpose_toEuclideanLin_le_of_mul_eq_one hVtV β₀
  obtain ⟨hint_norm2, hint_val2⟩ :=
    integrable_and_integral_norm_toEuclideanLin_sq_gaussMat n₀ (d₀ - r) (Vᵀ.toEuclideanLin β₀)
  have hint_prod_g : Integrable g_bnd ((GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r))) :=
    (integrable_const _).add ((htr_fin.1.const_mul 4).mul_prod hint_norm2)
  have hval_le_C : ∫ q, g_bnd q ∂((GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r))) ≤ C := by
    have hval_g : ∫ q, g_bnd q ∂((GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r))) =
        6 * ‖β₀‖ ^ 2 + 4 * ((n₀ : ℝ) / ((r : ℝ) - (n₀ : ℝ) - 1)) *
          (‖Vᵀ.toEuclideanLin β₀‖ ^ 2 * (n₀ : ℝ)) := by
      dsimp only [g_bnd]
      rw [integral_fun_add (integrable_const _) ((htr_fin.1.const_mul 4).mul_prod hint_norm2),
        integral_const, integral_prod_mul (f := f₁) (g := f₂)]
      dsimp only [f₁, f₂]
      rw [integral_const_mul, htr_fin.2, hint_val2]; simp
    rw [hval_g]; dsimp only [C]
    have hr_pos : 0 < (r : ℝ) - (n₀ : ℝ) - 1 := by
      have : (n₀ : ℝ) + 2 ≤ r := by exact_mod_cast hr_ge
      linarith
    have hcoeff_nn : 0 ≤ 4 * ((n₀ : ℝ) / ((r : ℝ) - (n₀ : ℝ) - 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV_norm (Nat.cast_nonneg n₀))
      hcoeff_nn]
  have hg_nn : 0 ≤ᵐ[(GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r))] g_bnd := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := n₀) (n := r)
        (by omega))] with q hq
    have htr_nn : 0 ≤ ((q.1 * q.1ᵀ)⁻¹).trace :=
      Finset.sum_nonneg fun i _ ↦ hq.inv.posSemidef.diag_nonneg
    dsimp only [g_bnd, f₁, f₂]; positivity
  calc ∫⁻ X, ENNReal.ofReal (‖(Xᵀ * schurA11 X W * X +
          Wᵀ * schurA21 X W * X - 1).toEuclideanLin β₀‖ ^ 2) ∂GaussMat n₀ d₀
      ≤ ∫⁻ X, ENNReal.ofReal (g_bnd (X * U, X * V)) ∂GaussMat n₀ d₀ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hS_ae] with X hXU
        exact ENNReal.ofReal_le_ofReal
          (schur_pointwise_bound β₀ hWW_unit hUUt hVVt' hUtU hXU)
    _ = ∫⁻ q, ENNReal.ofReal (g_bnd q) ∂((GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r))) := by
        rw [← (hmp_mat n₀).map_eq, lintegral_map hg_meas.ennreal_ofReal (hmp_mat n₀).measurable]
    _ = ENNReal.ofReal (∫ q, g_bnd q ∂((GaussMat n₀ r).prod (GaussMat n₀ (d₀ - r)))) :=
        (ofReal_integral_eq_lintegral_ofReal hint_prod_g hg_nn).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hval_le_C

/-- Integrability of the Schur-complement bias integrand in the augmented overparameterized regime
$n_0 \le n$ and $n + 2 \le d_0$. -/
theorem integrable_schur_bias_of_ge_n0 {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) :
    Integrable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦
        ‖(p.1ᵀ * schurA11 p.1 p.2 * p.1 +
          p.2ᵀ * schurA21 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)) := by
  let f : DesignPair n₀ d₀ n → ℝ := fun p ↦
    ‖(p.1ᵀ * schurA11 p.1 p.2 * p.1 + p.2ᵀ * schurA21 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2
  have hA11 := measurable_schurA11_pair (n₀ := n₀) (d₀ := d₀) (n := n)
  have hA21 := measurable_schurA21_pair (n₀ := n₀) (d₀ := d₀) (n := n)
  have hX : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.1) := measurable_fst
  have hW : Measurable (fun p : DesignPair n₀ d₀ n ↦ p.2) := measurable_snd
  have hm_f : Measurable f :=
    ((continuous_norm.measurable.comp (measurable_toEuclideanLin_apply (v := fun _ ↦ β₀)
      (measurable_matrix_sub (measurable_matrix_add
        (measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose hX) hA11) hX)
        (measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose hW) hA21) hX))
        measurable_const) measurable_const)).pow_const 2)
  let r : ℕ := d₀ - (n - n₀)
  let C : ℝ := 6 * ‖β₀‖ ^ 2 +
    4 * ((n₀ : ℝ) / ((r : ℝ) - (n₀ : ℝ) - 1)) * (n₀ : ℝ) * ‖β₀‖ ^ 2
  have hae_W : ∀ᵐ W ∂GaussMat (n - n₀) d₀, (W * Wᵀ).PosDef :=
    TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := n - n₀) (n := d₀)
      (by omega)
  have hlt :
      ∫⁻ p : DesignPair n₀ d₀ n, ENNReal.ofReal (f p) ∂designProdMeasureSeq2 n₀ d₀ n < ⊤ := by
    rw [lintegral_prod_symm _ hm_f.ennreal_ofReal.aemeasurable]
    calc ∫⁻ W, ∫⁻ X, ENNReal.ofReal (f (X, W)) ∂GaussMat n₀ d₀ ∂GaussMat (n - n₀) d₀
        ≤ ∫⁻ _, ENNReal.ofReal C ∂GaussMat (n - n₀) d₀ :=
          lintegral_mono_ae (hae_W.mono fun W hW ↦ schur_slice_lintegral_le β₀ hn₀ hd₀ hW)
      _ = ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hm_f.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ sq_nonneg _)]
  exact hlt

private lemma schur_pair {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) :
    Integrable
        (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq2 n₀ d₀ n σ) ∧
      testErrorSeq2 n₀ d₀ n β₀ σ =
        σ ^ 2 +
          (∫ p, ‖(p.1ᵀ * schurA11 p.1 p.2 * p.1 +
            p.2ᵀ * schurA21 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2
            ∂designProdMeasureSeq2 n₀ d₀ n) +
          σ ^ 2 *
            (∫ p, (schurA11 p.1 p.2 * p.1 * p.1ᵀ * schurA11 p.1 p.2 +
              (schurA21 p.1 p.2)ᵀ * p.2 * p.1ᵀ * schurA11 p.1 p.2 +
              schurA11 p.1 p.2 * p.1 * p.2ᵀ * schurA21 p.1 p.2 +
              (schurA21 p.1 p.2)ᵀ * p.2 * p.2ᵀ * schurA21 p.1 p.2).trace
              ∂designProdMeasureSeq2 n₀ d₀ n) := by
  have hnd₀ : n ≤ d₀ := by omega
  have hbias := integrable_schur_bias_of_ge_n0 β₀ hn₀ hd₀
  have htr := integrable_schur_trace_of_ge_n0 (n₀ := n₀) (d₀ := d₀) (n := n) hn₀ hd₀
  have hae : (fun p : DesignPair n₀ d₀ n ↦ σ ^ 2 +
      ‖(p.1ᵀ * schurA11 p.1 p.2 * p.1 + p.2ᵀ * schurA21 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2 +
      σ ^ 2 * (schurA11 p.1 p.2 * p.1 * p.1ᵀ * schurA11 p.1 p.2 +
        (schurA21 p.1 p.2)ᵀ * p.2 * p.1ᵀ * schurA11 p.1 p.2 +
        schurA11 p.1 p.2 * p.1 * p.2ᵀ * schurA21 p.1 p.2 +
        (schurA21 p.1 p.2)ᵀ * p.2 * p.2ᵀ * schurA21 p.1 p.2).trace) =ᵐ[
      designProdMeasureSeq2 n₀ d₀ n]
      partlyCondSeq2 β₀ σ := by
    filter_upwards [ae_posDef_schur_blocks_of_ge_n0 hn₀ hnd₀] with p ⟨_, _, hWW, hS⟩
    dsimp only [partlyCondSeq2]
    rw [estimatorMatrixSeq2_eq_schur p.1 p.2 hn₀ hnd₀ hWW hS, Matrix.add_mul,
      (schur_gram_eq p.1 p.2 hWW hS).1]
  have hpartly : Integrable (partlyCondSeq2 (n₀ := n₀) (d₀ := d₀) (n := n) β₀ σ)
      (designProdMeasureSeq2 n₀ d₀ n) :=
    ((integrable_fun_add (integrable_fun_add (integrable_const _) hbias)
      (htr.const_mul _)).congr hae)
  have hmain := testErrorSeq2_eq_of_integrable_partlyCond hpartly
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2.1, ← integral_congr_ae hae,
    integral_fun_add (integrable_fun_add (integrable_const _) hbias) (htr.const_mul _),
    integral_fun_add (integrable_const _) hbias, integral_const, integral_const_mul]
  simp

/-- Integrability of the conditional test error on `trainMeasureSeq2 n₀ d₀ n σ` in the augmented
overparameterized regime $n_0 \le n$ and $n + 2 \le d_0$. -/
theorem integrable_condTestErrorSeq2_of_ge_n0_of_le {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) :
    Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ) :=
  (schur_pair β₀ σ hn₀ hd₀).1

/-- Exact Schur-complement real-valued Sequence II test-error formula in the augmented
overparameterized regime $n_0 \le n$ and $n + 2 \le d_0$. -/
theorem testErrorSeq2_eq_schur_of_ge_n0 {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) :
    let μ₂ := (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀)
    testErrorSeq2 n₀ d₀ n β₀ σ =
      σ ^ 2 +
        (∫ p, ‖(p.1ᵀ * schurA11 p.1 p.2 * p.1 +
          p.2ᵀ * schurA21 p.1 p.2 * p.1 - 1).toEuclideanLin β₀‖ ^ 2 ∂μ₂) +
        σ ^ 2 *
          (∫ p, (schurA11 p.1 p.2 * p.1 * p.1ᵀ * schurA11 p.1 p.2 +
            (schurA21 p.1 p.2)ᵀ * p.2 * p.1ᵀ * schurA11 p.1 p.2 +
            schurA11 p.1 p.2 * p.1 * p.2ᵀ * schurA21 p.1 p.2 +
            (schurA21 p.1 p.2)ᵀ * p.2 * p.2ᵀ * schurA21 p.1 p.2).trace ∂μ₂) :=
  (schur_pair β₀ σ hn₀ hd₀).2

/-- Extended-nonnegative Sequence II test error agrees with `ENNReal.ofReal (testErrorSeq2 ...)` in
the augmented overparameterized regime $n_0 \le n$ and $n + 2 \le d_0$. -/
theorem testErrorENNRealSeq2_of_ge_n0_of_le {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n₀ ≤ n) (hd₀ : n + 2 ≤ d₀) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (testErrorSeq2 n₀ d₀ n β₀ σ) :=
  testErrorENNRealSeq2_eq_ofReal_of_integrable
    (integrable_condTestErrorSeq2_of_ge_n0_of_le β₀ σ hn₀ hd₀)

end Papers.arxiv_2408_07914

end
