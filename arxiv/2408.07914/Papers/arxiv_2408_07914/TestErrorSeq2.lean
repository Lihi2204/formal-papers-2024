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
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Test Error under Sequence II: Null Model, Truncated Regimes, and Interpolation Blow-Up

This module formalizes in Lean under standard Lean axioms the null-model and truncated-sample
finite-sample test-error characterizations under Sequence II (adding zero-response Gaussian noise
observations) from Section 3.2 (`\label{thrm_seq2}`) of Insha Ullah and A. H. Welsh, *On the
effect of noise on fitting linear regression models* (`arXiv:2408.07914v1`, `JASA-v3.tex`):

1. **Null model ($n = 0$)**: `testErrorSeq2_zero` and `testErrorENNRealSeq2_zero`.
2. **Truncated regimes ($n \le n_0$)**: exact closed-form expectations in the overparameterized
   regime $n + 2 \le d_0$ (`integrable_condTestErrorSeq2_of_le_n0_of_le`,
   `testErrorSeq2_of_le_n0_of_le`, `testErrorENNRealSeq2_of_le_n0_of_le`) and underparameterized OLS
   regime $d_0 + 2 \le n$ (`integrable_condTestErrorSeq2_of_le_n0_of_ge`,
   `testErrorSeq2_of_le_n0_of_ge`, `testErrorENNRealSeq2_of_le_n0_of_ge`).
3. **Interpolation threshold blow-up ($n \in \{d_0 - 1, d_0, d_0 + 1\}$)**: divergence to $\infty$
   when $1 \le n$, $1 \le n_0$, $1 \le d_0$, and $\sigma \ne 0$
   (`testErrorENNRealSeq2_eq_top_of_pos`, `testErrorENNRealSeq2_eq_top`), covering both truncated
   ($n \le n_0$) and augmented ($n_0 \le n$) sample sizes.

(The augmented Schur-complement, augmented OLS, and large-$n$ Theorem 3.3 asymptotics appear in
`Papers.«arxiv-2408.07914».TestErrorSeq2Asymptotics`.)

## Main declarations

* `Papers.«arxiv-2408.07914».testErrorSeq2_zero`, `testErrorENNRealSeq2_zero`.
* `Papers.«arxiv-2408.07914».testErrorSeq2_of_le_n0_of_le`, `testErrorSeq2_of_le_n0_of_ge`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_of_le_n0_of_le`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_of_le_n0_of_ge`.
* `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_eq_top_of_pos`,
  `Papers.«arxiv-2408.07914».testErrorENNRealSeq2_eq_top`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.2
  (`\label{thrm_seq2}`, lines 531–557).
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Measurability, noise integration, and Wishart trace helpers -/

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

private lemma integrable_and_integral_trace_inv_transpose_mul {m k : ℕ} (hkm : k + 2 ≤ m) :
    Integrable (fun D : Matrix (Fin m) (Fin k) ℝ ↦ ((Dᵀ * D)⁻¹).trace) (GaussMat m k) ∧
      ∫ D : Matrix (Fin m) (Fin k) ℝ, ((Dᵀ * D)⁻¹).trace ∂GaussMat m k =
        (k : ℝ) / ((m : ℝ) - (k : ℝ) - 1) := by
  have h := integrable_and_integral_trace_inv_mul_transpose hkm
  have hmp : MeasurePreserving Matrix.transpose (GaussMat m k) (GaussMat k m) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix m k⟩
  refine ⟨by simpa [Function.comp_def] using integrable_comp_mp h.1 hmp, ?_⟩
  have hm_f : Measurable (fun A : Matrix (Fin k) (Fin m) ℝ ↦ ((A * Aᵀ)⁻¹).trace) :=
    measurable_matrix_trace (measurable_matrix_inv.comp
      (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id)))
  rw [← h.2, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_f.aestronglyMeasurable]
  simp only [Matrix.transpose_transpose]

private def swapPermMatrix {k : ℕ} (i j : Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ if a = Equiv.swap i j b then 1 else 0

private lemma swapPermMatrix_props {k : ℕ} (i j : Fin k) :
    (swapPermMatrix i j)ᵀ = swapPermMatrix i j ∧
      (swapPermMatrix i j)ᵀ * swapPermMatrix i j = 1 ∧
      swapPermMatrix i j * swapPermMatrix i j = 1 ∧
      (swapPermMatrix i j)⁻¹ = swapPermMatrix i j := by
  have hQt : (swapPermMatrix i j)ᵀ = swapPermMatrix i j := by
    ext a b; simp only [swapPermMatrix, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : b = Equiv.swap i j a
    · have h' : a = Equiv.swap i j b := by rw [h]; exact (Equiv.swap_apply_self i j a).symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn)]
    · have h' : a ≠ Equiv.swap i j b := fun ha ↦
        h (by rw [ha]; exact (Equiv.swap_apply_self i j b).symm)
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h')]
  have hQtQ : (swapPermMatrix i j)ᵀ * swapPermMatrix i j = 1 := by
    ext a b
    simp only [swapPermMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [(Equiv.swap i j).injective.ne hab, hab]
    · intro s _ hs; simp [hs]
    · simp
  have hQQ : swapPermMatrix i j * swapPermMatrix i j = 1 := by simpa only [hQt] using hQtQ
  have hdet : IsUnit (swapPermMatrix i j).det := by
    have hu : IsUnit ((swapPermMatrix i j)ᵀ * swapPermMatrix i j).det := by
      rw [hQtQ, Matrix.det_one]; exact isUnit_one
    rw [Matrix.det_mul, Matrix.det_transpose] at hu; exact isUnit_of_mul_isUnit_left hu
  refine ⟨hQt, hQtQ, hQQ, ?_⟩
  calc (swapPermMatrix i j)⁻¹
      = (swapPermMatrix i j)⁻¹ * (swapPermMatrix i j * swapPermMatrix i j) := by
        rw [hQQ, Matrix.mul_one]
    _ = swapPermMatrix i j := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]

private lemma exists_unit_orthogonal_map {N : ℕ} (u w : EuclideanSpace ℝ (Fin N))
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : Matrix (Fin N) (Fin N) ℝ, Rᵀ * R = 1 ∧ R.toEuclideanLin w = u := by
  by_cases h : u = w
  · subst h; exact ⟨1, by simp, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]⟩
  · let z : EuclideanSpace ℝ (Fin N) := u - w
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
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
    let c : ℝ := 2 / ‖z‖ ^ 2
    let R : Matrix (Fin N) (Fin N) ℝ := 1 - c • P
    have hRtR : Rᵀ * R = 1 := by
      rw [show Rᵀ = R by simp [R, hPt]]; dsimp only [R]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hPP, smul_smul,
        show c * c * ‖z‖ ^ 2 = 2 * c by dsimp [c]; field_simp [hz_pos.ne'], two_mul, add_smul]; abel
    refine ⟨R, hRtR, ?_⟩
    ext i; change (R *ᵥ w.ofLp) i = u i
    have hRw : (R *ᵥ w.ofLp) i = w i - c * ∑ j : Fin N, z i * z j * w j := by
      simp only [R, P, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_zw : ∑ j : Fin N, z i * z j * w j = z i * ⟪z, w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hRw, hsum_zw, show c * (z i * ⟪z, w⟫_ℝ) = -z i by
      rw [hzw]; dsimp [c]; field_simp [hz_pos.ne', hnz]]; simp [z]

/-! ### 2. Null model ($n = 0$) -/

private lemma partlyCondSeq2_zero_eq (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    partlyCondSeq2 (n₀ := n₀) (d₀ := d₀) (n := 0) β₀ σ = fun _ ↦ σ ^ 2 + ‖β₀‖ ^ 2 := by
  funext p; dsimp only [partlyCondSeq2]
  have hM0 : estimatorMatrixSeq2 p.1 p.2 = 0 := by
    rw [estimatorMatrixSeq2_of_le p.1 p.2 (Nat.zero_le d₀)]; ext j k; simp [Matrix.mul_apply]
  rw [hM0]
  have hv : ((0 : Matrix (Fin d₀) (Fin n₀) ℝ) * p.1 - 1).toEuclideanLin β₀ = -β₀ := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hv, norm_neg]; simp

/-- At $n = 0$, the unconditional real-valued Sequence II test error equals the null-model risk
$\sigma^2 + \|\boldsymbol{\beta}_0\|^2$. -/
theorem testErrorSeq2_zero (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorSeq2 n₀ d₀ 0 β₀ σ = σ ^ 2 + ‖β₀‖ ^ 2 := by
  have hpartly := partlyCondSeq2_zero_eq n₀ d₀ β₀ σ
  have h := testErrorSeq2_eq_of_integrable_partlyCond (n₀ := n₀) (d₀ := d₀) (n := 0)
    (β₀ := β₀) (σ := σ) (by rw [hpartly]; exact integrable_const _)
  rw [h.2.1, hpartly, integral_const]; simp

/-- At $n = 0$, the extended-nonnegative Sequence II test error equals
`ENNReal.ofReal (σ ^ 2 + ‖β₀‖ ^ 2)`. -/
theorem testErrorENNRealSeq2_zero (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq2 n₀ d₀ 0 β₀ σ = ENNReal.ofReal (σ ^ 2 + ‖β₀‖ ^ 2) := by
  have hpartly := partlyCondSeq2_zero_eq n₀ d₀ β₀ σ
  have h := testErrorSeq2_eq_of_integrable_partlyCond (n₀ := n₀) (d₀ := d₀) (n := 0)
    (β₀ := β₀) (σ := σ) (by rw [hpartly]; exact integrable_const _)
  rw [h.2.2, testErrorSeq2_zero]

/-! ### 3. Truncated regimes ($n \le n_0$) and interpolation threshold blow-up -/

private def truncatedCoreMatrix {d₀ n : ℕ} (D : Matrix (Fin n) (Fin d₀) ℝ) :
    Matrix (Fin d₀) (Fin n) ℝ :=
  if n ≤ d₀ then Dᵀ * (D * Dᵀ)⁻¹ else (Dᵀ * D)⁻¹ * Dᵀ

private lemma estimatorMatrixSeq2_eq_truncatedCore_mul {n₀ d₀ n : ℕ}
    (X : Matrix (Fin n₀) (Fin d₀) ℝ) (W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ) :
    estimatorMatrixSeq2 X W = truncatedCoreMatrix (designSeq2 X W) * rowProjectSeq2 n₀ n := by
  rw [estimatorMatrixSeq2_def]; dsimp only [truncatedCoreMatrix]; split_ifs <;> rfl

private lemma partlyCondSeq2_of_le_n0 {n₀ d₀ n : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (hn₀ : n ≤ n₀) (p : DesignPair n₀ d₀ n) :
    let D := designSeq2 p.1 p.2
    let N := truncatedCoreMatrix D
    partlyCondSeq2 β₀ σ p =
      σ ^ 2 + ‖(N * D - 1).toEuclideanLin β₀‖ ^ 2 + σ ^ 2 * (Nᵀ * N).trace := by
  intro D N
  have hPX : rowProjectSeq2 n₀ n * p.1 = D := by
    ext i j; have hi : i.1 < n₀ := lt_of_lt_of_le i.2 hn₀
    simp only [D, Matrix.mul_apply, rowProjectSeq2_apply, designSeq2_apply, hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro k _ hk; simp [show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    · simp
  have hPP : rowProjectSeq2 n₀ n * (rowProjectSeq2 n₀ n)ᵀ = 1 := by
    ext i r; have hi : i.1 < n₀ := lt_of_lt_of_le i.2 hn₀
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rowProjectSeq2_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · by_cases hir : i = r
      · subst hir; simp
      · simp [hir, show r.1 ≠ i.1 from fun h ↦ hir (Fin.ext h.symm)]
    · intro k _ hk; simp [show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    · simp
  dsimp only [partlyCondSeq2]; rw [estimatorMatrixSeq2_eq_truncatedCore_mul]
  change _ + ‖(N * rowProjectSeq2 n₀ n * p.1 - 1).toEuclideanLin β₀‖ ^ 2 +
      σ ^ 2 * ((N * rowProjectSeq2 n₀ n)ᵀ * (N * rowProjectSeq2 n₀ n)).trace = _
  rw [Matrix.mul_assoc N (rowProjectSeq2 n₀ n) p.1, hPX, Matrix.transpose_mul,
    Matrix.trace_mul_comm ((rowProjectSeq2 n₀ n)ᵀ * Nᵀ),
    Matrix.mul_assoc N (rowProjectSeq2 n₀ n) ((rowProjectSeq2 n₀ n)ᵀ * Nᵀ),
    ← Matrix.mul_assoc (rowProjectSeq2 n₀ n), hPP, Matrix.one_mul, Matrix.trace_mul_comm N Nᵀ]

private lemma norm_orthProj_compl_sq_eq {d₀ n : ℕ} {D : Matrix (Fin n) (Fin d₀) ℝ}
    (hD : (D * Dᵀ).PosDef) (v : EuclideanSpace ℝ (Fin d₀)) :
    let Q := (1 : Matrix (Fin d₀) (Fin d₀) ℝ) - Dᵀ * (D * Dᵀ)⁻¹ * D
    Qᵀ = Q ∧ Q * Q = Q ∧ Q.trace = (d₀ : ℝ) - (n : ℝ) ∧ ‖Q.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 ∧
      ‖(Dᵀ * (D * Dᵀ)⁻¹ * D).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  intro Q
  have hunit : IsUnit (D * Dᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hinv_symm : ((D * Dᵀ)⁻¹)ᵀ = (D * Dᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD.isHermitian.isSymm.eq]
  let P : Matrix (Fin d₀) (Fin d₀) ℝ := Dᵀ * (D * Dᵀ)⁻¹ * D
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul, hinv_symm, Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    calc Dᵀ * (D * Dᵀ)⁻¹ * D * (Dᵀ * (D * Dᵀ)⁻¹ * D)
        = Dᵀ * ((D * Dᵀ)⁻¹ * ((D * Dᵀ) * (D * Dᵀ)⁻¹)) * D := by simp only [Matrix.mul_assoc]
      _ = P := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  have hQ_symm : Qᵀ = Q := by simp [Q, P, hP_symm]
  have hQ_idem : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem]; abel
  have hQ_tr : Q.trace = (d₀ : ℝ) - (n : ℝ) := by
    dsimp only [Q]
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm (Dᵀ * (D * Dᵀ)⁻¹) D, ← Matrix.mul_assoc D Dᵀ,
      Matrix.mul_nonsing_inv _ hunit, Matrix.trace_one, Fintype.card_fin]
  have horth : ⟪P.toEuclideanLin v, Q.toEuclideanLin v⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_right, hQ_symm,
      show Q.toEuclideanLin (P.toEuclideanLin v) = (Q * P).toEuclideanLin v by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      show Q * P = 0 by change (1 - P) * P = 0; rw [Matrix.sub_mul, Matrix.one_mul, hP_idem]; abel]
    simp [Matrix.toEuclideanLin]
  have hsum : P.toEuclideanLin v + Q.toEuclideanLin v = v := by
    have : (P + Q).toEuclideanLin v = v := by
      rw [show P + Q = 1 by simp [Q, P]]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rwa [map_add] at this
  have hpyth : ‖v‖ ^ 2 = ‖P.toEuclideanLin v‖ ^ 2 + ‖Q.toEuclideanLin v‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth]; ring
  exact ⟨hQ_symm, hQ_idem, hQ_tr, by linarith [sq_nonneg ‖P.toEuclideanLin v‖],
    by linarith [sq_nonneg ‖Q.toEuclideanLin v‖]⟩

private lemma integral_bias_mul_transpose_stdGaussianMatrix {d₀ n : ℕ} (hd₀ : n ≤ d₀)
    (β₀ : EuclideanSpace ℝ (Fin d₀)) :
    Integrable (fun D : Matrix (Fin n) (Fin d₀) ℝ ↦
        ‖(Dᵀ * (D * Dᵀ)⁻¹ * D - 1).toEuclideanLin β₀‖ ^ 2) (GaussMat n d₀) ∧
      ∫ D : Matrix (Fin n) (Fin d₀) ℝ, ‖(Dᵀ * (D * Dᵀ)⁻¹ * D - 1).toEuclideanLin β₀‖ ^ 2
        ∂GaussMat n d₀ = ‖β₀‖ ^ 2 * (1 - (n : ℝ) / (d₀ : ℝ)) := by
  let Q : Matrix (Fin n) (Fin d₀) ℝ → Matrix (Fin d₀) (Fin d₀) ℝ := fun D ↦ 1 - Dᵀ * (D * Dᵀ)⁻¹ * D
  have hQ_meas : Measurable Q :=
    measurable_matrix_sub (A := fun _ ↦ (1 : Matrix (Fin d₀) (Fin d₀) ℝ)) measurable_const
      (measurable_matrix_mul
        (measurable_matrix_mul (measurable_matrix_transpose measurable_id)
          (measurable_matrix_inv.comp
            (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id))))
        measurable_id)
  have hfn_eq : (fun D : Matrix (Fin n) (Fin d₀) ℝ ↦
      ‖(Dᵀ * (D * Dᵀ)⁻¹ * D - 1).toEuclideanLin β₀‖ ^ 2) = fun D ↦ ‖(Q D).toEuclideanLin β₀‖ ^ 2 :=
    funext fun D ↦ by
      have h : (Dᵀ * (D * Dᵀ)⁻¹ * D - 1).toEuclideanLin β₀ = -((Q D).toEuclideanLin β₀) := by
        rw [show Dᵀ * (D * Dᵀ)⁻¹ * D - 1 = -Q D by simp [Q], map_neg, LinearMap.neg_apply]
      rw [h, norm_neg]
  have hae_pos := TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := n) (n := d₀)
    hd₀
  have hint_v : ∀ v : EuclideanSpace ℝ (Fin d₀),
      Integrable (fun D ↦ ‖(Q D).toEuclideanLin v‖ ^ 2) (GaussMat n d₀) := fun v ↦ by
    have hm : Measurable (fun D ↦ ‖(Q D).toEuclideanLin v‖ ^ 2) :=
      (continuous_norm.measurable.comp
        (measurable_toEuclideanLin_apply (v := fun _ ↦ v) hQ_meas measurable_const)).pow_const 2
    refine Integrable.mono' (integrable_const (‖v‖ ^ 2)) hm.aestronglyMeasurable ?_
    filter_upwards [hae_pos] with D hD
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (norm_orthProj_compl_sq_eq hD v).2.2.2.1
  rw [hfn_eq]; refine ⟨hint_v β₀, ?_⟩
  by_cases hβ₀ : β₀ = 0
  · subst hβ₀; simp [Matrix.toEuclideanLin]
  · have hnorm_pos : 0 < ‖β₀‖ := norm_pos_iff.mpr hβ₀
    have hd₀_pos : 1 ≤ d₀ := by
      by_contra h0; have : d₀ = 0 := by omega
      subst this; exact hβ₀ (Subsingleton.elim _ _)
    have horth_inv : ∀ (R : Matrix (Fin d₀) (Fin d₀) ℝ) (v : EuclideanSpace ℝ (Fin d₀)),
        Rᵀ * R = 1 → ∫ D, ‖(Q D).toEuclideanLin (R.toEuclideanLin v)‖ ^ 2 ∂GaussMat n d₀ =
          ∫ D, ‖(Q D).toEuclideanLin v‖ ^ 2 ∂GaussMat n d₀ := fun R v hRtR ↦ by
      have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hRtR
      have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n) hRtR
      have hm_v : Measurable (fun D ↦ ‖(Q D).toEuclideanLin v‖ ^ 2) :=
        (continuous_norm.measurable.comp
          (measurable_toEuclideanLin_apply (v := fun _ ↦ v) hQ_meas measurable_const)).pow_const 2
      conv_rhs =>
        dsimp only [GaussMat]
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_v.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun D ↦ ?_); dsimp only
      have hQDR : Q (D * R) = Rᵀ * Q D * R := by
        dsimp only [Q]
        have hDD : (D * R) * (D * R)ᵀ = D * Dᵀ := by
          rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D R Rᵀ, hRRt,
            Matrix.mul_one]
        rw [hDD, Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hRtR]
        simp only [Matrix.mul_assoc]
      have hiso : ∀ w : EuclideanSpace ℝ (Fin d₀), ‖Rᵀ.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, Matrix.transpose_transpose]
        have h : R.toEuclideanLin (Rᵀ.toEuclideanLin w) = (R * Rᵀ).toEuclideanLin w := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [h, hRRt, ← real_inner_self_eq_norm_sq]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hassoc : (Rᵀ * Q D * R).toEuclideanLin v =
          Rᵀ.toEuclideanLin ((Q D).toEuclideanLin (R.toEuclideanLin v)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      rw [hQDR, hassoc, hiso]
    let e : Fin d₀ → EuclideanSpace ℝ (Fin d₀) := fun j ↦ EuclideanSpace.single j 1
    let u₀ : EuclideanSpace ℝ (Fin d₀) := (‖β₀‖⁻¹) • β₀
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨R₀, hR₀tR₀, hR₀e⟩ := exists_unit_orthogonal_map u₀ (e ⟨0, hd₀_pos⟩) hu₀ (by simp [e])
    have hβ_eq : β₀ = ‖β₀‖ • R₀.toEuclideanLin (e ⟨0, hd₀_pos⟩) := by
      rw [hR₀e]; simp [u₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hdiag_entry : ∀ j : Fin d₀, ∫ D, ‖(Q D).toEuclideanLin (e j)‖ ^ 2 ∂GaussMat n d₀ =
        ∫ D, ‖(Q D).toEuclideanLin (e ⟨0, hd₀_pos⟩)‖ ^ 2 ∂GaussMat n d₀ := fun j ↦ by
      obtain ⟨Rj, hRjtRj, hRje⟩ := exists_unit_orthogonal_map (e j) (e ⟨0, hd₀_pos⟩)
        (by simp [e]) (by simp [e])
      rw [← hRje, horth_inv Rj (e ⟨0, hd₀_pos⟩) hRjtRj]
    have hsum_e : ∑ j : Fin d₀, ∫ D, ‖(Q D).toEuclideanLin (e j)‖ ^ 2 ∂GaussMat n d₀ =
        (d₀ : ℝ) - (n : ℝ) := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_v (e j)]
      have hae_sum : ∀ᵐ D ∂GaussMat n d₀,
          (∑ j : Fin d₀, ‖(Q D).toEuclideanLin (e j)‖ ^ 2) = (d₀ : ℝ) - (n : ℝ) := by
        filter_upwards [hae_pos] with D hD
        have hQprop := norm_orthProj_compl_sq_eq hD 0
        have hcol : ∀ j : Fin d₀,
            ‖(Q D).toEuclideanLin (e j)‖ ^ 2 = ((Q D)ᵀ * Q D) j j := fun j ↦ by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hei : ((Q D).toEuclideanLin (e j)) i = Q D i j := by
            change ((Q D) *ᵥ (e j).ofLp) i = Q D i j; simp [e, Matrix.mulVec, dotProduct]
          rw [hei, sq]
        have htr_Q : ∑ j : Fin d₀, ((Q D)ᵀ * Q D) j j = (Q D).trace := by
          rw [hQprop.1, hQprop.2.1]; rfl
        simp_rw [hcol]; rw [htr_Q, hQprop.2.2.1]
      rw [integral_congr_ae hae_sum, integral_const]; simp
    have hc_val : ∫ D, ‖(Q D).toEuclideanLin (e ⟨0, hd₀_pos⟩)‖ ^ 2 ∂GaussMat n d₀ =
        1 - (n : ℝ) / (d₀ : ℝ) := by
      simp_rw [hdiag_entry] at hsum_e
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_e
      have hd₀_ne : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← show ((d₀ : ℝ) - (n : ℝ)) / (d₀ : ℝ) = 1 - (n : ℝ) / (d₀ : ℝ) by
        rw [sub_div, div_self hd₀_ne], eq_div_iff_mul_eq hd₀_ne, mul_comm]; exact hsum_e
    have hsmul_fn : (fun D ↦ ‖(Q D).toEuclideanLin β₀‖ ^ 2) =
        fun D ↦ ‖β₀‖ ^ 2 * ‖(Q D).toEuclideanLin (R₀.toEuclideanLin (e ⟨0, hd₀_pos⟩))‖ ^ 2 := by
      funext D; conv_lhs => rw [hβ_eq]
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsmul_fn, integral_const_mul, horth_inv R₀ (e ⟨0, hd₀_pos⟩) hR₀tR₀, hc_val]

private lemma truncated_overparam_pair {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : n + 2 ≤ d₀) :
    Integrable (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq2 n₀ d₀ n σ) ∧
      testErrorSeq2 n₀ d₀ n β₀ σ =
        ‖β₀‖ ^ 2 * (1 - (n : ℝ) / (d₀ : ℝ)) + σ ^ 2 * (1 + (n : ℝ) / ((d₀ : ℝ) - 1 - (n : ℝ))) := by
  have hnd₀ : n ≤ d₀ := by omega
  have hbias := integral_bias_mul_transpose_stdGaussianMatrix hnd₀ β₀
  have htr := integrable_and_integral_trace_inv_mul_transpose hd₀
  let g : Matrix (Fin n) (Fin d₀) ℝ → ℝ := fun D ↦
    σ ^ 2 + ‖(Dᵀ * (D * Dᵀ)⁻¹ * D - 1).toEuclideanLin β₀‖ ^ 2 + σ ^ 2 * ((D * Dᵀ)⁻¹).trace
  have hid_m : Measurable (fun D : Matrix (Fin n) (Fin d₀) ℝ ↦ D) := measurable_id
  have hDt_m := measurable_matrix_transpose hid_m
  have hinv_m := measurable_matrix_inv.comp (measurable_matrix_mul hid_m hDt_m)
  have hg_meas : Measurable g :=
    (measurable_const.add ((continuous_norm.measurable.comp
      (measurable_toEuclideanLin_apply (v := fun _ ↦ β₀)
        (measurable_matrix_sub (B := fun _ ↦ (1 : Matrix (Fin d₀) (Fin d₀) ℝ))
          (measurable_matrix_mul (measurable_matrix_mul hDt_m hinv_m) hid_m) measurable_const)
        measurable_const)).pow_const 2)).add (measurable_const.mul (measurable_matrix_trace hinv_m))
  have hg_int : Integrable g (GaussMat n d₀) :=
    integrable_fun_add (integrable_fun_add (integrable_const (σ ^ 2)) hbias.1)
      (htr.1.const_mul (σ ^ 2))
  have hmp := measurePreserving_designSeq2 n₀ d₀ n
  have hae_eq : (fun p ↦ g (designSeq2 p.1 p.2)) =ᵐ[designProdMeasureSeq2 n₀ d₀ n]
      partlyCondSeq2 β₀ σ := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hnd₀)] with p hD
    rw [partlyCondSeq2_of_le_n0 β₀ σ hn₀ p]
    dsimp only [truncatedCoreMatrix, g]; simp only [hnd₀, ↓reduceIte]
    have hpinv := TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hD
    rw [show (let D := designSeq2 p.1 p.2; (Dᵀ * (D * Dᵀ)⁻¹)ᵀ * (Dᵀ * (D * Dᵀ)⁻¹)) =
        (designSeq2 p.1 p.2 * (designSeq2 p.1 p.2)ᵀ)⁻¹ by simpa only [hpinv.2.1] using hpinv.2.2.2]
  have hmain := testErrorSeq2_eq_of_integrable_partlyCond ((integrable_comp_mp hg_int hmp).congr
    hae_eq)
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2.1, ← integral_congr_ae hae_eq,
    show ∫ p, g (designSeq2 p.1 p.2) ∂designProdMeasureSeq2 n₀ d₀ n = ∫ D, g D ∂GaussMat n d₀ by
      dsimp only [GaussMat]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]]
  dsimp only [g]
  rw [integral_fun_add (integrable_fun_add (integrable_const _) hbias.1) (htr.1.const_mul _),
    integral_fun_add (integrable_const _) hbias.1, integral_const, hbias.2, integral_const_mul,
    htr.2]
  simp only [probReal_univ, one_smul, show (d₀ : ℝ) - (n : ℝ) - 1 = (d₀ : ℝ) - 1 - n by ring]; ring

/-- Integrability of the conditional test error on `trainMeasureSeq2 n₀ d₀ n σ` in the truncated
overparameterized regime $n \le n_0$ and $n + 2 \le d_0$. -/
theorem integrable_condTestErrorSeq2_of_le_n0_of_le {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : n + 2 ≤ d₀) :
    Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ) :=
  (truncated_overparam_pair β₀ σ hn₀ hd₀).1

/-- Exact closed-form Sequence II test error in the truncated overparameterized regime
$n \le n_0$ and $n + 2 \le d_0$:
$R_{(n)} = \|\boldsymbol{\beta}_0\|^2 (1 - n / d_0) + \sigma^2 (1 + n / (d_0 - 1 - n))$. -/
theorem testErrorSeq2_of_le_n0_of_le {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : n + 2 ≤ d₀) :
    testErrorSeq2 n₀ d₀ n β₀ σ =
      ‖β₀‖ ^ 2 * (1 - (n : ℝ) / (d₀ : ℝ)) +
        σ ^ 2 * (1 + (n : ℝ) / ((d₀ : ℝ) - 1 - (n : ℝ))) :=
  (truncated_overparam_pair β₀ σ hn₀ hd₀).2

/-- Extended-nonnegative Sequence II test error in the truncated overparameterized regime
$n \le n_0$ and $n + 2 \le d_0$. -/
theorem testErrorENNRealSeq2_of_le_n0_of_le {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : n + 2 ≤ d₀) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (testErrorSeq2 n₀ d₀ n β₀ σ) :=
  testErrorENNRealSeq2_eq_ofReal_of_integrable (integrable_condTestErrorSeq2_of_le_n0_of_le β₀ σ
    hn₀ hd₀)

private lemma ae_posDef_transpose_mul_stdGaussianMatrix {n d₀ : ℕ} (hd₀ : d₀ ≤ n) :
    ∀ᵐ D ∂GaussMat n d₀, (Dᵀ * D).PosDef := by
  have hmp : MeasurePreserving Matrix.transpose (GaussMat n d₀) (GaussMat d₀ n) :=
    ⟨measurable_matrix_transpose measurable_id,
      TauCeti.Probability.map_transpose_stdGaussianMatrix n d₀⟩
  simpa using hmp.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hd₀)

private lemma ols_core_gram_trace_of_posDef {n d₀ : ℕ} {D : Matrix (Fin n) (Fin d₀) ℝ}
    (hD : (Dᵀ * D).PosDef) :
    (Dᵀ * D)⁻¹ * Dᵀ * D = 1 ∧
      (((Dᵀ * D)⁻¹ * Dᵀ)ᵀ * ((Dᵀ * D)⁻¹ * Dᵀ)).trace = ((Dᵀ * D)⁻¹).trace := by
  have hunit : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hinv_symm : ((Dᵀ * D)⁻¹)ᵀ = (Dᵀ * D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD.isHermitian.isSymm.eq]
  refine ⟨by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit], ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm,
    Matrix.trace_mul_comm (D * (Dᵀ * D)⁻¹), ← Matrix.mul_assoc,
    Matrix.mul_assoc (Dᵀ * D)⁻¹ Dᵀ D, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private lemma truncated_ols_pair {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : d₀ + 2 ≤ n) :
    Integrable (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        (trainMeasureSeq2 n₀ d₀ n σ) ∧
      testErrorSeq2 n₀ d₀ n β₀ σ = σ ^ 2 * (1 + (d₀ : ℝ) / ((n : ℝ) - (d₀ : ℝ) - 1)) := by
  have hlt : d₀ < n := by omega
  have hnot_le : ¬ (n ≤ d₀) := not_le.mpr hlt
  have htr := integrable_and_integral_trace_inv_transpose_mul hd₀
  let g : Matrix (Fin n) (Fin d₀) ℝ → ℝ := fun D ↦ σ ^ 2 + σ ^ 2 * ((Dᵀ * D)⁻¹).trace
  have hg_meas : Measurable g :=
    measurable_const.add (measurable_const.mul (measurable_matrix_trace
      (measurable_matrix_inv.comp
        (measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_id))))
  have hg_int : Integrable g (GaussMat n d₀) :=
    integrable_fun_add (integrable_const (σ ^ 2)) (htr.1.const_mul (σ ^ 2))
  have hmp := measurePreserving_designSeq2 n₀ d₀ n
  have hae_eq : (fun p ↦ g (designSeq2 p.1 p.2)) =ᵐ[designProdMeasureSeq2 n₀ d₀ n]
      partlyCondSeq2 β₀ σ := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (ae_posDef_transpose_mul_stdGaussianMatrix hlt.le)] with p hD
    rw [partlyCondSeq2_of_le_n0 β₀ σ hn₀ p]; dsimp only [truncatedCoreMatrix, g]
    simp only [hnot_le, ↓reduceIte]; have hols := ols_core_gram_trace_of_posDef hD
    rw [hols.1, sub_self, hols.2]; simp [Matrix.toEuclideanLin]
  have hmain := testErrorSeq2_eq_of_integrable_partlyCond ((integrable_comp_mp hg_int hmp).congr
    hae_eq)
  refine ⟨hmain.1, ?_⟩
  rw [hmain.2.1, ← integral_congr_ae hae_eq,
    show ∫ p, g (designSeq2 p.1 p.2) ∂designProdMeasureSeq2 n₀ d₀ n = ∫ D, g D ∂GaussMat n d₀ by
      dsimp only [GaussMat]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]]
  dsimp only [g]
  rw [integral_fun_add (integrable_const _) (htr.1.const_mul _), integral_const, integral_const_mul,
    htr.2]
  simp only [probReal_univ, one_smul]; ring

/-- Integrability of the conditional test error on `trainMeasureSeq2 n₀ d₀ n σ` in the truncated
underparameterized OLS regime $n \le n_0$ and $d_0 + 2 \le n$. -/
theorem integrable_condTestErrorSeq2_of_le_n0_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : d₀ + 2 ≤ n) :
    Integrable
      (fun ω ↦ condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
      (trainMeasureSeq2 n₀ d₀ n σ) :=
  (truncated_ols_pair β₀ σ hn₀ hd₀).1

/-- Exact closed-form Sequence II test error in the truncated underparameterized OLS regime
$n \le n_0$ and $d_0 + 2 \le n$:
$R_{(n)} = \sigma^2 (1 + d_0 / (n - d_0 - 1))$. -/
theorem testErrorSeq2_of_le_n0_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : d₀ + 2 ≤ n) :
    testErrorSeq2 n₀ d₀ n β₀ σ = σ ^ 2 * (1 + (d₀ : ℝ) / ((n : ℝ) - (d₀ : ℝ) - 1)) :=
  (truncated_ols_pair β₀ σ hn₀ hd₀).2

/-- Extended-nonnegative Sequence II test error in the truncated underparameterized OLS regime
$n \le n_0$ and $d_0 + 2 \le n$. -/
theorem testErrorENNRealSeq2_of_le_n0_of_ge {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) (hn₀ : n ≤ n₀) (hd₀ : d₀ + 2 ≤ n) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ENNReal.ofReal (testErrorSeq2 n₀ d₀ n β₀ σ) :=
  testErrorENNRealSeq2_eq_ofReal_of_integrable (integrable_condTestErrorSeq2_of_le_n0_of_ge β₀ σ
    hn₀ hd₀)

private lemma abs_apply_le_trace_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (i j : Fin k) : |M i j| ≤ M.trace := by
  have hdiag : ∀ r : Fin k, 0 ≤ M r r := fun r ↦ hM.posSemidef.diag_nonneg
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag i)]
    exact Finset.single_le_sum (fun r _ ↦ hdiag r) (Finset.mem_univ i)
  · have hsymm : M j i = M i j := hM.isHermitian.isSymm.apply i j
    let u_pos : Fin k → ℝ := fun r ↦ (if r = i then 1 else 0) + (if r = j then 1 else 0)
    let u_neg : Fin k → ℝ := fun r ↦ (if r = i then 1 else 0) - (if r = j then 1 else 0)
    have hq_pos : 0 ≤ u_pos ⬝ᵥ (M *ᵥ u_pos) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u_pos
    have hq_neg : 0 ≤ u_neg ⬝ᵥ (M *ᵥ u_neg) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u_neg
    have hexp_pos : u_pos ⬝ᵥ (M *ᵥ u_pos) = M i i + M j j + 2 * M i j := by
      simp only [u_pos, dotProduct, Matrix.mulVec, add_mul, mul_add, Finset.sum_add_distrib,
        ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hsymm]; ring
    have hexp_neg : u_neg ⬝ᵥ (M *ᵥ u_neg) = M i i + M j j - 2 * M i j := by
      simp only [u_neg, dotProduct, Matrix.mulVec, sub_mul, mul_sub, Finset.sum_sub_distrib,
        ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hsymm]; ring
    have hi_le : M i i ≤ M.trace :=
      Finset.single_le_sum (f := M.diag) (fun r _ ↦ hdiag r) (Finset.mem_univ i)
    have hj_le : M j j ≤ M.trace :=
      Finset.single_le_sum (f := M.diag) (fun r _ ↦ hdiag r) (Finset.mem_univ j)
    rw [abs_le]; constructor <;> linarith

private lemma lintegral_trace_inv_mul_transpose_eq_top {k m : ℕ} (hk : 1 ≤ k)
    (h1 : k ≤ m) (h2 : m ≤ k + 1) :
    ∫⁻ D : Matrix (Fin k) (Fin m) ℝ, ENNReal.ofReal (((D * Dᵀ)⁻¹).trace) ∂GaussMat k m = ⊤ := by
  have hnot_id := TauCeti.Probability.not_integrable_id_inverseWishartMeasure (p := k) (n := m)
    (S := (1 : Matrix (Fin k) (Fin k) ℝ)) (by omega) Matrix.PosDef.one
    (by exact_mod_cast (by omega : (k : ℤ) - 1 < m)) (by exact_mod_cast h2)
  have hnot_tr_iw : ¬ Integrable (fun B : SymMat k ↦ (B : Matrix (Fin k) (Fin k) ℝ).trace)
      (TauCeti.Probability.inverseWishartMeasure (m : ℝ) 1) := fun htr ↦
    hnot_id <| TauCeti.integrable_iff_integrable_coe_apply.mpr fun i j ↦ by
      refine Integrable.mono' htr (selfAdjoint.measurable_coe_apply i j).aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_posDef_inverseWishartMeasure (m : ℝ)
        (1 : Matrix (Fin k) (Fin k) ℝ)] with B hB
      simpa [Real.norm_eq_abs] using abs_apply_le_trace_of_posDef hB i j
  have hmap_gram := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := k) (n := m) h1
  have hmeas_tr_sym : Measurable (fun B : SymMat k ↦ (B : Matrix (Fin k) (Fin k) ℝ).trace) :=
    Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  have hnot_D : ¬ Integrable (fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace)
      (GaussMat k m) := fun hD ↦ hnot_tr_iw <| by
    rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one, ← hmap_gram,
      Measure.map_map TauCeti.measurable_symmetricInv
        (TauCeti.Probability.measurable_gramSym k m),
      integrable_map_measure hmeas_tr_sym.aestronglyMeasurable
        (TauCeti.measurable_symmetricInv.comp
          (TauCeti.Probability.measurable_gramSym k m)).aemeasurable]
    exact hD.congr (ae_of_all _ fun D ↦ by
      simp [TauCeti.coe_symmetricInv, TauCeti.Probability.coe_gramSym])
  have hmeas_D : Measurable (fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace) :=
    measurable_matrix_trace (measurable_matrix_inv.comp
      (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id)))
  have hnn_D : 0 ≤ᵐ[GaussMat k m] fun D : Matrix (Fin k) (Fin m) ℝ ↦ ((D * Dᵀ)⁻¹).trace := by
    filter_upwards [TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix h1] with D hD
    exact Finset.sum_nonneg fun i _ ↦ hD.inv.posSemidef.diag_nonneg
  exact lintegral_ofReal_eq_top_of_not_integrable hmeas_D.aestronglyMeasurable hnn_D hnot_D

private lemma lintegral_truncatedCore_gram_trace_eq_top {d₀ n : ℕ}
    (hn_pos : 1 ≤ n) (hd₀_pos : 1 ≤ d₀) (hn : d₀ - 1 ≤ n ∧ n ≤ d₀ + 1) :
    ∫⁻ D : Matrix (Fin n) (Fin d₀) ℝ,
      ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D).trace)
      ∂GaussMat n d₀ = ⊤ := by
  by_cases hle : n ≤ d₀
  · have hae : ∀ᵐ D ∂GaussMat n d₀,
        ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D).trace) =
          ENNReal.ofReal (((D * Dᵀ)⁻¹).trace) := by
      filter_upwards [TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hle] with D hD
      dsimp only [truncatedCoreMatrix]; simp only [hle, ↓reduceIte]
      have hpinv := TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hD
      rw [show (Dᵀ * (D * Dᵀ)⁻¹)ᵀ * (Dᵀ * (D * Dᵀ)⁻¹) = (D * Dᵀ)⁻¹ by
        simpa only [hpinv.2.1] using hpinv.2.2.2]
    rw [lintegral_congr_ae hae]
    exact lintegral_trace_inv_mul_transpose_eq_top hn_pos hle (by omega)
  · have hlt : d₀ < n := Nat.lt_of_not_ge hle
    have hae : ∀ᵐ D ∂GaussMat n d₀,
        ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D).trace) =
          ENNReal.ofReal (((Dᵀ * D)⁻¹).trace) := by
      filter_upwards [ae_posDef_transpose_mul_stdGaussianMatrix hlt.le] with D hD
      dsimp only [truncatedCoreMatrix]; simp only [hle, ↓reduceIte]
      rw [(ols_core_gram_trace_of_posDef hD).2]
    rw [lintegral_congr_ae hae]
    have hmp : MeasurePreserving Matrix.transpose (GaussMat n d₀) (GaussMat d₀ n) :=
      ⟨measurable_matrix_transpose measurable_id,
        TauCeti.Probability.map_transpose_stdGaussianMatrix n d₀⟩
    have hm_inv : Measurable (fun A : Matrix (Fin d₀) (Fin n) ℝ ↦
        ENNReal.ofReal (((A * Aᵀ)⁻¹).trace)) :=
      (measurable_matrix_trace (measurable_matrix_inv.comp
        (measurable_matrix_mul measurable_id
          (measurable_matrix_transpose measurable_id)))).ennreal_ofReal
    rw [show ∫⁻ D : Matrix (Fin n) (Fin d₀) ℝ, ENNReal.ofReal (((Dᵀ * D)⁻¹).trace) ∂GaussMat n d₀ =
          ∫⁻ A : Matrix (Fin d₀) (Fin n) ℝ, ENNReal.ofReal (((A * Aᵀ)⁻¹).trace) ∂GaussMat d₀ n by
        rw [← hmp.map_eq, lintegral_map hm_inv hmp.measurable]; simp]
    exact lintegral_trace_inv_mul_transpose_eq_top hd₀_pos hlt.le hn.2

/-- Divergence of the Sequence II unconditional test error at and adjacent to the interpolation
threshold ($n \in \{d_0 - 1, d_0, d_0 + 1\}$) whenever $1 \le n$, $1 \le n_0$, $1 \le d_0$, and
$\sigma \ne 0$ (covering both truncated $n \le n_0$ and augmented $n_0 \le n$ sample sizes). -/
theorem testErrorENNRealSeq2_eq_top_of_pos {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) {σ : ℝ}
    (hn_pos : 1 ≤ n) (hn₀_pos : 1 ≤ n₀) (hd₀_pos : 1 ≤ d₀) (hσ : σ ≠ 0)
    (hn : d₀ - 1 ≤ n ∧ n ≤ d₀ + 1) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ⊤ := by
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let k₀ : Fin n₀ := ⟨0, hn₀_pos⟩
  have hmeas_N : Measurable (truncatedCoreMatrix (d₀ := d₀) (n := n)) := by
    by_cases hle : n ≤ d₀
    · rw [show (truncatedCoreMatrix (d₀ := d₀) (n := n)) = fun D ↦ Dᵀ * (D * Dᵀ)⁻¹ by
        funext D; unfold truncatedCoreMatrix; simp only [hle, ↓reduceIte]]
      exact measurable_matrix_mul (measurable_matrix_transpose measurable_id)
        (measurable_matrix_inv.comp
          (measurable_matrix_mul measurable_id (measurable_matrix_transpose measurable_id)))
    · rw [show (truncatedCoreMatrix (d₀ := d₀) (n := n)) = fun D ↦ (Dᵀ * D)⁻¹ * Dᵀ by
        funext D; unfold truncatedCoreMatrix; simp only [hle, ↓reduceIte]]
      exact measurable_matrix_mul (measurable_matrix_inv.comp
        (measurable_matrix_mul (measurable_matrix_transpose measurable_id) measurable_id))
        (measurable_matrix_transpose measurable_id)
  have hmeas_diag : ∀ r : Fin n, Measurable (fun D : Matrix (Fin n) (Fin d₀) ℝ ↦
      ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) r r)) := fun r ↦
    ((Matrix.measurable_apply (i := r) (j := r)).comp
      (measurable_matrix_mul (measurable_matrix_transpose hmeas_N) hmeas_N)).ennreal_ofReal
  have hdiag_symm : ∀ r : Fin n,
      ∫⁻ D : Matrix (Fin n) (Fin d₀) ℝ,
          ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) r r) ∂GaussMat n d₀ =
        ∫⁻ D : Matrix (Fin n) (Fin d₀) ℝ,
          ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) i₀ i₀)
          ∂GaussMat n d₀ := fun r ↦ by
    let Q := swapPermMatrix i₀ r
    have hQp := swapPermMatrix_props i₀ r
    have hmp := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := d₀) hQp.2.1
    have hN_QD : ∀ D : Matrix (Fin n) (Fin d₀) ℝ,
        truncatedCoreMatrix (Q * D) = truncatedCoreMatrix D * Q := fun D ↦ by
      unfold truncatedCoreMatrix; split_ifs with hle
      · have hinv : (Q * D * (Q * D)ᵀ)⁻¹ = Q * (D * Dᵀ)⁻¹ * Q := by
          rw [show Q * D * (Q * D)ᵀ = (Q * (D * Dᵀ)) * Q by
            simp [Q, Matrix.transpose_mul, hQp.1, Matrix.mul_assoc],
            Matrix.mul_inv_rev, Matrix.mul_inv_rev, hQp.2.2.2, Matrix.mul_assoc]
        rw [hinv, Matrix.transpose_mul, hQp.1]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q Q, hQp.2.2.1, Matrix.one_mul]
      · rw [show (Q * D)ᵀ * (Q * D) = Dᵀ * D by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQp.2.1,
              Matrix.one_mul],
          Matrix.transpose_mul, hQp.1, Matrix.mul_assoc]
    conv_rhs =>
      dsimp only [GaussMat]
      rw [← hmp.map_eq, lintegral_map (hmeas_diag i₀) hmp.measurable]
    refine lintegral_congr fun D ↦ ?_
    rw [hN_QD D, Matrix.transpose_mul, hQp.1]
    have hentry : (Q * (truncatedCoreMatrix D)ᵀ * (truncatedCoreMatrix D * Q)) i₀ i₀ =
        ((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) r r := by
      rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc (truncatedCoreMatrix D)ᵀ]
      have hQi0 : ∀ s : Fin n, Q i₀ s = if s = r then 1 else 0 := fun s ↦ by
        simp only [Q, swapPermMatrix, Matrix.of_apply]
        by_cases hsr : s = r
        · subst hsr; simp
        · have hne : i₀ ≠ Equiv.swap i₀ r s := fun h ↦ hsr <| by
            have := congrArg (Equiv.swap i₀ r) h; simpa using this.symm
          simp [hsr, hne]
      have hQti0 : ∀ t : Fin n, Q t i₀ = if t = r then 1 else 0 := fun t ↦ by
        simp [Q, swapPermMatrix]
      simp [Matrix.mul_apply, hQi0, hQti0]
    rw [hentry]
  have htop_i0 : ∫⁻ D : Matrix (Fin n) (Fin d₀) ℝ,
      ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) i₀ i₀)
      ∂GaussMat n d₀ = ⊤ := by
    have hsum_top := lintegral_truncatedCore_gram_trace_eq_top hn_pos hd₀_pos hn
    have htr_split : ∀ D : Matrix (Fin n) (Fin d₀) ℝ,
        ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D).trace) =
          ∑ r : Fin n, ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) r r) :=
      fun D ↦ by
        rw [Matrix.trace]; refine ENNReal.ofReal_sum_of_nonneg fun r _ ↦ ?_
        simp only [Matrix.diag_apply]
        rw [show ((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) r r =
          ∑ j : Fin d₀, (truncatedCoreMatrix D j r) ^ 2 by simp [Matrix.mul_apply, sq]]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp_rw [htr_split] at hsum_top
    rw [lintegral_finsetSum Finset.univ fun r _ ↦ hmeas_diag r] at hsum_top
    simp_rw [hdiag_symm] at hsum_top
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_top
    by_contra hne_top; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hne_top hsum_top
  have hpt_le : ∀ p : DesignPair n₀ d₀ n,
      ((truncatedCoreMatrix (designSeq2 p.1 p.2))ᵀ *
          truncatedCoreMatrix (designSeq2 p.1 p.2)) i₀ i₀ ≤
        ((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace := fun p ↦ by
    let N := truncatedCoreMatrix (designSeq2 p.1 p.2)
    have hcol0 : ∀ j : Fin d₀, estimatorMatrixSeq2 p.1 p.2 j k₀ = N j i₀ := fun j ↦ by
      rw [estimatorMatrixSeq2_eq_truncatedCore_mul, Matrix.mul_apply, Finset.sum_eq_single i₀]
      · simp [N, i₀, k₀]
      · intro i _ hi; simp [k₀, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · simp
    rw [show ((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace =
          ∑ k : Fin n₀, ∑ j : Fin d₀, (estimatorMatrixSeq2 p.1 p.2 j k) ^ 2 by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq],
      show (Nᵀ * N) i₀ i₀ = ∑ j : Fin d₀, (N j i₀) ^ 2 by simp [Matrix.mul_apply, sq]]
    calc ∑ j : Fin d₀, (N j i₀) ^ 2
        = ∑ j : Fin d₀, (estimatorMatrixSeq2 p.1 p.2 j k₀) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcol0 j]
      _ ≤ ∑ k : Fin n₀, ∑ j : Fin d₀, (estimatorMatrixSeq2 p.1 p.2 j k) ^ 2 :=
          Finset.single_le_sum
            (f := fun k : Fin n₀ ↦ ∑ j : Fin d₀, (estimatorMatrixSeq2 p.1 p.2 j k) ^ 2)
            (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
  have hmp_D := measurePreserving_designSeq2 n₀ d₀ n
  have htr_top : ∫⁻ p, ENNReal.ofReal
      (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace)
      ∂designProdMeasureSeq2 n₀ d₀ n = ⊤ := top_unique <| by
    calc (⊤ : ℝ≥0∞)
        = ∫⁻ D, ENNReal.ofReal (((truncatedCoreMatrix D)ᵀ * truncatedCoreMatrix D) i₀ i₀)
            ∂GaussMat n d₀ := htop_i0.symm
      _ = ∫⁻ p, ENNReal.ofReal (((truncatedCoreMatrix (designSeq2 p.1 p.2))ᵀ *
            truncatedCoreMatrix (designSeq2 p.1 p.2)) i₀ i₀)
            ∂designProdMeasureSeq2 n₀ d₀ n := by
          dsimp only [GaussMat]
          rw [← hmp_D.map_eq, lintegral_map (hmeas_diag i₀) hmp_D.measurable]
      _ ≤ ∫⁻ p, ENNReal.ofReal
            (((estimatorMatrixSeq2 p.1 p.2)ᵀ * estimatorMatrixSeq2 p.1 p.2).trace)
            ∂designProdMeasureSeq2 n₀ d₀ n :=
          lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hpt_le p)
  rw [testErrorENNRealSeq2_eq_split, htr_top]
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hσ)).ne', add_top]

/-- Divergence of the Sequence II unconditional test error at and adjacent to the interpolation
threshold ($n \in \{d_0 - 1, d_0, d_0 + 1\}$) in the truncated regime $n \le n_0$ when
$1 \le n$, $1 \le d_0$, and $\sigma \ne 0$. -/
theorem testErrorENNRealSeq2_eq_top {n₀ d₀ n : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) {σ : ℝ}
    (hn₀ : n ≤ n₀) (hn_pos : 1 ≤ n) (hd₀_pos : 1 ≤ d₀) (hσ : σ ≠ 0)
    (hn : d₀ - 1 ≤ n ∧ n ≤ d₀ + 1) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ⊤ :=
  testErrorENNRealSeq2_eq_top_of_pos β₀ hn_pos (hn_pos.trans hn₀) hd₀_pos hσ hn

end Papers.arxiv_2408_07914

end

