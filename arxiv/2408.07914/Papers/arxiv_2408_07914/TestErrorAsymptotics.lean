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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_07914.StochasticOrder
import Papers.arxiv_2408_07914.TestError
import Papers.arxiv_2408_07914.TestErrorSeq2
import Papers.arxiv_2408_07914.TestErrorSeq2Asymptotics
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Large-$n$ Sequence II Test-Error Asymptotics and Equal-Endpoints Summary

Formalizes Section 3.3 (large-$n$ Sequence II test-error asymptotics and equal-endpoints /
blow-up summary) of Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear
regression models* (`arXiv:2408.07914v1`, `JASA-v3.tex`, lines 561–595):

* `isBigO_testErrorSeq2_sub`, `tendsto_testErrorSeq2_atTop` (`\label{thrm_asmpt_test}`,
  lines 570–579): $R_{(n)} = \sigma^2 + \|\boldsymbol{\beta}_0\|^2 + O(n^{-1})$ as $n \to \infty$
  with $n_0$ and $d_0$ fixed.
* `testError_equal_endpoints_and_blowup` (lines 566–595): both Sequence I and Sequence II start at
  $d = 0$ / $n = 0$ and asymptote as $d \to \infty$ / $n \to \infty$ to the null-model test error
  $\sigma^2 + \|\boldsymbol{\beta}_0\|^2$, while diverging to $\infty$ at and adjacent to their
  interpolation thresholds.

## Main declarations

* `Papers.«arxiv-2408.07914».isBigO_testErrorSeq2_sub`,
  `Papers.«arxiv-2408.07914».tendsto_testErrorSeq2_atTop`,
  `Papers.«arxiv-2408.07914».testError_equal_endpoints_and_blowup`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.3 (lines 561–595).
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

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

private lemma measurable_matrix_inv {k : ℕ} :
    Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M⁻¹ i j) = fun M ↦ M.det⁻¹ * M.adjugate i j by
    funext M; simp [Matrix.inv_def]]
  exact continuous_id.matrix_det.measurable.inv.mul
    ((Matrix.measurable_apply (i := i) (j := j)).comp continuous_id.matrix_adjugate.measurable)

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {l m r : ℕ}
    {A : α → Matrix (Fin l) (Fin m) ℝ} {B : α → Matrix (Fin m) (Fin r) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x * B x) :=
  Matrix.measurable_iff.mpr fun i k ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((Matrix.measurable_apply (i := j) (j := k)).comp hB)

private lemma measurable_transpose_fun {α : Type*} [MeasurableSpace α] {m r : ℕ}
    {A : α → Matrix (Fin m) (Fin r) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x)ᵀ) :=
  Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hA

private lemma measurable_matrix_trace {α : Type*} [MeasurableSpace α] {k : ℕ}
    {A : α → Matrix (Fin k) (Fin k) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x).trace) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ (Matrix.measurable_apply (i := i) (j := i)).comp hA

private lemma measurable_gram {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {A : α → Matrix (Fin m) (Fin k) ℝ} (hA : Measurable A) : Measurable (fun x ↦ (A x)ᵀ * A x) :=
  measurable_matrix_mul (measurable_transpose_fun hA) hA

private lemma measurable_gramT {α : Type*} [MeasurableSpace α] {k m : ℕ}
    {A : α → Matrix (Fin k) (Fin m) ℝ} (hA : Measurable A) : Measurable (fun x ↦ A x * (A x)ᵀ) :=
  measurable_matrix_mul hA (measurable_transpose_fun hA)

private lemma measurable_trace_inv_gram {m k : ℕ} :
    Measurable (fun W : Matrix (Fin m) (Fin k) ℝ ↦ ((Wᵀ * W)⁻¹).trace) :=
  measurable_matrix_trace (measurable_matrix_inv.comp (measurable_gram measurable_id))

private lemma measurable_trace_inv_gramT {k m : ℕ} :
    Measurable (fun A : Matrix (Fin k) (Fin m) ℝ ↦ ((A * Aᵀ)⁻¹).trace) :=
  measurable_matrix_trace (measurable_matrix_inv.comp (measurable_gramT measurable_id))

private lemma mp_transpose (m k : ℕ) :
    MeasurePreserving Matrix.transpose (GaussMat m k) (GaussMat k m) :=
  ⟨measurable_transpose_fun measurable_id,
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

private lemma inner_toEuclideanLin_right {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (e : EuclideanSpace ℝ (Fin r)) :
    ⟪v, M.toEuclideanLin e⟫_ℝ = ⟪Mᵀ.toEuclideanLin v, e⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]; change (M *ᵥ e.ofLp) ⬝ᵥ v.ofLp = e.ofLp ⬝ᵥ (Mᵀ *ᵥ v.ofLp)
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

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

private lemma posSemidef_spectral_repr {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin k)) :
    A.toEuclideanLin v = ∑ i : Fin k, (hA.isHermitian.eigenvalues i *
      ⟪hA.isHermitian.eigenvectorBasis i, v⟫_ℝ) • hA.isHermitian.eigenvectorBasis i := by
  let b := hA.isHermitian.eigenvectorBasis; conv_lhs => rw [← b.sum_repr' v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, show A.toEuclideanLin (b i) = hA.isHermitian.eigenvalues i • b i by
    ext r; change (A *ᵥ (b i).ofLp) r = _; rw [hA.isHermitian.mulVec_eigenvectorBasis]; rfl,
    smul_smul, mul_comm]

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

private lemma integrable_norm_transpose_mul_self_toEuclideanLin_sq {n₀ d₀ : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) :
    Integrable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ‖(Xᵀ * X).toEuclideanLin β₀‖ ^ 2)
      (GaussMat n₀ d₀) := by
  have hent (k : Fin n₀) (j : Fin d₀) :
      MemLp (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ X k j) 4 (GaussMat n₀ d₀) := by
    simpa [TauCeti.Probability.stdGaussianMatrix_def] using
      TauCeti.Probability.memLp_apply_matrixNormalMeasure (0 : Matrix (Fin n₀) (Fin d₀) ℝ) 1 1 k j 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hcoord (i : Fin d₀) :
      MemLp (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ((Xᵀ * X).toEuclideanLin β₀) i) 2
        (GaussMat n₀ d₀) := by
    rw [show (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ((Xᵀ * X).toEuclideanLin β₀) i) =
        fun X ↦ ∑ j : Fin d₀, ∑ k : Fin n₀, β₀ j • (X k i * X k j) by
      funext X; change ((Xᵀ * X) *ᵥ β₀.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦
        (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ by ring)]
    exact memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      ((hent k i).fun_mul (hent k j)).const_smul (β₀ j)
  rw [show (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ‖(Xᵀ * X).toEuclideanLin β₀‖ ^ 2) =
      fun X ↦ ∑ i : Fin d₀, (((Xᵀ * X).toEuclideanLin β₀) i) ^ 2 by
    funext X; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable_sq

private lemma integrable_norm_transpose_mul_self_toEuclideanLin {n₀ d₀ : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin d₀)) :
    Integrable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ‖(Xᵀ * X).toEuclideanLin β₀‖)
      (GaussMat n₀ d₀) := by
  have hm_id : Measurable (id : Matrix (Fin n₀) (Fin d₀) ℝ → Matrix (Fin n₀) (Fin d₀) ℝ) :=
    measurable_id
  have hm : Measurable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ ‖(Xᵀ * X).toEuclideanLin β₀‖) :=
    continuous_norm.measurable.comp
      (measurable_toEuclideanLin_apply (measurable_gram hm_id) measurable_const)
  refine ((integrable_const (1 : ℝ)).add
    (integrable_norm_transpose_mul_self_toEuclideanLin_sq β₀)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with X
  simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
  linarith [sq_nonneg (‖(Xᵀ * X).toEuclideanLin β₀‖ - 1 / 2)]

private lemma integrable_and_integral_trace_inv_sq_le {m d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hm : d₀ + 4 ≤ m) :
    Integrable (fun W : Matrix (Fin m) (Fin d₀) ℝ ↦ (((Wᵀ * W)⁻¹).trace) ^ 2) (GaussMat m d₀) ∧
      ∫ W : Matrix (Fin m) (Fin d₀) ℝ, (((Wᵀ * W)⁻¹).trace) ^ 2 ∂GaussMat m d₀ ≤
        2 * (3 * (d₀ : ℝ) / (((m - d₀ : ℕ) : ℝ) + 1)) ^ 2 := by
  set p : ℕ := m - d₀; have hp : 4 ≤ p := by omega
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  let c : ℝ := 3 * (d₀ : ℝ) / ((p : ℝ) + 1); have hc_pos : 0 < c := by positivity
  have hmap_t := mp_transpose m d₀
  have hmap_w := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := d₀) (n := m) (by omega)
  have hm_w : Measurable (fun B : SymMat d₀ ↦
      ENNReal.ofReal (((B : Matrix (Fin d₀) (Fin d₀) ℝ)⁻¹.trace) ^ ((p : ℝ) / 2))) := by
    have h1 : Measurable (fun B : SymMat d₀ ↦ (B : Matrix (Fin d₀) (Fin d₀) ℝ).trace) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
    have h2 : Measurable (fun B : SymMat d₀ ↦ (B : Matrix (Fin d₀) (Fin d₀) ℝ)⁻¹.trace) := by
      simpa [Function.comp_def, TauCeti.coe_symmetricInv] using
        h1.comp TauCeti.measurable_symmetricInv
    exact (h2.pow_const _).ennreal_ofReal
  have hm_A := ((measurable_trace_inv_gramT (k := d₀) (m := m)).pow_const
    ((p : ℝ) / 2)).ennreal_ofReal
  have hrpow_le : ∫⁻ W : Matrix (Fin m) (Fin d₀) ℝ,
      ENNReal.ofReal ((((Wᵀ * W)⁻¹).trace) ^ ((p : ℝ) / 2)) ∂GaussMat m d₀ ≤
      ENNReal.ofReal (c ^ ((p : ℝ) / 2)) := by
    calc ∫⁻ W, ENNReal.ofReal ((((Wᵀ * W)⁻¹).trace) ^ ((p : ℝ) / 2)) ∂GaussMat m d₀
        = ∫⁻ A, ENNReal.ofReal ((((A * Aᵀ)⁻¹).trace) ^ ((p : ℝ) / 2)) ∂GaussMat d₀ m := by
          rw [← hmap_t.map_eq, lintegral_map hm_A hmap_t.measurable]
          exact lintegral_congr fun _ ↦ by simp
      _ = ∫⁻ B : SymMat d₀, ENNReal.ofReal (((B : Matrix (Fin d₀) (Fin d₀) ℝ)⁻¹.trace) ^
            ((p : ℝ) / 2)) ∂TauCeti.Probability.nonsingularWishartMeasure ((d₀ : ℝ) + p) 1 := by
          rw [show ((d₀ : ℝ) + p) = (m : ℝ) by exact_mod_cast (by omega : d₀ + p = m),
            ← hmap_w, lintegral_map hm_w (TauCeti.Probability.measurable_gramSym d₀ m)]
          exact lintegral_congr fun _ ↦ by simp [TauCeti.Probability.coe_gramSym]
      _ ≤ ENNReal.ofReal (c ^ ((p : ℝ) / 2)) :=
          TauCeti.Probability.lintegral_trace_inv_rpow_nonsingularWishartMeasure_le hd₀ hp
  have hreal_ineq (y : ℝ) (hy : 0 ≤ y) :
      y ^ 2 ≤ c ^ 2 + c ^ (2 - (p : ℝ) / 2) * y ^ ((p : ℝ) / 2) := by
    rcases le_or_gt y c with hyc | hcy
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hy hyc 2)
        (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg hy _))
    · have hy_pos : 0 < y := lt_trans hc_pos hcy
      have hmul := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc_pos.le hcy.le (by linarith : 0 ≤ (p : ℝ) / 2 - 2))
        (mul_nonneg (Real.rpow_nonneg hc_pos.le (2 - (p : ℝ) / 2)) (sq_nonneg y))
      conv_lhs at hmul =>
        rw [mul_right_comm, ← Real.rpow_add hc_pos,
          show (2 - (p : ℝ) / 2) + ((p : ℝ) / 2 - 2) = 0 by ring, Real.rpow_zero, one_mul]
      conv_rhs at hmul =>
        rw [mul_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos,
          show ((2 : ℕ) : ℝ) + ((p : ℝ) / 2 - 2) = (p : ℝ) / 2 by push_cast; ring]
      exact hmul.trans (le_add_of_nonneg_left (sq_nonneg c))
  have hm_tr := measurable_trace_inv_gram (m := m) (k := d₀)
  have hlin_le : ∫⁻ W : Matrix (Fin m) (Fin d₀) ℝ,
      ENNReal.ofReal ((((Wᵀ * W)⁻¹).trace) ^ 2) ∂GaussMat m d₀ ≤ ENNReal.ofReal (2 * c ^ 2) := by
    calc ∫⁻ W, ENNReal.ofReal ((((Wᵀ * W)⁻¹).trace) ^ 2) ∂GaussMat m d₀
        ≤ ∫⁻ W, (ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (c ^ (2 - (p : ℝ) / 2)) *
            ENNReal.ofReal ((((Wᵀ * W)⁻¹).trace) ^ ((p : ℝ) / 2))) ∂GaussMat m d₀ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_posDef_transpose_mul_stdGaussianMatrix (by omega)] with W hW
          have htr_nn := posDef_trace_inv_nonneg hW
          refine (ENNReal.ofReal_le_ofReal (hreal_ineq _ htr_nn)).trans_eq ?_
          rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hc_pos.le _)
            (Real.rpow_nonneg htr_nn _)), ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)]
      _ = ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (c ^ (2 - (p : ℝ) / 2)) *
            ∫⁻ W, ENNReal.ofReal ((((Wᵀ * W)⁻¹).trace) ^ ((p : ℝ) / 2)) ∂GaussMat m d₀ := by
          rw [lintegral_add_left (f := fun _ : Matrix (Fin m) (Fin d₀) ℝ ↦ ENNReal.ofReal (c ^ 2))
              measurable_const,
            lintegral_const_mul _ (hm_tr.pow_const ((p : ℝ) / 2)).ennreal_ofReal, lintegral_const]
          simp
      _ ≤ ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (c ^ (2 - (p : ℝ) / 2)) *
            ENNReal.ofReal (c ^ ((p : ℝ) / 2)) := by gcongr
      _ = ENNReal.ofReal (2 * c ^ 2) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_add hc_pos,
            show (2 - (p : ℝ) / 2) + (p : ℝ) / 2 = (2 : ℕ) by ring, Real.rpow_natCast,
            ← ENNReal.ofReal_add (sq_nonneg c) (sq_nonneg c)]; congr 1; ring
  have hint : Integrable (fun W : Matrix (Fin m) (Fin d₀) ℝ ↦ (((Wᵀ * W)⁻¹).trace) ^ 2)
      (GaussMat m d₀) := ⟨(hm_tr.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ← ENNReal.toReal_ofReal (show 0 ≤ 2 * c ^ 2 by positivity)]
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_le hlin_le)

/-- Under Sequence II, as $n \to \infty$ with $n_0$ and $d_0$ fixed,
$R_{(n)} - (\sigma^2 + \|\boldsymbol{\beta}_0\|^2) = O(n^{-1})$ (`\ref{thrm_asmpt_test}`). -/
theorem isBigO_testErrorSeq2_sub (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    (fun n : ℕ ↦ testErrorSeq2 n₀ d₀ n β₀ σ - (σ ^ 2 + ‖β₀‖ ^ 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
  by_cases hd₀0 : d₀ = 0
  · subst hd₀0
    refine Asymptotics.IsBigO.of_bound 0 (Filter.eventually_atTop.mpr ⟨n₀ + 2, fun n hn ↦ ?_⟩)
    rw [testErrorSeq2_eq_ols_of_ge β₀ σ (by omega) (by omega),
      show β₀ = 0 from Subsingleton.elim _ _]; simp
  · have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero hd₀0; let μX := GaussMat n₀ d₀
    have hM₂_int := integrable_norm_transpose_mul_self_toEuclideanLin_sq (n₀ := n₀) β₀
    have hM₁_int := integrable_norm_transpose_mul_self_toEuclideanLin (n₀ := n₀) β₀
    let M₂ : ℝ := ∫ X, ‖(Xᵀ * X).toEuclideanLin β₀‖ ^ 2 ∂μX
    let M₁ : ℝ := ∫ X, ‖(Xᵀ * X).toEuclideanLin β₀‖ ∂μX
    let K : ℝ := 72 * (d₀ : ℝ) ^ 2 * M₂ + 4 * ‖β₀‖ * (d₀ : ℝ) * M₁ + 2 * σ ^ 2 * (d₀ : ℝ)
    refine Asymptotics.IsBigO.of_bound K (Filter.eventually_atTop.mpr ⟨2 * (n₀ + d₀ + 4),
      fun n hn ↦ ?_⟩)
    let p : ℕ := n - n₀ - d₀; have hn_eq : n - n₀ = d₀ + p := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv_half {x : ℝ} (hx : (n : ℝ) / 2 ≤ x) : x⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
      rw [← one_div, show (2 : ℝ) * (n : ℝ)⁻¹ = 1 / ((n : ℝ) / 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) hx
    have hp_sub_ge : (n : ℝ) / 2 ≤ (p : ℝ) - 1 := by
      have : (n : ℝ) + 2 ≤ 2 * (p : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * p)
      linarith
    let μW := GaussMat (n - n₀) d₀; let μ₂ := μX.prod μW
    have htrW := integrable_and_integral_trace_inv_transpose_mul (m := n - n₀) (k := d₀) (by omega)
    have htrW_le : ∫ W, ((Wᵀ * W)⁻¹).trace ∂μW ≤ 2 * (d₀ : ℝ) * (n : ℝ)⁻¹ := by
      rw [htrW.2, show ((n - n₀ : ℕ) : ℝ) - (d₀ : ℝ) - 1 = (p : ℝ) - 1 by
        rw [hn_eq]; push_cast; ring, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (hinv_half hp_sub_ge) (Nat.cast_nonneg d₀)).trans_eq
        (by ring)
    have htrW_sq := integrable_and_integral_trace_inv_sq_le (m := n - n₀) hd₀_pos (by omega)
    have htrW_sq_le : ∫ W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ, (((Wᵀ * W)⁻¹).trace) ^ 2 ∂μW ≤
        72 * (d₀ : ℝ) ^ 2 * (n : ℝ)⁻¹ := by
      have h2 : 3 * (d₀ : ℝ) / ((p : ℝ) + 1) ≤ 6 * (d₀ : ℝ) * (n : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (hinv_half (by linarith)) (by positivity)).trans_eq
          (by ring)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hinv_sq : ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by
        rw [sq]; exact mul_le_of_le_one_left (inv_nonneg.mpr hn_pos.le) (inv_le_one_of_one_le₀ hn1)
      calc _ ≤ 2 * (3 * (d₀ : ℝ) / ((p : ℝ) + 1)) ^ 2 := htrW_sq.2
        _ ≤ 72 * (d₀ : ℝ) ^ 2 * ((n : ℝ)⁻¹) ^ 2 := (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h2 2) zero_le_two).trans_eq (by ring)
        _ ≤ 72 * (d₀ : ℝ) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv_sq (by positivity)
    have hbias_int := integrable_ols_bias_of_ge (n₀ := n₀) (d₀ := d₀) (n := n) β₀ (by omega)
      (by omega)
    have htr_int := integrable_ols_trace_of_ge (n₀ := n₀) (d₀ := d₀) (n := n) (by omega) (by omega)
    have haeW : ∀ᵐ q : DesignPair n₀ d₀ n ∂μ₂, (q.2ᵀ * q.2).PosDef :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_posDef_transpose_mul_stdGaussianMatrix (n := n - n₀) (d₀ := d₀) (by omega))
    let f_bias : DesignPair n₀ d₀ n → ℝ := fun q ↦
      ‖((q.1ᵀ * q.1 + q.2ᵀ * q.2)⁻¹ * q.1ᵀ * q.1 - 1).toEuclideanLin β₀‖ ^ 2 - ‖β₀‖ ^ 2
    let f_tr : DesignPair n₀ d₀ n → ℝ :=
      fun q ↦ ((q.1ᵀ * q.1) * (q.1ᵀ * q.1 + q.2ᵀ * q.2)⁻¹ ^ 2).trace
    let g_dom : DesignPair n₀ d₀ n → ℝ := fun q ↦
      ‖(q.1ᵀ * q.1).toEuclideanLin β₀‖ ^ 2 * (((q.2ᵀ * q.2)⁻¹).trace) ^ 2 +
        (2 * ‖β₀‖) * (‖(q.1ᵀ * q.1).toEuclideanLin β₀‖ * ((q.2ᵀ * q.2)⁻¹).trace)
    have hpt_bias : ∀ᵐ q ∂μ₂, |f_bias q| ≤ g_dom q := by
      filter_upwards [haeW] with q hB; let C := q.1ᵀ * q.1; let B := q.2ᵀ * q.2
      obtain ⟨hA_pos, _, htr_le⟩ := rayleigh_inv_add_le (gram_posSemidef q.1) hB
      let v := (C + B)⁻¹.toEuclideanLin (C.toEuclideanLin β₀)
      have hf_eq : f_bias q = ‖v‖ ^ 2 - 2 * ⟪v, β₀⟫_ℝ := by
        dsimp only [f_bias]; rw [Matrix.mul_assoc ((q.1ᵀ * q.1 + q.2ᵀ * q.2)⁻¹)]
        change ‖((C + B)⁻¹ * C - 1).toEuclideanLin β₀‖ ^ 2 - ‖β₀‖ ^ 2 = _
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one, toEuclideanLin_mul, norm_sub_sq_real]
        ring
      have hv_le : ‖v‖ ≤ (B⁻¹).trace * ‖C.toEuclideanLin β₀‖ :=
        (posSemidef_norm_toEuclideanLin_le_trace_mul_norm hA_pos.inv.posSemidef _).trans
          (mul_le_mul_of_nonneg_right htr_le (norm_nonneg _))
      have habs : |f_bias q| ≤ ‖v‖ ^ 2 + (2 * ‖β₀‖) * ‖v‖ := by
        rw [hf_eq]; refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos zero_lt_two]
        linarith [abs_real_inner_le_norm v β₀, mul_comm ‖v‖ ‖β₀‖]
      exact habs.trans (add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hv_le 2).trans_eq (by ring))
        ((mul_le_mul_of_nonneg_left hv_le (by positivity)).trans_eq (by ring)))
    have hg_dom_int : Integrable g_dom μ₂ :=
      integrable_fun_add (hM₂_int.mul_prod htrW_sq.1) ((hM₁_int.mul_prod htrW.1).const_mul _)
    have hbias_norm : |∫ q, f_bias q ∂μ₂| ≤ M₂ * (∫ W, (((Wᵀ * W)⁻¹).trace) ^ 2 ∂μW) +
        (2 * ‖β₀‖) * (M₁ * ∫ W, ((Wᵀ * W)⁻¹).trace ∂μW) := by
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_ae (hbias_int.sub (integrable_const _)).abs hg_dom_int hpt_bias).trans_eq
          ?_)
      dsimp only [g_dom]
      rw [integral_fun_add (hM₂_int.mul_prod htrW_sq.1)
          ((hM₁_int.mul_prod htrW.1).const_mul (2 * ‖β₀‖)), integral_const_mul,
        integral_prod_mul (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦
          ‖(Xᵀ * X).toEuclideanLin β₀‖ ^ 2)
          (fun W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦ (((Wᵀ * W)⁻¹).trace) ^ 2),
        integral_prod_mul (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦
          ‖(Xᵀ * X).toEuclideanLin β₀‖)
          (fun W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦ ((Wᵀ * W)⁻¹).trace)]
    have hpt_tr : ∀ᵐ q ∂μ₂, f_tr q ≤ ((q.2ᵀ * q.2)⁻¹).trace := by
      filter_upwards [haeW] with q hB; let C := q.1ᵀ * q.1; let B := q.2ᵀ * q.2
      obtain ⟨hA_pos, _, htr_le⟩ := rayleigh_inv_add_le (gram_posSemidef q.1) hB
      have hAunit : IsUnit (C + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hA_pos.isUnit
      have hW_nn := trace_mul_transpose_mul_inv_sq_nonneg q.2 hA_pos.isHermitian.isSymm.eq
      have hsum : (C + B)⁻¹.trace = (C * (C + B)⁻¹ ^ 2).trace + (B * (C + B)⁻¹ ^ 2).trace := by
        conv_lhs => rw [show (C + B)⁻¹ = (C + B) * (C + B)⁻¹ ^ 2 from by
          rw [sq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAunit, Matrix.one_mul]]
        rw [Matrix.add_mul, Matrix.trace_add]
      exact (show f_tr q ≤ (C + B)⁻¹.trace by dsimp only [f_tr]; linarith).trans htr_le
    have htr_nn : 0 ≤ ∫ q, f_tr q ∂μ₂ := integral_nonneg fun q ↦
      trace_mul_transpose_mul_inv_sq_nonneg q.1
        (by simp [Matrix.transpose_add, Matrix.transpose_mul])
    have htr_int_le : ∫ q, f_tr q ∂μ₂ ≤ ∫ W, ((Wᵀ * W)⁻¹).trace ∂μW := by
      refine (integral_mono_ae htr_int (htrW.1.comp_snd μX) hpt_tr).trans_eq ?_
      rw [show (fun q : DesignPair n₀ d₀ n ↦ ((q.2ᵀ * q.2)⁻¹).trace) =
          fun q ↦ (1 : ℝ) * ((q.2ᵀ * q.2)⁻¹).trace by funext _; rw [one_mul],
        integral_prod_mul (fun _ : Matrix (Fin n₀) (Fin d₀) ℝ ↦ (1 : ℝ))
          (fun W : Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦ ((Wᵀ * W)⁻¹).trace),
        integral_const, probReal_univ, smul_eq_mul, one_mul, one_mul]
    have hdiff_eq : testErrorSeq2 n₀ d₀ n β₀ σ - (σ ^ 2 + ‖β₀‖ ^ 2) =
        (∫ q, f_bias q ∂μ₂) + σ ^ 2 * ∫ q, f_tr q ∂μ₂ := by
      rw [testErrorSeq2_eq_ols_of_ge β₀ σ (by omega) (by omega)]
      have hint_sub : ∫ q, f_bias q ∂μ₂ =
          (∫ q, ‖((q.1ᵀ * q.1 + q.2ᵀ * q.2)⁻¹ * q.1ᵀ * q.1 - 1).toEuclideanLin β₀‖ ^ 2 ∂μ₂) -
            ‖β₀‖ ^ 2 := by
        dsimp only [f_bias]; rw [integral_sub hbias_int (integrable_const _), integral_const,
          probReal_univ, one_smul]
      change _ = _; linarith [hint_sub]
    have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
    have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
    calc |(∫ q, f_bias q ∂μ₂) + σ ^ 2 * ∫ q, f_tr q ∂μ₂|
        ≤ |∫ q, f_bias q ∂μ₂| + σ ^ 2 * ∫ q, f_tr q ∂μ₂ := by
          have := abs_add_le (∫ q, f_bias q ∂μ₂) (σ ^ 2 * ∫ q, f_tr q ∂μ₂)
          rwa [abs_of_nonneg (mul_nonneg (sq_nonneg σ) htr_nn)] at this
      _ ≤ (M₂ * (∫ W, (((Wᵀ * W)⁻¹).trace) ^ 2 ∂μW) +
            (2 * ‖β₀‖) * (M₁ * ∫ W, ((Wᵀ * W)⁻¹).trace ∂μW)) +
            σ ^ 2 * ∫ W, ((Wᵀ * W)⁻¹).trace ∂μW :=
          add_le_add hbias_norm (mul_le_mul_of_nonneg_left htr_int_le (sq_nonneg σ))
      _ ≤ (M₂ * (72 * (d₀ : ℝ) ^ 2 * (n : ℝ)⁻¹) +
            (2 * ‖β₀‖) * (M₁ * (2 * (d₀ : ℝ) * (n : ℝ)⁻¹))) +
            σ ^ 2 * (2 * (d₀ : ℝ) * (n : ℝ)⁻¹) := by gcongr
      _ = K * (n : ℝ)⁻¹ := by dsimp only [K]; ring

/-- Under Sequence II, $R_{(n)}$ converges to the null-model test error
$\sigma^2 + \|\boldsymbol{\beta}_0\|^2$ as $n \to \infty$ (`\ref{thrm_asmpt_test}`). -/
theorem tendsto_testErrorSeq2_atTop (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    Tendsto (fun n : ℕ ↦ testErrorSeq2 n₀ d₀ n β₀ σ) Filter.atTop (nhds (σ ^ 2 + ‖β₀‖ ^ 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hadd :=
    ((isBigO_testErrorSeq2_sub n₀ d₀ β₀ σ).trans_tendsto hinv).add_const (σ ^ 2 + ‖β₀‖ ^ 2)
  rw [zero_add] at hadd; exact hadd.congr fun n ↦ sub_add_cancel _ _

/-- **Equal-endpoints and interpolation blow-up summary** (Section 3.3, `JASA-v3.tex` lines
566–595): both Sequence I ($d = 0$ and $d \to \infty$) and Sequence II ($n = 0$ and $n \to \infty$)
start and end at the null-model test error $\sigma^2 + \|\boldsymbol{\beta}_0\|^2$, while
diverging to $\infty$ at and adjacent to their interpolation thresholds
$d \in \{n_0 - 1, n_0, n_0 + 1\}$ and $n \in \{d_0 - 1, d_0, d_0 + 1\}$ when $\sigma \ne 0$ and
$1 \le n_0, d_0$. -/
theorem testError_equal_endpoints_and_blowup (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀))
    {σ : ℝ} (hn₀ : 1 ≤ n₀) (hd₀ : 1 ≤ d₀) (hσ : σ ≠ 0) :
    testErrorSeq1 n₀ d₀ 0 β₀ σ = σ ^ 2 + ‖β₀‖ ^ 2 ∧
      Tendsto (fun d : ℕ ↦ testErrorSeq1 n₀ d₀ d β₀ σ) Filter.atTop (nhds (σ ^ 2 + ‖β₀‖ ^ 2)) ∧
      (∀ d : ℕ, 1 ≤ d → n₀ - 1 ≤ d → d ≤ n₀ + 1 → testErrorENNRealSeq1 n₀ d₀ d β₀ σ = ⊤) ∧
      testErrorSeq2 n₀ d₀ 0 β₀ σ = σ ^ 2 + ‖β₀‖ ^ 2 ∧
      Tendsto (fun n : ℕ ↦ testErrorSeq2 n₀ d₀ n β₀ σ) Filter.atTop (nhds (σ ^ 2 + ‖β₀‖ ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n → d₀ - 1 ≤ n → n ≤ d₀ + 1 → testErrorENNRealSeq2 n₀ d₀ n β₀ σ = ⊤) :=
  ⟨testErrorSeq1_zero n₀ d₀ β₀ σ, tendsto_testErrorSeq1_atTop n₀ d₀ β₀ σ,
   fun _ hd_pos hd_lo hd_hi ↦ testErrorENNRealSeq1_eq_top β₀ hn₀ hd_pos hσ ⟨hd_lo, hd_hi⟩,
   testErrorSeq2_zero n₀ d₀ β₀ σ, tendsto_testErrorSeq2_atTop n₀ d₀ β₀ σ,
   fun _ hn_pos hn_lo hn_hi ↦
     testErrorENNRealSeq2_eq_top_of_pos β₀ hn_pos hn₀ hd₀ hσ ⟨hn_lo, hn_hi⟩⟩

end Papers.arxiv_2408_07914

end
