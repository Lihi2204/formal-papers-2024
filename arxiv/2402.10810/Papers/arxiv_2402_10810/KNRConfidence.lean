/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.MDP
public import Papers.arxiv_2402_10810.MatrixMartingale
public import Papers.arxiv_2402_10810.EllipticalAndFreedman
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# KNR Transition Model, Ridge Estimator, and Confidence-Ball Concentration

Kernelized Nonlinear Regulator (KNR) transition kernels (`eq:transition`), ridge regression
estimator and regularized least-squares optimality (`alg:OE`), and repaired confidence-ellipsoid
concentration (`lem:ball-radius`) for `main.tex`
(`arXiv:2402.10810v1`).

## Main declarations & source repairs

* `knrStageKernel`, `knrEpisodicKernel`: isotropic Gaussian KNR transition kernels (`main.tex:560`).
* `knrGram`, `knrRidgeEst`, `knrRidgeObj`, `isMinOn_knrRidgeEst`, `knrRidgeEst_eq_iff_forall_le`,
  `knrConfidenceSet`, `knrKernelConfidenceSet`: ridge estimator, unique regularized least-squares
  optimality, and confidence sets (`alg:OE`, `main.tex:692-701, 1079-1088`).
* `knrBallRadiusSeq`, `knrUniformRadius`, `knrMaxRadius`, `knr_tsum_confidence_failure_le`,
  `knr_forall_mem_confidenceSet_prob`: repaired confidence-ball concentration (`lem:ball-radius`,
  `main.tex:1062-1103`; coefficient `16 * σ²` from `(a + b)² ≤ 2a² + 2b²`, `dS * log 5`, and `t = 0`
  initialization radius `2 * lam * ‖W*‖²`, see `README.md#formalization-notes`).
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory BigOperators InnerProductSpace
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator
namespace Papers.arxiv_2402_10810
section TransitionAndRidge
private lemma toEuclideanLin_mul_apply {m n p : ℕ} (M₁ : Matrix (Fin m) (Fin n) ℝ)
    (M₂ : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2)]
private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by ext i; simp [Matrix.toEuclideanLin]
private lemma toEuclideanLin_smul_one_apply {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x = c • x := by
  ext i; simp [Matrix.toEuclideanLin]
private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma posSemidef_sum_vecMulVec {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, Matrix.vecMulVec (f i).ofLp (f i).ofLp).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun i _ ↦ by simpa using Matrix.posSemidef_vecMulVec_self_star (f i).ofLp
private lemma inv_sqrt_props {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹)ᴴ = (CFC.sqrt M)⁻¹ ∧ (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ ∧
      (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 ∧ CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).1 (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  refine ⟨?_, ?_, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit⟩
  · rw [Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
      (CFC.sqrt_nonneg M).star_eq]
  · rw [hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]
/-- Squared Euclidean norm `‖(CFC.sqrt M)⁻¹ v‖² = ⟪v, M⁻¹ v⟫` for positive-definite `M`. -/
theorem norm_inv_cfcSqrt_toEuclideanLin_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖((CFC.sqrt M)⁻¹).toEuclideanLin v‖ ^ 2 = ⟪v, (M⁻¹).toEuclideanLin v⟫_ℝ := by
  obtain ⟨hsym, hsq, _, _⟩ := inv_sqrt_props hM; rw [← real_inner_self_eq_norm_sq]
  have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) (CFC.sqrt M)⁻¹ 1 v
  rw [Matrix.mul_one, hsym, hsq, toEuclideanLin_one_apply] at hq; exact hq
section Kernels
variable {dS d : ℕ} {A : Type*} [MeasurableSpace A]
/-- KNR stage transition kernel `sa ↦ 𝒩(W ϕ(sa), σ² I)` (`eq:transition`, `main.tex:560-564`). -/
def knrStageKernel (W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin dS) × A) (EuclideanSpace ℝ (Fin dS)) where
  toFun sa := multivariateGaussian (W.toEuclideanLin (ϕ sa)) ((σ ^ 2) • 1)
  measurable' := measurable_multivariateGaussian.comp
    (((LinearMap.toContinuousLinearMap W.toEuclideanLin).measurable.comp hϕ).prodMk
      measurable_const)
@[simp] theorem knrStageKernel_apply (W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (σ : ℝ) (sa : EuclideanSpace ℝ (Fin dS) × A) :
    knrStageKernel W hϕ σ sa = multivariateGaussian (W.toEuclideanLin (ϕ sa)) ((σ ^ 2) • 1) := by
  unfold knrStageKernel; rfl
instance instIsMarkovKernel_knrStageKernel (W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ) (σ : ℝ) :
    IsMarkovKernel (knrStageKernel W hϕ σ) :=
  ⟨fun sa ↦ by rw [knrStageKernel_apply]; infer_instance⟩
/-- Time-homogeneous `H`-stage episodic KNR transition kernel (`eq:transition`). -/
def knrEpisodicKernel (H : ℕ) (W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ) (σ : ℝ) :
    EpisodicKernel (EuclideanSpace ℝ (Fin dS)) A H where
  kernel _ := knrStageKernel W hϕ σ
  isMarkov _ := inferInstance
@[simp] theorem knrEpisodicKernel_kernel (H : ℕ) (W : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (σ : ℝ) (h : Fin H) :
    (knrEpisodicKernel H W hϕ σ).kernel h = knrStageKernel W hϕ σ := by
  unfold knrEpisodicKernel; rfl
end Kernels
section RidgeDefs
variable {Ω A : Type*} {dS d H : ℕ} (lam : ℝ)
  (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
  (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
  (sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS))
/-- Regularized KNR feature Gram matrix `Λ^t` (`alg:OE` line 3, `main.tex:697`). -/
def knrGram (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := ellipCov lam (fun τ h ↦ ϕ (sa τ h ω)) t
theorem knrGram_def (t : ℕ) (ω : Ω) :
    knrGram lam ϕ sa t ω = ellipCov lam (fun τ h ↦ ϕ (sa τ h ω)) t := by unfold knrGram; rfl
theorem knrGram_eq_add_sum (t : ℕ) (ω : Ω) : knrGram lam ϕ sa t ω =
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ τ ∈ Finset.range t, ∑ h : Fin H,
      Matrix.vecMulVec (ϕ (sa τ h ω)).ofLp (ϕ (sa τ h ω)).ofLp := by
  rw [knrGram_def, ellipCov_def]
@[simp] theorem knrGram_zero (ω : Ω) :
    knrGram lam ϕ sa 0 ω = lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [knrGram_def, ellipCov_zero]
/-- Closed-form KNR ridge regression estimator (`main.tex:1079`). -/
def knrRidgeEst (t : ℕ) (ω : Ω) : Matrix (Fin dS) (Fin d) ℝ :=
  (∑ τ ∈ Finset.range t, ∑ h : Fin H,
    Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) * (knrGram lam ϕ sa t ω)⁻¹
theorem knrRidgeEst_def (t : ℕ) (ω : Ω) : knrRidgeEst lam ϕ sa sNext t ω =
    (∑ τ ∈ Finset.range t, ∑ h : Fin H,
      Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) * (knrGram lam ϕ sa t ω)⁻¹ := by
  unfold knrRidgeEst; rfl
@[simp] theorem knrRidgeEst_zero (ω : Ω) : knrRidgeEst lam ϕ sa sNext 0 ω = 0 := by
  simp [knrRidgeEst_def]
/-- Regularized least-squares objective (`alg:OE` line 2, `main.tex:696`). -/
def knrRidgeObj (t : ℕ) (ω : Ω) (W : Matrix (Fin dS) (Fin d) ℝ) : ℝ :=
  (∑ τ ∈ Finset.range t, ∑ h : Fin H, ‖W.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω‖ ^ 2) +
    lam * ∑ i : Fin dS, ∑ j : Fin d, (W i j) ^ 2
theorem knrRidgeObj_def (t : ℕ) (ω : Ω) (W : Matrix (Fin dS) (Fin d) ℝ) :
    knrRidgeObj lam ϕ sa sNext t ω W =
      (∑ τ ∈ Finset.range t, ∑ h : Fin H, ‖W.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω‖ ^ 2) +
        lam * ∑ i : Fin dS, ∑ j : Fin d, (W i j) ^ 2 := by unfold knrRidgeObj; rfl
/-- KNR matrix confidence set (`alg:OE` line 4, `main.tex:698`). -/
def knrConfidenceSet (R : ℝ) (t : ℕ) (ω : Ω) : Set (Matrix (Fin dS) (Fin d) ℝ) :=
  {W | ‖(W - knrRidgeEst lam ϕ sa sNext t ω) * CFC.sqrt (knrGram lam ϕ sa t ω)‖ ^ 2 ≤ R ∧ ‖W‖ ≤ 1}
theorem knrConfidenceSet_def (R : ℝ) (t : ℕ) (ω : Ω) : knrConfidenceSet lam ϕ sa sNext R t ω =
    {W | ‖(W - knrRidgeEst lam ϕ sa sNext t ω) * CFC.sqrt (knrGram lam ϕ sa t ω)‖ ^ 2 ≤ R ∧
      ‖W‖ ≤ 1} := by unfold knrConfidenceSet; rfl
end RidgeDefs
section RidgeProps
variable {Ω A : Type*} {dS d H : ℕ}
@[simp] theorem mem_knrConfidenceSet_iff {lam : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)}
    {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    {sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
    {R : ℝ} {t : ℕ} {ω : Ω} {W : Matrix (Fin dS) (Fin d) ℝ} :
    W ∈ knrConfidenceSet lam ϕ sa sNext R t ω ↔
      ‖(W - knrRidgeEst lam ϕ sa sNext t ω) * CFC.sqrt (knrGram lam ϕ sa t ω)‖ ^ 2 ≤ R ∧
        ‖W‖ ≤ 1 := by rw [knrConfidenceSet_def]; rfl
theorem posDef_knrGram {lam : ℝ} (hlam : 0 < lam)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A) (t : ℕ) (ω : Ω) :
    (knrGram lam ϕ sa t ω).PosDef := by rw [knrGram_def]; exact posDef_ellipCov hlam _ t
/-- Exact algebraic ridge-error decomposition (`main.tex:1084-1088`). -/
theorem knrRidgeEst_sub_eq {lam : ℝ} (hlam : 0 < lam) (WStar : Matrix (Fin dS) (Fin d) ℝ)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) {t : ℕ} {ω : Ω}
    (hsNext : ∀ τ < t, ∀ h : Fin H,
      sNext τ h ω = WStar.toEuclideanLin (ϕ (sa τ h ω)) + ε τ h ω) :
    knrRidgeEst lam ϕ sa sNext t ω - WStar = -(lam • WStar) * (knrGram lam ϕ sa t ω)⁻¹ +
      (∑ τ ∈ Finset.range t, ∑ h : Fin H,
        Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) * (knrGram lam ϕ sa t ω)⁻¹ := by
  let Λ := knrGram lam ϕ sa t ω
  have hmul_inv : Λ * Λ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.2 (posDef_knrGram hlam ϕ sa t ω).det_pos.ne')
  have hvec_split : ∀ τ ∈ Finset.range t, ∀ h : Fin H,
      Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp =
        WStar * Matrix.vecMulVec (ϕ (sa τ h ω)).ofLp (ϕ (sa τ h ω)).ofLp +
          Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp := fun τ hτ h ↦ by
    rw [hsNext τ (Finset.mem_range.1 hτ) h]; ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_add,
      Pi.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, add_mul, mul_assoc]
  have hsum_eq : (∑ τ ∈ Finset.range t, ∑ h : Fin H,
        Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) = WStar * (Λ - lam • 1) +
      ∑ τ ∈ Finset.range t, ∑ h : Fin H, Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp := by
    rw [Finset.sum_congr rfl fun τ hτ ↦ Finset.sum_congr rfl fun h _ ↦ hvec_split τ hτ h]
    simp_rw [Finset.sum_add_distrib, ← Matrix.mul_sum]; congr 2
    dsimp only [Λ]; rw [knrGram_eq_add_sum, add_sub_cancel_left]
  rw [knrRidgeEst_def]; change _ * Λ⁻¹ - WStar = -(lam • WStar) * Λ⁻¹ + _ * Λ⁻¹
  rw [hsum_eq, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc WStar Λ Λ⁻¹,
    hmul_inv, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.neg_mul,
    Matrix.smul_mul]; abel
private lemma inner_toEuclideanLin_vecMulVec (D W0 : Matrix (Fin dS) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin dS)) :
    ⟪D.toEuclideanLin x, W0.toEuclideanLin x - y⟫_ℝ = ∑ i : Fin dS, ∑ j : Fin d, D i j *
      ((W0 * Matrix.vecMulVec x.ofLp x.ofLp) i j - Matrix.vecMulVec y.ofLp x.ofLp i j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination D i j * (by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _ :
    (∑ k : Fin d, W0 i k * x.ofLp k) * x.ofLp j = ∑ k : Fin d, W0 i k * (x.ofLp k * x.ofLp j))
/-- Exact quadratic completion of the square around `knrRidgeEst` (`alg:OE` line 2). -/
theorem knrRidgeObj_eq_add_sq {lam : ℝ} (hlam : 0 < lam)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) (t : ℕ) (ω : Ω)
    (W : Matrix (Fin dS) (Fin d) ℝ) :
    let W0 := knrRidgeEst lam ϕ sa sNext t ω
    knrRidgeObj lam ϕ sa sNext t ω W = knrRidgeObj lam ϕ sa sNext t ω W0 +
      (∑ τ ∈ Finset.range t, ∑ h : Fin H, ‖(W - W0).toEuclideanLin (ϕ (sa τ h ω))‖ ^ 2) +
      lam * ∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) ^ 2 := by
  intro W0
  have hW0_mul : W0 * knrGram lam ϕ sa t ω = ∑ τ ∈ Finset.range t, ∑ h : Fin H,
      Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp := by
    dsimp only [W0]; rw [knrRidgeEst_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (posDef_knrGram hlam ϕ sa t ω).det_pos.ne'),
      Matrix.mul_one]
  have hterm : ∀ (τ : ℕ) (h : Fin H), ‖W.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω‖ ^ 2 =
      ‖W0.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω‖ ^ 2 +
        2 * ⟪(W - W0).toEuclideanLin (ϕ (sa τ h ω)),
          W0.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω⟫_ℝ +
        ‖(W - W0).toEuclideanLin (ϕ (sa τ h ω))‖ ^ 2 := fun τ h ↦ by
    rw [show W.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω =
        (W0.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω) + (W - W0).toEuclideanLin (ϕ (sa τ h ω))
      by conv_lhs => rw [show W = W0 + (W - W0) by abel]
         rw [map_add, LinearMap.add_apply]; abel, norm_add_sq_real, real_inner_comm]
  have hfrob : (∑ i : Fin dS, ∑ j : Fin d, (W i j) ^ 2) = (∑ i : Fin dS, ∑ j : Fin d, (W0 i j) ^ 2)
      + 2 * (∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) * W0 i j) +
      ∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) ^ 2 := by
    simp_rw [show ∀ (i : Fin dS) (j : Fin d), (W i j) ^ 2 =
      ((W0 i j) ^ 2 + 2 * ((W i j - W0 i j) * W0 i j)) + (W i j - W0 i j) ^ 2 from
      fun _ _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  let g : ℕ → Fin H → Fin dS → Fin d → ℝ := fun τ h i j ↦
    (W0 * Matrix.vecMulVec (ϕ (sa τ h ω)).ofLp (ϕ (sa τ h ω)).ofLp) i j -
      Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp i j
  have hcross : (∑ τ ∈ Finset.range t, ∑ h : Fin H,
        ⟪(W - W0).toEuclideanLin (ϕ (sa τ h ω)),
          W0.toEuclideanLin (ϕ (sa τ h ω)) - sNext τ h ω⟫_ℝ) +
      lam * (∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) * W0 i j) = 0 := by
    have hswap : (∑ τ ∈ Finset.range t, ∑ h : Fin H, ∑ i : Fin dS, ∑ j : Fin d,
          (W - W0) i j * g τ h i j) = ∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) *
            ∑ τ ∈ Finset.range t, ∑ h : Fin H, g τ h i j := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sub_apply, ← Finset.mul_sum]
    simp_rw [inner_toEuclideanLin_vecMulVec (W - W0) W0]
    change (∑ τ ∈ Finset.range t, ∑ h : Fin H, ∑ i : Fin dS, ∑ j : Fin d,
        (W - W0) i j * g τ h i j) + _ = 0
    rw [hswap, show lam * (∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) * W0 i j) =
        ∑ i : Fin dS, ∑ j : Fin d, lam * ((W i j - W0 i j) * W0 i j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hentry : (∑ τ ∈ Finset.range t, ∑ h : Fin H, g τ h i j) + lam * W0 i j = 0 := by
      have h0 : (W0 * knrGram lam ϕ sa t ω - ∑ τ ∈ Finset.range t, ∑ h : Fin H,
          Matrix.vecMulVec (sNext τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) i j = 0 := by
        rw [hW0_mul, sub_self, Matrix.zero_apply]
      rw [knrGram_eq_add_sum, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h0
      simp_rw [Matrix.mul_sum] at h0
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul] at h0
      dsimp only [g]; simp only [Finset.sum_sub_distrib]; linarith
    linear_combination (W i j - W0 i j) * hentry
  rw [knrRidgeObj_def, knrRidgeObj_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hfrob]
  linear_combination 2 * hcross
/-- `knrRidgeEst` globally minimizes `knrRidgeObj` (`alg:OE` line 2, `main.tex:696`). -/
theorem isMinOn_knrRidgeEst {lam : ℝ} (hlam : 0 < lam)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) (t : ℕ) (ω : Ω) :
    IsMinOn (knrRidgeObj lam ϕ sa sNext t ω) Set.univ (knrRidgeEst lam ϕ sa sNext t ω) := by
  intro W _; have hsq := knrRidgeObj_eq_add_sq hlam ϕ sa sNext t ω W; dsimp only at hsq
  have h1 : 0 ≤ ∑ τ ∈ Finset.range t, ∑ h : Fin H,
      ‖(W - knrRidgeEst lam ϕ sa sNext t ω).toEuclideanLin (ϕ (sa τ h ω))‖ ^ 2 := by positivity
  have h2 : 0 ≤ lam * ∑ i : Fin dS, ∑ j : Fin d,
      (W i j - knrRidgeEst lam ϕ sa sNext t ω i j) ^ 2 := by positivity
  change knrRidgeObj lam ϕ sa sNext t ω (knrRidgeEst lam ϕ sa sNext t ω) ≤
    knrRidgeObj lam ϕ sa sNext t ω W; linarith
/-- Strict uniqueness of `knrRidgeEst` as the global minimizer of `knrRidgeObj` for `0 < lam`. -/
theorem knrRidgeEst_eq_iff_forall_le {lam : ℝ} (hlam : 0 < lam)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) (t : ℕ) (ω : Ω)
    (W : Matrix (Fin dS) (Fin d) ℝ) : W = knrRidgeEst lam ϕ sa sNext t ω ↔
      ∀ W', knrRidgeObj lam ϕ sa sNext t ω W ≤ knrRidgeObj lam ϕ sa sNext t ω W' := by
  refine ⟨by rintro rfl W'; exact isMinOn_knrRidgeEst hlam ϕ sa sNext t ω (Set.mem_univ W'),
    fun hle ↦ ?_⟩
  let W0 := knrRidgeEst lam ϕ sa sNext t ω; have h0 := hle W0
  have hsq := knrRidgeObj_eq_add_sq hlam ϕ sa sNext t ω W; dsimp only at hsq
  change knrRidgeObj lam ϕ sa sNext t ω W = knrRidgeObj lam ϕ sa sNext t ω W0 + _ + _ at hsq
  have h1 : 0 ≤ ∑ τ ∈ Finset.range t, ∑ h : Fin H,
      ‖(W - W0).toEuclideanLin (ϕ (sa τ h ω))‖ ^ 2 := by positivity
  have hfrob_le : ∑ i : Fin dS, ∑ j : Fin d, (W i j - W0 i j) ^ 2 ≤ 0 := by nlinarith
  ext i j
  have hij := (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (W i j' - W0 i j'))
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (W i' j' - W0 i' j')) (Finset.mem_univ i))
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (hij.trans hfrob_le) (sq_nonneg _)))
/-- Episodic transition-kernel confidence set `𝒞^t` (`alg:OE` line 4, `main.tex:698`). -/
def knrKernelConfidenceSet [MeasurableSpace A] (H : ℕ) (lam : ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (σ : ℝ) (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS))
    (R : ℝ) (t : ℕ) (ω : Ω) : Set (EpisodicKernel (EuclideanSpace ℝ (Fin dS)) A H) :=
  (fun W ↦ knrEpisodicKernel H W hϕ σ) '' knrConfidenceSet lam ϕ sa sNext R t ω
theorem knrKernelConfidenceSet_def [MeasurableSpace A] (H : ℕ) (lam : ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    (σ : ℝ) (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) (R : ℝ) (t : ℕ) (ω : Ω) :
    knrKernelConfidenceSet H lam hϕ σ sa sNext R t ω =
      (fun W ↦ knrEpisodicKernel H W hϕ σ) '' knrConfidenceSet lam ϕ sa sNext R t ω := by
  unfold knrKernelConfidenceSet; rfl
@[simp] theorem mem_knrKernelConfidenceSet_iff [MeasurableSpace A] {lam : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {σ : ℝ} {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    {sNext : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
    {R : ℝ} {t : ℕ} {ω : Ω} {P : EpisodicKernel (EuclideanSpace ℝ (Fin dS)) A H} :
    P ∈ knrKernelConfidenceSet H lam hϕ σ sa sNext R t ω ↔
      ∃ W ∈ knrConfidenceSet lam ϕ sa sNext R t ω, knrEpisodicKernel H W hϕ σ = P := by
  rw [knrKernelConfidenceSet_def]; rfl
end RidgeProps
end TransitionAndRidge
section ConfidenceBallConcentration
private lemma opNorm_mul_of_quad_le {dS d : ℕ} (M : Matrix (Fin dS) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ v : EuclideanSpace ℝ (Fin d), ‖Bᵀ.toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2) :
    ‖M * B‖ ≤ c * ‖M‖ := by
  have htr : ‖M * B‖ = ‖(M * B)ᵀ‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (M * B), Matrix.l2_opNorm_conjTranspose]
  have hMtr : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose]
  rw [htr, Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro w; change ‖(M * B)ᵀ.toEuclideanLin w‖ ≤ c * ‖M‖ * ‖w‖
  rw [Matrix.transpose_mul, toEuclideanLin_mul_apply]; set v := Mᵀ.toEuclideanLin w
  have hv : ‖v‖ ≤ ‖M‖ * ‖w‖ := by
    rw [← hMtr, Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap Mᵀ.toEuclideanLin) w
  have hsq : ‖Bᵀ.toEuclideanLin v‖ ^ 2 ≤ (c * ‖M‖ * ‖w‖) ^ 2 := (hq v).trans (by
    rw [mul_pow, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left
      (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2) (sq_nonneg c))
  nlinarith [norm_nonneg (Bᵀ.toEuclideanLin v),
    mul_nonneg (mul_nonneg hc (norm_nonneg M)) (norm_nonneg w),
    sq_nonneg (‖Bᵀ.toEuclideanLin v‖ - c * ‖M‖ * ‖w‖)]
private lemma opNorm_mul_cfcSqrt_smul_one_le {dS d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (M : Matrix (Fin dS) (Fin d) ℝ) :
    ‖M * CFC.sqrt (lam • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ Real.sqrt lam * ‖M‖ := by
  let S : Matrix (Fin d) (Fin d) ℝ := lam • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul hlam
  refine opNorm_mul_of_quad_le M (CFC.sqrt S) (Real.sqrt_nonneg lam) fun v ↦ ?_
  rw [← real_inner_self_eq_norm_sq]
  have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) (CFC.sqrt S)ᵀ 1 v
  rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    hS.sqrt_mul_transpose_sqrt, toEuclideanLin_one_apply] at hq
  rw [hq, show S = lam • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl, toEuclideanLin_smul_one_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Real.sq_sqrt hlam]
private lemma opNorm_mul_inv_cfcSqrt_le {dS d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ_ge : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Λ)
    (M : Matrix (Fin dS) (Fin d) ℝ) :
    ‖M * (CFC.sqrt Λ)⁻¹‖ ≤ (Real.sqrt lam)⁻¹ * ‖M‖ := by
  have hlam_pd : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have hΛ : Λ.PosDef := by
    simpa [add_sub_cancel] using hlam_pd.add_posSemidef (Matrix.le_iff.1 hΛ_ge)
  obtain ⟨hsym, _, _, _⟩ := inv_sqrt_props hΛ
  have hinv_le : Λ⁻¹ ≤ lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = lam⁻¹ • 1 := Matrix.inv_eq_right_inv
      (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hlam.ne', one_smul])
    rw [← h1]; exact Matrix.PosDef.inv_le_inv hlam_pd hΛ_ge
  refine opNorm_mul_of_quad_le M (CFC.sqrt Λ)⁻¹ (inv_nonneg.2 (Real.sqrt_nonneg lam)) fun v ↦ ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hsym, norm_inv_cfcSqrt_toEuclideanLin_sq hΛ]
  have hdiff := (Matrix.le_iff.1 hinv_le).re_dotProduct_nonneg v.ofLp
  have hdot1 : v.ofLp ⬝ᵥ (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v.ofLp =
      lam⁻¹ * ‖v‖ ^ 2 := by
    rw [← inner_toEuclideanLin_eq_dot, toEuclideanLin_smul_one_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub, hdot1,
    ← inner_toEuclideanLin_eq_dot] at hdiff
  rw [inv_pow, Real.sq_sqrt hlam.le]; linarith
private lemma knr_weighted_err_sq_le {Ω A : Type*} {dS d H : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (WStar : Matrix (Fin dS) (Fin d) ℝ)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (sNext ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) {t : ℕ} {ω : Ω}
    (hsNext : ∀ τ < t, ∀ h : Fin H,
      sNext τ h ω = WStar.toEuclideanLin (ϕ (sa τ h ω)) + ε τ h ω) :
    ‖(WStar - knrRidgeEst lam ϕ sa sNext t ω) * CFC.sqrt (knrGram lam ϕ sa t ω)‖ ^ 2 ≤
      2 * lam * ‖WStar‖ ^ 2 + 2 * ‖(∑ τ ∈ Finset.range t, ∑ h : Fin H,
        Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) *
          (CFC.sqrt (knrGram lam ϕ sa t ω))⁻¹‖ ^ 2 := by
  let Λ := knrGram lam ϕ sa t ω
  obtain ⟨_, hsq_inv, hl, _⟩ := inv_sqrt_props (posDef_knrGram hlam ϕ sa t ω)
  have hinv_mul_sqrt : Λ⁻¹ * CFC.sqrt Λ = (CFC.sqrt Λ)⁻¹ := by
    rw [← hsq_inv, Matrix.mul_assoc, hl, Matrix.mul_one]
  have hΛ_ge : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Λ := by
    rw [Matrix.le_iff]; dsimp only [Λ]; rw [knrGram_eq_add_sum, add_sub_cancel_left]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun τ _ ↦ posSemidef_sum_vecMulVec _ fun h ↦ ϕ (sa τ h ω)
  rw [show (WStar - knrRidgeEst lam ϕ sa sNext t ω) * CFC.sqrt Λ =
    -((knrRidgeEst lam ϕ sa sNext t ω - WStar) * CFC.sqrt Λ) by rw [← Matrix.neg_mul, neg_sub],
    norm_neg, knrRidgeEst_sub_eq hlam WStar ϕ sa sNext ε hsNext, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
  change ‖-(lam • WStar) * (Λ⁻¹ * CFC.sqrt Λ) + _ * (Λ⁻¹ * CFC.sqrt Λ)‖ ^ 2 ≤ _; rw [hinv_mul_sqrt]
  set B₁ := -(lam • WStar) * (CFC.sqrt Λ)⁻¹
  set B₂ := (∑ τ ∈ Finset.range t, ∑ h : Fin H,
    Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) * (CFC.sqrt Λ)⁻¹
  have hB₁ : ‖B₁‖ ≤ Real.sqrt lam * ‖WStar‖ := by
    have h1 : ‖B₁‖ = lam * ‖WStar * (CFC.sqrt Λ)⁻¹‖ := by
      dsimp only [B₁]
      rw [Matrix.neg_mul, norm_neg, Matrix.smul_mul, norm_smul, Real.norm_of_nonneg hlam.le]
    have h3 : lam * ((Real.sqrt lam)⁻¹ * ‖WStar‖) = Real.sqrt lam * ‖WStar‖ := by
      have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
      field_simp [hs.ne']; rw [Real.sq_sqrt hlam.le]
    linarith [mul_le_mul_of_nonneg_left (opNorm_mul_inv_cfcSqrt_le hlam hΛ_ge WStar) hlam.le]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le B₁ B₂).trans (add_le_add_left hB₁ _)) 2
  have h2ab : (Real.sqrt lam * ‖WStar‖ + ‖B₂‖) ^ 2 ≤
      2 * (Real.sqrt lam * ‖WStar‖) ^ 2 + 2 * ‖B₂‖ ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt lam * ‖WStar‖ - ‖B₂‖)]
  rw [mul_pow, Real.sq_sqrt hlam.le] at h2ab; linarith
private def knrFlatFeat {Ω A : Type*} {dS d H : ℕ} (hH : 0 < H)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A) (i : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := ϕ (sa (i / H) ⟨i % H, Nat.mod_lt i hH⟩ ω)
private def knrFlatNoise {Ω : Type*} {dS H : ℕ} (hH : 0 < H)
    (ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) (i : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin dS) := ε (i / H) ⟨i % H, Nat.mod_lt i hH⟩ ω
private lemma sum_range_mul_eq_double_sum {M : Type*} [AddCommMonoid M] {H : ℕ} (hH : 0 < H)
    (f : ℕ → Fin H → M) (t : ℕ) :
    ∑ i ∈ Finset.range (t * H), f (i / H) ⟨i % H, Nat.mod_lt i hH⟩ =
      ∑ τ ∈ Finset.range t, ∑ h : Fin H, f τ h := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦
      f ((k * H + j) / H) ⟨(k * H + j) % H, Nat.mod_lt _ hH⟩)]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg₂ f
      (by rw [Nat.mul_comm k H, Nat.mul_add_div hH, Nat.div_eq_of_lt h.isLt, add_zero]) ?_
    apply Fin.ext; dsimp only; rw [Nat.mul_comm k H, Nat.mul_add_mod, Nat.mod_eq_of_lt h.isLt]
private lemma selfNormCov_knrFlatFeat_eq {Ω A : Type*} {dS d H : ℕ} (hH : 0 < H) (lam : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A) (t : ℕ) (ω : Ω) :
    selfNormCov (lam • (1 : Matrix (Fin d) (Fin d) ℝ)) (knrFlatFeat hH ϕ sa) (t * H) ω =
      knrGram lam ϕ sa t ω := by
  rw [selfNormCov_def, knrGram_eq_add_sum]
  exact congrArg _ (sum_range_mul_eq_double_sum hH
    (fun τ h ↦ Matrix.vecMulVec (ϕ (sa τ h ω)).ofLp (ϕ (sa τ h ω)).ofLp) t)
private lemma selfNormMatSum_knrFlat_eq {Ω A : Type*} {dS d H : ℕ} (hH : 0 < H)
    (ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d))
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A)
    (ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)) (t : ℕ) (ω : Ω) :
    selfNormMatSum (knrFlatFeat hH ϕ sa) (knrFlatNoise hH ε) (t * H) ω =
      ∑ τ ∈ Finset.range t, ∑ h : Fin H, Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp := by
  rw [selfNormMatSum_def]
  exact sum_range_mul_eq_double_sum hH
    (fun τ h ↦ Matrix.vecMulVec (ε τ h ω).ofLp (ϕ (sa τ h ω)).ofLp) t
private lemma knrFlat_adapted_and_subG {Ω A : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {dS d H : ℕ} (hH : 0 < H) {σ : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (sa τ h))
    {ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
    (hε_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1 + 1)] (ε τ h))
    (hε_subG : ∀ τ (h : Fin H), ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin dS)) 1,
      HasCondSubgaussianMGF (ℱ (τ * H + h.1)) (ℱ.le _) (fun ω ↦ ⟪w, ε τ h ω⟫_ℝ)
        ⟨σ ^ 2, sq_nonneg σ⟩ μ) :
    StronglyAdapted ℱ (knrFlatFeat hH ϕ sa) ∧
      (∀ i, Measurable[ℱ (i + 1)] (knrFlatNoise hH ε i)) ∧
      (∀ i, ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin dS)) 1,
        HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
          (fun ω ↦ ⟪w, knrFlatNoise hH ε i ω⟫_ℝ) ⟨σ ^ 2, sq_nonneg σ⟩ μ) := by
  have hi_eq : ∀ i, (i / H) * H + (i % H) = i := fun i ↦ by rw [Nat.mul_comm, Nat.div_add_mod]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i w hw ↦ ?_⟩
  · exact ((hϕ.comp (hsa_meas (i / H) ⟨i % H, Nat.mod_lt i hH⟩)).mono
      (ℱ.mono (hi_eq i).le) le_rfl).stronglyMeasurable
  · refine (hε_meas (i / H) ⟨i % H, Nat.mod_lt i hH⟩).mono (ℱ.mono ?_) le_rfl
    simp only; rw [hi_eq i]
  · simpa only [knrFlatNoise, hi_eq i] using hε_subG (i / H) ⟨i % H, Nat.mod_lt i hH⟩ w hw
/-- Repaired per-episode confidence-ball radius sequence (`lem:ball-radius`, `main.tex:1069`). -/
def knrBallRadiusSeq (dS : ℕ) (lam σ WStarNorm detRatio δ : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 2 * lam * WStarNorm ^ 2
  else 2 * lam * WStarNorm ^ 2 +
    16 * σ ^ 2 * ((dS : ℝ) * Real.log 5 + 2 * Real.log (t : ℝ) + Real.log 4 +
      Real.log (detRatio / δ))
theorem knrBallRadiusSeq_def (dS : ℕ) (lam σ WStarNorm detRatio δ : ℝ) (t : ℕ) :
    knrBallRadiusSeq dS lam σ WStarNorm detRatio δ t =
      if t = 0 then 2 * lam * WStarNorm ^ 2
      else 2 * lam * WStarNorm ^ 2 + 16 * σ ^ 2 *
        ((dS : ℝ) * Real.log 5 + 2 * Real.log (t : ℝ) + Real.log 4 + Real.log (detRatio / δ)) := by
  unfold knrBallRadiusSeq; rfl
@[simp] theorem knrBallRadiusSeq_zero (dS : ℕ) (lam σ WStarNorm detRatio δ : ℝ) :
    knrBallRadiusSeq dS lam σ WStarNorm detRatio δ 0 = 2 * lam * WStarNorm ^ 2 := by
  simp [knrBallRadiusSeq_def]
/-- Time-uniform confidence-ball radius at failure level `δ / 2`. -/
def knrUniformRadius (dS : ℕ) (lam σ δ WStarNorm detSqrtRatio : ℝ) : ℝ :=
  2 * lam * WStarNorm ^ 2 + 16 * σ ^ 2 * ((dS : ℝ) * Real.log 5 + Real.log (2 * detSqrtRatio / δ))
theorem knrUniformRadius_def (dS : ℕ) (lam σ δ WStarNorm detSqrtRatio : ℝ) :
    knrUniformRadius dS lam σ δ WStarNorm detSqrtRatio = 2 * lam * WStarNorm ^ 2 +
      16 * σ ^ 2 * ((dS : ℝ) * Real.log 5 + Real.log (2 * detSqrtRatio / δ)) := by
  unfold knrUniformRadius; rfl
/-- Deterministic horizon-`T` upper bound on `knrUniformRadius` (`main.tex:1190`). -/
def knrMaxRadius (dS d H T : ℕ) (lam σ δ : ℝ) : ℝ :=
  2 * lam + 16 * σ ^ 2 * ((dS : ℝ) * Real.log 5 +
    ((d : ℝ) / 2) * Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) + Real.log (2 / δ))
theorem knrMaxRadius_def (dS d H T : ℕ) (lam σ δ : ℝ) :
    knrMaxRadius dS d H T lam σ δ = 2 * lam + 16 * σ ^ 2 * ((dS : ℝ) * Real.log 5 +
      ((d : ℝ) / 2) * Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) + Real.log (2 / δ)) := by
  unfold knrMaxRadius; rfl
theorem knrMaxRadius_nonneg {dS d H T : ℕ} {lam σ δ : ℝ} (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 ≤ knrMaxRadius dS d H T lam σ δ := by
  rw [knrMaxRadius_def]
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hdiv : 0 ≤ (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam) := by positivity
  have hlog_det : 0 ≤ ((d : ℝ) / 2) * Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).2 (by linarith))
  positivity
/-- Deterministic domination `knrUniformRadius ... 1 ≤ knrMaxRadius` for `t ≤ T`
(`lem:log-sum`, `main.tex:1190`). -/
theorem knrUniformRadius_le_knrMaxRadius {Ω A : Type*} {dS d H T : ℕ} {lam σ δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ_bd : ∀ p, ‖ϕ p‖ ≤ 1)
    (sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A) {t : ℕ} (ht : t ≤ T) (ω : Ω) :
    knrUniformRadius dS lam σ δ 1
        ((knrGram lam ϕ sa t ω).det.sqrt * (knrGram lam ϕ sa 0 ω).det.sqrt⁻¹) ≤
      knrMaxRadius dS d H T lam σ δ := by
  let Λt := knrGram lam ϕ sa t ω; let Λ0 := knrGram lam ϕ sa 0 ω
  have hΛt : Λt.PosDef := posDef_knrGram hlam ϕ sa t ω
  have hΛ0 : Λ0.PosDef := posDef_knrGram hlam ϕ sa 0 ω
  have htr : ∀ τ < t,
      (∑ h : Fin H, Matrix.vecMulVec (ϕ (sa τ h ω)).ofLp (ϕ (sa τ h ω)).ofLp).trace ≤
        (Real.sqrt (H : ℝ)) ^ 2 := fun τ _ ↦ by
    rw [Real.sq_sqrt (Nat.cast_nonneg H), Matrix.trace_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun h _ ↦ ?_).trans_eq (by simp)
    have hsq : ‖ϕ (sa τ h ω)‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hϕ_bd (sa τ h ω)) 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    rw [Matrix.trace_vecMulVec]
    simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
  have hlog_sub := log_det_matrixSeq_sub_le (B := Real.sqrt (H : ℝ)) hlam
    (fun τ ↦ posSemidef_sum_vecMulVec _ fun h ↦ ϕ (sa τ h ω)) htr
  have hmat : ∀ s, matrixSeq lam
      (fun τ ↦ ∑ h : Fin H, Matrix.vecMulVec (ϕ (sa τ h ω)).ofLp (ϕ (sa τ h ω)).ofLp) s =
        knrGram lam ϕ sa s ω := fun s ↦ by rw [matrixSeq_def, knrGram_eq_add_sum]
  rw [Real.sq_sqrt (Nat.cast_nonneg H), hmat t, hmat 0] at hlog_sub
  have hmono : (d : ℝ) * Real.log (1 + (t : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam)) := by
    by_cases hd : d = 0
    · subst hd; simp
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht)
          (Nat.cast_nonneg H)) (mul_pos hd_pos hlam).le) 1)) hd_pos.le
  have hsqrt_pos := mul_pos (Real.sqrt_pos.2 hΛt.det_pos) (inv_pos.2 (Real.sqrt_pos.2 hΛ0.det_pos))
  rw [knrUniformRadius_def, knrMaxRadius_def, one_pow, mul_one]
  change 2 * lam + 16 * σ ^ 2 * ((dS : ℝ) * Real.log 5 +
    Real.log (2 * (Λt.det.sqrt * Λ0.det.sqrt⁻¹) / δ)) ≤ _
  rw [show 2 * (Λt.det.sqrt * Λ0.det.sqrt⁻¹) / δ = (2 / δ) * (Λt.det.sqrt / Λ0.det.sqrt) by ring,
    Real.log_mul (by positivity) (by rw [div_eq_mul_inv]; exact hsqrt_pos.ne'),
    Real.log_div (Real.sqrt_pos.2 hΛt.det_pos).ne' (Real.sqrt_pos.2 hΛ0.det_pos).ne',
    Real.log_sqrt hΛt.det_pos.le, Real.log_sqrt hΛ0.det_pos.le]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by dsimp only [Λt, Λ0]; linarith [hlog_sub.trans hmono]) (by positivity)) _
section StochasticConcentration
variable {Ω A : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {dS d H : ℕ}
/-- **Repaired `lem:ball-radius` (`main.tex:1062-1103`, summable failure-probability form)**. -/
theorem knr_tsum_confidence_failure_le {lam σ δ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hδ : 0 < δ)
    (WStar : Matrix (Fin dS) (Fin d) ℝ)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (sa τ h))
    {sNext ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
    (hε_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1 + 1)] (ε τ h))
    (hε_subG : ∀ τ (h : Fin H), ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin dS)) 1,
      HasCondSubgaussianMGF (ℱ (τ * H + h.1)) (ℱ.le _) (fun ω ↦ ⟪w, ε τ h ω⟫_ℝ)
        ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hsNext : ∀ τ (h : Fin H) ω, sNext τ h ω = WStar.toEuclideanLin (ϕ (sa τ h ω)) + ε τ h ω) :
    let Bad : ℕ → Set Ω := fun t ↦ {ω | knrBallRadiusSeq dS lam σ ‖WStar‖
      ((knrGram lam ϕ sa t ω).det / (knrGram lam ϕ sa 0 ω).det) δ t <
        ‖(WStar - knrRidgeEst lam ϕ sa sNext t ω) * CFC.sqrt (knrGram lam ϕ sa t ω)‖ ^ 2}
    μ.real (Bad 0) = 0 ∧ Summable (fun t ↦ μ.real (Bad t)) ∧ ∑' t : ℕ, μ.real (Bad t) ≤ δ / 2 := by
  intro Bad
  have hsq0 := (pow_le_pow_left₀ (norm_nonneg _)
    (opNorm_mul_cfcSqrt_smul_one_le hlam.le WStar) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hlam.le])
  have hBad0 : μ.real (Bad 0) = 0 := by
    suffices Bad 0 = ∅ by rw [this, measureReal_empty]
    ext ω; simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
      knrBallRadiusSeq_zero, knrRidgeEst_zero, knrGram_zero, sub_zero]
    nlinarith [sq_nonneg ‖WStar‖]
  let b : ℕ → ℝ := fun t ↦ (3 * δ / Real.pi ^ 2) * ((1 : ℝ) / (t : ℝ) ^ 2)
  have hb_sum : HasSum b (δ / 2) := by
    have hz := hasSum_zeta_two.mul_left (3 * δ / Real.pi ^ 2)
    rwa [show (3 * δ / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = δ / 2 by
      field_simp [Real.pi_pos.ne']; ring] at hz
  have hBad_le : ∀ t : ℕ, μ.real (Bad t) ≤ b t := fun t ↦ by
    cases t with
    | zero => rw [hBad0]; simp [b]
    | succ k =>
      have ht_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have ht_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hbt_pos : 0 < b (k + 1) := mul_pos (div_pos (by positivity) (sq_pos_of_pos Real.pi_pos))
        (div_pos zero_lt_one (sq_pos_of_pos ht_pos))
      have hpi_lt : Real.pi ^ 2 / 3 < 4 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      by_cases hH : H = 0
      · subst hH; by_cases hb1 : 1 ≤ b (k + 1)
        · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans
            (by rw [probReal_univ]; exact hb1)
        · push Not at hb1
          suffices Bad (k + 1) = ∅ by rw [this, measureReal_empty]; exact hbt_pos.le
          ext ω
          have hgram : knrGram lam ϕ sa (k + 1) ω = lam • 1 := by rw [knrGram_eq_add_sum]; simp
          have hridge : knrRidgeEst lam ϕ sa sNext (k + 1) ω = 0 := by rw [knrRidgeEst_def]; simp
          simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
            knrBallRadiusSeq_def, ht_ne, ↓reduceIte, hgram, knrGram_zero, hridge, sub_zero]
          rw [div_self (Matrix.PosDef.one.smul hlam).det_pos.ne']
          have hδ_lt : δ < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have hp2 : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos ht_pos
            have hmul := mul_lt_mul_of_pos_right hb1 hp2
            rw [mul_assoc, one_div_mul_cancel hp2.ne', mul_one, one_mul] at hmul
            have := (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).1 hmul; nlinarith
          have hcomb : 2 * Real.log ((k + 1 : ℕ) : ℝ) + Real.log 4 + Real.log (1 / δ) =
              Real.log (4 * ((k + 1 : ℕ) : ℝ) ^ 2 / δ) := by
            rw [show 2 * Real.log ((k + 1 : ℕ) : ℝ) = Real.log (((k + 1 : ℕ) : ℝ) ^ 2) by
              simp [Real.log_pow], ← Real.log_mul (sq_pos_of_pos ht_pos).ne' (by norm_num),
              ← Real.log_mul (mul_pos (sq_pos_of_pos ht_pos) (by norm_num)).ne' (by positivity)]
            congr 1; ring
          have hls : 0 ≤ (dS : ℝ) * Real.log 5 + 2 * Real.log ((k + 1 : ℕ) : ℝ) +
              Real.log 4 + Real.log (1 / δ) := by
            linarith [Real.log_nonneg ((one_le_div hδ).2 hδ_lt.le),
              mul_nonneg (Nat.cast_nonneg dS) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))]
          nlinarith [sq_nonneg ‖WStar‖, mul_nonneg (show 0 ≤ 16 * σ ^ 2 by positivity) hls]
      · have hH_pos : 0 < H := Nat.pos_of_ne_zero hH
        have hV : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
        obtain ⟨hadp, hε_flat, hsubG_flat⟩ :=
          knrFlat_adapted_and_subG (μ := μ) hH_pos hϕ hsa_meas hε_meas hε_subG
        refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans
          (measureReal_exists_selfNormMat_gt_le hV hadp hε_flat hσ hsubG_flat hbt_pos)
        simp only [Bad, Set.mem_ofPred_eq, knrBallRadiusSeq_def, ht_ne, ↓reduceIte] at hω ⊢
        refine ⟨(k + 1) * H, ?_⟩
        rw [selfNormCov_knrFlatFeat_eq hH_pos, selfNormMatSum_knrFlat_eq hH_pos,
          ← knrGram_zero lam ϕ sa ω]
        let Λt := knrGram lam ϕ sa (k + 1) ω; let Λ0 := knrGram lam ϕ sa 0 ω
        have herr := knr_weighted_err_sq_le hlam WStar ϕ sa sNext ε
          (t := k + 1) (ω := ω) (fun τ _ h ↦ hsNext τ h ω)
        have hΛt : Λt.PosDef := posDef_knrGram hlam ϕ sa (k + 1) ω
        have hΛ0 : Λ0.PosDef := posDef_knrGram hlam ϕ sa 0 ω
        have h1_le_div : 1 ≤ Λt.det / Λ0.det := (one_le_div hΛ0.det_pos).2 (by
          dsimp only [Λt, Λ0]; rw [knrGram_zero, knrGram_eq_add_sum]
          exact hV.posSemidef.det_le_det_add
            (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
              Matrix.PosSemidef.zero fun τ _ ↦ posSemidef_sum_vecMulVec _ fun h ↦ ϕ (sa τ h ω)))
        have hsqrt_le : Λt.det.sqrt * Λ0.det.sqrt⁻¹ ≤ Λt.det / Λ0.det := by
          rw [← div_eq_mul_inv, ← Real.sqrt_div hΛt.det_pos.le]
          exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
        have hsqrt_pos : 0 < Λt.det.sqrt * Λ0.det.sqrt⁻¹ :=
          mul_pos (Real.sqrt_pos.2 hΛt.det_pos) (inv_pos.2 (Real.sqrt_pos.2 hΛ0.det_pos))
        have hratio_le : (Λt.det.sqrt * Λ0.det.sqrt⁻¹) / b (k + 1) ≤
            ((Λt.det / Λ0.det) / δ) * 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
          rw [show (Λt.det.sqrt * Λ0.det.sqrt⁻¹) / b (k + 1) =
            ((Λt.det.sqrt * Λ0.det.sqrt⁻¹) / δ) * (Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2 by
            dsimp only [b]; field_simp [hδ.ne', Real.pi_pos.ne', ht_pos.ne']]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (div_le_div_of_nonneg_right hsqrt_le hδ.le) hpi_lt.le
              (by positivity) (by positivity)) (sq_nonneg _)
        have hpos_det : 0 < (Λt.det / Λ0.det) / δ := div_pos (div_pos hΛt.det_pos hΛ0.det_pos) hδ
        have hl := Real.log_le_log (div_pos hsqrt_pos hbt_pos) hratio_le
        rw [Real.log_mul (mul_pos hpos_det (by norm_num)).ne' (sq_pos_of_pos ht_pos).ne',
          Real.log_mul hpos_det.ne' (by norm_num),
          show Real.log (((k + 1 : ℕ) : ℝ) ^ 2) = 2 * Real.log ((k + 1 : ℕ) : ℝ) by
            simp [Real.log_pow]] at hl
        dsimp only [Λt, Λ0] at hl
        nlinarith [mul_pos (show (0 : ℝ) < 16 by norm_num) (sq_pos_of_pos hσ)]
  have hsum_Bad : Summable (fun t ↦ μ.real (Bad t)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hBad_le hb_sum.summable
  exact ⟨hBad0, hsum_Bad, hsum_Bad.tsum_le_tsum hBad_le hb_sum.summable |>.trans_eq hb_sum.tsum_eq⟩
/-- **Time-uniform KNR Confidence Set Concentration (`lem:ball-radius` uniform `∀ t` form)**. -/
theorem knr_forall_mem_confidenceSet_prob {lam σ δ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hδ : 0 < δ)
    {WStar : Matrix (Fin dS) (Fin d) ℝ} (hWStar : ‖WStar‖ ≤ 1)
    {ϕ : EuclideanSpace ℝ (Fin dS) × A → EuclideanSpace ℝ (Fin d)} (hϕ : Measurable ϕ)
    {sa : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS) × A}
    (hsa_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1)] (sa τ h))
    {sNext ε : ℕ → Fin H → Ω → EuclideanSpace ℝ (Fin dS)}
    (hε_meas : ∀ τ (h : Fin H), Measurable[ℱ (τ * H + h.1 + 1)] (ε τ h))
    (hε_subG : ∀ τ (h : Fin H), ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin dS)) 1,
      HasCondSubgaussianMGF (ℱ (τ * H + h.1)) (ℱ.le _) (fun ω ↦ ⟪w, ε τ h ω⟫_ℝ)
        ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hsNext : ∀ τ (h : Fin H) ω, sNext τ h ω = WStar.toEuclideanLin (ϕ (sa τ h ω)) + ε τ h ω) :
    ∃ E_cb : Set Ω, MeasurableSet E_cb ∧ 1 - δ / 2 ≤ μ.real E_cb ∧
      ∀ ω ∈ E_cb, ∀ t : ℕ,
        WStar ∈ knrConfidenceSet lam ϕ sa sNext
          (knrUniformRadius dS lam σ δ 1
            ((knrGram lam ϕ sa t ω).det.sqrt * (knrGram lam ϕ sa 0 ω).det.sqrt⁻¹)) t ω := by
  by_cases hδ2 : 2 ≤ δ
  · exact ⟨∅, MeasurableSet.empty, by rw [measureReal_empty]; linarith, fun _ hω ↦ False.elim hω⟩
  push Not at hδ2
  by_cases hH : H = 0
  · subst hH
    refine ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ t ↦ ?_⟩
    rw [mem_knrConfidenceSet_iff]; refine ⟨?_, hWStar⟩
    have hgram : knrGram lam ϕ sa t ω = lam • 1 := by rw [knrGram_eq_add_sum]; simp
    have hridge : knrRidgeEst lam ϕ sa sNext t ω = 0 := by rw [knrRidgeEst_def]; simp
    rw [hgram, knrGram_zero, hridge, sub_zero, knrUniformRadius_def, one_pow, mul_one,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (Matrix.PosDef.one.smul hlam).det_pos).ne', mul_one]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _)
      (opNorm_mul_cfcSqrt_smul_one_le hlam.le WStar) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hlam.le])
    have hW_sq : ‖WStar‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hWStar 2
    have hlog2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ2.le)
    have hlog5 : 0 ≤ (dS : ℝ) * Real.log 5 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    nlinarith [mul_nonneg (show 0 ≤ 16 * σ ^ 2 by positivity) (add_nonneg hlog5 hlog2)]
  · have hH_pos : 0 < H := Nat.pos_of_ne_zero hH
    have hV : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
    obtain ⟨hadp, hε_flat, hsubG_flat⟩ :=
      knrFlat_adapted_and_subG (μ := μ) hH_pos hϕ hsa_meas hε_meas hε_subG
    obtain ⟨E, hEm, hEprob, hEsub⟩ :=
      one_sub_le_measureReal_forall_selfNormMat_le hV hadp hε_flat hσ hsubG_flat (half_pos hδ)
    refine ⟨E, hEm, hEprob, fun ω hω t ↦ mem_knrConfidenceSet_iff.2 ⟨?_, hWStar⟩⟩
    have hb := hEsub hω (t * H)
    rw [selfNormCov_knrFlatFeat_eq hH_pos, selfNormMatSum_knrFlat_eq hH_pos,
      ← knrGram_zero lam ϕ sa ω] at hb
    have herr := knr_weighted_err_sq_le hlam WStar ϕ sa sNext ε (t := t) (ω := ω)
      (fun τ _ h ↦ hsNext τ h ω)
    have hW_sq : ‖WStar‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hWStar 2
    rw [show ((knrGram lam ϕ sa t ω).det.sqrt * (knrGram lam ϕ sa 0 ω).det.sqrt⁻¹) / (δ / 2) =
      2 * ((knrGram lam ϕ sa t ω).det.sqrt * (knrGram lam ϕ sa 0 ω).det.sqrt⁻¹) / δ by ring] at hb
    rw [knrUniformRadius_def, one_pow, mul_one]; nlinarith
end StochasticConcentration
end ConfidenceBallConcentration
end Papers.arxiv_2402_10810
