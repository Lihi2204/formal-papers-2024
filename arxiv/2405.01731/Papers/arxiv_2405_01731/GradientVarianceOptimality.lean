/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01731.Defs
public import Papers.arxiv_2405_01731.GradientVarianceMoments
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.VonNeumannTrace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Gradient Variance Optimality and Orthogonal Alignment (`arXiv:2405.01731`)

Matrix calculus, Lagrangian criticality, isospectral alignment inequalities, and exact
Gaussian-objective step variances for Dynamic Anisotropic Smoothing (`arXiv:2405.01731v1`), proved
under standard Lean axioms.
-/

namespace Papers.arxiv_2405_01731

open MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization Finset
open scoped Matrix InnerProductSpace

public section

section ErrorDefinitions

/-- Total gradient error `nS⁻¹ * ∑_i Var[c X_i(v) + d Y_i(v)]` of the quadratic Taylor
approximation under standard Gaussian perturbations. -/
noncomputable def exactTaylorGradError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS c d : ℝ) (H L : Matrix ι ι ℝ) : ℝ :=
  nS⁻¹ * totalGradError (stdGaussian (EuclideanSpace ℝ ι)) (taylorQuadStep c d H L)
theorem exactTaylorGradError_def {ι : Type*} [Fintype ι] [DecidableEq ι] (nS c d : ℝ)
    (H : Matrix ι ι ℝ) : exactTaylorGradError nS c d H = fun L ↦ nS⁻¹ *
      totalGradError (stdGaussian (EuclideanSpace ℝ ι)) (taylorQuadStep c d H L) := by rfl
@[simp] theorem exactTaylorGradError_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS c d : ℝ) (H L : Matrix ι ι ℝ) : exactTaylorGradError nS c d H L = nS⁻¹ *
      totalGradError (stdGaussian (EuclideanSpace ℝ ι)) (taylorQuadStep c d H L) := by rfl
private lemma trace_transpose_mul_self {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    (Lᵀ * L).trace = (L * Lᵀ).trace := Matrix.trace_mul_comm Lᵀ L
private lemma trace_mul_symm_trace_eq {ι : Type*} [Fintype ι] (H L : Matrix ι ι ℝ) :
    (Lᵀ * H * L).trace = (L * Lᵀ * H).trace := by
  rw [Matrix.trace_mul_comm (Lᵀ * H) L, ← Matrix.mul_assoc]
private lemma trace_sq_quad_eq {ι : Type*} [Fintype ι] (H L : Matrix ι ι ℝ) :
    ((Lᵀ * H * L) * (Lᵀ * H * L)).trace = ((L * Lᵀ) * H * (L * Lᵀ) * H).trace := by
  rw [show (Lᵀ * H * L) * (Lᵀ * H * L) = Lᵀ * (H * (L * Lᵀ) * H * L) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm Lᵀ _]
  simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm H _]; simp only [Matrix.mul_assoc]

/-- Exact closed-form trace expansion of `exactTaylorGradError` for symmetric `H`. -/
theorem exactTaylorGradError_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (nS c d : ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    exactTaylorGradError nS c d H L = nS⁻¹ * (c ^ 2 * (L * Lᵀ).trace +
      2 * c * d * ((L * Lᵀ).trace * (Lᵀ * H * L).trace + 2 * (L * (Lᵀ * H * L) * Lᵀ).trace) +
      d ^ 2 * ((L * Lᵀ).trace * ((Lᵀ * H * L).trace ^ 2 + 2 * ((Lᵀ * H * L) *
        (Lᵀ * H * L)).trace) + 4 * (L * (Lᵀ * H * L) * Lᵀ).trace * (Lᵀ * H * L).trace +
        8 * (L * (Lᵀ * H * L) * (Lᵀ * H * L) * Lᵀ).trace)) := by
  rw [exactTaylorGradError_apply, sum_variance_taylorQuadStep c d hH L]

/-- Representation of `exactTaylorGradError` purely in terms of `SMat = L * Lᵀ` and `H`. -/
theorem exactTaylorGradError_eq_sigma {ι : Type*} [Fintype ι] [DecidableEq ι] (nS c d : ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    let SMat : Matrix ι ι ℝ := L * Lᵀ
    exactTaylorGradError nS c d H L = nS⁻¹ * (c ^ 2 * SMat.trace +
      2 * c * d * (SMat.trace * (SMat * H).trace + 2 * (SMat * H * SMat).trace) +
      d ^ 2 * (SMat.trace * ((SMat * H).trace ^ 2 + 2 * (SMat * H * SMat * H).trace) +
        4 * (SMat * H * SMat).trace * (SMat * H).trace +
        8 * (SMat * H * SMat * H * SMat).trace)) := by
  intro SMat; rw [exactTaylorGradError_eq nS c d hH L, trace_mul_symm_trace_eq, trace_sq_quad_eq]
  simp only [SMat, Matrix.mul_assoc]

/-- Leading `O(S^2)` Taylor gradient error (dropping the `d^2` second-order variance term). -/
noncomputable def leadingTaylorGradError {ι : Type*} [Fintype ι] (nS c d : ℝ)
    (H L : Matrix ι ι ℝ) : ℝ := nS⁻¹ * (c ^ 2 * (L * Lᵀ).trace + 2 * c * d *
  ((L * Lᵀ).trace * (Lᵀ * H * L).trace + 2 * (L * (Lᵀ * H * L) * Lᵀ).trace))
theorem leadingTaylorGradError_def {ι : Type*} [Fintype ι] (nS c d : ℝ) (H : Matrix ι ι ℝ) :
    leadingTaylorGradError nS c d H = fun L ↦ nS⁻¹ * (c ^ 2 * (L * Lᵀ).trace + 2 * c * d *
      ((L * Lᵀ).trace * (Lᵀ * H * L).trace + 2 * (L * (Lᵀ * H * L) * Lᵀ).trace)) := by rfl
@[simp] theorem leadingTaylorGradError_apply {ι : Type*} [Fintype ι] (nS c d : ℝ)
    (H L : Matrix ι ι ℝ) : leadingTaylorGradError nS c d H L = nS⁻¹ * (c ^ 2 * (L * Lᵀ).trace +
      2 * c * d * ((L * Lᵀ).trace * (Lᵀ * H * L).trace +
        2 * (L * (Lᵀ * H * L) * Lᵀ).trace)) := by rfl
/-- Representation of `leadingTaylorGradError` purely in terms of `SMat = L * Lᵀ` and `H`. -/
theorem leadingTaylorGradError_eq_sigma {ι : Type*} [Fintype ι] (nS c d : ℝ)
    (H L : Matrix ι ι ℝ) : let SMat : Matrix ι ι ℝ := L * Lᵀ
    leadingTaylorGradError nS c d H L = nS⁻¹ * (c ^ 2 * SMat.trace +
      2 * c * d * (SMat.trace * (SMat * H).trace + 2 * (SMat * H * SMat).trace)) := by
  intro SMat; rw [leadingTaylorGradError_apply, trace_mul_symm_trace_eq]
  simp only [SMat, Matrix.mul_assoc]

/-- Paper's surrogate gradient error `eq: approx_eta_x` (`supplimentary_material.tex:140-143`). -/
noncomputable def paperApproxGradError {ι : Type*} [Fintype ι] (nS fBar : ℝ)
    (H L : Matrix ι ι ℝ) : ℝ := nS⁻¹ * ((L * Lᵀ).trace * fBar ^ 2 +
  (L * Lᵀ).trace * (Lᵀ * H * L).trace ^ 2 - 2 * fBar * (L * Lᵀ).trace * (Lᵀ * H * L).trace -
  4 * fBar * (Lᵀ * L).trace * (Lᵀ * H * L).trace)
theorem paperApproxGradError_def {ι : Type*} [Fintype ι] (nS fBar : ℝ) (H : Matrix ι ι ℝ) :
    paperApproxGradError nS fBar H = fun L ↦ nS⁻¹ * ((L * Lᵀ).trace * fBar ^ 2 +
      (L * Lᵀ).trace * (Lᵀ * H * L).trace ^ 2 - 2 * fBar * (L * Lᵀ).trace * (Lᵀ * H * L).trace -
      4 * fBar * (Lᵀ * L).trace * (Lᵀ * H * L).trace) := by rfl
@[simp] theorem paperApproxGradError_apply {ι : Type*} [Fintype ι] (nS fBar : ℝ)
    (H L : Matrix ι ι ℝ) : paperApproxGradError nS fBar H L = nS⁻¹ * ((L * Lᵀ).trace * fBar ^ 2 +
      (L * Lᵀ).trace * (Lᵀ * H * L).trace ^ 2 - 2 * fBar * (L * Lᵀ).trace * (Lᵀ * H * L).trace -
      4 * fBar * (Lᵀ * L).trace * (Lᵀ * H * L).trace) := by rfl

end ErrorDefinitions

section MatrixCalculus

open scoped Matrix.Norms.Elementwise

private noncomputable def traceCLM (ι : Type*) [Fintype ι] : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨Matrix.trace, Matrix.trace_add⟩, Matrix.trace_smul⟩
private noncomputable def transposeCLM (ι : Type*) [Fintype ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨Matrix.transpose, Matrix.transpose_add⟩, Matrix.transpose_smul⟩
private noncomputable def mulLeftCLM {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨(A * ·), Matrix.mul_add A⟩, Matrix.mul_smul A⟩
private noncomputable def mulRightCLM {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨(· * B), fun _ _ ↦ Matrix.add_mul _ _ B⟩, fun _ _ ↦ Matrix.smul_mul _ _ B⟩
private noncomputable def mulCLM (ι : Type*) [Fintype ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨mulLeftCLM, fun _ _ ↦ by ext B i j; simp [mulLeftCLM, Matrix.add_mul]⟩,
    fun _ _ ↦ by ext B i j; simp [mulLeftCLM, Matrix.smul_mul]⟩
private noncomputable def tracePairCLM {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun X ↦ (Gᵀ * X).trace, fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]⟩,
    fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.trace_smul]⟩
private lemma tracePair_add {ι : Type*} [Fintype ι] {f g : Matrix ι ι ℝ → ℝ}
    {G₁ G₂ L : Matrix ι ι ℝ} (hf : HasFDerivAt f (tracePairCLM G₁) L)
    (hg : HasFDerivAt g (tracePairCLM G₂) L) : HasFDerivAt (fun X ↦ f X + g X)
      (tracePairCLM (G₁ + G₂)) L := (hf.add hg).congr_fderiv (ContinuousLinearMap.ext fun ΔL ↦ by
  change (G₁ᵀ * ΔL).trace + (G₂ᵀ * ΔL).trace = ((G₁ + G₂)ᵀ * ΔL).trace
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add])
private lemma tracePair_const_mul {ι : Type*} [Fintype ι] {f : Matrix ι ι ℝ → ℝ} (c : ℝ)
    {G L : Matrix ι ι ℝ} (hf : HasFDerivAt f (tracePairCLM G) L) :
    HasFDerivAt (fun X ↦ c * f X) (tracePairCLM (c • G)) L :=
  (hf.const_mul c).congr_fderiv (ContinuousLinearMap.ext fun ΔL ↦ by
    change c * (Gᵀ * ΔL).trace = ((c • G)ᵀ * ΔL).trace
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
private lemma tracePair_mul {ι : Type*} [Fintype ι] {f g : Matrix ι ι ℝ → ℝ}
    {G₁ G₂ L : Matrix ι ι ℝ} (hf : HasFDerivAt f (tracePairCLM G₁) L)
    (hg : HasFDerivAt g (tracePairCLM G₂) L) : HasFDerivAt (fun X ↦ f X * g X)
      (tracePairCLM (f L • G₂ + g L • G₁)) L :=
  (hf.mul hg).congr_fderiv (ContinuousLinearMap.ext fun ΔL ↦ by
    change f L * (G₂ᵀ * ΔL).trace + g L * (G₁ᵀ * ΔL).trace = ((f L • G₂ + g L • G₁)ᵀ * ΔL).trace
    simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul])
private lemma hasFDerivAt_matMul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ → Matrix ι ι ℝ}
    {A' B' : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ} {L : Matrix ι ι ℝ} (hA : HasFDerivAt A A' L)
    (hB : HasFDerivAt B B' L) : HasFDerivAt (fun X ↦ A X * B X)
      ((mulLeftCLM (A L)).comp B' + (mulRightCLM (B L)).comp A') L := by
  refine (((mulCLM ι).isBoundedBilinearMap.hasFDerivAt (A L, B L)).comp L
    (hA.prodMk hB)).congr_fderiv (ContinuousLinearMap.ext fun ΔL ↦ ?_)
  change ((mulCLM ι).isBoundedBilinearMap.deriv (A L, B L)) (A' ΔL, B' ΔL) =
    A L * B' ΔL + A' ΔL * B L; rw [IsBoundedBilinearMap.deriv_apply]; rfl
private lemma matrixGrad_of_hasFDerivAt_tracePair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ → ℝ} {G L : Matrix ι ι ℝ} (hF : HasFDerivAt F (tracePairCLM G) L) :
    matrixGrad F L = G := by
  ext i j; rw [matrixGrad_apply, hF.fderiv]; change (Gᵀ * Matrix.single i j 1).trace = G i j
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
private lemma trace_delta_sigma_symm {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (L ΔL : Matrix ι ι ℝ) : ((L * ΔLᵀ + ΔL * Lᵀ) * B).trace = ((2 • (B * L))ᵀ * ΔL).trace := by
  have hBL : (B * L)ᵀ = Lᵀ * B := by rw [Matrix.transpose_mul, hB.eq]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_comm (L * ΔLᵀ) B, ← Matrix.mul_assoc,
    ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hB.eq,
    Matrix.transpose_transpose, Matrix.trace_mul_comm, ← hBL, Matrix.mul_assoc,
    Matrix.trace_mul_comm ΔL _, ← hBL, two_smul, Matrix.transpose_add, Matrix.add_mul,
    Matrix.trace_add]
private lemma hasFDerivAt_sigma {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ X * Xᵀ)
      ((mulLeftCLM L).comp (transposeCLM ι) + mulRightCLM Lᵀ) L :=
  hasFDerivAt_matMul (hasFDerivAt_id L) (transposeCLM ι).hasFDerivAt
private lemma hasFDerivAt_trace_sigma_mul_symm {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (X * Xᵀ * B).trace) (tracePairCLM (2 • (B * L))) L :=
  ((traceCLM ι).hasFDerivAt.comp L ((mulRightCLM B).hasFDerivAt.comp L
    (hasFDerivAt_sigma L))).congr_fderiv (ContinuousLinearMap.ext fun ΔL ↦
      trace_delta_sigma_symm hB L ΔL)
private lemma hasFDerivAt_trace_mul_transpose {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (X * Xᵀ).trace) (tracePairCLM (2 • L)) L := by
  classical simpa using hasFDerivAt_trace_sigma_mul_symm (Matrix.isSymm_one (α := ℝ) (n := ι)) L
private lemma hasFDerivAt_trace_transpose_mul_symm {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (Xᵀ * H * X).trace) (tracePairCLM (2 • (H * L))) L := by
  simpa only [trace_mul_symm_trace_eq H] using hasFDerivAt_trace_sigma_mul_symm hH L
private lemma hasFDerivAt_trace_sigma_quad_sigma_mul {ι : Type*} [Fintype ι]
    {H K : Matrix ι ι ℝ} (hH : H.IsSymm) (hK : K.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ ((X * Xᵀ) * H * (X * Xᵀ) * K).trace)
      (tracePairCLM (2 • ((H * (L * Lᵀ) * K + K * (L * Lᵀ) * H) * L))) L := by
  have hS := hasFDerivAt_sigma L
  refine ((traceCLM ι).hasFDerivAt.comp L ((mulRightCLM K).hasFDerivAt.comp L
    (hasFDerivAt_matMul ((mulRightCLM H).hasFDerivAt.comp L hS) hS))).congr_fderiv
      (ContinuousLinearMap.ext fun ΔL ↦ ?_)
  set SMat := L * Lᵀ; set dS := L * ΔLᵀ + ΔL * Lᵀ
  have hB : (H * SMat * K + K * SMat * H).IsSymm := by
    simp [Matrix.IsSymm, SMat, hH.eq, hK.eq, Matrix.mul_assoc, add_comm]
  change ((SMat * H * dS + dS * H * SMat) * K).trace = ((2 • ((H * SMat * K + K * SMat * H) *
    L))ᵀ * ΔL).trace
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_comm _ K, ← Matrix.mul_assoc K _ dS,
    Matrix.trace_mul_comm (K * _) dS, ← Matrix.mul_assoc K SMat H, Matrix.mul_assoc dS H SMat,
    Matrix.mul_assoc dS _ K, ← Matrix.trace_add, ← Matrix.mul_add, add_comm (K * SMat * H),
    trace_delta_sigma_symm hB L ΔL]
private lemma hasFDerivAt_trace_mul_quad_mul_transpose {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (X * (Xᵀ * H * X) * Xᵀ).trace)
      (tracePairCLM (2 • ((H * (L * Lᵀ) + (L * Lᵀ) * H) * L))) L := by
  classical
  have h := hasFDerivAt_trace_sigma_quad_sigma_mul hH (Matrix.isSymm_one (α := ℝ) (n := ι)) L
  have hfn : (fun X : Matrix ι ι ℝ ↦ ((X * Xᵀ) * H * (X * Xᵀ) * 1).trace) =
      fun X ↦ (X * (Xᵀ * H * X) * Xᵀ).trace := funext fun X ↦ by simp [Matrix.mul_assoc]
  rw [hfn] at h
  exact h.congr_fderiv (congrArg tracePairCLM (by simp only [Matrix.mul_one, Matrix.one_mul]))
private lemma hasFDerivAt_trace_sq_quad {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ ((Xᵀ * H * X) * (Xᵀ * H * X)).trace)
      (tracePairCLM (4 • (H * (L * Lᵀ) * H * L))) L := by
  simpa [funext fun X ↦ (trace_sq_quad_eq H X).symm] using
    (hasFDerivAt_trace_sigma_quad_sigma_mul hH hH L).congr_fderiv
      (congrArg tracePairCLM (by simp only [Matrix.add_mul]; module))
private lemma hasFDerivAt_trace_mul_sq_quad_mul_transpose {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ (X * (Xᵀ * H * X) * (Xᵀ * H * X) * Xᵀ).trace)
      (tracePairCLM (2 • ((H * (L * Lᵀ) * H * (L * Lᵀ) + H * (L * Lᵀ) * (L * Lᵀ) * H +
        (L * Lᵀ) * H * (L * Lᵀ) * H) * L))) L := by
  rw [show (fun X : Matrix ι ι ℝ ↦ (X * (Xᵀ * H * X) * (Xᵀ * H * X) * Xᵀ).trace) = fun X ↦
      ((X * Xᵀ) * H * (X * Xᵀ) * H * (X * Xᵀ)).trace from
    funext fun X ↦ by simp only [Matrix.mul_assoc]]
  have hS := hasFDerivAt_sigma L
  refine ((traceCLM ι).hasFDerivAt.comp L (hasFDerivAt_matMul ((mulRightCLM H).hasFDerivAt.comp L
    (hasFDerivAt_matMul ((mulRightCLM H).hasFDerivAt.comp L hS) hS)) hS)).congr_fderiv
      (ContinuousLinearMap.ext fun ΔL ↦ ?_)
  set SMat := L * Lᵀ; set dS := L * ΔLᵀ + ΔL * Lᵀ
  set B := H * SMat * H * SMat + H * SMat * SMat * H + SMat * H * SMat * H
  have hB : B.IsSymm := by simp [Matrix.IsSymm, B, SMat, hH.eq, Matrix.mul_assoc]; abel
  have h2 : (SMat * H * dS * H * SMat).trace = (dS * (H * SMat * SMat * H)).trace := by
    rw [Matrix.mul_assoc (SMat * H) dS, Matrix.mul_assoc _ (dS * H), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (dS * H * SMat * H * SMat).trace = (dS * (H * SMat * H * SMat)).trace := by
    simp only [Matrix.mul_assoc]
  change (SMat * H * SMat * H * dS + (SMat * H * dS + dS * H * SMat) * H * SMat).trace =
    ((2 • (B * L))ᵀ * ΔL).trace
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm _ dS, h2, h3, ← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add,
    ← Matrix.mul_add, show SMat * H * SMat * H + (H * SMat * SMat * H + H * SMat * H * SMat) = B
      by dsimp [B]; abel, trace_delta_sigma_symm hB L ΔL]
private lemma hasFDerivAt_paperApproxGradError {ι : Type*} [Fintype ι] (nS fBar : ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (paperApproxGradError nS fBar H)
      (tracePairCLM (nS⁻¹ • ((2 * fBar ^ 2 + 2 * (Lᵀ * H * L).trace ^ 2 -
        12 * fBar * (Lᵀ * H * L).trace) • L + (4 * (L * Lᵀ).trace * ((Lᵀ * H * L).trace -
        3 * fBar)) • (H * L)))) L := by
  have h1 := hasFDerivAt_trace_mul_transpose L
  have h3 := hasFDerivAt_trace_transpose_mul_symm hH L
  rw [show paperApproxGradError nS fBar H = fun X ↦ nS⁻¹ * (fBar ^ 2 * (X * Xᵀ).trace +
      (X * Xᵀ).trace * ((Xᵀ * H * X).trace * (Xᵀ * H * X).trace) + (-6 * fBar) *
        ((X * Xᵀ).trace * (Xᵀ * H * X).trace)) from funext fun X ↦ by
    simp only [paperApproxGradError_apply, trace_transpose_mul_self, pow_two]; ring]
  refine (tracePair_const_mul nS⁻¹ (tracePair_add (tracePair_add (tracePair_const_mul (fBar ^ 2)
    h1) (tracePair_mul h1 (tracePair_mul h3 h3))) (tracePair_const_mul (-6 * fBar)
    (tracePair_mul h1 h3)))).congr_fderiv (congrArg tracePairCLM ?_); simp only [pow_two]; module
private lemma hasFDerivAt_leadingTaylorGradError {ι : Type*} [Fintype ι] (nS c d : ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    HasFDerivAt (leadingTaylorGradError nS c d H) (tracePairCLM (nS⁻¹ • (2 • ((c ^ 2 + 2 * c * d *
      (Lᵀ * H * L).trace) • L + (2 * c * d * (L * Lᵀ).trace) • (H * L) + (4 * c * d) •
      ((H * (L * Lᵀ) + (L * Lᵀ) * H) * L))))) L :=
  (tracePair_const_mul nS⁻¹ (tracePair_add (tracePair_const_mul (c ^ 2)
    (hasFDerivAt_trace_mul_transpose L)) (tracePair_const_mul (2 * c * d) (tracePair_add
      (tracePair_mul (hasFDerivAt_trace_mul_transpose L)
        (hasFDerivAt_trace_transpose_mul_symm hH L))
      (tracePair_const_mul 2 (hasFDerivAt_trace_mul_quad_mul_transpose hH L)))))).congr_fderiv
    (congrArg tracePairCLM (by module))
private lemma matrixGrad_add_lagrangian_penalty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ → ℝ} {G L : Matrix ι ι ℝ} (μ S : ℝ)
    (hF : HasFDerivAt F (tracePairCLM G) L) : matrixGrad (fun X ↦ F X + μ * ((X * Xᵀ).trace - S))
      L = G + (2 * μ) • L :=
  matrixGrad_of_hasFDerivAt_tracePair ((tracePair_add hF (tracePair_const_mul μ
    ((hasFDerivAt_trace_mul_transpose L).sub_const S))).congr_fderiv (congrArg tracePairCLM
      (by module)))

/-- Matrix gradient `matrixGrad (fun L ↦ (L * Lᵀ).trace) L = 2 • L`. -/
theorem matrixGrad_trace_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) : matrixGrad (fun X : Matrix ι ι ℝ ↦ (X * Xᵀ).trace) L = 2 • L :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_trace_mul_transpose L)
/-- Matrix gradient of `L ↦ tr(Lᵀ H L)` equals `2 • (H * L)` for symmetric `H`. -/
theorem matrixGrad_trace_transpose_mul_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    matrixGrad (fun X : Matrix ι ι ℝ ↦ (Xᵀ * H * X).trace) L = 2 • (H * L) :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_trace_transpose_mul_symm hH L)
/-- Exact matrix gradient of `L ↦ tr(L (Lᵀ H L) Lᵀ)` for symmetric `H`. -/
theorem matrixGrad_trace_mul_quad_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    matrixGrad (fun X : Matrix ι ι ℝ ↦ (X * (Xᵀ * H * X) * Xᵀ).trace) L =
      2 • ((H * (L * Lᵀ) + (L * Lᵀ) * H) * L) :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_trace_mul_quad_mul_transpose hH L)
/-- Exact matrix gradient of `L ↦ tr((Lᵀ H L)^2)` for symmetric `H`. -/
theorem matrixGrad_trace_sq_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    matrixGrad (fun X : Matrix ι ι ℝ ↦ ((Xᵀ * H * X) * (Xᵀ * H * X)).trace) L =
      4 • (H * (L * Lᵀ) * H * L) :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_trace_sq_quad hH L)
/-- Exact matrix gradient of the paper's surrogate `paperApproxGradError`. -/
theorem matrixGrad_paperApproxGradError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS fBar : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    matrixGrad (paperApproxGradError nS fBar H) L =
      nS⁻¹ • ((2 * fBar ^ 2 + 2 * (Lᵀ * H * L).trace ^ 2 - 12 * fBar * (Lᵀ * H * L).trace) • L +
        (4 * (L * Lᵀ).trace * ((Lᵀ * H * L).trace - 3 * fBar)) • (H * L)) :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_paperApproxGradError nS fBar hH L)
/-- Exact matrix gradient of `leadingTaylorGradError` for symmetric `H`. -/
theorem matrixGrad_leadingTaylorGradError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS c d : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    matrixGrad (leadingTaylorGradError nS c d H) L =
      nS⁻¹ • (2 • ((c ^ 2 + 2 * c * d * (Lᵀ * H * L).trace) • L + (2 * c * d * (L * Lᵀ).trace) •
        (H * L) + (4 * c * d) • ((H * (L * Lᵀ) + (L * Lᵀ) * H) * L))) :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_leadingTaylorGradError nS c d hH L)

/-- Critical points of `paperApproxGradError + μ (tr(L Lᵀ) - S)` force `H * L = γ' • L`, and
`H = γ' • 1` when `L.det ≠ 0`. -/
theorem paperApproxGradError_lagrangian_critical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {nS fBar μ S : ℝ} (hnS : nS ≠ 0) {H : Matrix ι ι ℝ} (hH : H.IsSymm) {L : Matrix ι ι ℝ}
    (hcrit : matrixGrad (fun X ↦ paperApproxGradError nS fBar H X + μ * ((X * Xᵀ).trace - S)) L =
      0) (hcoeff : 4 * (L * Lᵀ).trace * ((Lᵀ * H * L).trace - 3 * fBar) ≠ 0) :
    (∃ γ' : ℝ, H * L = γ' • L) ∧ (L.det ≠ 0 → ∃ γ' : ℝ, H = γ' • (1 : Matrix ι ι ℝ)) := by
  rw [matrixGrad_add_lagrangian_penalty μ S
    (hasFDerivAt_paperApproxGradError nS fBar hH L)] at hcrit
  set α := 2 * fBar ^ 2 + 2 * (Lᵀ * H * L).trace ^ 2 - 12 * fBar * (Lᵀ * H * L).trace
  set β := 4 * (L * Lᵀ).trace * ((Lᵀ * H * L).trace - 3 * fBar)
  have hm := congrArg (fun M : Matrix ι ι ℝ ↦ nS • M) hcrit
  rw [smul_zero, smul_add, ← mul_smul, mul_inv_cancel₀ hnS, one_smul, smul_smul] at hm
  have hs := congrArg (fun M : Matrix ι ι ℝ ↦ β⁻¹ • M) (eq_neg_of_add_eq_zero_left
    (by rw [← hm]; module : β • (H * L) + (α + 2 * μ * nS) • L = 0))
  rw [← mul_smul, inv_mul_cancel₀ hcoeff, one_smul, smul_neg, smul_smul, ← neg_smul,
    show -(β⁻¹ * (α + 2 * μ * nS)) = -(α + 2 * μ * nS) / β by ring] at hs
  refine ⟨⟨_, hs⟩, fun hdet ↦ ⟨-(α + 2 * μ * nS) / β, ?_⟩⟩
  have hR := congrArg (fun M : Matrix ι ι ℝ ↦ M * L⁻¹) hs
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv L hdet.isUnit, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_nonsing_inv L hdet.isUnit] at hR
private lemma commute_of_commute_sq_poly {d : ℕ} {SMat H : Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : SMat.PosSemidef) (hcomm : Commute H (SMat.trace • SMat + 2 • (SMat * SMat))) :
    Commute SMat H := by
  let U : Matrix (Fin d) (Fin d) ℝ := hS_psd.isHermitian.eigenvectorUnitary
  let σ : Fin d → ℝ := hS_psd.isHermitian.eigenvalues
  have hUTU : Uᵀ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hS_psd.isHermitian.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have conjL (X Y : Matrix _ _ ℝ) : Uᵀ * (X * Y) * U = (Uᵀ * X * U) * (Uᵀ * Y * U) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᵀ, hUUT, Matrix.one_mul]
  have hmulU (X : Matrix _ _ ℝ) : U * (Uᵀ * X * U) * Uᵀ = X := by
    simp only [Matrix.mul_assoc, hUUT, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUUT, Matrix.one_mul]
  have hdiag : Uᵀ * SMat * U = Matrix.diagonal σ := by
    simpa [U, σ, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hS_psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hnn := hS_psd.eigenvalues_nonneg; set H' := Uᵀ * H * U
  let p : Fin d → ℝ := fun i ↦ SMat.trace * σ i + 2 * σ i ^ 2
  have hcomm' : Commute H' (Matrix.diagonal p) := by
    have hp : Uᵀ * (SMat.trace • SMat + 2 • (SMat * SMat)) * U = Matrix.diagonal p := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, two_smul,
        Matrix.mul_add, Matrix.add_mul, conjL, hdiag, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [p, hij]; ring
    have h0 := congrArg (fun M ↦ Uᵀ * M * U) hcomm.eq; rwa [conjL, conjL, hp] at h0
  have hcomm_diag : Commute H' (Matrix.diagonal σ) := by
    ext i j; have hij := congrArg (fun M : Matrix _ _ ℝ ↦ M i j) hcomm'.eq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    by_cases hH : H' i j = 0; · simp [hH]
    have hσ : σ i = σ j := by
      have hp : p i = p j := mul_right_cancel₀ hH (by linarith)
      dsimp [p] at hp; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [hnn i, hnn j, hS_psd.trace_nonneg]
    simp [hσ, mul_comm]
  have hback := congrArg (fun M ↦ U * M * Uᵀ) hcomm_diag.eq
  rw [← hdiag, ← conjL, ← conjL, hmulU, hmulU] at hback; exact hback.symm

/-- Unconditional commutation `[L * Lᵀ, H] = 0` at any constrained critical point of
`leadingTaylorGradError` with symmetric `H` (`nS ≠ 0`, `c * d ≠ 0`). -/
theorem leadingTaylorGradError_lagrangian_commute {d : ℕ} {nS c dCoeff μ S : ℝ} (hnS : nS ≠ 0)
    (hcd : c * dCoeff ≠ 0) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    {L : Matrix (Fin d) (Fin d) ℝ} (hcrit : matrixGrad (fun X ↦
      leadingTaylorGradError nS c dCoeff H X + μ * ((X * Xᵀ).trace - S)) L = 0) :
    Commute (L * Lᵀ) H := by
  rw [matrixGrad_add_lagrangian_penalty μ S
    (hasFDerivAt_leadingTaylorGradError nS c dCoeff hH L)] at hcrit; set SMat := L * Lᵀ
  have hmul : (c ^ 2 + 2 * c * dCoeff * (Lᵀ * H * L).trace + μ * nS) • SMat +
      (2 * c * dCoeff * SMat.trace) • (H * SMat) +
      (4 * c * dCoeff) • ((H * SMat + SMat * H) * SMat) = 0 := by
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (nS / 2) • (M * Lᵀ)) hcrit
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h0
    rw [Matrix.zero_mul, smul_zero, Matrix.add_mul, smul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, smul_smul, smul_smul, show nS / 2 * nS⁻¹ * 2 = 1 by
      field_simp [hnS], one_smul, show nS / 2 * (2 * μ) = μ * nS by ring, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc H L Lᵀ,
      Matrix.mul_assoc (H * SMat + SMat * H) L Lᵀ] at h0
    rw [← h0]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcomm_raw : (2 * c * dCoeff) • (H * (SMat.trace • SMat + 2 • (SMat * SMat)) -
      (SMat.trace • SMat + 2 • (SMat * SMat)) * H) = 0 := by
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M - Mᵀ) hmul
    simp only [Matrix.transpose_zero, sub_zero, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, show SMatᵀ = SMat by simp [SMat], hH.eq] at h0
    rw [← h0]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, smul_add, smul_sub, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine commute_of_commute_sq_poly (by simpa [SMat, Matrix.conjTranspose_eq_transpose_of_trivial]
    using (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).mul_mul_conjTranspose_same L)
    (sub_eq_zero.mp ((smul_eq_zero.mp hcomm_raw).resolve_left
      (by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hcd)))
private lemma hasFDerivAt_exactTaylorGradError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS c d : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    let SMat := L * Lᵀ; let M := Lᵀ * H * L
    HasFDerivAt (exactTaylorGradError nS c d H) (tracePairCLM (nS⁻¹ • ((2 * c ^ 2) • L +
      (2 * c * d) • (2 • (M.trace • L + SMat.trace • (H * L) +
        (2 : ℝ) • ((H * SMat + SMat * H) * L))) +
      d ^ 2 • ((2 * (M.trace ^ 2 + 2 * (M * M).trace)) • L + SMat.trace • ((4 * M.trace) •
        (H * L) + 8 • (H * SMat * H * L)) + (8 * M.trace) • ((H * SMat + SMat * H) * L) +
        (8 * (L * M * Lᵀ).trace) • (H * L) + 16 • ((H * SMat * H * SMat + H * SMat * SMat * H +
          SMat * H * SMat * H) * L))))) L := by
  have ht1 := hasFDerivAt_trace_mul_transpose L
  have ht2 := hasFDerivAt_trace_transpose_mul_symm hH L
  have ht3 := hasFDerivAt_trace_mul_quad_mul_transpose hH L
  rw [show exactTaylorGradError nS c d H = fun X ↦ nS⁻¹ * (c ^ 2 * (X * Xᵀ).trace + 2 * c * d *
      ((X * Xᵀ).trace * (Xᵀ * H * X).trace + 2 * (X * (Xᵀ * H * X) * Xᵀ).trace) + d ^ 2 *
      ((X * Xᵀ).trace * ((Xᵀ * H * X).trace * (Xᵀ * H * X).trace + 2 * ((Xᵀ * H * X) *
        (Xᵀ * H * X)).trace) + 4 * (X * (Xᵀ * H * X) * Xᵀ).trace * (Xᵀ * H * X).trace + 8 *
        (X * (Xᵀ * H * X) * (Xᵀ * H * X) * Xᵀ).trace)) from
    funext fun X ↦ by rw [exactTaylorGradError_eq nS c d hH X]; ring]
  refine (tracePair_const_mul nS⁻¹ (tracePair_add (tracePair_add (tracePair_const_mul (c ^ 2) ht1)
    (tracePair_const_mul (2 * c * d) (tracePair_add (tracePair_mul ht1 ht2)
      (tracePair_const_mul 2 ht3)))) (tracePair_const_mul (d ^ 2) (tracePair_add (tracePair_add
      (tracePair_mul ht1 (tracePair_add (tracePair_mul ht2 ht2)
        (tracePair_const_mul 2 (hasFDerivAt_trace_sq_quad hH L))))
      (tracePair_mul (tracePair_const_mul 4 ht3) ht2)) (tracePair_const_mul 8
      (hasFDerivAt_trace_mul_sq_quad_mul_transpose hH L)))))).congr_fderiv
    (congrArg tracePairCLM ?_); simp only [pow_two]; module

/-- Closed-form matrix gradient of `exactTaylorGradError` for symmetric `H`. -/
theorem matrixGrad_exactTaylorGradError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS c d : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) (L : Matrix ι ι ℝ) :
    let SMat : Matrix ι ι ℝ := L * Lᵀ
    let M : Matrix ι ι ℝ := Lᵀ * H * L
    let G₁ : Matrix ι ι ℝ := (2 * c ^ 2) • L
    let G₂ : Matrix ι ι ℝ := 2 • (M.trace • L + SMat.trace • (H * L) +
      (2 : ℝ) • ((H * SMat + SMat * H) * L))
    let G₃ : Matrix ι ι ℝ := (2 * (M.trace ^ 2 + 2 * (M * M).trace)) • L +
      SMat.trace • ((4 * M.trace) • (H * L) + 8 • (H * SMat * H * L)) +
      (8 * M.trace) • ((H * SMat + SMat * H) * L) + (8 * (L * M * Lᵀ).trace) • (H * L) +
      16 • ((H * SMat * H * SMat + H * SMat * SMat * H + SMat * H * SMat * H) * L)
    matrixGrad (exactTaylorGradError nS c d H) L = nS⁻¹ • (G₁ + (2 * c * d) • G₂ + d ^ 2 • G₃) :=
  matrixGrad_of_hasFDerivAt_tracePair (hasFDerivAt_exactTaylorGradError nS c d hH L)

/-- Whenever `L * Lᵀ` commutes with symmetric `H`, `(matrixGrad L) * Lᵀ` of the constrained
`exactTaylorGradError` Lagrangian is symmetric. -/
theorem exactTaylorGradError_commute_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nS c d μ S : ℝ) {H : Matrix ι ι ℝ} (hH : H.IsSymm) {L : Matrix ι ι ℝ}
    (hcomm : Commute (L * Lᵀ) H) : ((matrixGrad (fun X ↦
      exactTaylorGradError nS c d H X + μ * ((X * Xᵀ).trace - S)) L) * Lᵀ).IsSymm := by
  rw [matrixGrad_add_lagrangian_penalty μ S (hasFDerivAt_exactTaylorGradError nS c d hH L)]
  set SMat := L * Lᵀ; have hc : SMat * H = H * SMat := hcomm.eq
  have hcR (X : Matrix ι ι ℝ) : SMat * (H * X) = H * (SMat * X) := by
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hLLR (X : Matrix ι ι ℝ) : L * (Lᵀ * X) = SMat * X := by rw [← Matrix.mul_assoc]
  rw [Matrix.IsSymm]; simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, Matrix.add_mul,
    Matrix.smul_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    show SMatᵀ = SMat by simp [SMat], hH.eq, Matrix.mul_assoc, show L * Lᵀ = SMat from rfl, hLLR,
    hc, hcR]

end MatrixCalculus

section OrthogonalAlignment
private lemma trace_orth_diagonal_eq {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (hW : Wᵀ * W = 1)
    (x : Fin d → ℝ) : (W * Matrix.diagonal x * Wᵀ).trace = ∑ k, x k := by
  rw [Matrix.trace_mul_comm (W * _) Wᵀ, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    Matrix.trace_diagonal]
private lemma orth_diagonal_sq {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (hW : Wᵀ * W = 1)
    (s : Fin d → ℝ) : (W * Matrix.diagonal s * Wᵀ) * (W * Matrix.diagonal s * Wᵀ) =
      W * Matrix.diagonal (fun i ↦ s i ^ 2) * Wᵀ := by
  rw [show (W * Matrix.diagonal s * Wᵀ) * (W * Matrix.diagonal s * Wᵀ) = W * (Matrix.diagonal s *
    (Wᵀ * W) * Matrix.diagonal s) * Wᵀ by simp only [Matrix.mul_assoc], hW, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]; simp only [← sq]
private lemma trace_aba {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B * A).trace = (A * A * B).trace := by
  rw [Matrix.trace_mul_comm (A * B) A, Matrix.mul_assoc]
private lemma trace_orth_diagonal_mul_orth_diagonal {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ)
    (a s : Fin d → ℝ) : ((V * Matrix.diagonal s * Vᵀ) * (U * Matrix.diagonal a * Uᵀ)).trace =
      ∑ i : Fin d, ∑ j : Fin d, s i * a j * ((Vᵀ * U) i j) ^ 2 := by
  rw [show ((V * Matrix.diagonal s * Vᵀ) * (U * Matrix.diagonal a * Uᵀ)).trace =
      (Matrix.diagonal s * (Vᵀ * U) * Matrix.diagonal a * (Vᵀ * U)ᵀ).trace by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.trace_mul_comm V _]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
    Finset.sum_ite_eq', Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Isospectral upper trace bound via doubly substochastic spectral overlap weights, with equality
at aligned eigenbases (`V = U`). -/
theorem trace_aligned_upper {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a s : Fin d → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha : Antitone a)
    (hs_nn : ∀ i, 0 ≤ s i) (hs : Antitone s) :
    ((V * Matrix.diagonal s * Vᵀ) * (U * Matrix.diagonal a * Uᵀ)).trace ≤ ∑ k : Fin d, s k * a k ∧
      ((U * Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal a * Uᵀ)).trace =
        ∑ k : Fin d, s k * a k :=
  ⟨by rw [trace_orth_diagonal_mul_orth_diagonal]; exact
      Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hs_nn hs ha_nn ha
        (Matrix.isDoublySubstochastic_sq_transpose_mul hV hU),
   by rw [show (U * Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal a * Uᵀ) = U *
        (Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal a) * Uᵀ by simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, trace_orth_diagonal_eq hU]⟩

/-- Isospectral upper bound for `tr(Σ^2 A)` with equality at aligned eigenbases. -/
theorem trace_sq_aligned_upper {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a s : Fin d → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha : Antitone a)
    (hs_nn : ∀ i, 0 ≤ s i) (hs : Antitone s) :
    ((V * Matrix.diagonal s * Vᵀ) * (V * Matrix.diagonal s * Vᵀ) *
        (U * Matrix.diagonal a * Uᵀ)).trace ≤ ∑ k : Fin d, s k ^ 2 * a k ∧
      ((U * Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Uᵀ) *
        (U * Matrix.diagonal a * Uᵀ)).trace = ∑ k : Fin d, s k ^ 2 * a k := by
  rw [orth_diagonal_sq hV, orth_diagonal_sq hU]
  exact trace_aligned_upper hU hV ha_nn ha (fun i ↦ sq_nonneg (s i))
    (fun _ _ hij ↦ pow_le_pow_left₀ (hs_nn _) (hs hij) 2)

/-- Isospectral lower bound `∑ k, s k * a (Fin.rev k) ≤ tr(Σ A)`. -/
theorem trace_aligned_lower {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a s : Fin d → ℝ} (ha : Antitone a) (hs_nn : ∀ i, 0 ≤ s i)
    (hs : Antitone s) : ∑ k : Fin d, s k * a (Fin.rev k) ≤
      ((V * Matrix.diagonal s * Vᵀ) * (U * Matrix.diagonal a * Uᵀ)).trace := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : NeZero d := ⟨hd.ne'⟩; let C := a 0; let b : Fin d → ℝ := fun i ↦ C - a (Fin.rev i)
    let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if Fin.rev i = j then 1 else 0
    have hP : Pᵀ * P = 1 := by
      ext i j; simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Fin.rev i) (fun _ _ hk ↦ by simp [Fin.rev_eq_iff, hk])
        (by simp)]; by_cases hij : i = j <;> simp [hij]
    have hUrev : (U * P)ᵀ * (U * P) = 1 := by
      rw [show (U * P)ᵀ * (U * P) = Pᵀ * (Uᵀ * U) * P by simp [Matrix.mul_assoc], hU,
        Matrix.mul_one, hP]
    have hdiff : C • (1 : Matrix (Fin d) (Fin d) ℝ) - U * Matrix.diagonal a * Uᵀ =
        (U * P) * Matrix.diagonal b * (U * P)ᵀ := by
      rw [show (U * P) * Matrix.diagonal b * (U * P)ᵀ =
          U * (P * Matrix.diagonal b * Pᵀ) * Uᵀ by simp [Matrix.mul_assoc],
        show P * Matrix.diagonal b * Pᵀ = C • 1 - Matrix.diagonal a by
          ext i j; by_cases hij : i = j <;> simp [P, b, Matrix.mul_apply, hij, Fin.rev_rev],
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        mul_eq_one_comm.mp hU]
    have hup := (trace_aligned_upper hUrev hV (fun i ↦ sub_nonneg.mpr (ha (Fin.zero_le _)))
      (fun _ _ hij ↦ sub_le_sub_left (ha (Fin.rev_le_rev.mpr hij)) C) hs_nn hs).1
    rw [← hdiff, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_one, trace_orth_diagonal_eq hV, smul_eq_mul] at hup
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hup; linarith

/-- Aligned eigenbasis (`L₀ * L₀ᵀ = U * diagonal s * Uᵀ`) minimizes `leadingTaylorGradError` at
`H = -A` among all matrices `L` with isospectral `L * Lᵀ = V * diagonal s * Vᵀ`. -/
theorem leadingTaylorGradError_aligned_le {d : ℕ} {nS c dCoeff : ℝ} (hnS : 0 ≤ nS) (hc : 0 ≤ c)
    (hd : 0 ≤ dCoeff) {U V : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a s : Fin d → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (ha : Antitone a) (hs_nn : ∀ i, 0 ≤ s i)
    (hs : Antitone s) {L L₀ : Matrix (Fin d) (Fin d) ℝ} (hL : L * Lᵀ = V * Matrix.diagonal s * Vᵀ)
    (hL₀ : L₀ * L₀ᵀ = U * Matrix.diagonal s * Uᵀ) :
    leadingTaylorGradError nS c dCoeff (-(U * Matrix.diagonal a * Uᵀ)) L₀ ≤
      leadingTaylorGradError nS c dCoeff (-(U * Matrix.diagonal a * Uᵀ)) L := by
  rw [leadingTaylorGradError_eq_sigma, leadingTaylorGradError_eq_sigma, hL, hL₀]
  have ht1 := trace_aligned_upper hU hV ha_nn ha hs_nn hs
  have ht2 := trace_sq_aligned_upper hU hV ha_nn ha hs_nn hs
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  rw [trace_orth_diagonal_eq hV, trace_orth_diagonal_eq hU, ht1.2, trace_aba, trace_aba, ht2.2]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht1.1
    (Fintype.sum_nonneg hs_nn)) (mul_le_mul_of_nonneg_left ht2.1 zero_le_two))
    (by positivity : 0 ≤ 2 * c * dCoeff)
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnS)

/-- Anti-aligned eigenbasis (`L_anti * L_antiᵀ = U * diagonal (s ∘ Fin.rev) * Uᵀ`, matching the
DAS fixed-point inverse-Hessian ordering `(L Lᵀ)⁻¹ ∝ A`) **maximizes** unweighted
`leadingTaylorGradError` at `H = -A` among all matrices `L` with isospectral
`L * Lᵀ = V * diagonal s * Vᵀ` (whenever `0 ≤ nS`, `0 ≤ c`, `0 ≤ dCoeff`). -/
theorem leadingTaylorGradError_anti_aligned_ge {d : ℕ} {nS c dCoeff : ℝ} (hnS : 0 ≤ nS)
    (hc : 0 ≤ c) (hd : 0 ≤ dCoeff) {U V : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a s : Fin d → ℝ} (ha : Antitone a) (hs_nn : ∀ i, 0 ≤ s i)
    (hs : Antitone s) {L L_anti : Matrix (Fin d) (Fin d) ℝ}
    (hL : L * Lᵀ = V * Matrix.diagonal s * Vᵀ)
    (hL_anti : L_anti * L_antiᵀ = U * Matrix.diagonal (fun k ↦ s (Fin.rev k)) * Uᵀ) :
    leadingTaylorGradError nS c dCoeff (-(U * Matrix.diagonal a * Uᵀ)) L ≤
      leadingTaylorGradError nS c dCoeff (-(U * Matrix.diagonal a * Uᵀ)) L_anti := by
  rw [leadingTaylorGradError_eq_sigma, leadingTaylorGradError_eq_sigma, hL, hL_anti]
  have htr_rev : ∑ k : Fin d, s (Fin.rev k) = ∑ k : Fin d, s k :=
    Fintype.sum_equiv Fin.revPerm _ s fun _ ↦ rfl
  have ht1_rev : ∑ k : Fin d, s (Fin.rev k) * a k = ∑ k : Fin d, s k * a (Fin.rev k) :=
    Fintype.sum_equiv Fin.revPerm _ (fun k ↦ s k * a (Fin.rev k)) fun k ↦ by simp
  have ht2_rev : ∑ k : Fin d, s (Fin.rev k) ^ 2 * a k = ∑ k : Fin d, s k ^ 2 * a (Fin.rev k) :=
    Fintype.sum_equiv Fin.revPerm _ (fun k ↦ s k ^ 2 * a (Fin.rev k)) fun k ↦ by simp
  have ht1 := trace_aligned_lower hU hV ha hs_nn hs
  have ht2 := trace_aligned_lower hU hV ha (fun i ↦ sq_nonneg (s i))
    (fun _ _ hij ↦ pow_le_pow_left₀ (hs_nn _) (hs hij) 2)
  rw [← orth_diagonal_sq hV] at ht2
  have h_anti_1 : ((U * Matrix.diagonal (fun k ↦ s (Fin.rev k)) * Uᵀ) *
      (U * Matrix.diagonal a * Uᵀ)).trace = ∑ k : Fin d, s (Fin.rev k) * a k := by
    rw [show (U * Matrix.diagonal (fun k ↦ s (Fin.rev k)) * Uᵀ) *
        (U * Matrix.diagonal a * Uᵀ) = U * (Matrix.diagonal (fun k ↦ s (Fin.rev k)) *
        (Uᵀ * U) * Matrix.diagonal a) * Uᵀ by simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, trace_orth_diagonal_eq hU]
  have h_anti_2 : ((U * Matrix.diagonal (fun k ↦ s (Fin.rev k)) * Uᵀ) *
      (U * Matrix.diagonal a * Uᵀ) *
      (U * Matrix.diagonal (fun k ↦ s (Fin.rev k)) * Uᵀ)).trace =
      ∑ k : Fin d, s (Fin.rev k) ^ 2 * a k := by
    rw [trace_aba, orth_diagonal_sq hU,
      show (U * Matrix.diagonal (fun k ↦ s (Fin.rev k) ^ 2) * Uᵀ) *
        (U * Matrix.diagonal a * Uᵀ) = U * (Matrix.diagonal (fun k ↦ s (Fin.rev k) ^ 2) *
        (Uᵀ * U) * Matrix.diagonal a) * Uᵀ by simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, trace_orth_diagonal_eq hU]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  rw [trace_orth_diagonal_eq hV, trace_orth_diagonal_eq hU, htr_rev, h_anti_1, ht1_rev,
    h_anti_2, ht2_rev, trace_aba]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht1
    (Fintype.sum_nonneg hs_nn)) (mul_le_mul_of_nonneg_left ht2 zero_le_two))
    (by positivity : 0 ≤ 2 * c * dCoeff)
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnS)

/-- In the small-window regime `∑ k, s k * a k ≤ 3 * fBar`, aligned eigenbasis minimizes the
paper's surrogate `paperApproxGradError` at `H = A`. -/
theorem paperApproxGradError_aligned_le {d : ℕ} {nS fBar : ℝ} (hnS : 0 ≤ nS)
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a s : Fin d → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha : Antitone a) (hs_nn : ∀ i, 0 ≤ s i) (hs : Antitone s)
    (hwin : ∑ k : Fin d, s k * a k ≤ 3 * fBar) {L L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hL : L * Lᵀ = V * Matrix.diagonal s * Vᵀ) (hL₀ : L₀ * L₀ᵀ = U * Matrix.diagonal s * Uᵀ) :
    paperApproxGradError nS fBar (U * Matrix.diagonal a * Uᵀ) L₀ ≤
      paperApproxGradError nS fBar (U * Matrix.diagonal a * Uᵀ) L := by
  set A := U * Matrix.diagonal a * Uᵀ
  simp only [paperApproxGradError_apply, trace_transpose_mul_self, trace_mul_symm_trace_eq, hL,
    hL₀]; have ht1 := trace_aligned_upper hU hV ha_nn ha hs_nn hs
  rw [trace_orth_diagonal_eq hV, trace_orth_diagonal_eq hU, ht1.2]
  have hp := mul_nonneg (sub_nonneg.mpr ht1.1) (show 0 ≤ 6 * fBar - (∑ k, s k * a k +
    ((V * Matrix.diagonal s * Vᵀ) * A).trace) by linarith [ht1.1])
  have hsc := mul_le_mul_of_nonneg_left (show (∑ k, s k * a k) ^ 2 - 6 * fBar * ∑ k, s k * a k ≤
    ((V * Matrix.diagonal s * Vᵀ) * A).trace ^ 2 - 6 * fBar * ((V * Matrix.diagonal s * Vᵀ) *
      A).trace by linarith) (Fintype.sum_nonneg hs_nn)
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnS)

end OrthogonalAlignment

section GaussianObjectiveVariance

open TauCeti.Probability (multivariateGaussianPDFReal multivariateGaussianPDFReal_def
  multivariateGaussian_eq_withDensity measurable_multivariateGaussianPDF
  multivariateGaussianPDF_lt_top toReal_multivariateGaussianPDF integral_eval_multivariateGaussian
  covMatrix_multivariateGaussian)
private lemma gaussianKernel_matrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L : Matrix ι ι ℝ) : (1 + (2 : ℝ) • (Lᵀ * (Mᵀ * M) * L)).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    Matrix.PosDef.one.add_posSemidef (((Matrix.posSemidef_conjTranspose_mul_self
      M).conjTranspose_mul_mul_same L).smul (by norm_num))
private lemma stdGaussianDensity_mul_gaussianObjective_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar v : EuclideanSpace ℝ ι) :
    let B : Matrix ι ι ℝ := 1 + (2 : ℝ) • (Lᵀ * (Mᵀ * M) * L)
    stdGaussianDensity (EuclideanSpace ℝ ι) v * (gaussianObjective M xBar
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + xBar)) ^ 2 = (2 * Real.pi) ^
      (-(Fintype.card ι : ℝ)) * B.det ^ (-(1 : ℝ) / 2) * multivariateGaussianPDFReal 0 B⁻¹ v := by
  intro B; set z := Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) L v)
  have hB : B.PosDef := gaussianKernel_matrix_posDef M L
  have hdet : B.det ^ (-(1 : ℝ) / 2) * (B⁻¹).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hB.det_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hB.det_pos _).ne']
  have hinnerB : ‖v‖ ^ 2 / 2 + ‖z‖ ^ 2 = ⟪v, B.toEuclideanLin v⟫_ℝ / 2 := by
    have hML : ‖z‖ ^ 2 = ⟪v, (Lᵀ * (Mᵀ * M) * L).toEuclideanLin v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]; dsimp [z]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        ← Matrix.toEuclideanCLM_apply]
      simpa [Matrix.mul_assoc] using
        (Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (𝕜 := ℝ) (M * L)ᴴ 1 v v).symm
    rw [← real_inner_self_eq_norm_sq, hML, ← Matrix.toEuclideanCLM_apply]
    simp [B, inner_add_right, inner_smul_right]; ring
  simp only [gaussianObjective_apply, add_sub_cancel_right, stdGaussianDensity_apply,
    finrank_euclideanSpace, multivariateGaussianPDFReal_def, sub_zero,
    Matrix.nonsing_inv_nonsing_inv B hB.det_pos.ne'.isUnit]
  set pi := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  have hpi : pi * pi ^ 2 = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ)) * pi := by
    dsimp [pi]; rw [sq, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_add (by positivity)]; congr 1; ring
  have hexp : Real.exp (-‖v‖ ^ 2 / 2) * (Real.exp (-‖z‖ ^ 2 / 2)) ^ 2 =
      Real.exp (-⟪v, B.toEuclideanLin v⟫_ℝ / 2) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add]; congr 1; linarith [hinnerB]
  calc (pi * Real.exp (-‖v‖ ^ 2 / 2)) * (pi * Real.exp (-‖z‖ ^ 2 / 2)) ^ 2
      = (pi * pi ^ 2) * (Real.exp (-‖v‖ ^ 2 / 2) * (Real.exp (-‖z‖ ^ 2 / 2)) ^ 2) *
          (B.det ^ (-(1 : ℝ) / 2) * (B⁻¹).det ^ (-(1 : ℝ) / 2)) := by rw [hdet]; ring
    _ = _ := by rw [hpi, hexp]; ring
private lemma integral_quad_gaussianObjective_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L A : Matrix ι ι ℝ) (xBar : EuclideanSpace ℝ ι) :
    let B : Matrix ι ι ℝ := 1 + (2 : ℝ) • (Lᵀ * (Mᵀ * M) * L)
    ∫ v : EuclideanSpace ℝ ι, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L v, Matrix.toEuclideanCLM (𝕜 := ℝ)
      A (Matrix.toEuclideanCLM (𝕜 := ℝ) L v)⟫_ℝ * (gaussianObjective M xBar
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + xBar)) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ)) * B.det ^ (-(1 : ℝ) / 2) *
        (A * L * B⁻¹ * Lᵀ).trace := by
  intro B; have hBinv : B⁻¹.PosDef := (gaussianKernel_matrix_posDef M L).inv
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
  have hfn : (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v *
      (⟪T L v, T A (T L v)⟫_ℝ * (gaussianObjective M xBar (T L v + xBar)) ^ 2)) =
      fun v ↦ ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ)) * B.det ^ (-(1 : ℝ) / 2)) *
        (multivariateGaussianPDFReal 0 B⁻¹ v * ⟪(Lᵀ * A * L).toEuclideanLin v, v⟫_ℝ) := by
    ext v; have hpt := stdGaussianDensity_mul_gaussianObjective_sq M L xBar v
    dsimp only [B] at hpt ⊢; simp only [T, Matrix.toEuclideanCLM_apply] at hpt ⊢
    rw [show Lᵀ * A * L = Lᴴ * A * L by simp, Matrix.inner_toEuclideanLin_toEuclideanLin,
      real_inner_comm, mul_left_comm, mul_comm ⟪_, _⟫_ℝ, hpt]; ring
  let μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 B⁻¹
  have hdens : ∫ v, multivariateGaussianPDFReal 0 B⁻¹ v * ⟪(Lᵀ * A * L).toEuclideanLin v, v⟫_ℝ =
      ∫ v : EuclideanSpace ℝ ι, ⟪(Lᵀ * A * L).toEuclideanLin v, v⟫_ℝ ∂μ := by
    dsimp only [μ]; rw [multivariateGaussian_eq_withDensity hBinv 0,
      integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF 0 B⁻¹)
        (Filter.Eventually.of_forall (multivariateGaussianPDF_lt_top 0 B⁻¹))]
    simp only [toReal_multivariateGaussianPDF, smul_eq_mul]
  have hcov : ∫ v, ⟪(Lᵀ * A * L).toEuclideanLin v, v⟫_ℝ ∂μ = (Lᵀ * A * L * B⁻¹).trace := by
    have hint0 := TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id μ μ)
    simpa [μ, hint0, sub_zero, covMatrix_multivariateGaussian 0 hBinv.posSemidef] using
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ
        IsGaussian.memLp_two_id (Lᵀ * A * L)
  rw [integral_stdGaussian_eq_volume_integral]
  simp only [smul_eq_mul]
  rw [hfn, integral_const_mul, hdens, hcov]
  dsimp only [B]; rw [Matrix.mul_assoc Lᵀ A L, Matrix.mul_assoc Lᵀ (A * L),
    Matrix.trace_mul_comm Lᵀ, Matrix.mul_assoc (A * L), Matrix.mul_assoc A]

/-- Exact unweighted step variance `E_{v ∼ N(0, I)}[‖f(L v + xBar) • (L v)‖^2]` for
`f = gaussianObjective M xBar`. -/
theorem gaussianObjective_unweighted_step_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar : EuclideanSpace ℝ ι) :
    let B : Matrix ι ι ℝ := 1 + (2 : ℝ) • (Lᵀ * (Mᵀ * M) * L)
    ∫ v : EuclideanSpace ℝ ι, ‖gaussianObjective M xBar
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + xBar) • Matrix.toEuclideanCLM (𝕜 := ℝ) L v‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ)) *
      B.det ^ (-(1 : ℝ) / 2) * (L * B⁻¹ * Lᵀ).trace := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
  have hfn : (fun v ↦ ‖gaussianObjective M xBar (T L v + xBar) • T L v‖ ^ 2) = fun v ↦
      ⟪T L v, T 1 (T L v)⟫_ℝ * (gaussianObjective M xBar (T L v + xBar)) ^ 2 := by
    ext v; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm,
      ← real_inner_self_eq_norm_sq]; simp [T]
  rw [hfn]; simpa only [Matrix.one_mul] using integral_quad_gaussianObjective_sq M L 1 xBar

/-- Exact curvature-weighted step variance `E_{v ∼ N(0, I)}[⟨L v, (Mᵀ M)(L v)⟩ f(L v + xBar)^2]`
for `f = gaussianObjective M xBar`. -/
theorem gaussianObjective_curvature_weighted_step_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar : EuclideanSpace ℝ ι) :
    let A : Matrix ι ι ℝ := Mᵀ * M; let B : Matrix ι ι ℝ := 1 + (2 : ℝ) • (Lᵀ * A * L)
    ∫ v : EuclideanSpace ℝ ι, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L v, Matrix.toEuclideanCLM (𝕜 := ℝ)
      A (Matrix.toEuclideanCLM (𝕜 := ℝ) L v)⟫_ℝ * (gaussianObjective M xBar
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + xBar)) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ)) * B.det ^ (-(1 : ℝ) / 2) *
        (A * L * B⁻¹ * Lᵀ).trace := integral_quad_gaussianObjective_sq M L (Mᵀ * M) xBar

/-- Non-vacuous `Fin 2` witness matching the co-ordered curve in `variancedx.png`: when `Σ` is
co-ordered with `-H = diag(4, 1)`, aligned `L = diag(0.2, 0.1)` strictly beats `π/2`-rotated
`L_rot` for `exactTaylorGradError` (`0.03265875 < 0.04248`), illustrating
`leadingTaylorGradError_aligned_le` (contrast `erratum_fixed_point_unweighted_error_reversal` for
the anti-ordered DAS fixed point `Σ ∝ A⁻¹`). -/
theorem witness_exactTaylor_aligned_lt_rotated :
    let H : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.diagonal ![4, 1]
    let L_aligned : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.2, 0.1]
    let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0.1], ![-0.2, 0]]
    exactTaylorGradError 1 1 (1 / 2) H L_aligned < exactTaylorGradError 1 1 (1 / 2) H L_rot := by
  intro H L_aligned L_rot; have hH : H.IsSymm := (Matrix.isSymm_diagonal _).neg
  rw [exactTaylorGradError_eq 1 1 (1 / 2) hH, exactTaylorGradError_eq 1 1 (1 / 2) hH]
  simp only [H, L_aligned, L_rot, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num

/-- Non-vacuous `Fin 2` witness: aligned `L = diag(0.2, 0.1)` strictly beats `π/2`-rotated `L_rot`
for `paperApproxGradError` (`0.000445 < 0.02632`). -/
theorem witness_paperApprox_aligned_lt_rotated :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let L_aligned : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.2, 0.1]
    let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0.1], ![-0.2, 0]]
    paperApproxGradError 1 1 A L_aligned < paperApproxGradError 1 1 A L_rot := by
  intro A L_aligned L_rot
  simp only [paperApproxGradError_apply, A, L_aligned, L_rot, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num
private lemma diag2_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_left_inv (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb])

/-- Non-vacuous `Fin 2` witness for `gaussianObjective` with `M = diag(1, 2)` (`A = diag(1, 4)`):
inverse-Hessian-aligned `L = diag(0.2, 0.1)` (`L Lᵀ ∝ A⁻¹`) achieves strictly smaller
curvature-weighted step variance than `π/2`-rotated `L_rot`. -/
theorem witness_curvatureWeighted_aligned_lt_rotated :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * M; let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let L_aligned : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.2, 0.1]
    let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0.1], ![-0.2, 0]]
    ∫ v : EuclideanSpace ℝ (Fin 2), ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L_aligned v,
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) L_aligned v)⟫_ℝ *
      (gaussianObjective M xBar (Matrix.toEuclideanCLM (𝕜 := ℝ) L_aligned v + xBar)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) < ∫ v : EuclideanSpace ℝ (Fin 2),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) L_rot v, Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (Matrix.toEuclideanCLM (𝕜 := ℝ) L_rot v)⟫_ℝ * (gaussianObjective M xBar
        (Matrix.toEuclideanCLM (𝕜 := ℝ) L_rot v + xBar)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  intro M A xBar L_aligned L_rot
  rw [gaussianObjective_curvature_weighted_step_variance M L_aligned xBar,
    gaussianObjective_curvature_weighted_step_variance M L_rot xBar,
    mul_assoc ((2 * Real.pi) ^ _), mul_assoc ((2 * Real.pi) ^ _)]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hB1 : 1 + (2 : ℝ) • (L_alignedᵀ * (Mᵀ * M) * L_aligned) =
      Matrix.diagonal ![1.08, 1.08] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, L_aligned] <;> norm_num
  have hB2 : 1 + (2 : ℝ) • (L_rotᵀ * (Mᵀ * M) * L_rot) = Matrix.diagonal ![1.32, 1.02] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, L_rot, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hB1, hB2, Matrix.det_diagonal, Matrix.det_diagonal, diag2_inv (by norm_num) (by norm_num),
    diag2_inv (by norm_num) (by norm_num)]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, M, L_aligned, L_rot, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    Matrix.of_apply]
  norm_num; refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast ((1683 / 1250 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

end GaussianObjectiveVariance

end

end Papers.arxiv_2405_01731
