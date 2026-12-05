module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.AppendixTheorems
public import Papers.arxiv_2403_00140.SampleMoments

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Smoothness, Gradient, and Hessian Positive Definiteness of the Optimal-Transport Loss

This module establishes $C^2$ (and $C^\infty$) regularity on the strictly positive radical locus and
feasible balls around $(\boldsymbol{\beta}, \sigma_\epsilon^2)$, explicit Euclidean gradient
`\label{def:gradvarphi_n}` and Hessian formulas, and strict positive definiteness of the population
optimal-transport Hessian $\mathbf{H}(\boldsymbol{\beta}, \sigma_\epsilon^2)$ for Polina
Arsenteva, Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear regression
between variables that are never jointly observed: application in in vivo experiments"*,
`arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.paramSigmaSq_pos_of_mem_interior`,
  `Papers.arxiv_2403_00140.var_eps_pos_of_mem_interior`,
  `Papers.arxiv_2403_00140.paramSigmaSq_ge_of_mem_closedBall`,
  `Papers.arxiv_2403_00140.quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall`,
  `Papers.arxiv_2403_00140.quadFormSymm_add_paramSigmaSq_pos_of_mem_ball`: radical positivity
  on interior balls around $(\boldsymbol{\beta}, \sigma_\epsilon^2)$.
- `Papers.arxiv_2403_00140.isOpen_otSmoothDomain`,
  `Papers.arxiv_2403_00140.contDiffOn_otLoss`,
  `Papers.arxiv_2403_00140.contDiffOn_otLoss_ball`,
  `Papers.arxiv_2403_00140.contDiffOn_otEmpiricalLoss_ball`: `ContDiffOn ℝ n` (including `n = 2`)
  regularity of population and empirical optimal-transport losses.
- `Papers.arxiv_2403_00140.otGrad`, `Papers.arxiv_2403_00140.otMeanJacVec`,
  `Papers.arxiv_2403_00140.otVarGradVec`,
  `Papers.arxiv_2403_00140.gradient_otLoss_eq`,
  `Papers.arxiv_2403_00140.gradient_otEmpiricalLoss_eq`,
  `Papers.arxiv_2403_00140.otGrad_true_eq_zero`,
  `Papers.arxiv_2403_00140.gradient_otLoss_true_eq_zero`: explicit Euclidean gradient
  `\label{def:gradvarphi_n}` and score vanishing at the truth.
- `Papers.arxiv_2403_00140.otEmbedCovMatrix`, `Papers.arxiv_2403_00140.otHessianMatrix`,
  `Papers.arxiv_2403_00140.isSymm_otHessianMatrix`,
  `Papers.arxiv_2403_00140.continuousOn_otHessianMatrix`,
  `Papers.arxiv_2403_00140.euclidHessianMatrix_otLoss_eq`,
  `Papers.arxiv_2403_00140.euclidHessianMatrix_otEmpiricalLoss_eq`: explicit Euclidean Hessian,
  symmetry, and joint continuity in moments and parameters.
- `Papers.arxiv_2403_00140.dotProduct_mulVec_otPopHessian_eq`,
  `Papers.arxiv_2403_00140.posDef_otPopHessian`,
  `Papers.arxiv_2403_00140.isUnit_det_otPopHessian`,
  `Papers.arxiv_2403_00140.isSymm_otPopHessian`: sum-of-squares quadratic form and positive
  definiteness of the population optimal-transport Hessian under $\mathbf{H}_1$ and
  $\sigma_\epsilon^2 > 0$.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{def:gradvarphi_n}` (`Vivo_LR_11-24.tex:663-669`): `otGrad`, `gradient_otLoss_eq`,
  `gradient_otEmpiricalLoss_eq`.
- `\label{prop:ot_asympt_norm}` Hessian positivity (`Vivo_LR_11-24.tex:675-755`):
  `otHessianMatrix`, `isSymm_otHessianMatrix`, `continuousOn_otHessianMatrix`,
  `euclidHessianMatrix_otLoss_eq`, `dotProduct_mulVec_otPopHessian_eq`, `posDef_otPopHessian`,
  `isUnit_det_otPopHessian`.

## Formalization Notes

- In `\label{prop:ot_asympt_norm}` (`Vivo_LR_11-24.tex:272-281, 662, 704`), the source omits
  interiority `θ₀ ∈ interior Θ` (which forces $\sigma_\epsilon^2 > 0$ when
  $\Theta \subseteq \{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$) and writes `2` for the `(0, 0)`
  entry of $\mathbf{H}(\boldsymbol{\beta}, \sigma_\epsilon^2)$ assuming $\sum_k \pi_k = 1$; for
  general positive weights $\pi_k > 0$, the exact `(0, 0)` entry in `otHessianMatrix` is
  $2 \sum_{k=1}^K \pi_k$.
- Notice `dotProduct_mulVec_otPopHessian_eq` and `posDef_otPopHessian` avoid the block-determinant
  algebra altogether via direct positive-weight sum-of-squares factorization.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section SmoothnessAndGradient

/-- Any interior point `θ₀ ∈ interior Θ` of a subset `Θ ⊆ {θ | 0 ≤ paramSigmaSq θ}` has
strictly positive variance component `0 < paramSigmaSq θ₀`. -/
theorem paramSigmaSq_pos_of_mem_interior {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {θ₀ : EuclideanSpace ℝ (Fin (d + 2))} (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    (hmem : θ₀ ∈ interior Θ) :
    0 < paramSigmaSq θ₀ := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmem)
  let e : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)
  let θ' : EuclideanSpace ℝ (Fin (d + 2)) := θ₀ - (r / 2) • e
  have hdist : dist θ' θ₀ < r := by
    rw [dist_eq_norm,
      show θ' - θ₀ = (-(r / 2)) • e by dsimp [θ']; rw [sub_sub_cancel_left, neg_smul],
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos),
      show ‖e‖ = 1 by simp [e]]
    linarith
  have hnn : 0 ≤ paramSigmaSq θ' := hΘ_sub (interior_subset (hr_ball hdist))
  have hcoord : paramSigmaSq θ' = paramSigmaSq θ₀ - r / 2 := by
    simp [θ', e, paramSigmaSq_apply, EuclideanSpace.single]
  linarith

/-- If `(β, Var[ε; P]) ∈ interior Θ` for `Θ ⊆ {θ | 0 ≤ paramSigmaSq θ}`, then `0 < Var[ε; P]`. -/
theorem var_eps_pos_of_mem_interior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (ε : Ω → ℝ) (β : EuclideanSpace ℝ (Fin (d + 1)))
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    (hΘ_sub : Θ ⊆ {θ | 0 ≤ paramSigmaSq θ})
    (hmem : joinParam β (Var[ε; P]) ∈ interior Θ) :
    0 < Var[ε; P] := by
  simpa only [paramSigmaSq_joinParam] using paramSigmaSq_pos_of_mem_interior hΘ_sub hmem

/-- On `Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)` with `0 < σ₀Sq`, every `θ` satisfies
`0 < σ₀Sq / 2 ∧ σ₀Sq / 2 ≤ paramSigmaSq θ`. -/
theorem paramSigmaSq_ge_of_mem_closedBall {d : ℕ} (β₀ : EuclideanSpace ℝ (Fin (d + 1)))
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hθ : θ ∈ Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) :
    0 < σ₀Sq / 2 ∧ σ₀Sq / 2 ≤ paramSigmaSq θ := by
  have hnorm : ‖θ - joinParam β₀ σ₀Sq‖ ≤ σ₀Sq / 2 := by simpa [dist_eq_norm] using hθ
  have hcoord : |paramSigmaSq θ - σ₀Sq| ≤ σ₀Sq / 2 := by
    calc |paramSigmaSq θ - σ₀Sq| = ‖(θ - joinParam β₀ σ₀Sq) (Fin.last (d + 1))‖ := by
          rw [Real.norm_eq_abs, PiLp.sub_apply, paramSigmaSq_apply, joinParam_last]
      _ ≤ ‖θ - joinParam β₀ σ₀Sq‖ := PiLp.norm_apply_le _ _
      _ ≤ σ₀Sq / 2 := hnorm
  exact ⟨half_pos hσ, by linarith [(abs_le.mp hcoord).1]⟩

private lemma quadFormSymm_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadFormSymm A v := by
  rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), PiLp.inner_apply]
  have hdot : (∑ r : Fin d, ⟪v r, (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) r⟫_ℝ) =
      star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply, star_trivial,
      dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hdot]; exact hA.dotProduct_mulVec_nonneg v.ofLp

/-- On `Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)` with `0 < σ₀Sq` and positive semidefinite
`ΓX k`, every `θ` satisfies `0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ`
for all `k : Fin K`. -/
theorem quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall {d K : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ} (hΓ : ∀ k, (ΓX k).PosSemidef)
    {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hθ : θ ∈ Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) (k : Fin K) :
    0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ := by
  have h1 := quadFormSymm_nonneg_of_posSemidef (hΓ k) (slopeVec (paramBeta θ))
  obtain ⟨hpos, h2⟩ := paramSigmaSq_ge_of_mem_closedBall β₀ hσ hθ
  linarith

/-- Open-ball specialization of `quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall`. -/
theorem quadFormSymm_add_paramSigmaSq_pos_of_mem_ball {d K : ℕ}
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ} (hΓ : ∀ k, (ΓX k).PosSemidef)
    {θ : EuclideanSpace ℝ (Fin (d + 2))} (hθ : θ ∈ Metric.ball (joinParam β₀ σ₀Sq) (σ₀Sq / 2))
    (k : Fin K) :
    0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ :=
  quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β₀ hσ hΓ (Metric.ball_subset_closedBall hθ) k

private noncomputable def paramBetaCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  { toFun := paramBeta
    map_add' := fun x y ↦ by ext i; simp [paramBeta_apply]
    map_smul' := fun c x ↦ by ext i; simp [paramBeta_apply]
    cont := by
      rw [show (paramBeta : EuclideanSpace ℝ (Fin (d + 2)) → _) =
          fun θ ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ θ i.castSucc from funext paramBeta_def]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous) }

private noncomputable def slopeVecCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toFun := slopeVec
    map_add' := fun x y ↦ by ext j; simp [slopeVec_apply]
    map_smul' := fun c x ↦ by ext j; simp [slopeVec_apply]
    cont := by
      rw [show (slopeVec : EuclideanSpace ℝ (Fin (d + 1)) → _) =
          fun γ ↦ WithLp.toLp 2 fun j : Fin d ↦ γ j.succ from funext slopeVec_def]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous) }

private noncomputable def slopeParamCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (slopeVecCLM d).comp (paramBetaCLM d)

private noncomputable def paramSigmaSqCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ :=
  { toFun := paramSigmaSq
    map_add' := fun x y ↦ by simp [paramSigmaSq_apply]
    map_smul' := fun c x ↦ by simp [paramSigmaSq_apply]
    cont := by
      rw [show (paramSigmaSq : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) =
          fun θ ↦ θ (Fin.last (d + 1)) from funext paramSigmaSq_def]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (d + 1))).continuous }

private noncomputable def interceptCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ :=
  { toFun := fun θ ↦ (paramBeta θ) 0
    map_add' := fun x y ↦ by simp [paramBeta_apply]
    map_smul' := fun c x ↦ by simp [paramBeta_apply]
    cont := by
      rw [show (fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦ (paramBeta θ) 0) =
          fun θ ↦ θ 0 from funext fun θ ↦ by simp [paramBeta_apply]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 2))).continuous }

@[simp]
private lemma slopeParamCLM_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    slopeParamCLM d θ = slopeVec (paramBeta θ) := rfl

@[simp]
private lemma paramSigmaSqCLM_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    paramSigmaSqCLM d θ = paramSigmaSq θ := rfl

@[simp]
private lemma interceptCLM_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    interceptCLM d θ = (paramBeta θ) 0 := rfl

/-- The strictly positive radical locus `{θ | ∀ k, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ))
+ paramSigmaSq θ}` is open in $\mathbb{R}^{d+2}$. -/
theorem isOpen_otSmoothDomain {d K : ℕ} (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    IsOpen {θ : EuclideanSpace ℝ (Fin (d + 2)) |
      ∀ k : Fin K, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ} := by
  have hset : {θ : EuclideanSpace ℝ (Fin (d + 2)) |
        ∀ k : Fin K, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ} =
      ⋂ k : Fin K, (fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦
        quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) ⁻¹' Set.Ioi 0 := by
    ext θ; simp
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage ?_
  have hq : Continuous fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) := by
    simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← slopeParamCLM_apply]
    exact (slopeParamCLM d).continuous.inner
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k)).comp (slopeParamCLM d)).continuous)
  exact hq.add (paramSigmaSqCLM d).continuous

/-- Smoothness (`ContDiffOn ℝ n`, including `n = 2` and `n = ∞`) of `otLoss` on the open locus
where every radical `quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ` is strictly
positive. -/
theorem contDiffOn_otLoss {d K : ℕ} (n : WithTop ℕ∞) (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) :
    ContDiffOn ℝ n (otLoss π μX μY σY ΓX)
      {θ | ∀ k : Fin K, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ} := by
  rw [otLoss_def]
  refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul ?_
  have hf : ContDiff ℝ n fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ := by
    simp_rw [← interceptCLM_apply, ← slopeParamCLM_apply]
    exact (contDiff_const.sub (interceptCLM d).contDiff).sub
      (ContDiff.inner ℝ (slopeParamCLM d).contDiff contDiff_const)
  have hq : ContDiff ℝ n fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦
      quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ := by
    simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← slopeParamCLM_apply,
      ← paramSigmaSqCLM_apply]
    exact (ContDiff.inner ℝ (slopeParamCLM d).contDiff
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k)).comp (slopeParamCLM d)).contDiff).add
      (paramSigmaSqCLM d).contDiff
  have hsqrt : ContDiffOn ℝ n (fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦
        √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))
      {θ | ∀ j : Fin K, 0 < quadFormSymm (ΓX j) (slopeVec (paramBeta θ)) + paramSigmaSq θ} :=
    hq.contDiffOn.sqrt fun θ hθ ↦ (hθ k).ne'
  exact (hf.contDiffOn.pow 2).add ((contDiffOn_const.sub hsqrt).pow 2)

/-- Open-ball `ContDiffOn ℝ 2` smoothness of `otLoss` on
`Metric.ball (joinParam β₀ σ₀Sq) (σ₀Sq / 2)` whenever `0 < σ₀Sq` and each `ΓX k` is positive
semidefinite. -/
theorem contDiffOn_otLoss_ball {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (hΓ : ∀ k, (ΓX k).PosSemidef)
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) :
    ContDiffOn ℝ 2 (otLoss π μX μY σY ΓX) (Metric.ball (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) :=
  (contDiffOn_otLoss 2 π μX μY σY ΓX).mono fun _ hθ k ↦
    quadFormSymm_add_paramSigmaSq_pos_of_mem_ball β₀ hσ hΓ hθ k

/-- Open-ball `ContDiffOn ℝ 2` smoothness of `otEmpiricalLoss` on
`Metric.ball (joinParam β₀ σ₀Sq) (σ₀Sq / 2)` for any `0 < σ₀Sq` and any sample sizes `nx, ny`. -/
theorem contDiffOn_otEmpiricalLoss_ball {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) :
    ContDiffOn ℝ 2 (otEmpiricalLoss π xSample ySample)
      (Metric.ball (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) := by
  rw [otEmpiricalLoss_def]
  exact contDiffOn_otLoss_ball π _ _ _ _ (posSemidef_sampleGroupCovX xSample) β₀ hσ

/-- Explicit Euclidean gradient `\label{def:gradvarphi_n}` of `otLoss` at `θ`. -/
noncomputable def otGrad {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  joinParam
    (joinBeta
      (-2 * ∑ k : Fin K, π k * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ))
      (WithLp.toLp 2 fun j : Fin d ↦ ∑ k : Fin K, π k *
        (-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) * μX k j +
          2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
            ((ΓX k *ᵥ (slopeVec (paramBeta θ)).ofLp) j))))
    (∑ k : Fin K, π k *
      (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)))

/-- Defining formula for `otGrad`. -/
lemma otGrad_def {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otGrad π μX μY σY ΓX θ =
      joinParam
        (joinBeta
          (-2 * ∑ k : Fin K, π k * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ))
          (WithLp.toLp 2 fun j : Fin d ↦ ∑ k : Fin K, π k *
            (-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) * μX k j +
              2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
                ((ΓX k *ᵥ (slopeVec (paramBeta θ)).ofLp) j))))
        (∑ k : Fin K, π k *
          (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))) := by rfl

/-- Intercept (`0`-th) coordinate of `otGrad`. -/
@[simp]
lemma otGrad_apply_zero {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otGrad π μX μY σY ΓX θ 0 =
      -2 * ∑ k : Fin K, π k * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) := by
  rw [otGrad_def, show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl,
    joinParam_castSucc, joinBeta_zero]

/-- Slope (`j.castSucc.succ`-th) coordinate of `otGrad`. -/
@[simp]
lemma otGrad_apply_castSucc_succ {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) (j : Fin d) :
    otGrad π μX μY σY ΓX θ j.castSucc.succ =
      ∑ k : Fin K, π k *
        (-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) * μX k j +
          2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
            ((ΓX k *ᵥ (slopeVec (paramBeta θ)).ofLp) j)) := by
  rw [otGrad_def, ← Fin.castSucc_succ, joinParam_castSucc, joinBeta_succ]

/-- Slope (`j.succ.castSucc`-th) coordinate of `otGrad`. -/
lemma otGrad_apply_succ_castSucc {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) (j : Fin d) :
    otGrad π μX μY σY ΓX θ j.succ.castSucc =
      ∑ k : Fin K, π k *
        (-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ) * μX k j +
          2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
            ((ΓX k *ᵥ (slopeVec (paramBeta θ)).ofLp) j)) := by
  rw [Fin.castSucc_succ, otGrad_apply_castSucc_succ]

/-- Variance (`Fin.last (d + 1)`) coordinate of `otGrad`. -/
@[simp]
lemma otGrad_apply_last {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otGrad π μX μY σY ΓX θ (Fin.last (d + 1)) =
      ∑ k : Fin K, π k *
        (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) := by
  rw [otGrad_def, joinParam_last]

/-- Per-group mean Jacobian direction `(1, μX, 0) ∈ ℝ^{d+2}`. -/
noncomputable def otMeanJacVec {d : ℕ} (μX : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  joinParam (joinBeta 1 μX) 0

/-- Defining formula for `otMeanJacVec`. -/
lemma otMeanJacVec_def {d : ℕ} (μX : EuclideanSpace ℝ (Fin d)) :
    otMeanJacVec μX = joinParam (joinBeta 1 μX) 0 := by rfl

/-- Intercept coordinate (`0`) of `otMeanJacVec`. -/
@[simp]
lemma otMeanJacVec_zero {d : ℕ} (μX : EuclideanSpace ℝ (Fin d)) :
    otMeanJacVec μX 0 = 1 := by
  rw [otMeanJacVec_def, show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl,
    joinParam_castSucc, joinBeta_zero]

/-- Slope coordinate (`j.castSucc.succ`) of `otMeanJacVec`. -/
@[simp]
lemma otMeanJacVec_castSucc_succ {d : ℕ} (μX : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    otMeanJacVec μX j.castSucc.succ = μX j := by
  rw [otMeanJacVec_def, ← Fin.castSucc_succ, joinParam_castSucc, joinBeta_succ]

/-- Variance coordinate (`Fin.last (d + 1)`) of `otMeanJacVec`. -/
@[simp]
lemma otMeanJacVec_last {d : ℕ} (μX : EuclideanSpace ℝ (Fin d)) :
    otMeanJacVec μX (Fin.last (d + 1)) = 0 := by
  rw [otMeanJacVec_def, joinParam_last]

/-- Per-group variance-radical gradient direction `(0, 2 ΓX γ_{-0}, 1) ∈ ℝ^{d+2}`. -/
noncomputable def otVarGradVec {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (γSlope : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 2)) :=
  joinParam (joinBeta 0 (2 • WithLp.toLp 2 (ΓX *ᵥ γSlope.ofLp))) 1

/-- Defining formula for `otVarGradVec`. -/
lemma otVarGradVec_def {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (γSlope : EuclideanSpace ℝ (Fin d)) :
    otVarGradVec ΓX γSlope =
      joinParam (joinBeta 0 (2 • WithLp.toLp 2 (ΓX *ᵥ γSlope.ofLp))) 1 := by
  rfl

/-- Intercept coordinate (`0`) of `otVarGradVec`. -/
@[simp]
lemma otVarGradVec_zero {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (γSlope : EuclideanSpace ℝ (Fin d)) :
    otVarGradVec ΓX γSlope 0 = 0 := by
  rw [otVarGradVec_def, show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl,
    joinParam_castSucc, joinBeta_zero]

/-- Slope coordinate (`j.castSucc.succ`) of `otVarGradVec`. -/
@[simp]
lemma otVarGradVec_castSucc_succ {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (γSlope : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    otVarGradVec ΓX γSlope j.castSucc.succ = 2 * (ΓX *ᵥ γSlope.ofLp) j := by
  rw [otVarGradVec_def, ← Fin.castSucc_succ, joinParam_castSucc, joinBeta_succ,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp, two_smul, two_mul]

/-- Variance coordinate (`Fin.last (d + 1)`) of `otVarGradVec`. -/
@[simp]
lemma otVarGradVec_last {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (γSlope : EuclideanSpace ℝ (Fin d)) :
    otVarGradVec ΓX γSlope (Fin.last (d + 1)) = 1 := by
  rw [otVarGradVec_def, joinParam_last]

private lemma inner_otMeanJacVec {d : ℕ} (μX : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin (d + 2))) :
    ⟪otMeanJacVec μX, v⟫_ℝ = (paramBeta v) 0 + ⟪slopeVec (paramBeta v), μX⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [otMeanJacVec_last, RCLike.inner_apply, conj_trivial, mul_zero, add_zero,
    Fin.castSucc_zero, otMeanJacVec_zero, mul_one, Fin.castSucc_succ, otMeanJacVec_castSucc_succ,
    paramBeta_apply, slopeVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ (μX j)

private lemma inner_otVarGradVec {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ)
    (γSlope : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin (d + 2))) :
    ⟪otVarGradVec ΓX γSlope, v⟫_ℝ =
      2 * ⟪slopeVec (paramBeta v), Matrix.toEuclideanCLM (𝕜 := ℝ) ΓX γSlope⟫_ℝ +
        paramSigmaSq v := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ, PiLp.inner_apply]
  simp only [otVarGradVec_last, RCLike.inner_apply, conj_trivial, mul_one, Fin.castSucc_zero,
    otVarGradVec_zero, mul_zero, zero_add, Fin.castSucc_succ, otVarGradVec_castSucc_succ,
    paramSigmaSq_apply, slopeVec_apply, paramBeta_apply, Matrix.toEuclideanCLM_apply_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]; ring

private lemma otGrad_eq_sum_vectors {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otGrad π μX μY σY ΓX θ =
      ∑ k : Fin K, π k •
        ((-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ)) •
            otMeanJacVec (μX k) +
          (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) •
            otVarGradVec (ΓX k) (slopeVec (paramBeta θ))) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.lastCases ?_ (fun r ↦ Fin.cases ?_ (fun j ↦ ?_) r) i
  · simp [otGrad_apply_last]
  · simp only [Fin.castSucc_zero, otGrad_apply_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      otMeanJacVec_zero, mul_one, otVarGradVec_zero, mul_zero, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [Fin.castSucc_succ, otGrad_apply_castSucc_succ, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, otMeanJacVec_castSucc_succ, otVarGradVec_castSucc_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasFDerivAt_quadFormSymm_slope {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦ quadFormSymm A (slopeVec (paramBeta x)))
      ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A (slopeVec (paramBeta θ)))).comp (slopeParamCLM d))
      θ := by
  have h1 : HasFDerivAt (slopeParamCLM d) (slopeParamCLM d) θ := (slopeParamCLM d).hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (slopeParamCLM d x))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (slopeParamCLM d)) θ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp (slopeParamCLM d)).hasFDerivAt
  have hinner := HasFDerivAt.inner ℝ h1 h2
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    rw [Matrix.adjoint_toEuclideanCLM, (Matrix.isHermitian_iff_isSymm.mpr hA).eq]
  have heq : (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
        ⟪slopeParamCLM d x, Matrix.toEuclideanCLM (𝕜 := ℝ) A (slopeParamCLM d x)⟫_ℝ) =
      fun x ↦ quadFormSymm A (slopeVec (paramBeta x)) := by
    ext x; rw [quadFormSymm_apply, slopeParamCLM_apply, Matrix.toEuclideanCLM_apply]
  rw [heq] at hinner
  refine hinner.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, slopeParamCLM_apply]
  have hsym : ⟪slopeVec (paramBeta θ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (slopeVec (paramBeta v))⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A (slopeVec (paramBeta θ)), slopeVec (paramBeta v)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  rw [hsym, real_inner_comm (slopeVec (paramBeta v))]; ring

private lemma hasFDerivAt_otLoss {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (hΓ : ∀ k, (ΓX k).IsSymm)
    {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hq : ∀ k : Fin K, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) :
    HasFDerivAt (otLoss π μX μY σY ΓX)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2))) (otGrad π μX μY σY ΓX θ))
      θ := by
  have hterm (k : Fin K) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦
          π k * ((μY k - (paramBeta x) 0 - ⟪slopeVec (paramBeta x), μX k⟫_ℝ) ^ 2 +
            (σY k - √(quadFormSymm (ΓX k) (slopeVec (paramBeta x)) + paramSigmaSq x)) ^ 2))
        (π k • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))
          ((-2 * (μY k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), μX k⟫_ℝ)) •
              otMeanJacVec (μX k) +
            (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) •
              otVarGradVec (ΓX k) (slopeVec (paramBeta θ))))) θ := by
    let fk : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦
      μY k - (paramBeta x) 0 - ⟪slopeVec (paramBeta x), μX k⟫_ℝ
    have hfk_eq (x : EuclideanSpace ℝ (Fin (d + 2))) :
        fk x = μY k - ⟪otMeanJacVec (μX k), x⟫_ℝ := by
      dsimp only [fk]; rw [inner_otMeanJacVec]; ring
    let lk : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2))) (otMeanJacVec (μX k))
    have hfk : HasFDerivAt fk (-lk) θ := by
      have hlin := lk.hasFDerivAt (x := θ)
      have hsub := ((hasFDerivAt_const (𝕜 := ℝ) (μY k) θ).fun_sub hlin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ hfk_eq x)
      simpa only [zero_sub] using hsub
    have hfk2 : HasFDerivAt (fun x ↦ (fk x) ^ 2) ((2 * fk θ) • (-lk)) θ := by
      simpa using hfk.pow 2
    let qk : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦
      quadFormSymm (ΓX k) (slopeVec (paramBeta x)) + paramSigmaSq x
    let dqk : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ :=
      (2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec (paramBeta θ)))).comp
        (slopeParamCLM d) + paramSigmaSqCLM d
    have hqk : HasFDerivAt qk dqk θ :=
      (hasFDerivAt_quadFormSymm_slope (hΓ k) θ).fun_add (paramSigmaSqCLM d).hasFDerivAt
    have hsq_pos : 0 < √(qk θ) := Real.sqrt_pos.mpr (hq k)
    have hgk : HasFDerivAt (fun x ↦ σY k - √(qk x)) (-(1 / (2 * √(qk θ))) • dqk) θ := by
      simpa only [zero_sub, ← neg_smul] using
        (hasFDerivAt_const (𝕜 := ℝ) (σY k) θ).fun_sub (hqk.sqrt (hq k).ne')
    have hgk2 : HasFDerivAt (fun x ↦ (σY k - √(qk x)) ^ 2)
        ((2 * (σY k - √(qk θ))) • (-(1 / (2 * √(qk θ))) • dqk)) θ := by
      simpa using hgk.pow 2
    refine ((hfk2.fun_add hgk2).const_mul (π k)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, neg_apply, InnerProductSpace.toDual_apply_apply, map_add,
      map_smul, smul_eq_mul, lk, dqk, ContinuousLinearMap.comp_apply, slopeParamCLM_apply,
      paramSigmaSqCLM_apply]
    rw [inner_otMeanJacVec, inner_otVarGradVec]
    have hsc : 2 * (σY k - √(qk θ)) * -(1 / (2 * √(qk θ))) = 1 - σY k / √(qk θ) := by
      field_simp [hsq_pos.ne']; ring
    dsimp only [fk, qk] at hsc ⊢
    have hcomm : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec (paramBeta θ)),
        slopeVec (paramBeta v)⟫_ℝ =
        ⟪slopeVec (paramBeta v),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec (paramBeta θ))⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm, ← hsc]
    ring
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [show (fun x ↦ ∑ k : Fin K, π k *
      ((μY k - (paramBeta x) 0 - ⟪slopeVec (paramBeta x), μX k⟫_ℝ) ^ 2 +
        (σY k - √(quadFormSymm (ΓX k) (slopeVec (paramBeta x)) + paramSigmaSq x)) ^ 2)) =
      otLoss π μX μY σY ΓX from funext fun x ↦ (otLoss_apply π μX μY σY ΓX x).symm] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [otGrad_eq_sum_vectors, sum_apply, smul_apply, map_sum, map_smul,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]

/-- Exact Euclidean gradient identification: whenever each `ΓX k` is symmetric and every radical
`quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ` is strictly positive,
`gradient (otLoss π μX μY σY ΓX) θ = otGrad π μX μY σY ΓX θ`. -/
theorem gradient_otLoss_eq {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (hΓ : ∀ k, (ΓX k).IsSymm)
    {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hq : ∀ k : Fin K, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) :
    gradient (otLoss π μX μY σY ΓX) θ = otGrad π μX μY σY ΓX θ := by
  have hg := (hasFDerivAt_otLoss π μX μY σY ΓX hΓ hq).hasGradientAt.gradient
  rw [hg, LinearIsometryEquiv.symm_apply_apply]

/-- Empirical Euclidean gradient identification on `Metric.closedBall (joinParam β₀ σ₀Sq)
(σ₀Sq / 2)` for `0 < σ₀Sq`. -/
theorem gradient_otEmpiricalLoss_eq {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hθ : θ ∈ Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) :
    gradient (otEmpiricalLoss π xSample ySample) θ =
      otGrad π (sampleGroupMeanX xSample) (sampleGroupMeanY ySample)
        (sampleGroupStdY ySample) (sampleGroupCovX xSample) θ := by
  rw [otEmpiricalLoss_def]
  exact gradient_otLoss_eq π _ _ _ _
    (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (posSemidef_sampleGroupCovX xSample k).isHermitian)
    (quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β₀ hσ
      (posSemidef_sampleGroupCovX xSample) hθ)

/-- Vanishing of `otGrad` at the population truth `joinParam β (Var[ε; P])` whenever
`0 < Var[ε; P]`. -/
theorem otGrad_true_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (hVar : 0 < Var[ε; P])
    (π : Fin K → ℝ) :
    otGrad π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G)
      (joinParam β (Var[ε; P])) = 0 := by
  have hmean (k : Fin K) :
      condMeanY P Y G k - (paramBeta (joinParam β (Var[ε; P]))) 0 -
        ⟪slopeVec (paramBeta (joinParam β (Var[ε; P]))), condMeanX P X G k⟫_ℝ = 0 := by
    rw [paramBeta_joinParam, condMeanY_eq h (hX.integrable one_le_two) k]; ring
  have hstd (k : Fin K) :
      1 - condStdY P Y G k / √(quadFormSymm (condCovX P X G k)
        (slopeVec (paramBeta (joinParam β (Var[ε; P])))) +
        paramSigmaSq (joinParam β (Var[ε; P]))) = 0 := by
    rw [paramBeta_joinParam, paramSigmaSq_joinParam, condStdY_apply, condVarY_eq h hX k,
      add_comm (Var[ε; P])]
    have hprob := isProbabilityMeasure_cond_group h k
    have hX_meas := (isGroupedLinearModel_iff.mp h).1
    have hmap_id : MemLp id 2 ((P[|G ⁻¹' {k}]).map X) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr (memLp_X_cond h hX k)
    have hq_nn : 0 ≤ quadFormSymm (condCovX P X G k) (slopeVec β) := by
      rw [condCovX_apply, quadFormSymm_apply, ← TauCeti.covarianceBilin_eq_covMatrix _ hmap_id]
      exact covarianceBilin_self_nonneg _
    rw [div_self (Real.sqrt_pos.mpr (by linarith)).ne', sub_self]
  ext i
  refine Fin.lastCases ?_ (fun r ↦ Fin.cases ?_ (fun j ↦ ?_) r) i
  · rw [otGrad_apply_last]; simp_rw [hstd, mul_zero, Finset.sum_const_zero]; rfl
  · rw [Fin.castSucc_zero, otGrad_apply_zero]
    simp_rw [hmean, mul_zero, Finset.sum_const_zero, mul_zero]; rfl
  · rw [Fin.castSucc_succ, otGrad_apply_castSucc_succ]
    simp only [hmean, hstd, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]; rfl

/-- Vanishing of `gradient` of the population `otLoss` at `joinParam β (Var[ε; P])` whenever
`0 < Var[ε; P]`. -/
theorem gradient_otLoss_true_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (hVar : 0 < Var[ε; P])
    (π : Fin K → ℝ) :
    gradient (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
      (joinParam β (Var[ε; P])) = 0 := by
  have hX_meas := (isGroupedLinearModel_iff.mp h).1
  have hPos (k : Fin K) : (condCovX P X G k).PosSemidef := by
    have hprob := isProbabilityMeasure_cond_group h k
    rw [condCovX_apply]
    exact TauCeti.posSemidef_covMatrix _
      ((memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr
        (memLp_X_cond h hX k))
  rw [gradient_otLoss_eq π _ _ _ _
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian)
      (fun k ↦ quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
        (Metric.mem_closedBall_self (by positivity)) k),
    otGrad_true_eq_zero h hX hVar π]

end SmoothnessAndGradient

section HessianAndPositiveDefiniteness

/-- Embeds a `d × d` covariate covariance matrix into the slope block `(1..d, 1..d)` of a
`(d + 2) × (d + 2)` parameter Hessian matrix. -/
def otEmbedCovMatrix {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun (i m : Fin (d + 2)) ↦
    if _ : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ d then
      if _ : 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ d then
        ΓX ⟨i.1 - 1, by omega⟩ ⟨m.1 - 1, by omega⟩
      else 0
    else 0

/-- Defining formula for `otEmbedCovMatrix`. -/
lemma otEmbedCovMatrix_def {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) :
    otEmbedCovMatrix ΓX = Matrix.of fun (i m : Fin (d + 2)) ↦
      if _ : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ d then
        if _ : 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ d then
          ΓX ⟨i.1 - 1, by omega⟩ ⟨m.1 - 1, by omega⟩
        else 0
      else 0 := by rfl

/-- Variance row (`Fin.last (d + 1)`) of `otEmbedCovMatrix` is zero. -/
@[simp]
lemma otEmbedCovMatrix_last_left {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) (m : Fin (d + 2)) :
    otEmbedCovMatrix ΓX (Fin.last (d + 1)) m = 0 := by
  rw [otEmbedCovMatrix_def, Matrix.of_apply]; simp [Fin.val_last]

/-- Variance column (`Fin.last (d + 1)`) of `otEmbedCovMatrix` is zero. -/
@[simp]
lemma otEmbedCovMatrix_last_right {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) (i : Fin (d + 2)) :
    otEmbedCovMatrix ΓX i (Fin.last (d + 1)) = 0 := by
  rw [otEmbedCovMatrix_def, Matrix.of_apply]
  split_ifs with h₁ h₂
  · exfalso; have := h₂.2; rw [Fin.val_last] at this; omega
  · rfl
  · rfl

/-- Intercept row (`0`) of `otEmbedCovMatrix` is zero. -/
@[simp]
lemma otEmbedCovMatrix_zero_left {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) (m : Fin (d + 2)) :
    otEmbedCovMatrix ΓX 0 m = 0 := by
  rw [otEmbedCovMatrix_def, Matrix.of_apply]; simp

/-- Intercept column (`0`) of `otEmbedCovMatrix` is zero. -/
@[simp]
lemma otEmbedCovMatrix_zero_right {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) (i : Fin (d + 2)) :
    otEmbedCovMatrix ΓX i 0 = 0 := by
  rw [otEmbedCovMatrix_def, Matrix.of_apply]
  split_ifs with h₁ h₂
  · exfalso; have := h₂.1; simp at this
  · rfl
  · rfl

/-- Slope block entry `(j₁.castSucc.succ, j₂.castSucc.succ)` of `otEmbedCovMatrix`. -/
@[simp]
lemma otEmbedCovMatrix_castSucc_succ {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) (j₁ j₂ : Fin d) :
    otEmbedCovMatrix ΓX j₁.castSucc.succ j₂.castSucc.succ = ΓX j₁ j₂ := by
  simp [otEmbedCovMatrix_def]

/-- Explicit Hessian matrix of `otLoss π μX μY σY ΓX` at `θ ∈ ℝ^{d+2}`. -/
noncomputable def otHessianMatrix {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun i m ↦ ∑ k : Fin K, π k *
    (2 * otMeanJacVec (μX k) i * otMeanJacVec (μX k) m +
      (1 / 2) * σY k *
        ((quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) *
          √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))⁻¹ *
        (otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) i *
          otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) m) +
      2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
        otEmbedCovMatrix (ΓX k) i m)

/-- Defining formula for `otHessianMatrix`. -/
lemma otHessianMatrix_def {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otHessianMatrix π μX σY ΓX θ = Matrix.of fun i m ↦ ∑ k : Fin K, π k *
      (2 * otMeanJacVec (μX k) i * otMeanJacVec (μX k) m +
        (1 / 2) * σY k *
          ((quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) *
            √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))⁻¹ *
          (otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) i *
            otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) m) +
        2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
          otEmbedCovMatrix (ΓX k) i m) := by rfl

/-- Entrywise evaluation lemma for `otHessianMatrix`. -/
@[simp]
lemma otHessianMatrix_apply {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2)))
    (i m : Fin (d + 2)) :
    otHessianMatrix π μX σY ΓX θ i m = ∑ k : Fin K, π k *
      (2 * otMeanJacVec (μX k) i * otMeanJacVec (μX k) m +
        (1 / 2) * σY k *
          ((quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) *
            √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))⁻¹ *
          (otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) i *
            otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) m) +
        2 * (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
          otEmbedCovMatrix (ΓX k) i m) := by rfl

/-- Symmetry of `otHessianMatrix` whenever every `ΓX k` is symmetric. -/
theorem isSymm_otHessianMatrix {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (hΓ : ∀ k, (ΓX k).IsSymm)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    (otHessianMatrix π μX σY ΓX θ).IsSymm := by
  ext i m
  rw [Matrix.transpose_apply, otHessianMatrix_apply, otHessianMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hE : otEmbedCovMatrix (ΓX k) m i = otEmbedCovMatrix (ΓX k) i m := by
    simp only [otEmbedCovMatrix_def, Matrix.of_apply]
    split_ifs <;> first | exact (hΓ k).apply _ _ | rfl
  rw [hE]; ring

/-- Joint continuity of `otHessianMatrix` in `(μX, σY, ΓX, θ)` on the open locus where every
radical `quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ` is strictly positive. -/
theorem continuousOn_otHessianMatrix {d K : ℕ} (π : Fin K → ℝ) :
    ContinuousOn
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
          (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) ↦
        otHessianMatrix π p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | ∀ k : Fin K,
        0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) + paramSigmaSq p.2.2.2} := by
  let S := {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ×
      (Fin K → Matrix (Fin d) (Fin d) ℝ) × EuclideanSpace ℝ (Fin (d + 2)) |
    ∀ k : Fin K,
      0 < quadFormSymm (p.2.2.1 k) (slopeVec (paramBeta p.2.2.2)) + paramSigmaSq p.2.2.2}
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i m ↦ ?_
  simp_rw [Set.domRestrict_apply, otHessianMatrix_apply]
  refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
  have hμX : Continuous fun p : S ↦ p.1.1 k :=
    ((continuous_apply k).comp continuous_fst).comp continuous_subtype_val
  have hσY : Continuous fun p : S ↦ p.1.2.1 k :=
    ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).comp continuous_subtype_val
  have hΓX : Continuous fun p : S ↦ p.1.2.2.1 k :=
    ((continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).comp
      continuous_subtype_val
  have hθ : Continuous fun p : S ↦ p.1.2.2.2 :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp continuous_subtype_val
  have hslope : Continuous fun p : S ↦ slopeVec (paramBeta p.1.2.2.2) :=
    (slopeParamCLM d).continuous.comp hθ
  have hq : Continuous fun p : S ↦
      quadFormSymm (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2)) + paramSigmaSq p.1.2.2.2 := by
    have hL : Continuous fun p : S ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2)) :=
      (Matrix.continuous_toEuclideanCLM.comp hΓX).clm_apply hslope
    have hquad : Continuous fun p : S ↦
        quadFormSymm (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2)) := by
      simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact hslope.inner hL
    exact hquad.add ((paramSigmaSqCLM d).continuous.comp hθ)
  have hq_pos : ∀ p : S, 0 < quadFormSymm (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2)) +
      paramSigmaSq p.1.2.2.2 := fun p ↦ p.2 k
  have hsqrt_q := hq.sqrt
  have hq_inv := (hq.mul hsqrt_q).inv₀ fun p ↦
    mul_ne_zero (hq_pos p).ne' (Real.sqrt_pos.mpr (hq_pos p)).ne'
  have hu (a : Fin (d + 2)) : Continuous fun p : S ↦ otMeanJacVec (p.1.1 k) a := by
    refine Fin.lastCases (by simp [continuous_const])
      (fun r ↦ Fin.cases (by simp [Fin.castSucc_zero, continuous_const]) (fun j ↦ ?_) r) a
    rw [show (fun p : S ↦ otMeanJacVec (p.1.1 k) j.succ.castSucc) = fun p : S ↦ p.1.1 k j from
      funext fun p ↦ by simp [Fin.castSucc_succ]]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hμX
  have hc (a : Fin (d + 2)) : Continuous fun p : S ↦
      otVarGradVec (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2)) a := by
    refine Fin.lastCases (by simp [continuous_const])
      (fun r ↦ Fin.cases (by simp [Fin.castSucc_zero, continuous_const]) (fun j ↦ ?_) r) a
    have hmul : Continuous fun p : S ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2))) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((Matrix.continuous_toEuclideanCLM.comp hΓX).clm_apply hslope)
    rw [show (fun p : S ↦ otVarGradVec (p.1.2.2.1 k) (slopeVec (paramBeta p.1.2.2.2))
          j.succ.castSucc) = fun p : S ↦ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (p.1.2.2.1 k)
          (slopeVec (paramBeta p.1.2.2.2))) j from funext fun p ↦ by
        simp [Fin.castSucc_succ]]
    exact hmul.const_mul 2
  have hemb : Continuous fun p : S ↦ otEmbedCovMatrix (p.1.2.2.1 k) i m := by
    simp only [otEmbedCovMatrix_def, Matrix.of_apply]
    split_ifs
    · exact ((continuous_apply _).comp ((continuous_apply _).comp hΓX))
    all_goals exact continuous_const
  exact ((((hu i).const_mul 2).mul (hu m)).add
    (((hσY.const_mul (1 / 2)).mul hq_inv).mul ((hc i).mul (hc m)))).add
    (((continuous_const.sub (hσY.div hsqrt_q fun p ↦
      (Real.sqrt_pos.mpr (hq_pos p)).ne')).const_mul 2).mul hemb)

private lemma otVarGradVec_coord_clm {d : ℕ} (ΓX : Matrix (Fin d) (Fin d) ℝ) (j : Fin (d + 2)) :
    ∃ L : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ,
      (∀ x, otVarGradVec ΓX (slopeVec (paramBeta x)) j =
        L x + if j = Fin.last (d + 1) then 1 else 0) ∧
      (∀ m, L (EuclideanSpace.single m (1 : ℝ)) = 2 * otEmbedCovMatrix ΓX j m) := by
  refine Fin.lastCases ?_ (fun r ↦ Fin.cases ?_ (fun a ↦ ?_) r) j
  · exact ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩
  · refine ⟨0, fun _ ↦ ?_, fun _ ↦ by simp [Fin.castSucc_zero]⟩
    rw [Fin.castSucc_zero, otVarGradVec_zero, zero_apply, zero_add]
    exact (ite_eq_right_iff.mpr fun h ↦ by simp [Fin.ext_iff] at h).symm
  · refine ⟨(2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) ΓX).comp (slopeParamCLM d))), fun x ↦ ?_, fun m ↦ ?_⟩
    · rw [Fin.castSucc_succ, otVarGradVec_castSucc_succ, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        PiLp.proj_apply, slopeParamCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      have hne : a.castSucc.succ ≠ Fin.last (d + 1) := by simp [Fin.ext_iff]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero, Matrix.mulVec, dotProduct]
    · simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        PiLp.proj_apply, slopeParamCLM_apply]
      refine Fin.lastCases ?_ (fun r₂ ↦ Fin.cases ?_ (fun b ↦ ?_) r₂) m
      · have hz : slopeVec (paramBeta (EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ))) = 0 := by
          ext i; simp [EuclideanSpace.single, Fin.ext_iff]; omega
        simp [hz, Fin.castSucc_succ]
      · have hz : slopeVec (paramBeta (EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ))) = 0 := by
          ext i; simp [EuclideanSpace.single, Fin.ext_iff]
        rw [Fin.castSucc_zero, hz, map_zero, PiLp.zero_apply, mul_zero, Fin.castSucc_succ,
          otEmbedCovMatrix_zero_right, mul_zero]
      · have he : slopeVec (paramBeta (EuclideanSpace.single b.castSucc.succ (1 : ℝ))) =
            EuclideanSpace.single b (1 : ℝ) := by
          ext i; simp [EuclideanSpace.single, Fin.ext_iff]
        rw [Fin.castSucc_succ, Fin.castSucc_succ, he, Matrix.toEuclideanCLM_apply_apply,
          otEmbedCovMatrix_castSucc_succ]
        simp [EuclideanSpace.single]

/-- Exact Euclidean Hessian identification: whenever each `ΓX k` is symmetric and every radical
`quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ` is strictly positive,
`euclidHessianMatrix (otLoss π μX μY σY ΓX) θ = otHessianMatrix π μX σY ΓX θ`. -/
theorem euclidHessianMatrix_otLoss_eq {d K : ℕ} (π : Fin K → ℝ)
    (μX : Fin K → EuclideanSpace ℝ (Fin d)) (μY σY : Fin K → ℝ)
    (ΓX : Fin K → Matrix (Fin d) (Fin d) ℝ) (hΓ : ∀ k, (ΓX k).IsSymm)
    {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hq : ∀ k : Fin K, 0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) :
    euclidHessianMatrix (otLoss π μX μY σY ΓX) θ = otHessianMatrix π μX σY ΓX θ := by
  have hev_grad : ∀ᶠ x in 𝓝 θ,
      gradient (otLoss π μX μY σY ΓX) x = otGrad π μX μY σY ΓX x :=
    Filter.eventually_of_mem ((isOpen_otSmoothDomain ΓX).mem_nhds hq) fun x hx ↦
      gradient_otLoss_eq π μX μY σY ΓX hΓ hx
  have hf_at : ContDiffAt ℝ 2 (otLoss π μX μY σY ΓX) θ :=
    (contDiffOn_otLoss 2 π μX μY σY ΓX).contDiffAt ((isOpen_otSmoothDomain ΓX).mem_nhds hq)
  have hgrad_diff : DifferentiableAt ℝ (gradient (otLoss π μX μY σY ΓX)) θ := by
    let toDual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))
    have hfun : gradient (otLoss π μX μY σY ΓX) =
        toDual.symm ∘ fderiv ℝ (otLoss π μX μY σY ΓX) := by
      ext x; simp [gradient, toDual]
    rw [hfun]
    exact toDual.symm.toContinuousLinearMap.differentiableAt.comp θ
      ((hf_at.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
  ext j m
  rw [euclidHessianMatrix_apply, otHessianMatrix_apply]
  have hcomp : (fun x ↦ gradient (otLoss π μX μY σY ΓX) x j) =
      EuclideanSpace.proj (𝕜 := ℝ) j ∘ gradient (otLoss π μX μY σY ΓX) := rfl
  have hproj : fderiv ℝ (fun x ↦ gradient (otLoss π μX μY σY ΓX) x j) θ
        (EuclideanSpace.single m 1) =
      (fderiv ℝ (gradient (otLoss π μX μY σY ΓX)) θ (EuclideanSpace.single m 1)).ofLp j := by
    rw [hcomp, ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp θ hgrad_diff.hasFDerivAt).fderiv]
    rfl
  have hev_j : (fun x ↦ gradient (otLoss π μX μY σY ΓX) x j) =ᶠ[𝓝 θ]
      fun x ↦ otGrad π μX μY σY ΓX x j :=
    hev_grad.mono fun x hx ↦ congrArg (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦ z j) hx
  rw [← hproj, hev_j.fderiv_eq]
  have hcoord_eq : (fun x ↦ otGrad π μX μY σY ΓX x j) =
      fun x ↦ ∑ k : Fin K, π k *
        ((-2 * (μY k - (paramBeta x) 0 - ⟪slopeVec (paramBeta x), μX k⟫_ℝ)) *
            otMeanJacVec (μX k) j +
          (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta x)) + paramSigmaSq x)) *
            otVarGradVec (ΓX k) (slopeVec (paramBeta x)) j) := by
    ext x; rw [otGrad_eq_sum_vectors, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcoord_eq]
  choose Lk hLk_eq hLk_single using fun k : Fin K ↦ otVarGradVec_coord_clm (ΓX k) j
  have hterm (k : Fin K) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦ π k *
          ((-2 * (μY k - (paramBeta x) 0 - ⟪slopeVec (paramBeta x), μX k⟫_ℝ)) *
              otMeanJacVec (μX k) j +
            (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta x)) + paramSigmaSq x)) *
              otVarGradVec (ΓX k) (slopeVec (paramBeta x)) j))
        (π k •
          (((2 * otMeanJacVec (μX k) j) •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2))) (otMeanJacVec (μX k))) +
            (((1 / 2) * σY k *
                ((quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) *
                  √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) + paramSigmaSq θ))⁻¹ *
                otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) j) •
                InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))
                  (otVarGradVec (ΓX k) (slopeVec (paramBeta θ))) +
              (1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ)) +
                  paramSigmaSq θ)) • Lk k))) θ := by
    let fk : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦
      μY k - (paramBeta x) 0 - ⟪slopeVec (paramBeta x), μX k⟫_ℝ
    have hfk : HasFDerivAt fk
        (-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2))) (otMeanJacVec (μX k))) θ := by
      have hlin := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))
        (otMeanJacVec (μX k))).hasFDerivAt (x := θ)
      simpa only [zero_sub] using
        ((hasFDerivAt_const (𝕜 := ℝ) (μY k) θ).fun_sub hlin).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only [fk]; rw [InnerProductSpace.toDual_apply_apply, inner_otMeanJacVec]; ring)
    have hpart1 : HasFDerivAt (fun x ↦ (-2 * fk x) * otMeanJacVec (μX k) j)
        ((2 * otMeanJacVec (μX k) j) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2))) (otMeanJacVec (μX k))) θ := by
      refine ((hfk.const_mul (-2)).mul_const (otMeanJacVec (μX k) j)).congr_fderiv ?_
      ext v; simp only [smul_apply, neg_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      ring
    let qk : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun x ↦
      quadFormSymm (ΓX k) (slopeVec (paramBeta x)) + paramSigmaSq x
    let dqk : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ :=
      (2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec (paramBeta θ)))).comp
        (slopeParamCLM d) + paramSigmaSqCLM d
    have hqk : HasFDerivAt qk dqk θ :=
      (hasFDerivAt_quadFormSymm_slope (hΓ k) θ).fun_add (paramSigmaSqCLM d).hasFDerivAt
    have hdqk_eq : dqk = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))
        (otVarGradVec (ΓX k) (slopeVec (paramBeta θ))) := by
      ext v
      simp only [dqk, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, slopeParamCLM_apply, paramSigmaSqCLM_apply,
        smul_eq_mul]
      rw [inner_otVarGradVec, real_inner_comm (slopeVec (paramBeta v))]
    have hsqrt_pos : 0 < √(qk θ) := Real.sqrt_pos.mpr (hq k)
    have hinv_sqrt : HasFDerivAt (fun x ↦ (√(qk x))⁻¹)
        (-(√(qk θ) ^ 2)⁻¹ • ((1 / (2 * √(qk θ))) • dqk)) θ :=
      (hasDerivAt_inv hsqrt_pos.ne').comp_hasFDerivAt θ (hqk.sqrt (hq k).ne')
    have hcoeff : HasFDerivAt (fun x ↦ 1 - σY k / √(qk x))
        ((σY k * (1 / 2) * (qk θ * √(qk θ))⁻¹) • dqk) θ := by
      have h1 : HasFDerivAt (fun x ↦ 1 - σY k * (√(qk x))⁻¹)
          (-(σY k • (-(√(qk θ) ^ 2)⁻¹ • ((1 / (2 * √(qk θ))) • dqk)))) θ := by
        simpa only [zero_sub] using
          (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ).fun_sub (hinv_sqrt.const_mul (σY k))
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
      · rw [div_eq_mul_inv]
      · ext v
        have hsq : √(qk θ) ^ 2 = qk θ := Real.sq_sqrt (hq k).le
        simp only [neg_apply, smul_apply, smul_eq_mul]
        rw [hsq]; field_simp [hsqrt_pos.ne', (hq k).ne']
    have hc_j : HasFDerivAt (fun x ↦ otVarGradVec (ΓX k) (slopeVec (paramBeta x)) j) (Lk k) θ := by
      have h1 : HasFDerivAt (fun x ↦ (Lk k) x + if j = Fin.last (d + 1) then (1 : ℝ) else 0)
          (Lk k) θ := by
        simpa only [add_zero] using ((Lk k).hasFDerivAt (x := θ)).fun_add
          (hasFDerivAt_const (𝕜 := ℝ) (if j = Fin.last (d + 1) then (1 : ℝ) else 0) θ)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ hLk_eq k x)
    have hpart2 : HasFDerivAt (fun x ↦ (1 - σY k / √(qk x)) *
          otVarGradVec (ΓX k) (slopeVec (paramBeta x)) j)
        (((1 / 2) * σY k * (qk θ * √(qk θ))⁻¹ *
            otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) j) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 2)))
              (otVarGradVec (ΓX k) (slopeVec (paramBeta θ))) +
          (1 - σY k / √(qk θ)) • Lk k) θ := by
      refine (hcoeff.fun_mul hc_j).congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, hdqk_eq]; ring
    exact (hpart1.fun_add hpart2).const_mul (π k)
  rw [(HasFDerivAt.fun_sum fun k _ ↦ hterm k).fderiv]
  simp only [sum_apply, smul_apply, add_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hu : ⟪otMeanJacVec (μX k), EuclideanSpace.single m (1 : ℝ)⟫_ℝ = otMeanJacVec (μX k) m := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
  have hc : ⟪otVarGradVec (ΓX k) (slopeVec (paramBeta θ)), EuclideanSpace.single m (1 : ℝ)⟫_ℝ =
      otVarGradVec (ΓX k) (slopeVec (paramBeta θ)) m := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
  rw [hu, hc, hLk_single k m]; ring

/-- Empirical Euclidean Hessian identification on `Metric.closedBall (joinParam β₀ σ₀Sq)
(σ₀Sq / 2)` for `0 < σ₀Sq`. -/
theorem euclidHessianMatrix_otEmpiricalLoss_eq {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin (d + 1))) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hθ : θ ∈ Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) :
    euclidHessianMatrix (otEmpiricalLoss π xSample ySample) θ =
      otHessianMatrix π (sampleGroupMeanX xSample) (sampleGroupStdY ySample)
        (sampleGroupCovX xSample) θ := by
  rw [otEmpiricalLoss_def]
  exact euclidHessianMatrix_otLoss_eq π _ _ _ _
    (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (posSemidef_sampleGroupCovX xSample k).isHermitian)
    (quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β₀ hσ
      (posSemidef_sampleGroupCovX xSample) hθ)

/-- Exact sum-of-squares quadratic form of the population OT Hessian at `(β, Var[ε; P])` whenever
`0 < Var[ε; P]`. -/
theorem dotProduct_mulVec_otPopHessian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (hVar : 0 < Var[ε; P])
    (π : Fin K → ℝ) (v : Fin (d + 2) → ℝ) :
    v ⬝ᵥ (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
        (condCovX P X G)) (joinParam β (Var[ε; P])) *ᵥ v) =
      2 * ∑ k : Fin K, π k *
        ((WithLp.toLp 2 v 0 + ⟪slopeVec (paramBeta (WithLp.toLp 2 v)), condMeanX P X G k⟫_ℝ) ^ 2 +
          ((2 * condStdY P Y G k) ^ 2)⁻¹ *
            (2 * ⟪slopeVec (paramBeta (WithLp.toLp 2 v)),
              Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovX P X G k) (slopeVec β)⟫_ℝ +
              paramSigmaSq (WithLp.toLp 2 v)) ^ 2) := by
  let μX := condMeanX P X G
  let σY := condStdY P Y G
  let ΓX := condCovX P X G
  let θ₀ := joinParam β (Var[ε; P])
  let w : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 v
  have hX_meas := (isGroupedLinearModel_iff.mp h).1
  have hPos (k : Fin K) : (ΓX k).PosSemidef := by
    have hprob := isProbabilityMeasure_cond_group h k
    dsimp [ΓX]; rw [condCovX_apply]
    exact TauCeti.posSemidef_covMatrix _
      ((memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr
        (memLp_X_cond h hX k))
  have hq_pos (k : Fin K) :
      0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀ :=
    quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
      (Metric.mem_closedBall_self (by positivity)) k
  have hσ_eq (k : Fin K) :
      σY k = √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀) := by
    dsimp [σY, θ₀, ΓX]
    rw [condStdY_apply, condVarY_eq h hX k, paramBeta_joinParam, paramSigmaSq_joinParam,
      add_comm (Var[ε; P])]
  have hσ_pos (k : Fin K) : 0 < σY k := by rw [hσ_eq k]; exact Real.sqrt_pos.mpr (hq_pos k)
  have hcancel (k : Fin K) :
      1 - σY k / √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀) = 0 := by
    rw [← hσ_eq k, div_self (hσ_pos k).ne', sub_self]
  have hrad (k : Fin K) :
      σY k * ((quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀) *
        √(quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀))⁻¹ =
        ((σY k) ^ 2)⁻¹ := by
    have hsq : quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀ = (σY k) ^ 2 := by
      rw [hσ_eq k, Real.sq_sqrt (hq_pos k).le]
    rw [← hσ_eq k, hsq]; field_simp [(hσ_pos k).ne']
  rw [euclidHessianMatrix_otLoss_eq π μX (condMeanY P Y G) σY ΓX
    (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian) hq_pos]
  let u (k : Fin K) := otMeanJacVec (μX k)
  let c (k : Fin K) := otVarGradVec (ΓX k) (slopeVec (paramBeta θ₀))
  have hdot : v ⬝ᵥ (otHessianMatrix π μX σY ΓX θ₀ *ᵥ v) =
      ∑ k : Fin K, π k *
        (2 * (∑ i : Fin (d + 2), u k i * w i) ^ 2 +
          (1 / 2) * ((σY k) ^ 2)⁻¹ * (∑ i : Fin (d + 2), c k i * w i) ^ 2) := by
    have h1 : v ⬝ᵥ (otHessianMatrix π μX σY ΓX θ₀ *ᵥ v) =
        ∑ i : Fin (d + 2), ∑ m : Fin (d + 2), ∑ k : Fin K, π k *
          (2 * (u k i * w i) * (u k m * w m) +
            (1 / 2) * ((σY k) ^ 2)⁻¹ * ((c k i * w i) * (c k m * w m))) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [otHessianMatrix_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcancel k, mul_assoc (1 / 2 : ℝ) (σY k), hrad k]
      change v i * (π k * (2 * u k i * u k m + (1 / 2) * ((σY k) ^ 2)⁻¹ * (c k i * c k m) +
        2 * 0 * otEmbedCovMatrix (ΓX k) i m) * v m) = _
      have hwi : w i = v i := rfl
      have hwm : w m = v m := rfl
      rw [hwi, hwm]; ring
    rw [h1, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    refine congrArg (π k * ·) ?_
    simp_rw [Finset.sum_add_distrib, sq, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]
  rw [hdot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hu : (∑ i : Fin (d + 2), u k i * w i) = w 0 + ⟪slopeVec (paramBeta w), μX k⟫_ℝ := by
    have h := inner_otMeanJacVec (μX k) w
    rw [PiLp.inner_apply] at h
    simpa [u, RCLike.inner_apply, conj_trivial, paramBeta_apply, mul_comm] using h
  have hc : (∑ i : Fin (d + 2), c k i * w i) =
      2 * ⟪slopeVec (paramBeta w), Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec β)⟫_ℝ +
        paramSigmaSq w := by
    have h := inner_otVarGradVec (ΓX k) (slopeVec (paramBeta θ₀)) w
    rw [PiLp.inner_apply] at h
    simpa [c, RCLike.inner_apply, conj_trivial, θ₀, paramBeta_joinParam, mul_comm] using h
  rw [hu, hc]; ring

/-- **Positive definiteness of the population optimal-transport Hessian** at
$(\boldsymbol{\beta}, \sigma_\epsilon^2)$ under the grouped linear regression model,
$\mathbf{H}_1$, square-integrable covariates, strictly positive weights $\pi_k > 0$, and
$\sigma_\epsilon^2 > 0$. -/
theorem posDef_otPopHessian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    (hVar : 0 < Var[ε; P]) :
    (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
      (condCovX P X G)) (joinParam β (Var[ε; P]))).PosDef := by
  let μX := condMeanX P X G
  let σY := condStdY P Y G
  let ΓX := condCovX P X G
  let θ₀ := joinParam β (Var[ε; P])
  have hX_meas := (isGroupedLinearModel_iff.mp h).1
  have hPos (k : Fin K) : (ΓX k).PosSemidef := by
    have hprob := isProbabilityMeasure_cond_group h k
    dsimp [ΓX]; rw [condCovX_apply]
    exact TauCeti.posSemidef_covMatrix _
      ((memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr
        (memLp_X_cond h hX k))
  have hq_pos (k : Fin K) :
      0 < quadFormSymm (ΓX k) (slopeVec (paramBeta θ₀)) + paramSigmaSq θ₀ :=
    quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
      (Metric.mem_closedBall_self (by positivity)) k
  have hSymm : (euclidHessianMatrix (otLoss π μX (condMeanY P Y G) σY ΓX) θ₀).IsSymm := by
    rw [euclidHessianMatrix_otLoss_eq π μX (condMeanY P Y G) σY ΓX
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian) hq_pos]
    exact isSymm_otHessianMatrix π μX σY ΓX
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian) θ₀
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_otPopHessian_eq h hX hVar π v]
  let w : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 v
  have hterm_nn (k : Fin K) :
      0 ≤ π k * ((w 0 + ⟪slopeVec (paramBeta w), μX k⟫_ℝ) ^ 2 + ((2 * σY k) ^ 2)⁻¹ *
        (2 * ⟪slopeVec (paramBeta w), Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec β)⟫_ℝ +
          paramSigmaSq w) ^ 2) :=
    mul_nonneg (hπ k).le (add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (sq_nonneg _)))
  have hsum_nn : 0 ≤ ∑ k : Fin K, π k * ((w 0 + ⟪slopeVec (paramBeta w), μX k⟫_ℝ) ^ 2 +
        ((2 * σY k) ^ 2)⁻¹ * (2 * ⟪slopeVec (paramBeta w),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec β)⟫_ℝ + paramSigmaSq w) ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ hterm_nn k
  refine lt_of_le_of_ne (mul_nonneg (by positivity) hsum_nn) fun hzero ↦ ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp
    ((mul_eq_zero.mp hzero.symm).resolve_left two_ne_zero)
  have hmul : augDesignMatrix μX *ᵥ (paramBeta w).ofLp = 0 := by
    ext k
    rw [augDesignMatrix_mulVec_ofLp_apply, Pi.zero_apply]
    have hk := (mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_left (hπ k).ne'
    have h2nn : 0 ≤ ((2 * σY k) ^ 2)⁻¹ * (2 * ⟪slopeVec (paramBeta w),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k) (slopeVec β)⟫_ℝ + paramSigmaSq w) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
    have hsq0 : (w 0 + ⟪slopeVec (paramBeta w), μX k⟫_ℝ) ^ 2 = 0 :=
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) h2nn).mp hk).1
    simpa [paramBeta_apply] using sq_eq_zero_iff.mp hsq0
  have hbeta0 : paramBeta w = 0 := by
    have hinj := (hasFullDesignRank_iff_injective.mp hRank)
      (hmul.trans (Matrix.mulVec_zero (augDesignMatrix μX)).symm)
    ext i; exact congrFun hinj i
  have hK_pos : 0 < K := by have hle := le_of_hasFullDesignRank hRank; omega
  let k₀ : Fin K := ⟨0, hK_pos⟩
  have hk₀ := (mul_eq_zero.mp (hall k₀ (Finset.mem_univ k₀))).resolve_left (hπ k₀).ne'
  have hσ_pos : 0 < σY k₀ := by
    dsimp [σY]; rw [condStdY_apply, condVarY_eq h hX k₀, add_comm (Var[ε; P])]
    exact Real.sqrt_pos.mpr (by simpa [θ₀, ΓX] using hq_pos k₀)
  have hsl0 : slopeVec (paramBeta w) = 0 := by rw [hbeta0]; ext j; simp [slopeVec_apply]
  have hsecond : ((2 * σY k₀) ^ 2)⁻¹ * (2 * ⟪slopeVec (paramBeta w),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ΓX k₀) (slopeVec β)⟫_ℝ + paramSigmaSq w) ^ 2 = 0 := by
    have hw0 : (w 0 + ⟪slopeVec (paramBeta w), μX k₀⟫_ℝ) ^ 2 = 0 := by
      rw [hsl0, inner_zero_left, add_zero, ← Fin.castSucc_zero, ← paramBeta_apply w 0, hbeta0]
      simp
    rw [hw0, zero_add] at hk₀
    exact hk₀
  have hsig0 : paramSigmaSq w = 0 := sq_eq_zero_iff.mp (by
    simpa [hsl0] using (mul_eq_zero.mp hsecond).resolve_left
      (inv_ne_zero (pow_ne_zero 2 (by positivity))))
  have hw0 : w = 0 := by
    rw [← joinParam_paramBeta_paramSigmaSq w, hbeta0, hsig0, joinParam_eq_zero_iff]
    exact ⟨rfl, rfl⟩
  apply hv; ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦ z i) hw0

/-- Invertibility of the determinant of the population optimal-transport Hessian at
$(\boldsymbol{\beta}, \sigma_\epsilon^2)$. -/
theorem isUnit_det_otPopHessian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    (hVar : 0 < Var[ε; P]) :
    IsUnit (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
      (condCovX P X G)) (joinParam β (Var[ε; P]))).det :=
  isUnit_iff_ne_zero.mpr (posDef_otPopHessian h hX hRank hπ hVar).det_pos.ne'

/-- Symmetry of the population optimal-transport Hessian at
$(\boldsymbol{\beta}, \sigma_\epsilon^2)$. -/
theorem isSymm_otPopHessian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P)
    (hRank : HasFullDesignRank (condMeanX P X G)) {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k)
    (hVar : 0 < Var[ε; P]) :
    (euclidHessianMatrix (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G)
      (condCovX P X G)) (joinParam β (Var[ε; P]))).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_otPopHessian h hX hRank hπ hVar).isHermitian

end HessianAndPositiveDefiniteness

end Papers.arxiv_2403_00140
