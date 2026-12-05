/-
Copyright (c) 2026 Joseph Hart, Bart van Bloemen Waanders, and the Formal Papers contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Posterior Optimal
   Solution Sampling", arXiv:2402.10957, https://arxiv.org/abs/2402.10957. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10957.GramAndComplement
public import Papers.arxiv_2402_10957.HessianProjectionAndLaplacian
public import Papers.arxiv_2402_10957.PostOptimality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Model and Source Discrepancy Counterexamples (`arXiv:2402.10957`)

Explicit non-degenerate domain instantiation (`m = 2, n = 3, N = 2`) jointly inhabiting all
standing assumptions of Hart and van Bloemen Waanders (`arXiv:2402.10957`), together with
genuine-carrier counterexamples documenting the three typographical discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

- **Concrete domain model (`m = 2, n = 3, N = 2`)**: `modelMu`, `modelMz`, `modelKu`, `modelKz`,
  `modelWu`, `modelWz`, `modelTargetU`, `modelObj`, `modelSolverMat`, `modelSolver`, `modelZtilde`,
  `modelZtildeLp`, `modelZ`, `modelH`, `modelJu`, `modelJuu`, `modelSz`, `modelB`.
- **Joint standing-assumption verification**: `exists_joint_standing_model` witnessing simultaneous
  positive definiteness of `M_u, M_z, W_u, W_z, W_θ, G, Σ, H`, Assumption 1
  (`LinearIndependent ℝ modelZ`), Assumption 2 (`modelZ 0 = modelZtilde`), existence of the Gram
  eigenbasis `(Γ, μ)` and complement basis `z_breve`, and non-trivial post-optimality sensitivity
  `∇_θ F(0) = -H⁻¹ B ≠ 0`.
- **Errata counterexamples**:
  - `errata_alg1_line7_plus_sign_counterexample` (Algorithm 1 line 7, `main.tex` line 634: `+` vs.
    `-` sign in front of `P H⁻¹ B (θ̄ + θ̂ + θ̆)`).
  - `errata_appB_psi_gram_size_and_outer_ne_one` and `appB_outer_ne_one_of_linearIndependent`
    (Appendix B, `main.tex` lines 924 and 997: `I_p` vs. `I_{mN}` for `Ψᵀ W_θ Ψ` and rank
    deficiency of `(Lᵀ Ψ)(Lᵀ Ψ)ᵀ`).
  - `errata_sec46_state_vs_opt_dim_mismatch` (Section 4.6, `main.tex` lines 583–584: `ℝ^{m × r}`
    and `x ∈ ℝ^m` vs. `ℝ^{n × r}` and `x ∈ ℝ^n` when `m ≠ n`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10957`):
- Section 3, Section 4.1–4.6, Section 5.1 (Algorithm 1,
  ), and Appendix B.

## Formalization Notes

Provides the compiling genuine-carrier counterexamples cited in `README.md#formalization-notes`
for `main.tex` line 634, lines 924 & 997, and lines 583–584.
-/

public section

noncomputable section

open Matrix
open scoped ContDiff

namespace Papers.arxiv_2402_10957

/-! ### 1. Concrete Non-Degenerate Domain System (`m = 2, n = 3, N = 2`) -/

/-- State mass matrix `M_u = I_2` on `m = 2`. -/
def modelMu : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `modelMu`. -/
theorem modelMu_def : modelMu = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Optimization-variable mass matrix `M_z = I_3` on `n = 3`. -/
def modelMz : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Definitional unfolding of `modelMz`. -/
theorem modelMz_def : modelMz = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- State stiffness matrix `K_u = diag(1, 2)` on `m = 2`. -/
def modelKu : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]

/-- Definitional unfolding of `modelKu`. -/
theorem modelKu_def : modelKu = diagonal ![1, 2] := by rfl

/-- Optimization-variable stiffness matrix `K_z = diag(1, 2, 3)` on `n = 3`. -/
def modelKz : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]

/-- Definitional unfolding of `modelKz`. -/
theorem modelKz_def : modelKz = diagonal ![1, 2, 3] := by rfl

/-- Laplacian-like state prior precision `W_u = laplacianPrecision 1 1 K_u M_u` on `m = 2`. -/
def modelWu : Matrix (Fin 2) (Fin 2) ℝ := laplacianPrecision 1 1 modelKu modelMu

/-- Definitional unfolding of `modelWu`. -/
theorem modelWu_def : modelWu = laplacianPrecision 1 1 modelKu modelMu := by rfl

/-- Laplacian-like optimization prior precision `W_z = laplacianPrecision 1 1 K_z M_z` on
`n = 3`. -/
def modelWz : Matrix (Fin 3) (Fin 3) ℝ := laplacianPrecision 1 1 modelKz modelMz

/-- Definitional unfolding of `modelWz`. -/
theorem modelWz_def : modelWz = laplacianPrecision 1 1 modelKz modelMz := by rfl

/-- Positive definiteness of `modelMu`. -/
theorem posDef_modelMu : modelMu.PosDef := Matrix.PosDef.one

/-- Positive definiteness of `modelMz`. -/
theorem posDef_modelMz : modelMz.PosDef := Matrix.PosDef.one

/-- Positive semidefiniteness of `modelKu`. -/
theorem posSemidef_modelKu : modelKu.PosSemidef := by
  rw [modelKu_def, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Positive semidefiniteness of `modelKz`. -/
theorem posSemidef_modelKz : modelKz.PosSemidef := by
  rw [modelKz_def, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Positive definiteness of `modelWu`. -/
theorem posDef_modelWu : modelWu.PosDef :=
  posDef_laplacianPrecision one_pos zero_le_one posSemidef_modelKu posDef_modelMu

/-- Positive definiteness of `modelWz`. -/
theorem posDef_modelWz : modelWz.PosDef :=
  posDef_laplacianPrecision one_pos zero_le_one posSemidef_modelKz posDef_modelMz

/-- Target state vector `u_target = (1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def modelTargetU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `modelTargetU`. -/
theorem modelTargetU_def : modelTargetU = WithLp.toLp 2 ![1, 1] := by rfl

/-- Quadratic tracking-and-regularization objective
`J(u, z) = (1 / 2) ‖u - u_target‖² + (1 / 2) ‖z‖²` on `ℝ^2 × ℝ^3`. -/
def modelObj (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖p.1 - modelTargetU‖ ^ 2 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2

/-- Definitional unfolding of `modelObj`. -/
theorem modelObj_def :
    modelObj = fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖p.1 - modelTargetU‖ ^ 2 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `modelObj`. -/
@[simp]
theorem modelObj_apply (u : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 3)) :
    modelObj (u, z) = (1 / 2 : ℝ) * ‖u - modelTargetU‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  rfl

/-- Matrix `[[1, 0, 0], [0, 1, 0]]` of the low-fidelity state operator `S̃ : ℝ^3 → ℝ^2`. -/
def modelSolverMat : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]

/-- Definitional unfolding of `modelSolverMat`. -/
theorem modelSolverMat_def : modelSolverMat = Matrix.of ![![1, 0, 0], ![0, 1, 0]] := by rfl

/-- Low-fidelity solver `S̃(z) = (z_0, z_1)` mapping `ℝ^3` to `ℝ^2`. -/
def modelSolver (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0, z 1]

/-- Definitional unfolding of `modelSolver`. -/
theorem modelSolver_def (z : EuclideanSpace ℝ (Fin 3)) :
    modelSolver z = WithLp.toLp 2 ![z 0, z 1] := by rfl

/-- Nominal low-fidelity optimal solution `z̃ = (1/2, 1/2, 0) ∈ ℝ^3`. -/
def modelZtilde : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- Definitional unfolding of `modelZtilde`. -/
theorem modelZtilde_def : modelZtilde = ![1 / 2, 1 / 2, 0] := by rfl

/-- Euclidean-space wrapper of `modelZtilde`. -/
def modelZtildeLp : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 modelZtilde

/-- Definitional unfolding of `modelZtildeLp`. -/
theorem modelZtildeLp_def : modelZtildeLp = WithLp.toLp 2 modelZtilde := by rfl

/-- High-fidelity evaluation points `z_0 = (1/2, 1/2, 0)` and `z_1 = (1/2, 3/2, 1)` (`N = 2`). -/
def modelZ : Fin 2 → Fin 3 → ℝ := ![modelZtilde, ![1 / 2, 3 / 2, 1]]

/-- Definitional unfolding of `modelZ`. -/
theorem modelZ_def : modelZ = ![modelZtilde, ![1 / 2, 3 / 2, 1]] := by rfl

/-- **Assumption 2** on the concrete system: `z_0 = z̃`. -/
@[simp]
theorem modelZ_zero : modelZ 0 = modelZtilde := by rfl

/-- **Assumption 1** on the concrete system: `{z_0, z_1}` is linearly independent in `ℝ^3`. -/
theorem linearIndependent_modelZ : LinearIndependent ℝ modelZ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h2 := congr_fun hc 2
  have h0 := congr_fun hc 0
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    modelZ_def, modelZtilde_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h2 h0
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  fin_cases i
  · exact hc0
  · exact hc1

/-! ### 2. Smoothness, Derivatives, and Joint Non-Vacuity of the Concrete System -/

private theorem modelObj_eq_coords (u : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 3)) :
    modelObj (u, z) =
      (1 / 2 : ℝ) * ((u 0 - 1) ^ 2 + (u 1 - 1) ^ 2) +
        (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
  rw [modelObj_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Fin.sum_univ_three]
  simp [modelTargetU_def, Real.norm_eq_abs, sq_abs]

/-- Smoothness (`C^∞`) of `modelObj`. -/
theorem contDiff_modelObj : ContDiff ℝ ⊤ modelObj := by
  have hfn : modelObj = fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) *
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
            (ContinuousLinearMap.fst ℝ _ _)) p - 1) ^ 2 +
         (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
            (ContinuousLinearMap.fst ℝ _ _)) p - 1) ^ 2) +
      (1 / 2 : ℝ) *
        ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℝ _ _)) p) ^ 2 +
         (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
            (ContinuousLinearMap.snd ℝ _ _)) p) ^ 2 +
         (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
            (ContinuousLinearMap.snd ℝ _ _)) p) ^ 2) := by
    ext ⟨u, z⟩
    exact modelObj_eq_coords u z
  rw [hfn]
  refine ContDiff.add (contDiff_const.mul (ContDiff.add ?_ ?_))
      (contDiff_const.mul (ContDiff.add (ContDiff.add ?_ ?_) ?_))
  · exact ((ContinuousLinearMap.contDiff _).sub contDiff_const).pow 2
  · exact ((ContinuousLinearMap.contDiff _).sub contDiff_const).pow 2
  · exact (ContinuousLinearMap.contDiff _).pow 2
  · exact (ContinuousLinearMap.contDiff _).pow 2
  · exact (ContinuousLinearMap.contDiff _).pow 2

private theorem modelSolver_eq_clm :
    modelSolver = (modelSolverMat.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) := by
  ext z i
  fin_cases i <;>
    simp [modelSolver_def, modelSolverMat_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_three]

/-- Smoothness (`C^∞`) of `modelSolver`. -/
theorem contDiff_modelSolver : ContDiff ℝ ⊤ modelSolver := by
  rw [modelSolver_eq_clm]
  exact ContinuousLinearMap.contDiff _

/-- Coordinate Jacobian of `modelSolver` equals `modelSolverMat` everywhere. -/
theorem coordJacobian_modelSolver (z : EuclideanSpace ℝ (Fin 3)) :
    coordJacobian modelSolver z = modelSolverMat := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    modelSolverMat.toEuclideanLin.toContinuousLinearMap
  have hdiff : DifferentiableAt ℝ modelSolver z := by
    rw [modelSolver_eq_clm]; exact L.differentiableAt
  refine coordJacobian_eq_of_toEuclideanLin_eq hdiff ?_
  rw [modelSolver_eq_clm, L.fderiv]
  rfl

private theorem hasFDerivAt_half_sq_affine {ι : Type*} [Finite ι]
    (i : ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * (y i + c) ^ 2)
      ((x i + c) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have := Fintype.ofFinite ι
  let p : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ p y + c) p x := p.hasFDerivAt.add_const c
  have hsq := (hp.pow 2).const_mul (1 / 2 : ℝ)
  have hclm : ((1 / 2 : ℝ) • (2 • (p x + c) ^ (2 - 1)) • p) = (x i + c) • p := by
    ext v
    simp [p, nsmul_eq_mul]
    ring
  rw [hclm] at hsq
  exact hsq

private theorem coordGrad_modelObj_u (u : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 3)) :
    coordGrad (fun u' ↦ modelObj (u', z)) u = WithLp.toLp 2 ![u 0 - 1, u 1 - 1] := by
  have h0 := hasFDerivAt_half_sq_affine (0 : Fin 2) (-1) u
  have h1 := hasFDerivAt_half_sq_affine (1 : Fin 2) (-1) u
  have hsum : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin 2) ↦ modelObj (u', z))
      ((u 0 + -1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (u 1 + -1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have hfn : (fun u' : EuclideanSpace ℝ (Fin 2) ↦ modelObj (u', z)) =
        fun u' ↦ ((1 / 2 : ℝ) * (u' 0 + -1) ^ 2 + (1 / 2 : ℝ) * (u' 1 + -1) ^ 2) +
          (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext u'
      rw [modelObj_apply, PiLp.norm_sq_eq_of_L2 (x := u' - modelTargetU), Fin.sum_univ_two]
      simp only [PiLp.sub_apply, modelTargetU_def, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hfn]
    exact (h0.add h1).add_const _
  ext i
  rw [coordGrad_apply, hsum.fderiv]
  fin_cases i <;> simp [sub_eq_add_neg]

private theorem perturbedObjective_model_vec2_zero (θ₀ : Fin 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    perturbedObjective modelObj modelSolver modelMz (WithLp.toLp 2 (vec2 θ₀ 0), z) =
      (1 / 2 : ℝ) * ((z 0 + (θ₀ 0 - 1)) ^ 2 + (z 1 + (θ₀ 1 - 1)) ^ 2) +
        (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
  have hdisc : discrepancy modelMz z.ofLp (vec2 θ₀ 0) = θ₀ := by
    rw [discrepancy_vec2, mulVec_zero, add_zero]
  rw [perturbedObjective_apply, hdisc, modelObj_eq_coords]
  simp only [modelSolver_def, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem gradZ_model_vec2_zero (θ₀ : Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    gradZ (perturbedObjective modelObj modelSolver modelMz) (WithLp.toLp 2 (vec2 θ₀ 0), z) =
      WithLp.toLp 2 ![2 * z 0 + θ₀ 0 - 1, 2 * z 1 + θ₀ 1 - 1, z 2] := by
  have ha0 := hasFDerivAt_half_sq_affine (0 : Fin 3) (θ₀ 0 - 1) z
  have ha1 := hasFDerivAt_half_sq_affine (1 : Fin 3) (θ₀ 1 - 1) z
  have hb0 := hasFDerivAt_half_sq_affine (0 : Fin 3) 0 z
  have hb1 := hasFDerivAt_half_sq_affine (1 : Fin 3) 0 z
  have hb2 := hasFDerivAt_half_sq_affine (2 : Fin 3) 0 z
  have hsum : HasFDerivAt
      (fun z' : EuclideanSpace ℝ (Fin 3) ↦
        perturbedObjective modelObj modelSolver modelMz (WithLp.toLp 2 (vec2 θ₀ 0), z'))
      (((z 0 + (θ₀ 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (z 1 + (θ₀ 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
       (((z 0 + 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
         (z 1 + 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
        (z 2 + 0) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) z := by
    have hfn : (fun z' : EuclideanSpace ℝ (Fin 3) ↦
        perturbedObjective modelObj modelSolver modelMz (WithLp.toLp 2 (vec2 θ₀ 0), z')) =
        fun z' ↦
          ((1 / 2 : ℝ) * (z' 0 + (θ₀ 0 - 1)) ^ 2 + (1 / 2 : ℝ) * (z' 1 + (θ₀ 1 - 1)) ^ 2) +
          (((1 / 2 : ℝ) * (z' 0 + 0) ^ 2 + (1 / 2 : ℝ) * (z' 1 + 0) ^ 2) +
            (1 / 2 : ℝ) * (z' 2 + 0) ^ 2) := by
      ext z'
      rw [perturbedObjective_model_vec2_zero]
      ring
    rw [hfn]
    exact (ha0.add ha1).add ((hb0.add hb1).add hb2)
  ext i
  rw [gradZ_apply, coordGrad_apply, hsum.fderiv]
  fin_cases i <;> simp <;> ring

/-- Nominal stationarity `∇_z 𝓙(0, z̃) = 0` at `z̃ = (1/2, 1/2, 0)`. -/
theorem gradZ_model_eq_zero :
    gradZ (perturbedObjective modelObj modelSolver modelMz) (0, modelZtildeLp) = 0 := by
  have hzero : (0 : EuclideanSpace ℝ (ThetaIdx 2 3)) = WithLp.toLp 2 (vec2 0 0) := by simp
  rw [hzero, gradZ_model_vec2_zero]
  ext i
  fin_cases i <;> simp [modelZtildeLp_def, modelZtilde_def]

/-- Nominal reduced Hessian `H = ∇_{z,z} 𝓙(0, z̃)` of the concrete model. -/
def modelH : Matrix (Fin 3) (Fin 3) ℝ :=
  hessianZ (perturbedObjective modelObj modelSolver modelMz) (0, modelZtildeLp)

/-- Definitional unfolding of `modelH`. -/
theorem modelH_def :
    modelH = hessianZ (perturbedObjective modelObj modelSolver modelMz) (0, modelZtildeLp) := by
  rfl

/-- Explicit diagonal form `H = diag(2, 2, 1)` of `modelH`. -/
theorem modelH_eq_diagonal : modelH = diagonal ![2, 2, 1] := by
  rw [modelH_def, hessianZ_apply]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, 2, 1]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hgrad_fn : (fun z' : EuclideanSpace ℝ (Fin 3) ↦
      gradZ (perturbedObjective modelObj modelSolver modelMz) (0, z')) =
      fun z' ↦ L z' + WithLp.toLp 2 ![-1, -1, 0] := by
    have hzero : (0 : EuclideanSpace ℝ (ThetaIdx 2 3)) = WithLp.toLp 2 (vec2 0 0) := by simp
    ext z' i
    rw [hzero, gradZ_model_vec2_zero]
    fin_cases i <;>
      simp [L, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] <;>
      ring
  have hhas : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin 3) ↦
      gradZ (perturbedObjective modelObj modelSolver modelMz) (0, z')) L modelZtildeLp := by
    rw [hgrad_fn]
    exact L.hasFDerivAt.add_const _
  refine coordJacobian_eq_of_toEuclideanLin_eq hhas.differentiableAt ?_
  rw [hhas.fderiv]
  rfl

/-- Positive definiteness of the concrete reduced Hessian `modelH`. -/
theorem posDef_modelH : modelH.PosDef := by
  rw [modelH_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Nominal state gradient `J_u = ∇_u J(S̃(z̃), z̃)` of the concrete model. -/
def modelJu : Fin 2 → ℝ :=
  (coordGrad (fun u ↦ modelObj (u, modelZtildeLp)) (modelSolver modelZtildeLp)).ofLp

/-- Definitional unfolding of `modelJu`. -/
theorem modelJu_def :
    modelJu =
      (coordGrad (fun u ↦ modelObj (u, modelZtildeLp)) (modelSolver modelZtildeLp)).ofLp := by
  rfl

/-- Nominal state Hessian `J_{u,u} = ∇_{u,u} J(S̃(z̃), z̃)` of the concrete model. -/
def modelJuu : Matrix (Fin 2) (Fin 2) ℝ :=
  coordJacobian (fun u' ↦ coordGrad (fun u'' ↦ modelObj (u'', modelZtildeLp)) u')
    (modelSolver modelZtildeLp)

/-- Definitional unfolding of `modelJuu`. -/
theorem modelJuu_def :
    modelJuu =
      coordJacobian (fun u' ↦ coordGrad (fun u'' ↦ modelObj (u'', modelZtildeLp)) u')
        (modelSolver modelZtildeLp) := by
  rfl

/-- Nominal solver Jacobian `S_z = ∇_z S̃(z̃)` of the concrete model. -/
def modelSz : Matrix (Fin 2) (Fin 3) ℝ := coordJacobian modelSolver modelZtildeLp

/-- Definitional unfolding of `modelSz`. -/
theorem modelSz_def : modelSz = coordJacobian modelSolver modelZtildeLp := by rfl

/-- Sensitivity mixed-derivative matrix `B` of the concrete model. -/
def modelB : Matrix (Fin 3) (ThetaIdx 2 3) ℝ :=
  sensitivityMixedMatrix modelJu modelJuu modelSz modelMz modelZtilde

/-- Definitional unfolding of `modelB`. -/
theorem modelB_def :
    modelB = sensitivityMixedMatrix modelJu modelJuu modelSz modelMz modelZtilde := by
  rfl

/-- Non-vanishing of the nominal state gradient `J_u = (-1/2, -1/2) ≠ 0`. -/
theorem modelJu_ne_zero : modelJu ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  rw [modelJu_def, coordGrad_modelObj_u] at h0
  simp [modelSolver_def, modelZtildeLp_def, modelZtilde_def] at h0
  norm_num at h0

private theorem modelJuu_eq_one : modelJuu = 1 := by
  rw [modelJuu_def]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hfn : (fun u' : EuclideanSpace ℝ (Fin 2) ↦
      coordGrad (fun u'' ↦ modelObj (u'', modelZtildeLp)) u') =
      fun u' ↦ L u' + WithLp.toLp 2 ![-1, -1] := by
    ext u' i
    rw [coordGrad_modelObj_u]
    fin_cases i <;> simp [L, sub_eq_add_neg]
  have hhas : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin 2) ↦
      coordGrad (fun u'' ↦ modelObj (u'', modelZtildeLp)) u') L (modelSolver modelZtildeLp) := by
    rw [hfn]
    exact L.hasFDerivAt.add_const _
  refine coordJacobian_eq_of_toEuclideanLin_eq hhas.differentiableAt ?_
  rw [hhas.fderiv]
  ext v i
  simp [L, Matrix.toEuclideanLin]

private theorem modelB_mulVec_vec2_zero (θ₀ : Fin 2 → ℝ) :
    modelB *ᵥ vec2 θ₀ 0 = ![θ₀ 0, θ₀ 1, 0] := by
  rw [modelB_def, sensitivityMixedMatrix_def, add_mulVec, ← mulVec_mulVec,
    ← discrepancy_def, discrepancy_vec2, mulVec_zero, add_zero,
    fromCols_mulVec_vec2, zero_mulVec, mulVec_zero, add_zero, add_zero,
    modelJuu_eq_one, Matrix.mul_one, modelSz_def, coordJacobian_modelSolver]
  ext i
  fin_cases i <;> simp [modelSolverMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-vanishing of the sensitivity mixed-derivative matrix `modelB`. -/
theorem modelB_ne_zero : modelB ≠ 0 := by
  intro h
  have hv : (modelB *ᵥ vec2 ![1, 0] 0) 0 = 0 := by simp [h]
  rw [modelB_mulVec_vec2_zero] at hv
  norm_num at hv

private theorem modelObj_mixed_zero (i : Fin 3) (j : Fin 2) :
    fderiv ℝ (fun u' ↦ fderiv ℝ (fun z' ↦ modelObj (u', z')) modelZtildeLp
      (EuclideanSpace.single i 1)) (modelSolver modelZtildeLp) (EuclideanSpace.single j 1) = 0 := by
  have hconst : (fun u' : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z' ↦ modelObj (u', z')) modelZtildeLp (EuclideanSpace.single i 1)) =
      fun _ ↦ fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2)
        modelZtildeLp (EuclideanSpace.single i 1) := by
    ext u'
    have hfn : (fun z' : EuclideanSpace ℝ (Fin 3) ↦ modelObj (u', z')) =
        fun z' ↦ (1 / 2 : ℝ) * ‖u' - modelTargetU‖ ^ 2 + (1 / 2 : ℝ) * ‖z'‖ ^ 2 := rfl
    rw [hfn, fderiv_const_add]
  rw [hconst]
  simp

/-- Chain-rule identification `∇_{z,θ} 𝓙(0, z̃) = modelB` on the concrete system. -/
theorem mixedDerivZTheta_model_eq :
    mixedDerivZTheta (perturbedObjective modelObj modelSolver modelMz) (0, modelZtildeLp) =
      modelB := by
  have hJ : ContDiffAt ℝ 2 modelObj (modelSolver modelZtildeLp, modelZtildeLp) :=
    (contDiff_modelObj.of_le le_top).contDiffAt
  have hS : ContDiffAt ℝ 2 modelSolver modelZtildeLp :=
    (contDiff_modelSolver.of_le le_top).contDiffAt
  exact mixedDerivZTheta_perturbedObjective_eq_sensitivityMixedMatrix
    modelObj modelSolver modelMz modelZtildeLp hJ hS modelObj_mixed_zero

private theorem modelH_inv_eq : modelH⁻¹ = diagonal ![1 / 2, 1 / 2, 1] := by
  rw [modelH_eq_diagonal]
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; fin_cases i <;> norm_num

/-- **Joint non-vacuity of all standing paper hypotheses** on the concrete non-degenerate domain
system (`m = 2, n = 3, N = 2`). -/
theorem exists_joint_standing_model :
    modelMu.PosDef ∧ modelMz.PosDef ∧ modelWu.PosDef ∧ modelWz.PosDef ∧
    LinearIndependent ℝ modelZ ∧ modelZ 0 = modelZtilde ∧
    (priorPrecision modelWu modelWz modelMz modelZtilde).PosDef ∧
    (dataGramMatrix modelWz modelZ modelZtilde).PosDef ∧
    (∃ Γ μ, IsGramEigenbasis (dataGramMatrix modelWz modelZ modelZtilde) Γ μ) ∧
    (∃ z_breve, IsComplementBasis modelWz modelZ modelZtilde z_breve) ∧
    (posteriorCov 1 modelWu modelMu modelWz modelMz modelZ modelZtilde).PosDef ∧
    gradZ (perturbedObjective modelObj modelSolver modelMz) (0, modelZtildeLp) = 0 ∧
    modelH.PosDef ∧ modelJu ≠ 0 ∧ modelB ≠ 0 ∧
    (∃ ε > 0, ∃ F : EuclideanSpace ℝ (ThetaIdx 2 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffAt ℝ 1 F 0 ∧ F 0 = modelZtildeLp ∧
      (∀ θ ∈ Metric.ball 0 ε,
        gradZ (perturbedObjective modelObj modelSolver modelMz) (θ, F θ) = 0) ∧
      (∀ θ ∈ Metric.ball 0 ε,
        (hessianZ (perturbedObjective modelObj modelSolver modelMz) (θ, F θ)).PosDef) ∧
      coordJacobian F 0 = -modelH⁻¹ * modelB ∧ coordJacobian F 0 ≠ 0) := by
  have hG : (dataGramMatrix modelWz modelZ modelZtilde).PosDef :=
    posDef_dataGramMatrix posDef_modelWz linearIndependent_modelZ modelZtilde
  have hJ : ContDiffAt ℝ 2 modelObj (modelSolver modelZtildeLp, modelZtildeLp) :=
    (contDiff_modelObj.of_le le_top).contDiffAt
  have hS : ContDiffAt ℝ 2 modelSolver modelZtildeLp :=
    (contDiff_modelSolver.of_le le_top).contDiffAt
  obtain ⟨ε, hε, F, hFC1, hF0, hFgrad, hFpos, hFjac⟩ :=
    post_optimality_sensitivity_perturbedObjective
      modelObj modelSolver modelMz modelZtildeLp hJ hS gradZ_model_eq_zero posDef_modelH
      modelObj_mixed_zero
  have hFjac_ne : coordJacobian F 0 ≠ 0 := by
    rw [hFjac]
    change -modelH⁻¹ * modelB ≠ 0
    intro hzero
    have hv : ((-modelH⁻¹ * modelB) *ᵥ vec2 ![1, 0] 0) 0 = 0 := by simp [hzero]
    rw [Matrix.neg_mul, neg_mulVec, ← mulVec_mulVec, modelB_mulVec_vec2_zero, modelH_inv_eq] at hv
    simp [Matrix.mulVec_diagonal] at hv
  exact ⟨posDef_modelMu, posDef_modelMz, posDef_modelWu, posDef_modelWz,
    linearIndependent_modelZ, modelZ_zero,
    posDef_priorPrecision_of_posDef posDef_modelWu posDef_modelWz posDef_modelMz modelZtilde,
    hG, exists_isGramEigenbasis hG,
    exists_isComplementBasis posDef_modelWz linearIndependent_modelZ (by decide) modelZ_zero,
    posDef_posteriorCov one_pos posDef_modelWu posDef_modelMu.posSemidef posDef_modelWz
      posDef_modelMz.isHermitian.isSymm posDef_modelMz.isUnit modelZ modelZtilde,
    gradZ_model_eq_zero, posDef_modelH, modelJu_ne_zero, modelB_ne_zero,
    ⟨ε, hε, F, hFC1, hF0, hFgrad, hFpos, hFjac, hFjac_ne⟩⟩

/-! ### 3. Errata 1: Algorithm 1 Line 7 (`main.tex` line 634) `+` vs. `-` Sign -/

/-- **Counterexample for Algorithm 1, Line 7 (`main.tex` line 634)**: on the concrete
`m = 2, n = 3, N = 2` optimization system with full-rank Hessian projector
`P = hessianProjector modelWz V`, there exists a discrepancy parameter `θ` inside the
implicit-function ball `Metric.ball 0 ε` for which `projectedPosteriorSample` (`z̃ - P H⁻¹ B θ`)
equals both the first-order Taylor optimal update `z̃ + P ∇_θ F(0) θ` and the exact perturbed
minimizer `F(θ)`, whereas the literal `+` expression `z̃ + P H⁻¹ B θ` neither equals the Taylor
update nor `F(θ)` and strictly increases the perturbed objective above `𝓙(θ, z̃)`. -/
theorem errata_alg1_line7_plus_sign_counterexample :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (ρ : Fin 3 → ℝ),
      Vᵀ * modelWz * V = 1 ∧ modelH * V = modelWz * V * diagonal ρ ∧
      (∀ j, 0 < ρ j) ∧ Antitone ρ ∧
      ∃ ε > 0, ∃ F : EuclideanSpace ℝ (ThetaIdx 2 3) → EuclideanSpace ℝ (Fin 3),
        ContDiffAt ℝ 1 F 0 ∧ F 0 = modelZtildeLp ∧
        (∀ θ ∈ Metric.ball 0 ε,
          gradZ (perturbedObjective modelObj modelSolver modelMz) (θ, F θ) = 0) ∧
        coordJacobian F 0 = -modelH⁻¹ * modelB ∧
        ∃ θ : ThetaIdx 2 3 → ℝ,
          let P := hessianProjector modelWz V
          WithLp.toLp 2 θ ∈ Metric.ball (0 : EuclideanSpace ℝ (ThetaIdx 2 3)) ε ∧
          projectedPosteriorSample modelZtilde P modelH modelB θ 0 0 =
            modelZtilde + (P * coordJacobian F 0) *ᵥ θ ∧
          projectedPosteriorSample modelZtilde P modelH modelB θ 0 0 =
            (F (WithLp.toLp 2 θ)).ofLp ∧
          modelZtilde + (P * modelH⁻¹ * modelB) *ᵥ θ ≠
            modelZtilde + (P * coordJacobian F 0) *ᵥ θ ∧
          modelZtilde + (P * modelH⁻¹ * modelB) *ᵥ θ ≠
            (F (WithLp.toLp 2 θ)).ofLp ∧
          perturbedObjective modelObj modelSolver modelMz
              (WithLp.toLp 2 θ, F (WithLp.toLp 2 θ)) <
            perturbedObjective modelObj modelSolver modelMz
              (WithLp.toLp 2 θ, modelZtildeLp) ∧
          perturbedObjective modelObj modelSolver modelMz
              (WithLp.toLp 2 θ, modelZtildeLp) <
            perturbedObjective modelObj modelSolver modelMz
              (WithLp.toLp 2 θ,
                WithLp.toLp 2 (modelZtilde + (P * modelH⁻¹ * modelB) *ᵥ θ)) := by
  obtain ⟨V, ρ, hVWV, hHV, hρ_pos, hρ_anti⟩ :=
    exists_ordered_hessian_eigenbasis posDef_modelH posDef_modelWz
  have hJ : ContDiffAt ℝ 2 modelObj (modelSolver modelZtildeLp, modelZtildeLp) :=
    (contDiff_modelObj.of_le le_top).contDiffAt
  have hS : ContDiffAt ℝ 2 modelSolver modelZtildeLp :=
    (contDiff_modelSolver.of_le le_top).contDiffAt
  obtain ⟨ε, hε, F, hFC1, hF0, hFgrad, -, hFjac⟩ :=
    post_optimality_sensitivity_perturbedObjective
      modelObj modelSolver modelMz modelZtildeLp hJ hS gradZ_model_eq_zero posDef_modelH
      modelObj_mixed_zero
  refine ⟨V, ρ, hVWV, hHV, hρ_pos, hρ_anti, ε, hε, F, hFC1, hF0, hFgrad, hFjac, ?_⟩
  let t : ℝ := ε / 2
  have ht : 0 < t := half_pos hε
  let θ₀ : Fin 2 → ℝ := ![t, 0]
  let θ : ThetaIdx 2 3 → ℝ := vec2 θ₀ 0
  have hP : hessianProjector modelWz V = 1 := hessianProjector_eq_one hVWV
  have hstep : (hessianProjector modelWz V * modelH⁻¹ * modelB) *ᵥ θ = ![t / 2, 0, 0] := by
    rw [hP, Matrix.one_mul, ← mulVec_mulVec, modelB_mulVec_vec2_zero, modelH_inv_eq]
    ext i
    fin_cases i <;> simp [θ₀, Matrix.mulVec_diagonal]; ring
  have hball : WithLp.toLp 2 θ ∈ Metric.ball (0 : EuclideanSpace ℝ (ThetaIdx 2 3)) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnsq : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (ThetaIdx 2 3))‖ ^ 2 = t ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, θ, θ₀, vec2_inl, vec2_inr, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hn : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (ThetaIdx 2 3))‖ = t := by
      nlinarith [norm_nonneg (WithLp.toLp 2 θ : EuclideanSpace ℝ (ThetaIdx 2 3))]
    rw [hn]
    exact half_lt_self hε
  have hF_val : F (WithLp.toLp 2 θ) = WithLp.toLp 2 ![1 / 2 - t / 2, 1 / 2, 0] := by
    have hg0 := hFgrad (WithLp.toLp 2 θ) hball
    rw [gradZ_model_vec2_zero] at hg0
    have h0 : 2 * F (WithLp.toLp 2 θ) 0 + t - 1 = 0 := by
      simpa [θ₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg0
    have h1 : 2 * F (WithLp.toLp 2 θ) 1 + 0 - 1 = 0 := by
      simpa [θ₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg0
    have h2 : F (WithLp.toLp 2 θ) 2 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg0
    ext i
    fin_cases i <;> simp <;> linarith
  have hproj_eq :
      projectedPosteriorSample modelZtilde (hessianProjector modelWz V) modelH modelB θ 0 0 =
        ![1 / 2 - t / 2, 1 / 2, 0] := by
    rw [projectedPosteriorSample_def, add_zero, add_zero, hstep]
    ext i; fin_cases i <;> simp [modelZtilde_def]
  have hplus_eq :
      modelZtilde + (hessianProjector modelWz V * modelH⁻¹ * modelB) *ᵥ θ =
        ![1 / 2 + t / 2, 1 / 2, 0] := by
    rw [hstep]
    ext i; fin_cases i <;> simp [modelZtilde_def]
  have htaylor :
      modelZtilde + (hessianProjector modelWz V * coordJacobian F 0) *ᵥ θ =
        projectedPosteriorSample modelZtilde (hessianProjector modelWz V) modelH modelB θ 0 0 := by
    rw [projectedPosteriorSample_def, add_zero, add_zero, hFjac]
    change modelZtilde + (hessianProjector modelWz V * (-modelH⁻¹ * modelB)) *ᵥ θ = _
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, neg_mulVec, sub_eq_add_neg]
  have hne :
      modelZtilde + (hessianProjector modelWz V * modelH⁻¹ * modelB) *ᵥ θ ≠
        ![1 / 2 - t / 2, 1 / 2, 0] := by
    rw [hplus_eq]
    intro h
    have h0 := congr_fun h 0
    simp at h0
    linarith
  refine ⟨θ, hball, htaylor.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj_eq, hF_val]
  · rw [htaylor, hproj_eq]; exact hne
  · rw [hF_val]; exact hne
  · rw [hF_val, perturbedObjective_model_vec2_zero, perturbedObjective_model_vec2_zero]
    simp only [θ₀, modelZtildeLp_def, modelZtilde_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [sq_pos_of_pos ht]
  · rw [hplus_eq, perturbedObjective_model_vec2_zero, perturbedObjective_model_vec2_zero]
    simp only [θ₀, modelZtildeLp_def, modelZtilde_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [sq_pos_of_pos ht]

/-! ### 4. Errata 2: Appendix B (`main.tex` lines 924 & 997) `I_p` vs. `I_{mN}` -/

/-- Under Assumption 1 (`LinearIndependent ℝ z`) and `0 < m`, the generalized singular-vector index
set `Fin N × Fin m` has strictly smaller cardinality than `ThetaIdx m n` (`m N < p = m (n + 1)`),
so no matrix `U : Matrix (ThetaIdx m n) (Fin N × Fin m) ℝ` can satisfy `U * Uᵀ = 1`. -/
theorem appB_outer_ne_one_of_linearIndependent {m n N : ℕ} (hm : 0 < m)
    {z : Fin N → Fin n → ℝ} (hz : LinearIndependent ℝ z) :
    Fintype.card (Fin N × Fin m) < Fintype.card (ThetaIdx m n) ∧
      ∀ U : Matrix (ThetaIdx m n) (Fin N × Fin m) ℝ,
        U * Uᵀ ≠ (1 : Matrix (ThetaIdx m n) (ThetaIdx m n) ℝ) := by
  have hle : N ≤ n := card_le_of_linearIndependent hz
  have hlt : Fintype.card (Fin N × Fin m) < Fintype.card (ThetaIdx m n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_thetaIdx]
    nlinarith
  refine ⟨hlt, fun U hUU ↦ ?_⟩
  have hinj : Function.Injective Uᵀ.mulVecLin := by
    intro x y hxy
    change Uᵀ *ᵥ x = Uᵀ *ᵥ y at hxy
    have hmul : U *ᵥ (Uᵀ *ᵥ x) = U *ᵥ (Uᵀ *ᵥ y) := congrArg (U *ᵥ ·) hxy
    rw [mulVec_mulVec, mulVec_mulVec, hUU, one_mulVec, one_mulVec] at hmul
    exact hmul
  have hfin := LinearMap.finrank_le_finrank_of_injective (R := ℝ) hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hfin
  omega

/-- **Counterexample for Appendix B (`main.tex` lines 924 and 997)**: on `m = 2, n = 3, N = 2`
(`m N = 4 < p = 8`), `Ψᵀ W_θ Ψ` has index size `4 ≠ 8`, and for every
`U : Matrix (ThetaIdx 2 3) (Fin 2 × Fin 2) ℝ` (in particular `U = Lᵀ * Ψ`), the `p × p` outer
product `U * Uᵀ` cannot equal the `p × p` identity `I_p`. -/
theorem errata_appB_psi_gram_size_and_outer_ne_one :
    Fintype.card (Fin 2 × Fin 2) = 4 ∧
    Fintype.card (ThetaIdx 2 3) = 8 ∧
    Fintype.card (Fin 2 × Fin 2) ≠ Fintype.card (ThetaIdx 2 3) ∧
    (∀ U : Matrix (ThetaIdx 2 3) (Fin 2 × Fin 2) ℝ,
      U * Uᵀ ≠ (1 : Matrix (ThetaIdx 2 3) (ThetaIdx 2 3) ℝ)) ∧
    (∀ (L : Matrix (ThetaIdx 2 3) (ThetaIdx 2 3) ℝ)
       (Ψ : Matrix (ThetaIdx 2 3) (Fin 2 × Fin 2) ℝ),
      (Lᵀ * Ψ)ᵀ * (Lᵀ * Ψ) = Ψᵀ * (L * Lᵀ) * Ψ ∧
      (Lᵀ * Ψ) * (Lᵀ * Ψ)ᵀ ≠ (1 : Matrix (ThetaIdx 2 3) (ThetaIdx 2 3) ℝ)) := by
  obtain ⟨hlt, houter⟩ := appB_outer_ne_one_of_linearIndependent (by decide : 0 < 2)
    linearIndependent_modelZ
  refine ⟨by decide, card_thetaIdx 2 3, ne_of_lt hlt, houter, fun L Ψ ↦ ⟨?_, ?_⟩⟩
  · simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · exact houter (Lᵀ * Ψ)

/-! ### 5. Errata 3: Section 4.6 (`main.tex` lines 583–584) `ℝ^m` vs. `ℝ^n` -/

/-- **Counterexample for Section 4.6 (`main.tex` lines 583–584)**: on the concrete `m = 2, n = 3`
system (`m ≠ n`), the state dimension `m = 2` and optimization dimension `n = 3` disagree, while
the generalized Hessian eigenbasis `V` and rank-`r` projector `hessianProjector modelWz V_r` act on
the optimization space `ℝ^3` and satisfy idempotence and `\eqref{eqn:proj_hess_inv}` for all
`x : Fin 3 → ℝ`. -/
theorem errata_sec46_state_vs_opt_dim_mismatch :
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 3) ∧
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≠
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (ρ : Fin 3 → ℝ),
      Vᵀ * modelWz * V = 1 ∧ modelH * V = modelWz * V * diagonal ρ ∧
      (∀ j, 0 < ρ j) ∧ Antitone ρ ∧
      ∀ (r : ℕ) (hr : r ≤ 3),
        let V_r : Matrix (Fin 3) (Fin r) ℝ := V.submatrix id (Fin.castLE hr)
        hessianProjector modelWz V_r * hessianProjector modelWz V_r =
          hessianProjector modelWz V_r ∧
        ∀ x : Fin 3 → ℝ,
          (hessianProjector modelWz V_r * modelH⁻¹) *ᵥ x =
            ∑ j : Fin r, (((fun i ↦ V_r i j) ⬝ᵥ x) / ρ (Fin.castLE hr j)) •
              (fun i ↦ V_r i j) := by
  obtain ⟨V, ρ, hVWV, hHV, hρ_pos, hρ_anti⟩ :=
    exists_ordered_hessian_eigenbasis posDef_modelH posDef_modelWz
  refine ⟨by decide, by simp, V, ρ, hVWV, hHV, hρ_pos, hρ_anti, fun r hr ↦ ?_⟩
  dsimp only
  have hVr_ortho :
      (V.submatrix id (Fin.castLE hr))ᵀ * modelWz * V.submatrix id (Fin.castLE hr) = 1 := by
    ext j₁ j₂
    have hentry :
        ((V.submatrix id (Fin.castLE hr))ᵀ * modelWz * V.submatrix id (Fin.castLE hr)) j₁ j₂ =
          (Vᵀ * modelWz * V) (Fin.castLE hr j₁) (Fin.castLE hr j₂) := by
      simp [Matrix.mul_apply]
    rw [hentry, hVWV]
    simp [(Fin.castLE_injective hr).eq_iff, Matrix.one_apply]
  exact ⟨hessianProjector_idempotent hVr_ortho,
    hessianProjector_mul_inv_mulVec hVWV hHV posDef_modelH hr rfl⟩

end Papers.arxiv_2402_10957
