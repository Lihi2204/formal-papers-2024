module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteLagrangian
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.PropagatorSensitivity
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Exponential.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Terminal Fidelity Gradient and Backward Discrete-Time Adjoint Recursion

This module formalizes the terminal quantum state fidelity gradient (including its spectral
outer-product representation), the running external-potential directional derivative, and the
backward discrete-time adjoint state recursion (Bhat, Bassi, and Isborn, 2024, Section 3.3).

## Main declarations

* `Papers.arxiv_2412_03672.fidelityGrad`, `Papers.arxiv_2412_03672.fidelityGradEigen`,
  `Papers.arxiv_2412_03672.fidelityGradEigen_eq_fidelityGrad`,
  `Papers.arxiv_2412_03672.fidelityGradEigen_eigenvectorBasis`,
  `Papers.arxiv_2412_03672.hasDerivAt_fidelity`,
  `Papers.arxiv_2412_03672.hasDerivAt_fidelity_sq`: gradient of the squared terminal quantum
  state fidelity, its spectral outer-product representation, and its directional derivative.
* `Papers.arxiv_2412_03672.adjointStep`,
  `Papers.arxiv_2412_03672.repairedAdjointSeq`,
  `Papers.arxiv_2412_03672.paperAdjointSeq`,
  `Papers.arxiv_2412_03672.lagrangianStateGrad`,
  `Papers.arxiv_2412_03672.lagrangianStateGrad_eq_zero_iff`: backward adjoint recursion,
  Lagrangian state gradient, and equivalence between vanishing state gradient and the backward
  adjoint recursion.
* `Papers.arxiv_2412_03672.isHermitian_repairedAdjointSeq`,
  `Papers.arxiv_2412_03672.isHermitian_paperAdjointSeq`: Hermiticity preservation along the
  backward adjoint trajectory.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section FidelityDerivative

variable {N : ℕ}

private def conjTransposeCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' := fun r A ↦ by simp
  cont := continuous_matrix fun i j ↦
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private def entryCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ where
  toFun := fun M ↦ M i j
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P Y : E) :
    HasDerivAt (fun ε : ℝ ↦ P + ε • Y) Y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add P

private theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P Y : E}
    (hf : DifferentiableAt ℝ f P) :
    HasDerivAt (fun ε : ℝ ↦ f (P + ε • Y)) (fderiv ℝ f P Y) 0 :=
  (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f P) (P + (0 : ℝ) • Y)).comp_hasDerivAt
    0 (hasDerivAt_line P Y)

private theorem hasDerivAt_re_frobeniusInner (A : Matrix (Fin N) (Fin N) ℂ)
    {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {M' : Matrix (Fin N) (Fin N) ℂ}
    (hM : HasDerivAt M M' 0) :
    HasDerivAt (fun ε : ℝ ↦ (frobeniusInner A (M ε)).re) (frobeniusInner A M').re 0 := by
  have htr : HasDerivAt (fun ε : ℝ ↦ frobeniusInner A (M ε)) (frobeniusInner A M') 0 := by
    simp_rw [frobeniusInner_eq_sum]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((entryCLM j i).hasFDerivAt.comp_hasDerivAt 0 hM).const_mul (star (A j i))
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htr using 1 <;> rfl

/-- If `F : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ` takes Hermitian values and is
`ℝ`-differentiable at `P`, then its directional Fréchet derivative `fderiv ℝ F P Y` is Hermitian. -/
theorem isHermitian_fderiv_of_isHermitian
    {F : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ Q : Matrix (Fin N) (Fin N) ℂ, (F Q).IsHermitian)
    {P : Matrix (Fin N) (Fin N) ℂ} (hdiff : DifferentiableAt ℝ F P)
    (Y : Matrix (Fin N) (Fin N) ℂ) : (fderiv ℝ F P Y).IsHermitian := by
  have h1 := hasDerivAt_comp_line (Y := Y) hdiff
  have h2 :
      HasDerivAt (fun ε : ℝ ↦ (F (P + ε • Y))ᴴ) (conjTransposeCLM N (fderiv ℝ F P Y)) 0 :=
    (conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [show (fun ε : ℝ ↦ (F (P + ε • Y))ᴴ) = fun ε : ℝ ↦ F (P + ε • Y) from
    funext fun ε ↦ (hF (P + ε • Y)).eq] at h2
  exact h2.unique h1

/-- If `F : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ` preserves Hermiticity on
Hermitian matrices and is `ℝ`-differentiable at a Hermitian matrix `P`, then `fderiv ℝ F P Y` is
Hermitian for every Hermitian direction `Y`. -/
theorem isHermitian_fderiv_of_hermitian_preserving
    {F : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (F Q).IsHermitian)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian)
    (hdiff : DifferentiableAt ℝ F P)
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) :
    (fderiv ℝ F P Y).IsHermitian := by
  have h1 := hasDerivAt_comp_line (Y := Y) hdiff
  have h2 :
      HasDerivAt (fun ε : ℝ ↦ (F (P + ε • Y))ᴴ) (conjTransposeCLM N (fderiv ℝ F P Y)) 0 :=
    (conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [show (fun ε : ℝ ↦ (F (P + ε • Y))ᴴ) = fun ε : ℝ ↦ F (P + ε • Y) from
    funext fun ε ↦ (hF (P + ε • Y) (hP.add (hY.smul (by simp [IsSelfAdjoint])))).eq] at h2
  exact h2.unique h1

/-- Gradient `fidelityGrad P PT ρ = (ρ * F(P, PT)) • (P * PT + PT * P)` of terminal fidelity. -/
@[expose]
def fidelityGrad (P PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((ρ * fidelity P PT : ℝ) : ℂ) • (P * PT + PT * P)

/-- Unfolding lemma for `fidelityGrad`. -/
theorem fidelityGrad_def (P PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ) :
    fidelityGrad P PT ρ = ((ρ * fidelity P PT : ℝ) : ℂ) • (P * PT + PT * P) :=
  rfl

/-- `fidelityGrad P PT ρ` is Hermitian whenever `P` and `PT` are Hermitian. -/
theorem isHermitian_fidelityGrad {P PT : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.IsHermitian) (hPT : PT.IsHermitian) (ρ : ℝ) :
    (fidelityGrad P PT ρ).IsHermitian :=
  fidelityGrad_def P PT ρ ▸ (show (P * PT + PT * P).IsHermitian by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hP.eq, hPT.eq, add_comm]).smul (by simp [IsSelfAdjoint])

/-- Spectral outer-product representation of `fidelityGrad` in an orthonormal basis `v`. -/
@[expose]
def fidelityGradEigen (P PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (v : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) : Matrix (Fin N) (Fin N) ℂ :=
  ((ρ * fidelity P PT : ℝ) : ℂ) • ∑ j : Fin N,
    let Pj := Matrix.replicateCol (Fin 1) (v j) * Matrix.replicateRow (Fin 1) (star ⇑(v j))
    Pj * P * PT + PT * P * Pj

/-- Unfolding lemma for `fidelityGradEigen`. -/
theorem fidelityGradEigen_def (P PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (v : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    fidelityGradEigen P PT ρ v = ((ρ * fidelity P PT : ℝ) : ℂ) • ∑ j : Fin N,
      let Pj := Matrix.replicateCol (Fin 1) (v j) * Matrix.replicateRow (Fin 1) (star ⇑(v j))
      Pj * P * PT + PT * P * Pj :=
  rfl

/-- Completeness of `v` identifies `fidelityGradEigen P PT ρ v` with `fidelityGrad P PT ρ`. -/
theorem fidelityGradEigen_eq_fidelityGrad (P PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (v : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    fidelityGradEigen P PT ρ v = fidelityGrad P PT ρ := by
  rw [fidelityGradEigen_def, fidelityGrad_def]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_col_mul_row_star_eq_one v, Matrix.one_mul, Matrix.mul_one]

/-- Spectral eigenvector formula for `fidelityGrad` using `hZ.eigenvectorBasis`. -/
theorem fidelityGradEigen_eigenvectorBasis (P PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (hZ : (P * PT * P).IsHermitian) :
    fidelityGradEigen P PT ρ hZ.eigenvectorBasis = fidelityGrad P PT ρ :=
  fidelityGradEigen_eq_fidelityGrad P PT ρ hZ.eigenvectorBasis

/-- Directional derivative of `ε ↦ fidelity (P + ε • δP) PT` at `ε = 0`. -/
theorem hasDerivAt_fidelity {P PT : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.IsHermitian) (hPT : PT.IsHermitian) (δP : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun ε : ℝ ↦ fidelity (P + ε • δP) PT)
      (frobeniusInner (P * PT + PT * P) δP).re 0 := by
  let c₀ : ℝ := fidelity P PT
  let c₁ : ℝ := (δP * PT * P + P * PT * δP).trace.re
  let c₂ : ℝ := (δP * PT * δP).trace.re
  simp_rw [show ∀ ε : ℝ, fidelity (P + ε • δP) PT = c₀ + c₁ * ε + c₂ * ε ^ 2 by
    intro ε
    rw [fidelity_def, show (P + ε • δP) * PT * (P + ε • δP) =
        P * PT * P + (ε : ℂ) • (δP * PT * P + P * PT * δP) + ((ε : ℂ) ^ 2) • (δP * PT * δP) by
      rw [← Complex.coe_smul ε δP]
      noncomm_ring
      simp only [smul_add, smul_smul]
      abel,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      show ((ε : ℂ) ^ 2) = ((ε ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    simp only [c₀, c₁, c₂, fidelity_def]
    ring]
  refine (((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by simp) |>.congr_deriv ?_
  dsimp only [c₁]
  rw [zero_add, mul_one, show ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) = 0 by norm_num, mul_zero,
    add_zero, frobeniusInner_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hP.eq, hPT.eq, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    ← Matrix.trace_mul_cycle P δP PT, ← Matrix.trace_mul_cycle δP PT P]

/-- Directional derivative of `ε ↦ (ρ / 2) * (fidelity (P + ε • δP) PT) ^ 2` at `ε = 0`. -/
theorem hasDerivAt_fidelity_sq {P PT : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.IsHermitian) (hPT : PT.IsHermitian) (ρ : ℝ) (δP : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun ε : ℝ ↦ (ρ / 2) * (fidelity (P + ε • δP) PT) ^ 2)
      (frobeniusInner (fidelityGrad P PT ρ) δP).re 0 := by
  refine ((hasDerivAt_fidelity hP hPT δP).pow 2).const_mul (ρ / 2) |>.congr_deriv ?_
  simp only [zero_smul, add_zero, fidelityGrad_def]
  rw [Complex.coe_smul, re_frobeniusInner_real_smul_left]
  ring

/-- Directional derivative of the running control effort `(1 / 2) * ‖V^{ext}(P + ε δP; θ)‖^2` at
`ε = 0`. -/
theorem hasDerivAt_half_norm_sq_externalPotential {M : ℕ}
    (model : DipoleControlModel N M) (P δP : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * ‖externalPotential model (P + ε • δP) θ‖ ^ 2)
      ((frobeniusInner
        (rightContract (externalPotential model P θ) (conjTensor4 (externalPotentialJac model P θ)))
        δP).re) 0 := by
  have hV := hasDerivAt_comp_line (Y := δP) (differentiableAt_externalPotential model P θ hp)
  have hgram := hasDerivAt_re_frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ)
    (((conjTransposeCLM N).hasFDerivAt.comp_hasDerivAt 0 hV).fun_mul hV)
  change HasDerivAt (fun ε : ℝ ↦ (frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ)
      ((externalPotential model (P + ε • δP) θ)ᴴ * externalPotential model (P + ε • δP) θ)).re)
    (frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ)
      ((fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP)ᴴ *
          externalPotential model (P + (0 : ℝ) • δP) θ +
        (externalPotential model (P + (0 : ℝ) • δP) θ)ᴴ *
          fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP)).re 0 at hgram
  rw [show (fun ε : ℝ ↦ (frobeniusInner (1 : Matrix (Fin N) (Fin N) ℂ)
        ((externalPotential model (P + ε • δP) θ)ᴴ *
          externalPotential model (P + ε • δP) θ)).re) =
      fun ε : ℝ ↦ ‖externalPotential model (P + ε • δP) θ‖ ^ 2 by
    funext ε
    rw [frobeniusInner_def, Matrix.conjTranspose_one, Matrix.one_mul,
      ← frobeniusInner_def, frobeniusInner_self_eq_norm_sq, Complex.ofReal_re]] at hgram
  refine (hgram.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [frobeniusInner_def, Matrix.conjTranspose_one, Matrix.one_mul, zero_smul, add_zero,
    Matrix.trace_add, Complex.add_re]
  rw [← frobeniusInner_def, ← frobeniusInner_def,
    re_frobeniusInner_swap (fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP),
    show ((rightContract (externalPotential model P θ)
          (conjTensor4 (externalPotentialJac model P θ)))ᴴ * δP).trace.re =
        (frobeniusInner (externalPotential model P θ)
          (fderiv ℝ (fun Q ↦ externalPotential model Q θ) P δP)).re by
      rw [← frobeniusInner_def, ← re_frobeniusInner_leftContract]
      simpa only [frobeniusInner_def, leftContract_def] using
        (re_trace_conjTranspose_mul_fderiv_externalPotential model P θ hp
          (isHermitian_externalPotential model P θ) δP).symm]
  exact (fun x : ℝ ↦ by ring : ∀ x : ℝ, (1 / 2 : ℝ) * (x + x) = x) _

end FidelityDerivative

section DiscreteAdjoint

variable {N M K : ℕ}

/-- Single backward adjoint recursion step computing `λ^{m+1}` from `λ^{m+2}` and `λ^{m+3}`. -/
@[expose]
def adjointStep (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : ℕ) (lamNext1 lamNext2 : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let Pseq := stateSeq P0 P
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  rightContract (externalPotential model (Pseq (m + 1)) θ)
      (conjTensor4 (externalPotentialJac model (Pseq (m + 1)) θ)) +
    (U (m + 2))ᴴ * lamNext2 * U (m + 2) + (2 * Complex.I * (dt : ℂ)) •
      rightContract (lamNext1 * U (m + 1) * Pseq m)
        (conjTensor4 (zetaMinus H0 H0Jac model dt (Pseq (m + 1)) θ)) -
    (2 * Complex.I * (dt : ℂ)) • rightContract (Pseq m * (U (m + 1))ᴴ * lamNext1)
      (conjTensor4 (zetaPlus H0 H0Jac model dt (Pseq (m + 1)) θ))

/-- Unfolding lemma for `adjointStep`. -/
theorem adjointStep_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : ℕ) (lamNext1 lamNext2 : Matrix (Fin N) (Fin N) ℂ) :
    adjointStep H0 H0Jac model dt P0 P θ m lamNext1 lamNext2 =
      let Pseq := stateSeq P0 P
      let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
      rightContract (externalPotential model (Pseq (m + 1)) θ)
          (conjTensor4 (externalPotentialJac model (Pseq (m + 1)) θ)) +
        (U (m + 2))ᴴ * lamNext2 * U (m + 2) + (2 * Complex.I * (dt : ℂ)) •
          rightContract (lamNext1 * U (m + 1) * Pseq m)
            (conjTensor4 (zetaMinus H0 H0Jac model dt (Pseq (m + 1)) θ)) -
        (2 * Complex.I * (dt : ℂ)) • rightContract (Pseq m * (U (m + 1))ᴴ * lamNext1)
          (conjTensor4 (zetaPlus H0 H0Jac model dt (Pseq (m + 1)) θ)) :=
  rfl

/-- Auxiliary recursion computing the backward adjoint state at remaining depth `K - m`. -/
@[expose]
def repairedAdjointSeqAux (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 0
  | 1 => - fidelityGrad (stateSeq P0 P K) PT ρ
  | d + 2 => adjointStep H0 H0Jac model dt P0 P θ (K - (d + 2))
      (repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ (d + 1))
      (repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ d)

/-- Base case `d = 0` for `repairedAdjointSeqAux`. -/
@[simp]
theorem repairedAdjointSeqAux_zero (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ 0 = 0 :=
  rfl

/-- Base case `d = 1` for `repairedAdjointSeqAux`. -/
@[simp]
theorem repairedAdjointSeqAux_one (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ 1 = - fidelityGrad (stateSeq P0 P K) PT ρ :=
  rfl

/-- Recursive step `d + 2` for `repairedAdjointSeqAux`. -/
@[simp]
theorem repairedAdjointSeqAux_succ_succ (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (d : ℕ) :
    repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ (d + 2) =
      adjointStep H0 H0Jac model dt P0 P θ (K - (d + 2))
        (repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ (d + 1))
        (repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ d) :=
  rfl

/-- Backward recursive adjoint state sequence indexed by `m : ℕ` (`m ≥ K` padded by `0`). -/
@[expose]
def repairedAdjointSeqVal (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  repairedAdjointSeqAux H0 H0Jac model dt P0 PT ρ P θ (K - m)

/-- Padding property `repairedAdjointSeqVal ... m = 0` for `K ≤ m`. -/
@[simp]
theorem repairedAdjointSeqVal_of_ge (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    {m : ℕ} (hm : K ≤ m) :
    repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m = 0 := by
  rw [repairedAdjointSeqVal, Nat.sub_eq_zero_of_le hm]
  rfl

/-- Terminal condition `λ^K = - fidelityGrad P^K PT ρ` at `m = K - 1` (when `0 < K`). -/
theorem repairedAdjointSeqVal_last (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (hK : 0 < K) :
    repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ (K - 1) =
      - fidelityGrad (stateSeq P0 P K) PT ρ := by
  rw [repairedAdjointSeqVal, show K - (K - 1) = 1 by omega]
  rfl

/-- General backward recursion equation for `repairedAdjointSeqVal` at `m` with `m + 1 < K`. -/
theorem repairedAdjointSeqVal_lt (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    {m : ℕ} (hm1 : m + 1 < K) :
    repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m =
      adjointStep H0 H0Jac model dt P0 P θ m
        (repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ (m + 1))
        (repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ (m + 2)) := by
  rw [repairedAdjointSeqVal, show K - m = (K - (m + 2)) + 2 by omega]
  simp only [repairedAdjointSeqAux]
  rw [show K - ((K - (m + 2)) + 2) = m by omega,
    ← show K - (m + 1) = (K - (m + 2)) + 1 by omega]
  rfl

/-- First backward step `λ^{K-1}` at `m = K - 2` (when `1 < K`), where `λ^{K+1} = 0`. -/
theorem repairedAdjointSeqVal_penultimate
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (hK : 1 < K) :
    repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ (K - 2) =
      adjointStep H0 H0Jac model dt P0 P θ (K - 2)
        (repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ (K - 1)) 0 := by
  rw [repairedAdjointSeqVal_lt H0 H0Jac model dt P0 PT ρ P θ (by omega : K - 2 + 1 < K),
    show K - 2 + 1 = K - 1 by omega,
    repairedAdjointSeqVal_of_ge H0 H0Jac model dt P0 PT ρ P θ (by omega : K ≤ K - 2 + 2)]

/-- Finite backward adjoint state sequence `Λ : Fin K → Matrix (Fin N) (Fin N) ℂ`. -/
@[expose]
def repairedAdjointSeq (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    Fin K → Matrix (Fin N) (Fin N) ℂ :=
  fun m ↦ repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m.1

/-- Unfolding lemma for `repairedAdjointSeq`. -/
theorem repairedAdjointSeq_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : Fin K) :
    repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ m =
      repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m.1 :=
  rfl

private theorem adjointSeq_repairedAdjointSeq_succ
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (m : ℕ) :
    adjointSeq (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ) (m + 1) =
      repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m := by
  by_cases hm : m < K
  · rw [adjointSeq_succ_of_lt _ hm, repairedAdjointSeq_def]
  · rw [adjointSeq_def]
    dsimp only
    rw [dite_eq_right hm, repairedAdjointSeqVal_of_ge H0 H0Jac model dt P0 PT ρ P θ (by omega)]

/-- Finite backward adjoint state sequence `paperAdjointSeq` corresponding to `H0Jac = 0`. -/
@[expose]
def paperAdjointSeq (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    Fin K → Matrix (Fin N) (Fin N) ℂ :=
  repairedAdjointSeq H0 0 model dt P0 PT ρ P θ

/-- Unfolding lemma for `paperAdjointSeq`. -/
theorem paperAdjointSeq_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    paperAdjointSeq H0 model dt P0 PT ρ P θ = repairedAdjointSeq H0 0 model dt P0 PT ρ P θ :=
  rfl

/-- State gradient `∇_{P^{k+1}} L(P, Λ, θ)` of the discrete-time Lagrangian at `k : Fin K`. -/
@[expose]
def lagrangianStateGrad (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (k : Fin K) :
    Matrix (Fin N) (Fin N) ℂ :=
  (if k.1 + 1 = K then - fidelityGrad (stateSeq P0 P K) PT ρ
   else adjointStep H0 H0Jac model dt P0 P θ k.1
     (adjointSeq Λ (k.1 + 2)) (adjointSeq Λ (k.1 + 3))) - Λ k

/-- Unfolding lemma for `lagrangianStateGrad`. -/
theorem lagrangianStateGrad_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (k : Fin K) :
    lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k =
      (if k.1 + 1 = K then - fidelityGrad (stateSeq P0 P K) PT ρ
       else adjointStep H0 H0Jac model dt P0 P θ k.1
         (adjointSeq Λ (k.1 + 2)) (adjointSeq Λ (k.1 + 3))) - Λ k :=
  rfl

/-- Backward induction reconstructing `Λ = repairedAdjointSeq ...` from step-by-step vanishing of
`lagrangianStateGrad`. -/
theorem eq_repairedAdjointSeq_of_backward_grad
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hstep : ∀ m : ℕ, (hm : m < K) →
      (∀ k : Fin K, m < k.1 → Λ k = repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ k.1) →
      lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ ⟨m, hm⟩ = 0) :
    Λ = repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ := by
  have hind : ∀ d m : ℕ, (hm : m < K) → K - m ≤ d →
      Λ ⟨m, hm⟩ = repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m := by
    intro d
    induction d with
    | zero => intro m hm hd; omega
    | succ d ih =>
        intro m hm hd
        have hafter : ∀ k : Fin K, m < k.1 →
            Λ k = repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ k.1 :=
          fun k hk ↦ ih k.1 k.2 (by omega)
        have hgk := sub_eq_zero.mp (hstep m hm hafter)
        dsimp only at hgk
        by_cases hm1 : m + 1 = K
        · rw [ite_eq_left hm1] at hgk
          obtain rfl : m = K - 1 := by omega
          rw [repairedAdjointSeqVal_last H0 H0Jac model dt P0 PT ρ P θ (by omega), hgk]
        · rw [ite_eq_right hm1] at hgk
          have hm1_lt : m + 1 < K := by omega
          rw [repairedAdjointSeqVal_lt H0 H0Jac model dt P0 PT ρ P θ hm1_lt, ← hgk,
            show adjointSeq Λ (m + 2) =
                repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ (m + 1) by
              rw [adjointSeq_succ_of_lt _ hm1_lt]
              exact hafter ⟨m + 1, hm1_lt⟩ (Nat.lt_succ_self m),
            show adjointSeq Λ (m + 3) = repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ
              (m + 2) by
              by_cases hm2 : m + 2 < K
              · rw [adjointSeq_succ_of_lt _ hm2]
                exact hafter ⟨m + 2, hm2⟩ (by dsimp only; omega)
              · rw [adjointSeq_def]
                dsimp only
                rw [dite_eq_right hm2, repairedAdjointSeqVal_of_ge H0 H0Jac model dt P0 PT ρ P θ
                  (by omega)]]
  ext k i j
  exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hind K k.1 k.2 (by omega))

/-- Vanishing of `lagrangianStateGrad` at all `k : Fin K` iff `Λ = repairedAdjointSeq`. -/
theorem lagrangianStateGrad_eq_zero_iff
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) :
    (∀ k : Fin K, lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k = 0) ↔
      Λ = repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ := by
  refine ⟨fun h ↦ eq_repairedAdjointSeq_of_backward_grad H0 H0Jac model dt P0 PT ρ P Λ θ
    fun m hm _ ↦ h ⟨m, hm⟩, ?_⟩
  rintro rfl k
  rw [lagrangianStateGrad_def, sub_eq_zero]
  by_cases hk1 : k.1 + 1 = K
  · rw [ite_eq_left hk1, repairedAdjointSeq_def, show k.1 = K - 1 by omega,
      repairedAdjointSeqVal_last H0 H0Jac model dt P0 PT ρ P θ (by omega)]
  · rw [ite_eq_right hk1, repairedAdjointSeq_def,
      repairedAdjointSeqVal_lt H0 H0Jac model dt P0 PT ρ P θ (by omega),
      adjointSeq_repairedAdjointSeq_succ, adjointSeq_repairedAdjointSeq_succ]

private theorem isHermitian_leftContract_externalPotentialJac
    (model : DipoleControlModel N M) (P : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) :
    (leftContract (externalPotentialJac model P θ) Y).IsHermitian := by
  by_cases hp : DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean P)
  · rw [leftContract_def, ← fderiv_externalPotential_hermitian_eq model P θ hp hY]
    exact isHermitian_fderiv_of_isHermitian (fun Q ↦ isHermitian_externalPotential model Q θ)
      (differentiableAt_externalPotential model P θ hp) Y
  · rw [show externalPotentialJac model P θ = 0 by
      ext i j r s; simp [externalPotentialJac_apply, fderiv_zero_of_not_differentiableAt hp],
      leftContract_zero_left]
    exact Matrix.isHermitian_zero

/-- Single backward step `adjointStep` preserves Hermiticity whenever `P0`, `P`, `lamNext1`,
`lamNext2`, `H0`, and `leftContract (H0Jac (P m))` preserve Hermiticity. -/
theorem isHermitian_adjointStep
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) {m : ℕ} (hm : m + 1 < K)
    {lamNext1 lamNext2 : Matrix (Fin N) (Fin N) ℂ}
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0Jac : ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → (leftContract (H0Jac (P ⟨m, Nat.lt_of_succ_lt hm⟩)) Y).IsHermitian)
    (h1 : lamNext1.IsHermitian) (h2 : lamNext2.IsHermitian) :
    (adjointStep H0 H0Jac model dt P0 P θ m lamNext1 lamNext2).IsHermitian := by
  rw [adjointStep_def, add_sub_assoc]
  have hm_lt : m < K := Nat.lt_of_succ_lt hm
  have hPm : (stateSeq P0 P m).IsHermitian := by
    cases m with
    | zero => simpa using hP0
    | succ j => rw [stateSeq_succ_of_lt P0 P (Nat.lt_of_succ_lt hm_lt)]; exact hP _
  have hPm1 : (stateSeq P0 P (m + 1)).IsHermitian := by
    rw [stateSeq_succ_of_lt P0 P hm_lt]
    exact hP _
  refine ((show (rightContract (externalPotential model (stateSeq P0 P (m + 1)) θ)
      (conjTensor4 (externalPotentialJac model (stateSeq P0 P (m + 1)) θ))).IsHermitian by
    refine isHermitian_of_forall_im_frobeniusInner_eq_zero fun Y hY ↦ ?_
    rw [← frobeniusInner_leftContract]
    exact im_frobeniusInner_of_isHermitian
      (isHermitian_externalPotential model (stateSeq P0 P (m + 1)) θ)
      (isHermitian_leftContract_externalPotentialJac model (stateSeq P0 P (m + 1)) θ hY)).add
    (show ((mmutPropagator (totalHamiltonian H0 model θ) dt (stateSeq P0 P) (m + 2))ᴴ *
        lamNext2 *
        mmutPropagator (totalHamiltonian H0 model θ) dt (stateSeq P0 P) (m + 2)).IsHermitian by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, h2.eq, Matrix.mul_assoc])).add ?_
  refine isHermitian_of_forall_im_frobeniusInner_eq_zero fun Y hY ↦ ?_
  rw [frobeniusInner_sub_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
    ← frobeniusInner_leftContract, ← frobeniusInner_leftContract,
    leftContract_zetaMinus, leftContract_zetaPlus]
  set W := leftContract (totalHamiltonianJac H0Jac model (stateSeq P0 P (m + 1)) θ) Y
  have hW : W.IsHermitian := by
    dsimp only [W]
    rw [leftContract_totalHamiltonianJac, stateSeq_succ_of_lt P0 P hm_lt]
    exact (hH0Jac Y hY).add (isHermitian_leftContract_externalPotentialJac model _ θ hY)
  set Zminus :=
    (-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ (stateSeq P0 P (m + 1)) 0
  have hH := isHermitian_totalHamiltonian hH0 model θ hPm1 0
  set U1 := mmutPropagator (totalHamiltonian H0 model θ) dt (stateSeq P0 P) (m + 1)
  rw [show TauCeti.expFDeriv ℂ ((2 * Complex.I * (dt : ℂ)) •
        totalHamiltonian H0 model θ (stateSeq P0 P (m + 1)) 0) W =
      (TauCeti.expFDeriv ℂ Zminus W)ᴴ by
      rw [show (2 * Complex.I * (dt : ℂ)) •
          totalHamiltonian H0 model θ (stateSeq P0 P (m + 1)) 0 = Zminusᴴ by
          simp only [Zminus, Matrix.conjTranspose_smul, hH.eq]
          congr 1
          simp [mul_comm],
        conjTranspose_expFDeriv, hW.eq],
    show frobeniusInner (stateSeq P0 P m * U1ᴴ * lamNext1) (TauCeti.expFDeriv ℂ Zminus W)ᴴ =
      star (frobeniusInner (lamNext1 * U1 * stateSeq P0 P m) (TauCeti.expFDeriv ℂ Zminus W)) by
      rw [star_frobeniusInner_eq_swap, frobeniusInner_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, h1.eq, hPm.eq, Matrix.mul_assoc],
    show star (2 * Complex.I * (dt : ℂ)) = -2 * Complex.I * (dt : ℂ) by
      simp only [star_mul', star_ofNat, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring]
  simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Hermiticity of `repairedAdjointSeq` assuming `leftContract (H0Jac (P k))` preserves Hermiticity
on interior sequence entries. -/
theorem isHermitian_repairedAdjointSeq_on_seq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0Jac : ∀ k : Fin K, k.1 + 1 < K → ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → (leftContract (H0Jac (P k)) Y).IsHermitian) :
    ∀ k : Fin K, (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ k).IsHermitian := by
  have hind : ∀ d m : ℕ, K - m ≤ d →
      (repairedAdjointSeqVal H0 H0Jac model dt P0 PT ρ P θ m).IsHermitian := by
    intro d
    induction d with
    | zero =>
        intro m hd
        exact (repairedAdjointSeqVal_of_ge H0 H0Jac model dt P0 PT ρ P θ
          (by omega : K ≤ m)).symm ▸ Matrix.isHermitian_zero
    | succ d ih =>
        intro m hd
        by_cases hm : m < K
        · by_cases hm1 : m + 1 = K
          · obtain rfl : m = K - 1 := by omega
            rw [repairedAdjointSeqVal_last H0 H0Jac model dt P0 PT ρ P θ (by omega),
              show stateSeq P0 P K = P ⟨K - 1, by omega⟩ by
                conv_lhs => arg 3; rw [← Nat.sub_add_cancel (by omega : 1 ≤ K)]
                exact stateSeq_succ_of_lt P0 P (by omega)]
            exact (isHermitian_fidelityGrad (hP _) hPT ρ).neg
          · have hm1_lt : m + 1 < K := by omega
            rw [repairedAdjointSeqVal_lt H0 H0Jac model dt P0 PT ρ P θ hm1_lt]
            exact isHermitian_adjointStep H0Jac model dt P0 P θ hm1_lt hP0 hP hH0
              (hH0Jac ⟨m, Nat.lt_of_succ_lt hm1_lt⟩ hm1_lt) (ih (m + 1) (by omega))
              (ih (m + 2) (by omega))
        · exact (repairedAdjointSeqVal_of_ge H0 H0Jac model dt P0 PT ρ P θ
            (Nat.le_of_not_lt hm)).symm ▸ Matrix.isHermitian_zero
  intro k
  rw [repairedAdjointSeq_def]
  exact hind K k.1 (by omega)

/-- Every entry `repairedAdjointSeq ... k` of the backward adjoint trajectory is Hermitian. -/
theorem isHermitian_repairedAdjointSeq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0Jac : ∀ Q Y : Matrix (Fin N) (Fin N) ℂ,
      Q.IsHermitian → Y.IsHermitian → (leftContract (H0Jac Q) Y).IsHermitian) :
    ∀ k : Fin K, (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ k).IsHermitian :=
  isHermitian_repairedAdjointSeq_on_seq H0Jac model dt P0 PT ρ P θ hP0 hP hPT hH0
    fun k _ Y hY ↦ hH0Jac (P k) Y (hP k) hY

/-- Every entry `paperAdjointSeq ... k` of the backward adjoint trajectory is Hermitian. -/
theorem isHermitian_paperAdjointSeq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hH0 : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian) :
    ∀ k : Fin K, (paperAdjointSeq H0 model dt P0 PT ρ P θ k).IsHermitian :=
  isHermitian_repairedAdjointSeq 0 model dt P0 PT ρ P θ hP0 hP hPT hH0 fun Q _ _ _ ↦ by
    rw [show (0 : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) Q = 0 from rfl,
      leftContract_zero_left]
    exact Matrix.isHermitian_zero

end DiscreteAdjoint

end Papers.arxiv_2412_03672
