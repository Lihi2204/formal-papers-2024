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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.AdjointCounterexample
public import Papers.arxiv_2412_03672.AdjointRecursion
public import Papers.arxiv_2412_03672.AdjointState
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteLagrangian
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.LagrangianGradient
public import Papers.arxiv_2412_03672.MolecularBenchmarks
public import Papers.arxiv_2412_03672.NeuralNetworkModels
public import Papers.arxiv_2412_03672.ParameterSensitivities
public import Papers.arxiv_2412_03672.PropagatorSensitivity
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.Matrix.Exponential.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Feasible-Trajectory Objective Gradient and Molecular Benchmark Gradients

This module formalizes the equality between the Lagrangian parameter gradient `∇_θ L(P, Λ, θ)` and
the reduced objective gradient `∇_θ J(θ)` along feasible MMUT trajectories and backward adjoint
trajectories (Bhat, Bassi, and Isborn, 2024, Section 3.4 and Section 4.2), together with
instantiations across all molecular control benchmarks in Section 4.

## Main declarations

* `Papers.arxiv_2412_03672.differentiableAt_mmutPair_param`,
  `Papers.arxiv_2412_03672.differentiableAt_feasibleStateSeq_param`: smooth parameter
  differentiability of the forward MMUT state trajectory.
* `Papers.arxiv_2412_03672.hasGradientAt_discreteObjective_eq_lagrangianParamGrad`: main
  gradient equivalence `HasGradientAt (discreteObjective ...) (lagrangianParamGrad ... P Λ θ) θ`
  for density-dependent TDHF control along feasible trajectories `P = feasibleStateSeq ...` and
  adjoint state trajectories `Λ = repairedAdjointSeq ...`.
* `Papers.arxiv_2412_03672.hasGradientAt_discreteObjective_paperAdjoint_of_const_H0`:
  specialization to constant field-free Hamiltonians with `paperAdjointSeq`.
* `Papers.arxiv_2412_03672.hasGradientAt_rescaledDiscreteObjective_eq`: Section 4.2 gradient
  equivalence for the mean-rescaled discrete objective `rescaledDiscreteObjective`.
* `Papers.arxiv_2412_03672.hasGradientAt_twoLevel_discreteObjective`,
  `Papers.arxiv_2412_03672.hasGradientAt_h2HeH_discreteObjective`,
  `Papers.arxiv_2412_03672.hasGradientAt_h2HeH_discreteObjective_densityDependent`,
  `Papers.arxiv_2412_03672.hasGradientAt_lih_rescaledDiscreteObjective`,
  `Papers.arxiv_2412_03672.hasGradientAt_lih_rescaledDiscreteObjective_densityDependent`,
  `Papers.arxiv_2412_03672.hasGradientAt_errataHartreeFock_discreteObjective`: concrete gradient
  theorems for the two-level benchmark, $\mathrm{H}_2$ and $\mathrm{HeH}^+$, $\mathrm{LiH}$ (both
  constant and general density-dependent $H_0$), and the density-dependent Hartree-Fock system.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section FeasibleTrajectoryGradient

variable {N M K : ℕ}

private def conjTransposeCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by simp }

private def unvecCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] EuclideanSpace ℝ (Fin (N * N)) :=
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → ℂ))
  LinearMap.toContinuousLinearMap
    { toFun := unvecEuclidean
      map_add' := fun P Q ↦ by ext m; simp [unvecEuclidean_apply, unvecMatrix_add]
      map_smul' := fun c P ↦ by
        ext m
        have hsmul : (c : ℝ) • P = (c : ℂ) • P := Complex.coe_smul c P
        rw [unvecEuclidean_apply, hsmul, unvecMatrix_smul_real]
        simp [unvecEuclidean_apply] }

private def hermMatrixSeqCLM (N K : ℕ) :
    (Fin K → EuclideanSpace ℝ (Fin (N * N))) →L[ℝ]
      (Fin K → Matrix (Fin N) (Fin N) ℂ) :=
  have : FiniteDimensional ℝ (Fin K → EuclideanSpace ℝ (Fin (N * N))) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun p k ↦ ((hermitianEuclideanEquiv N).symm (p k) : Matrix (Fin N) (Fin N) ℂ)
      map_add' := fun p q ↦ by
        funext k
        simp only [Pi.add_apply]
        rw [map_add, coe_hermitianMatrix_add]
      map_smul' := fun c p ↦ by
        funext k
        simp only [Pi.smul_apply, RingHom.id_apply]
        rw [map_smul, coe_hermitianMatrix_smul, Complex.coe_smul] }

private def dipoleCombCLM {N M : ℕ} (model : DipoleControlModel N M) :
    (Fin 3 → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  have : FiniteDimensional ℝ (Fin 3 → ℝ) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦
        ∑ j ∈ model.active, (a j : ℂ) • (model.dipole j : Matrix (Fin N) (Fin N) ℂ)
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.coe_smul, smul_smul] }

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P Y : E) :
    HasDerivAt (fun ε : ℝ ↦ P + ε • Y) Y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add P

private theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {P Y : E}
    (hf : DifferentiableAt ℝ f P) :
    HasDerivAt (fun ε : ℝ ↦ f (P + ε • Y)) (fderiv ℝ f P Y) 0 :=
  (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f P) (P + (0 : ℝ) • Y)).comp_hasDerivAt
    0 (hasDerivAt_line P Y)

private theorem differentiableAt_exp_mat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Matrix (Fin N) (Fin N) ℂ} {x : X} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ NormedSpace.exp (f y)) x :=
  ((TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (f x)).restrictScalars ℝ).differentiableAt.comp x hf

private theorem differentiableAt_conjTranspose_mat {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → Matrix (Fin N) (Fin N) ℂ} {x : X} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y)ᴴ) x :=
  (conjTransposeCLM N).differentiableAt.comp x hf

private theorem hasFDerivAt_diag_comp
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → E₁} {g : E₁ → E₂ → F} {x : E₂}
    (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ (Function.uncurry g) (f x, x)) :
    HasFDerivAt (fun θ ↦ g (f θ) θ)
      ((fderiv ℝ (fun Q ↦ g Q x) (f x)).comp (fderiv ℝ f x) +
        fderiv ℝ (fun φ ↦ g (f x) φ) x) x := by
  let D : E₁ × E₂ →L[ℝ] F := fderiv ℝ (Function.uncurry g) (f x, x)
  have hD : HasFDerivAt (Function.uncurry g) D (f x, x) := hg.hasFDerivAt
  have h1 : fderiv ℝ (fun Q ↦ g Q x) (f x) = D.comp ((ContinuousLinearMap.id ℝ E₁).prod 0) :=
    (HasFDerivAt.comp (g := Function.uncurry g) (f := fun Q : E₁ ↦ (Q, x)) (f x) hD
      ((hasFDerivAt_id (f x)).prodMk (hasFDerivAt_const x (f x)))).fderiv
  have h2 : fderiv ℝ (fun φ ↦ g (f x) φ) x = D.comp ((0 : E₂ →L[ℝ] E₁).prod (.id ℝ E₂)) :=
    (HasFDerivAt.comp (g := Function.uncurry g) (f := fun φ : E₂ ↦ (f x, φ)) x hD
      ((hasFDerivAt_const (f x) x).prodMk (hasFDerivAt_id x))).fderiv
  have hpair : HasFDerivAt (fun φ : E₂ ↦ (f φ, φ)) ((fderiv ℝ f x).prod (.id ℝ E₂)) x :=
    hf.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have hcomp' : HasFDerivAt (Function.uncurry g ∘ fun φ : E₂ ↦ (f φ, φ))
      (D.comp ((fderiv ℝ f x).prod (.id ℝ E₂))) x :=
    HasFDerivAt.comp x hD hpair
  refine hcomp'.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    zero_apply, h1, h2]
  rw [← D.map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Differentiability of the two-step MMUT state pair
`φ ↦ mmutPair (totalHamiltonian H0 model φ) dt P0 k` with respect to `φ` at `θ`. -/
theorem differentiableAt_mmutPair_param
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (k : ℕ)
    (hH0_diff : ∀ j : ℕ, j < k →
      DifferentiableAt ℝ H0 (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 j))
    (hctrl0 : 0 < k → DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ j : ℕ, 0 < j → j < k →
      DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
          model.control q.1 q.2)
        (unvecEuclidean (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 j), θ)) :
    DifferentiableAt ℝ
      (fun φ ↦ mmutPair (totalHamiltonian H0 model φ) dt P0 k) θ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | m
      · exact differentiableAt_const (P0, P0)
      · have hctrl0' := hctrl0 Nat.zero_lt_one
        have hext : DifferentiableAt ℝ (fun φ ↦ externalPotential model P0 φ) θ := by
          simp_rw [externalPotential_def]
          change DifferentiableAt ℝ
            (⇑(dipoleCombCLM model) ∘ fun φ ↦ model.control (unvecEuclidean P0) φ) θ
          exact (dipoleCombCLM model).differentiableAt.comp θ hctrl0'
        have hH : DifferentiableAt ℝ (fun φ ↦ totalHamiltonian H0 model φ P0 0) θ := by
          simp_rw [totalHamiltonian_def]
          exact (differentiableAt_const (H0 P0)).add hext
        have hU0 : DifferentiableAt ℝ
            (fun φ ↦ NormedSpace.exp ((-Complex.I * (dt : ℂ)) •
              totalHamiltonian H0 model φ P0 0)) θ :=
          differentiableAt_exp_mat (hH.const_smul (-Complex.I * (dt : ℂ)))
        exact ((hU0.mul_const P0).mul (differentiableAt_conjTranspose_mat hU0)).prodMk
          (differentiableAt_const P0)
      · have hprev : DifferentiableAt ℝ
            (fun φ ↦ mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)) θ :=
          ih (m + 1) (by omega) (fun j hj ↦ hH0_diff j (by omega))
            (fun _ ↦ hctrl0 (by omega))
            (fun j hj0 hj ↦ hctrl_joint j hj0 (by omega))
        have hp1 : DifferentiableAt ℝ
            (fun φ ↦ (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1) θ :=
          hprev.fst
        have hp2 : DifferentiableAt ℝ
            (fun φ ↦ (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).2) θ :=
          hprev.snd
        have hH0m1 : DifferentiableAt ℝ
            (fun φ ↦ H0 (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1) θ :=
          (hH0_diff (m + 1) (by omega)).comp θ hp1
        have hext : DifferentiableAt ℝ
            (fun φ ↦ externalPotential model
              (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1 φ) θ := by
          have hc' := hctrl_joint (m + 1) (Nat.succ_pos m) (by omega)
          have hpair :
              DifferentiableAt ℝ
                (fun φ ↦ (unvecEuclidean
                  (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1, φ)) θ :=
            ((unvecCLM N).differentiableAt.comp θ hp1).prodMk (differentiableAt_id (𝕜 := ℝ))
          have hpair0 :
              (unvecEuclidean (mmutPair (totalHamiltonian H0 model θ) dt P0 (m + 1)).1, θ) =
                (unvecEuclidean (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 (m + 1)), θ) :=
            rfl
          have hc : DifferentiableAt ℝ
              (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
                model.control q.1 q.2)
              (unvecEuclidean (mmutPair (totalHamiltonian H0 model θ) dt P0 (m + 1)).1, θ) :=
            hpair0 ▸ hc'
          have hcomp_ctrl :
              DifferentiableAt ℝ
                (fun φ ↦ model.control (unvecEuclidean
                  (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1) φ) θ :=
            DifferentiableAt.comp
              (g := fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
                model.control q.1 q.2)
              (f := fun φ ↦ (unvecEuclidean
                (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1, φ))
              θ hc hpair
          simp_rw [externalPotential_def]
          exact (dipoleCombCLM model).differentiableAt.comp
            (g := ⇑(dipoleCombCLM model))
            (f := fun φ ↦ model.control (unvecEuclidean
              (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1) φ)
            θ hcomp_ctrl
        have hH : DifferentiableAt ℝ
            (fun φ ↦ totalHamiltonian H0 model φ
              (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1
              (((m + 1 : ℕ) : ℝ) * dt)) θ :=
          hH0m1.add hext
        have hUm : DifferentiableAt ℝ
            (fun φ ↦ NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) •
              totalHamiltonian H0 model φ
                (mmutPair (totalHamiltonian H0 model φ) dt P0 (m + 1)).1
                (((m + 1 : ℕ) : ℝ) * dt))) θ :=
          differentiableAt_exp_mat (hH.const_smul (-2 * Complex.I * (dt : ℂ)))
        exact ((hUm.mul hp2).mul (differentiableAt_conjTranspose_mat hUm)).prodMk hp1

/-- Differentiability of `φ ↦ feasibleStateSeq H0 model dt P0 K φ` with respect to the control
parameters `φ` at `θ`. -/
theorem differentiableAt_feasibleStateSeq_param
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin M))
    (hH0_diff0 : DifferentiableAt ℝ H0 P0)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k))
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2)
      (unvecEuclidean (feasibleStateSeq H0 model dt P0 K θ k), θ)) :
    DifferentiableAt ℝ (fun φ ↦ feasibleStateSeq H0 model dt P0 K φ) θ := by
  refine differentiableAt_pi.mpr fun m ↦ ?_
  have hpair := differentiableAt_mmutPair_param H0 model dt P0 θ (m.1 + 1)
    (fun j hj ↦ by
      cases j with
      | zero => simpa using hH0_diff0
      | succ r => exact hH0_diff ⟨r, by omega⟩)
    (fun _ ↦ hctrl0)
    (fun j hj0 hj ↦ by
      cases j with
      | zero => omega
      | succ r => exact hctrl_joint ⟨r, by omega⟩)
  exact hpair.fst

private theorem hasGradientAt_weightedDiscreteObjective_eq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) (w ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hPT : PT.IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff0 : DifferentiableAt ℝ H0 P0)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ, Y.IsHermitian →
      fderiv ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k) Y =
        leftContract (H0Jac (feasibleStateSeq H0 model dt P0 K θ k)) Y)
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2)
      (unvecEuclidean (feasibleStateSeq H0 model dt P0 K θ k), θ)) :
    let P := feasibleStateSeq H0 model dt P0 K θ
    let Λ := weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ
    HasGradientAt
      (fun φ ↦ (w / 2 : ℝ) * ∑ k ∈ Finset.range K,
          ‖externalPotential model (mmutTrajectory (totalHamiltonian H0 model φ) dt P0 k) φ‖ ^ 2 -
        (ρ / 2) * (fidelity (mmutTrajectory (totalHamiltonian H0 model φ) dt P0 K) PT) ^ 2)
      (WithLp.toLp 2 (fun m : Fin M ↦ weightedLagrangianParamPartial H0 model dt P0 w P Λ θ m))
      θ := by
  dsimp only
  let Jw : EuclideanSpace ℝ (Fin M) → ℝ := fun φ ↦
    (w / 2 : ℝ) * ∑ k ∈ Finset.range K,
        ‖externalPotential model (mmutTrajectory (totalHamiltonian H0 model φ) dt P0 k) φ‖ ^ 2 -
      (ρ / 2) * (fidelity (mmutTrajectory (totalHamiltonian H0 model φ) dt P0 K) PT) ^ 2
  change HasGradientAt Jw _ θ
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hconst : Jw = fun _ ↦ -(ρ / 2) * (fidelity P0 PT) ^ 2 := by
      funext φ
      simp [Jw]
    have hgrad0 : WithLp.toLp 2
        (fun m : Fin M ↦ weightedLagrangianParamPartial H0 model dt P0 w
          (feasibleStateSeq H0 model dt P0 0 θ)
          (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ
            (feasibleStateSeq H0 model dt P0 0 θ) θ) θ m) = 0 := by
      ext m
      dsimp only
      simp only [PiLp.zero_apply]
      rw [weightedLagrangianParamPartial_def]
      simp
    rw [hconst, hgrad0]
    exact @hasGradientAt_const ℝ (EuclideanSpace ℝ (Fin M)) _ _ _ _ θ
      (-(ρ / 2) * (fidelity P0 PT) ^ 2)
  · set P := feasibleStateSeq H0 model dt P0 K θ
    set Λ := weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT w ρ P θ
    let realStateSeq : EuclideanSpace ℝ (Fin M) → Fin K → EuclideanSpace ℝ (Fin (N * N)) :=
      fun φ k ↦ unvecCLM N (feasibleStateSeq H0 model dt P0 K φ k)
    have hHermLift : ∀ φ, hermMatrixSeqCLM N K (realStateSeq φ) =
        feasibleStateSeq H0 model dt P0 K φ := by
      intro φ
      funext k
      have hPk_herm : (feasibleStateSeq H0 model dt P0 K φ k).IsHermitian :=
        mmutTrajectory_totalHamiltonian_isHermitian hH0_herm model φ dt hP0 (k.1 + 1)
      change ((hermitianEuclideanEquiv N).symm
        (unvecEuclidean (feasibleStateSeq H0 model dt P0 K φ k)) : Matrix (Fin N) (Fin N) ℂ) =
        feasibleStateSeq H0 model dt P0 K φ k
      rw [← coe_hermitianMatrixMk hPk_herm, ← hermitianEuclideanEquiv_apply,
        (hermitianEuclideanEquiv N).symm_apply_apply]
    have hP_herm : ∀ k : Fin K, (P k).IsHermitian := fun k ↦
      mmutTrajectory_totalHamiltonian_isHermitian hH0_herm model θ dt hP0 (k.1 + 1)
    have hctrlP : ∀ k : Fin K,
        DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k)) :=
      fun k ↦ DifferentiableAt.comp
        (g := fun p : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
          model.control p.1 p.2)
        (f := fun p : EuclideanSpace ℝ (Fin (N * N)) ↦ (p, θ))
        (unvecEuclidean (P k)) (hctrl_joint k)
        ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const θ))
    have hstat := fun δp ↦ hasDerivAt_weightedLagrangian_state_stationary_hermitian H0Jac model dt
      P0 PT w ρ P (hermMatrixSeqCLM N K δp) θ hP0 hP_herm hPT
      (fun k ↦ isHermitian_coe _) hH0_herm hH0_diff hH0_jac_herm hctrlP
    have hjoint := differentiableAt_weightedLagrangian_joint model dt P0 PT K w ρ P Λ θ
      hH0_diff hctrl0 hctrl_joint
    have hPdiff := differentiableAt_feasibleStateSeq_param H0 model dt P0
      K θ hH0_diff0 hH0_diff hctrl0 hctrl_joint
    have hRealPdiff : DifferentiableAt ℝ realStateSeq θ :=
      differentiableAt_pi.mpr fun k ↦
        (unvecCLM N).differentiableAt.comp θ (differentiableAt_pi.mp hPdiff k)
    have hLiftAtTheta : hermMatrixSeqCLM N K (realStateSeq θ) = P := hHermLift θ
    have hjoint_real : DifferentiableAt ℝ
        (Function.uncurry fun (p : Fin K → EuclideanSpace ℝ (Fin (N * N)))
            (φ : EuclideanSpace ℝ (Fin M)) ↦
          weightedLagrangian H0 model dt P0 PT K w ρ (hermMatrixSeqCLM N K p) Λ φ)
        (realStateSeq θ, θ) := by
      have hmap : DifferentiableAt ℝ
          (fun q : (Fin K → EuclideanSpace ℝ (Fin (N * N))) × EuclideanSpace ℝ (Fin M) ↦
            (hermMatrixSeqCLM N K q.1, q.2)) (realStateSeq θ, θ) :=
        ((hermMatrixSeqCLM N K).differentiableAt.comp (realStateSeq θ, θ)
          differentiableAt_fst).prodMk differentiableAt_snd
      have hjoint' : DifferentiableAt ℝ
          (fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
            weightedLagrangian H0 model dt P0 PT K w ρ q.1 Λ q.2)
          (hermMatrixSeqCLM N K (realStateSeq θ), θ) := by
        simpa [hLiftAtTheta] using hjoint
      exact DifferentiableAt.comp
        (g := fun q : (Fin K → Matrix (Fin N) (Fin N) ℂ) × EuclideanSpace ℝ (Fin M) ↦
          weightedLagrangian H0 model dt P0 PT K w ρ q.1 Λ q.2)
        (f := fun q : (Fin K → EuclideanSpace ℝ (Fin (N * N))) × EuclideanSpace ℝ (Fin M) ↦
          (hermMatrixSeqCLM N K q.1, q.2))
        (realStateSeq θ, θ) hjoint' hmap
    have hgradL := hasGradientAt_weightedLagrangian_param hH0_herm model dt P0 PT
      K w ρ P Λ θ hP0 hP_herm hH0_diff hctrl0 hctrl_joint
    have hcomp := hasFDerivAt_diag_comp
      (f := realStateSeq)
      (g := fun (p : Fin K → EuclideanSpace ℝ (Fin (N * N))) (φ : EuclideanSpace ℝ (Fin M)) ↦
        weightedLagrangian H0 model dt P0 PT K w ρ (hermMatrixSeqCLM N K p) Λ φ)
      hRealPdiff hjoint_real
    have hL1_zero :
        fderiv ℝ (fun p ↦ weightedLagrangian H0 model dt P0 PT K w ρ
          (hermMatrixSeqCLM N K p) Λ θ) (realStateSeq θ) = 0 := by
      ext δp
      have hpdiff : DifferentiableAt ℝ
          (fun p ↦ weightedLagrangian H0 model dt P0 PT K w ρ
            (hermMatrixSeqCLM N K p) Λ θ) (realStateSeq θ) :=
        DifferentiableAt.comp
          (g := Function.uncurry fun (p : Fin K → EuclideanSpace ℝ (Fin (N * N)))
              (φ : EuclideanSpace ℝ (Fin M)) ↦
            weightedLagrangian H0 model dt P0 PT K w ρ (hermMatrixSeqCLM N K p) Λ φ)
          (f := fun p : Fin K → EuclideanSpace ℝ (Fin (N * N)) ↦ (p, θ))
          (realStateSeq θ) hjoint_real
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const θ))
      have hline :
          (fun ε : ℝ ↦ weightedLagrangian H0 model dt P0 PT K w ρ
            (hermMatrixSeqCLM N K (realStateSeq θ + ε • δp)) Λ θ) =
          fun ε : ℝ ↦ weightedLagrangian H0 model dt P0 PT K w ρ
            (P + ε • hermMatrixSeqCLM N K δp) Λ θ := by
        funext ε
        rw [map_add, map_smul, hLiftAtTheta]
      exact (hasDerivAt_comp_line (Y := δp) hpdiff).unique (hline ▸ hstat δp)
    have hL2 :
        fderiv ℝ (fun φ ↦ weightedLagrangian H0 model dt P0 PT K w ρ
            (hermMatrixSeqCLM N K (realStateSeq θ)) Λ φ) θ =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))
            (WithLp.toLp 2 (fun m : Fin M ↦
              weightedLagrangianParamPartial H0 model dt P0 w P Λ θ m)) := by
      simpa [hLiftAtTheta] using (hasGradientAt_iff_hasFDerivAt.mp hgradL).fderiv
    have heq_obj : Jw =
        fun φ ↦ weightedLagrangian H0 model dt P0 PT K w ρ
          (hermMatrixSeqCLM N K (realStateSeq φ)) Λ φ := by
      funext φ
      rw [hHermLift φ]
      have h0 := weightedLagrangian_eq_lagrangian_add H0 model dt P0 PT K w ρ
        (feasibleStateSeq H0 model dt P0 K φ) Λ φ
      have h1 := lagrangian_eq_discreteObjective_of_feasible H0 model dt P0 PT K hK ρ Λ φ
      rw [h1, discreteObjective_def] at h0
      rw [h0]
      have hsum :
          (∑ k ∈ Finset.range K,
              ‖externalPotential model
                (stateSeq P0 (feasibleStateSeq H0 model dt P0 K φ) k) φ‖ ^ 2) =
            ∑ k ∈ Finset.range K,
              ‖externalPotential model
                (mmutTrajectory (totalHamiltonian H0 model φ) dt P0 k) φ‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [stateSeq_feasibleStateSeq H0 model dt P0 K φ k (le_of_lt (Finset.mem_range.mp hk))]
      rw [hsum]
      ring
    rw [heq_obj, hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    change (fderiv ℝ (fun p ↦ weightedLagrangian H0 model dt P0 PT K w ρ
          (hermMatrixSeqCLM N K p) Λ θ) (realStateSeq θ)).comp
        (fderiv ℝ realStateSeq θ) +
      fderiv ℝ (fun φ ↦ weightedLagrangian H0 model dt P0 PT K w ρ
        (hermMatrixSeqCLM N K (realStateSeq θ)) Λ φ) θ = _
    rw [hL1_zero, ContinuousLinearMap.zero_comp, zero_add, hL2]

/-- Main theorem of Section 3.4: along a feasible MMUT trajectory
`P = feasibleStateSeq H0 model dt P0 K θ` and adjoint state trajectory
`Λ = repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ`, the gradient of the discrete optimal
control objective `discreteObjective H0 model dt P0 PT K ρ` at `θ` equals
`lagrangianParamGrad H0 model dt P0 P Λ θ`. -/
theorem hasGradientAt_discreteObjective_eq_lagrangianParamGrad
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hPT : PT.IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff0 : DifferentiableAt ℝ H0 P0)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ, Y.IsHermitian →
      fderiv ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k) Y =
        leftContract (H0Jac (feasibleStateSeq H0 model dt P0 K θ k)) Y)
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2)
      (unvecEuclidean (feasibleStateSeq H0 model dt P0 K θ k), θ)) :
    let P := feasibleStateSeq H0 model dt P0 K θ
    let Λ := repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ
    HasGradientAt (discreteObjective H0 model dt P0 PT K ρ)
      (lagrangianParamGrad H0 model dt P0 P Λ θ) θ := by
  have hg := hasGradientAt_weightedDiscreteObjective_eq H0Jac model dt P0 PT K 1 ρ θ
    hP0 hPT hH0_herm hH0_diff0 hH0_diff hH0_jac_herm hctrl0 hctrl_joint
  dsimp only at hg ⊢
  rw [lagrangianParamGrad_def]
  have hLw : weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT 1 ρ
        (feasibleStateSeq H0 model dt P0 K θ) θ =
      repairedAdjointSeq H0 H0Jac model dt P0 PT ρ
        (feasibleStateSeq H0 model dt P0 K θ) θ :=
    weightedRepairedAdjointSeq_one H0 H0Jac model dt P0 PT ρ
      (feasibleStateSeq H0 model dt P0 K θ) θ
  have hL :
      WithLp.toLp 2 (fun m : Fin M ↦ weightedLagrangianParamPartial H0 model dt P0 1
        (feasibleStateSeq H0 model dt P0 K θ)
        (weightedRepairedAdjointSeq H0 H0Jac model dt P0 PT 1 ρ
          (feasibleStateSeq H0 model dt P0 K θ) θ) θ m) =
      WithLp.toLp 2 (fun m : Fin M ↦ lagrangianParamPartial H0 model dt P0
        (feasibleStateSeq H0 model dt P0 K θ)
        (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ
          (feasibleStateSeq H0 model dt P0 K θ) θ) θ m) := by
    rw [hLw]
    rfl
  rw [← hL]
  convert hg using 1
  funext φ
  rw [discreteObjective_def]

/-- Constant field-free Hamiltonian specialization of
`hasGradientAt_discreteObjective_eq_lagrangianParamGrad` using `paperAdjointSeq`. -/
theorem hasGradientAt_discreteObjective_paperAdjoint_of_const_H0
    (H0_const : Matrix (Fin N) (Fin N) ℂ) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hPT : PT.IsHermitian) (hH0 : H0_const.IsHermitian)
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2)
      (unvecEuclidean (feasibleStateSeq (fun _ ↦ H0_const) model dt P0 K θ k), θ)) :
    let P := feasibleStateSeq (fun _ ↦ H0_const) model dt P0 K θ
    let Λ := paperAdjointSeq (fun _ ↦ H0_const) model dt P0 PT ρ P θ
    HasGradientAt (discreteObjective (fun _ ↦ H0_const) model dt P0 PT K ρ)
      (lagrangianParamGrad (fun _ ↦ H0_const) model dt P0 P Λ θ) θ := by
  dsimp only
  rw [paperAdjointSeq_def]
  exact hasGradientAt_discreteObjective_eq_lagrangianParamGrad
    (H0 := fun _ ↦ H0_const) 0 model dt P0 PT K ρ θ hP0 hPT
    (fun _ _ ↦ hH0) (differentiableAt_const H0_const) (fun _ ↦ differentiableAt_const H0_const)
    (fun _ Y _ ↦ by simp [fderiv_const_apply, leftContract_zero_left])
    hctrl0 hctrl_joint

/-- Main theorem of Section 4.2: along a feasible MMUT trajectory `P = feasibleStateSeq ...` and
mean-rescaled adjoint trajectory `Λ = rescaledRepairedAdjointSeq ...` (with `1 ≤ N` and `1 ≤ K`),
the gradient of `rescaledDiscreteObjective` at `θ` equals
`rescaledLagrangianParamGrad H0 model dt P0 P Λ θ`. -/
theorem hasGradientAt_rescaledDiscreteObjective_eq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (K : ℕ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hP0 : P0.IsHermitian) (hPT : PT.IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff0 : DifferentiableAt ℝ H0 P0)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ, Y.IsHermitian →
      fderiv ℝ H0 (feasibleStateSeq H0 model dt P0 K θ k) Y =
        leftContract (H0Jac (feasibleStateSeq H0 model dt P0 K θ k)) Y)
    (hctrl0 : DifferentiableAt ℝ (fun φ ↦ model.control (unvecEuclidean P0) φ) θ)
    (hctrl_joint : ∀ k : Fin K, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (N * N)) × EuclideanSpace ℝ (Fin M) ↦
        model.control q.1 q.2)
      (unvecEuclidean (feasibleStateSeq H0 model dt P0 K θ k), θ)) :
    let P := feasibleStateSeq H0 model dt P0 K θ
    let Λ := rescaledRepairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ
    HasGradientAt (rescaledDiscreteObjective H0 model dt P0 PT K ρ)
      (rescaledLagrangianParamGrad H0 model dt P0 P Λ θ) θ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hK)
  have hg := hasGradientAt_weightedDiscreteObjective_eq H0Jac model dt P0 PT K
    (1 / ((N * N : ℝ) * K)) ρ θ hP0 hPT hH0_herm hH0_diff0 hH0_diff hH0_jac_herm
    hctrl0 hctrl_joint
  dsimp only at hg ⊢
  rw [rescaledLagrangianParamGrad_def, rescaledRepairedAdjointSeq_def]
  convert hg using 1
  funext φ
  rw [rescaledDiscreteObjective_def]
  field_simp [hN0, hK0]

end FeasibleTrajectoryGradient

section MolecularBenchmarkGradients

private theorem contDiff_twoLevelModel_control :
    ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
        twoLevelModel.control q.1 q.2) := by
  simp_rw [twoLevelModel_def]
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact ((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp contDiff_snd).mul
      ((EuclideanSpace.proj (1 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp contDiff_fst)

/-- Joint non-vacuity and gradient witness on the two-level benchmark (`N = 2, M = 1`). -/
theorem hasGradientAt_twoLevel_discreteObjective
    (dt : ℝ) (K : ℕ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    let P := feasibleStateSeq (fun _ ↦ twoLevelH0) twoLevelModel dt twoLevelP0 K θ
    let Λ := paperAdjointSeq (fun _ ↦ twoLevelH0) twoLevelModel dt twoLevelP0 twoLevelPT ρ P θ
    HasGradientAt
      (discreteObjective (fun _ ↦ twoLevelH0) twoLevelModel dt twoLevelP0 twoLevelPT K ρ)
      (lagrangianParamGrad (fun _ ↦ twoLevelH0) twoLevelModel dt twoLevelP0 P Λ θ) θ := by
  have hc := contDiff_twoLevelModel_control.differentiable (by simp)
  exact hasGradientAt_discreteObjective_paperAdjoint_of_const_H0 twoLevelH0 twoLevelModel dt
    twoLevelP0 twoLevelPT K ρ θ isHermitian_twoLevelP0 isHermitian_twoLevelPT
    isHermitian_twoLevelH0
    (DifferentiableAt.comp
      (g := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
        twoLevelModel.control q.1 q.2)
      (f := fun φ : EuclideanSpace ℝ (Fin 1) ↦ (unvecEuclidean twoLevelP0, φ))
      θ (hc (unvecEuclidean twoLevelP0, θ))
      ((differentiableAt_const (unvecEuclidean twoLevelP0)).prodMk
        (differentiableAt_id (𝕜 := ℝ))))
    fun k ↦ hc _

/-- Joint non-vacuity and gradient witness for STO-3G $\mathrm{H}_2$ (`K = 700`) and
$\mathrm{HeH}^+$ (`K = 1000`) with a constant field-free Hamiltonian `H0_const` and the
`45`-parameter softplus-identity neural network control. -/
theorem hasGradientAt_h2HeH_discreteObjective
    (H0_const : Matrix (Fin 2) (Fin 2) ℂ) (hH0 : H0_const.IsHermitian)
    (Mz : HermitianMatrix 2) (K : ℕ) (θ : EuclideanSpace ℝ (Fin 45)) :
    let P := feasibleStateSeq (fun _ ↦ H0_const) (h2HeHDipoleModel Mz) h2HeHDt h2InitialState K θ
    let Λ := paperAdjointSeq (fun _ ↦ H0_const) (h2HeHDipoleModel Mz) h2HeHDt h2InitialState
      h2TargetState h2HeHRho P θ
    HasGradientAt
      (discreteObjective (fun _ ↦ H0_const) (h2HeHDipoleModel Mz) h2HeHDt h2InitialState
        h2TargetState K h2HeHRho)
      (lagrangianParamGrad (fun _ ↦ H0_const) (h2HeHDipoleModel Mz) h2HeHDt h2InitialState
        P Λ θ) θ := by
  have hc := (contDiff_h2HeHDipoleModel_control Mz).differentiable (by simp)
  exact hasGradientAt_discreteObjective_paperAdjoint_of_const_H0 H0_const (h2HeHDipoleModel Mz)
    h2HeHDt h2InitialState h2TargetState K h2HeHRho θ isHermitian_h2InitialState
    isHermitian_h2TargetState hH0
    (DifferentiableAt.comp
      (g := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 45) ↦
        (h2HeHDipoleModel Mz).control q.1 q.2)
      (f := fun φ : EuclideanSpace ℝ (Fin 45) ↦ (unvecEuclidean h2InitialState, φ))
      θ (hc (unvecEuclidean h2InitialState, θ))
      ((differentiableAt_const (unvecEuclidean h2InitialState)).prodMk
        (differentiableAt_id (𝕜 := ℝ))))
    fun k ↦ hc _

/-- Joint non-vacuity and gradient witness for STO-3G $\mathrm{H}_2$ (`K = 700`) and
$\mathrm{HeH}^+$ (`K = 1000`) with a general density-dependent field-free Hamiltonian `H0` and
Jacobian `H0Jac`. -/
theorem hasGradientAt_h2HeH_discreteObjective_densityDependent
    {H0 : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (H0Jac : Matrix (Fin 2) (Fin 2) ℂ → Tensor4 (Fin 2))
    (Mz : HermitianMatrix 2) (K : ℕ) (θ : EuclideanSpace ℝ (Fin 45))
    (hH0_herm : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff0 : DifferentiableAt ℝ H0 h2InitialState)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0
      (feasibleStateSeq H0 (h2HeHDipoleModel Mz) h2HeHDt h2InitialState K θ k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.IsHermitian →
      fderiv ℝ H0 (feasibleStateSeq H0 (h2HeHDipoleModel Mz) h2HeHDt h2InitialState K θ k) Y =
        leftContract (H0Jac (feasibleStateSeq H0 (h2HeHDipoleModel Mz) h2HeHDt
          h2InitialState K θ k)) Y) :
    let model := h2HeHDipoleModel Mz
    let P := feasibleStateSeq H0 model h2HeHDt h2InitialState K θ
    let Λ := repairedAdjointSeq H0 H0Jac model h2HeHDt h2InitialState h2TargetState h2HeHRho P θ
    HasGradientAt (discreteObjective H0 model h2HeHDt h2InitialState h2TargetState K h2HeHRho)
      (lagrangianParamGrad H0 model h2HeHDt h2InitialState P Λ θ) θ := by
  have hc := (contDiff_h2HeHDipoleModel_control Mz).differentiable (by simp)
  exact hasGradientAt_discreteObjective_eq_lagrangianParamGrad H0Jac (h2HeHDipoleModel Mz)
    h2HeHDt h2InitialState h2TargetState K h2HeHRho θ isHermitian_h2InitialState
    isHermitian_h2TargetState hH0_herm hH0_diff0 hH0_diff hH0_jac_herm
    (DifferentiableAt.comp
      (g := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 45) ↦
        (h2HeHDipoleModel Mz).control q.1 q.2)
      (f := fun φ : EuclideanSpace ℝ (Fin 45) ↦ (unvecEuclidean h2InitialState, φ))
      θ (hc (unvecEuclidean h2InitialState, θ))
      ((differentiableAt_const (unvecEuclidean h2InitialState)).prodMk
        (differentiableAt_id (𝕜 := ℝ))))
    fun k ↦ hc _

/-- Joint non-vacuity and mean-rescaled gradient witness for STO-3G $\mathrm{LiH}$ (`K = 1400`,
`ρ = 10^3`) with a constant field-free Hamiltonian `H0_const` and the `203`-parameter
softplus-`10 tanh` neural network control. -/
theorem hasGradientAt_lih_rescaledDiscreteObjective
    (H0_const : Matrix (Fin 6) (Fin 6) ℂ) (hH0 : H0_const.IsHermitian)
    (Mx My Mz : HermitianMatrix 6) (θ : EuclideanSpace ℝ (Fin 203)) :
    let model := lihDipoleModel Mx My Mz
    let P := feasibleStateSeq (fun _ ↦ H0_const) model lihDt lihInitialState lihNumSteps θ
    let Λ := rescaledRepairedAdjointSeq (fun _ ↦ H0_const) 0 model lihDt lihInitialState
      lihTargetState lihRho P θ
    HasGradientAt
      (rescaledDiscreteObjective (fun _ ↦ H0_const) model lihDt lihInitialState lihTargetState
        lihNumSteps lihRho)
      (rescaledLagrangianParamGrad (fun _ ↦ H0_const) model lihDt lihInitialState P Λ θ) θ := by
  have hc := (contDiff_lihDipoleModel_control Mx My Mz).differentiable (by simp)
  exact hasGradientAt_rescaledDiscreteObjective_eq 0 (lihDipoleModel Mx My Mz) lihDt
    lihInitialState lihTargetState lihNumSteps lihRho θ
    (by norm_num) (by rw [lihNumSteps_def]; decide)
    isHermitian_lihInitialState isHermitian_lihTargetState (fun _ _ ↦ hH0)
    (differentiableAt_const H0_const) (fun _ ↦ differentiableAt_const H0_const)
    (fun _ Y _ ↦ by simp [fderiv_const_apply, leftContract_zero_left])
    (DifferentiableAt.comp
      (g := fun q : EuclideanSpace ℝ (Fin 36) × EuclideanSpace ℝ (Fin 203) ↦
        (lihDipoleModel Mx My Mz).control q.1 q.2)
      (f := fun φ : EuclideanSpace ℝ (Fin 203) ↦ (unvecEuclidean lihInitialState, φ))
      θ (hc (unvecEuclidean lihInitialState, θ))
      ((differentiableAt_const (unvecEuclidean lihInitialState)).prodMk
        (differentiableAt_id (𝕜 := ℝ))))
    fun k ↦ hc _

/-- Joint non-vacuity and mean-rescaled gradient witness for STO-3G $\mathrm{LiH}$ (`K = 1400`,
`ρ = 10^3`) with a general density-dependent field-free Hamiltonian `H0` and Jacobian `H0Jac`. -/
theorem hasGradientAt_lih_rescaledDiscreteObjective_densityDependent
    {H0 : Matrix (Fin 6) (Fin 6) ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (H0Jac : Matrix (Fin 6) (Fin 6) ℂ → Tensor4 (Fin 6))
    (Mx My Mz : HermitianMatrix 6) (θ : EuclideanSpace ℝ (Fin 203))
    (hH0_herm : ∀ Q : Matrix (Fin 6) (Fin 6) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff0 : DifferentiableAt ℝ H0 lihInitialState)
    (hH0_diff : ∀ k : Fin lihNumSteps, DifferentiableAt ℝ H0
      (feasibleStateSeq H0 (lihDipoleModel Mx My Mz) lihDt lihInitialState lihNumSteps θ k))
    (hH0_jac_herm : ∀ k : Fin lihNumSteps, ∀ Y : Matrix (Fin 6) (Fin 6) ℂ, Y.IsHermitian →
      fderiv ℝ H0
          (feasibleStateSeq H0 (lihDipoleModel Mx My Mz) lihDt lihInitialState lihNumSteps θ k) Y =
        leftContract (H0Jac (feasibleStateSeq H0 (lihDipoleModel Mx My Mz) lihDt
          lihInitialState lihNumSteps θ k)) Y) :
    let model := lihDipoleModel Mx My Mz
    let P := feasibleStateSeq H0 model lihDt lihInitialState lihNumSteps θ
    let Λ := rescaledRepairedAdjointSeq H0 H0Jac model lihDt lihInitialState lihTargetState
      lihRho P θ
    HasGradientAt
      (rescaledDiscreteObjective H0 model lihDt lihInitialState lihTargetState lihNumSteps lihRho)
      (rescaledLagrangianParamGrad H0 model lihDt lihInitialState P Λ θ) θ := by
  have hc := (contDiff_lihDipoleModel_control Mx My Mz).differentiable (by simp)
  exact hasGradientAt_rescaledDiscreteObjective_eq H0Jac (lihDipoleModel Mx My Mz) lihDt
    lihInitialState lihTargetState lihNumSteps lihRho θ
    (by norm_num) (by rw [lihNumSteps_def]; decide)
    isHermitian_lihInitialState isHermitian_lihTargetState hH0_herm hH0_diff0 hH0_diff
    hH0_jac_herm
    (DifferentiableAt.comp
      (g := fun q : EuclideanSpace ℝ (Fin 36) × EuclideanSpace ℝ (Fin 203) ↦
        (lihDipoleModel Mx My Mz).control q.1 q.2)
      (f := fun φ : EuclideanSpace ℝ (Fin 203) ↦ (unvecEuclidean lihInitialState, φ))
      θ (hc (unvecEuclidean lihInitialState, θ))
      ((differentiableAt_const (unvecEuclidean lihInitialState)).prodMk
        (differentiableAt_id (𝕜 := ℝ))))
    fun k ↦ hc _

/-- Joint non-vacuity and gradient witness for the density-dependent Hartree-Fock Hamiltonian
`errataHartreeFockH0` with exact Jacobian `errataHartreeFockH0Jac`. -/
theorem hasGradientAt_errataHartreeFock_discreteObjective
    (dt : ℝ) (K : ℕ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    let P := feasibleStateSeq errataHartreeFockH0 twoLevelModel dt errataHartreeFockP0 K θ
    let Λ := repairedAdjointSeq errataHartreeFockH0 errataHartreeFockH0Jac twoLevelModel dt
      errataHartreeFockP0 twoLevelPT ρ P θ
    HasGradientAt
      (discreteObjective errataHartreeFockH0 twoLevelModel dt errataHartreeFockP0 twoLevelPT K ρ)
      (lagrangianParamGrad errataHartreeFockH0 twoLevelModel dt errataHartreeFockP0 P Λ θ) θ := by
  have hc := contDiff_twoLevelModel_control.differentiable (by simp)
  exact hasGradientAt_discreteObjective_eq_lagrangianParamGrad errataHartreeFockH0Jac
    twoLevelModel dt errataHartreeFockP0 twoLevelPT K ρ θ
    isHermitian_errataHartreeFockP0 isHermitian_twoLevelPT
    (fun Q _ ↦ isHermitian_errataHartreeFockH0 Q)
    (differentiableAt_errataHartreeFockH0 errataHartreeFockP0)
    (fun k ↦ differentiableAt_errataHartreeFockH0 _)
    (fun k Y hY ↦ fderiv_errataHartreeFockH0_hermitian _ Y hY)
    (DifferentiableAt.comp
      (g := fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) ↦
        twoLevelModel.control q.1 q.2)
      (f := fun φ : EuclideanSpace ℝ (Fin 1) ↦ (unvecEuclidean errataHartreeFockP0, φ))
      θ (hc (unvecEuclidean errataHartreeFockP0, θ))
      ((differentiableAt_const (unvecEuclidean errataHartreeFockP0)).prodMk
        (differentiableAt_id (𝕜 := ℝ))))
    fun k ↦ hc _

end MolecularBenchmarkGradients

end Papers.arxiv_2412_03672
