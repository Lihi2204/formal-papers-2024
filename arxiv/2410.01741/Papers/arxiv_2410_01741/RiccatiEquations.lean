module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwei Wu, Xun Li, Qingxin Meng,
   "Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference Games with Random
   Coefficients: Open-Loop Nash Equilibrium", arXiv:2410.01741,
   https://arxiv.org/abs/2410.01741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_01741/README.md.
-/

public import Papers.arxiv_2410_01741.HamiltonianSystem

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Stochastic Riccati Difference Equations and Feedback Nash Equilibria

This module formalizes the stochastic difference Riccati equations, inhomogeneous offset backward
stochastic difference equation, closed-loop feedback control synthesis, and unified Hamiltonian
decoupling theorem in Section 4.2 (lines 857–1003) of Yiwei Wu, Xun Li, and Qingxin Meng,
*Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference Games with Random Coefficients:
Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`):

- **Bounded-invertible Riccati equations (`eq:4.34`) and offset BSΔE (`eq:4.35`)**:
  `stronglyMeasurable_matrix_inv`, `HasBoundedInvUpsilon`, `IsRiccatiSolution`,
  `IsRiccatiOffsetSolution`, together with backward-recursive existence and almost-sure uniqueness
  of the offset BSΔE (`riccatiOffsetProcess`, `riccatiOffsetProcess_isRiccatiOffsetSolution`,
  `isRiccatiOffsetSolution_unique_ae`) whenever `T` solves the Riccati equation.
- **State-feedback synthesis (`eq:4.32`, `eq:4.36`, `eq:4.37`)**:
  `riccatiFeedbackGain`, `riccatiFeedbackOffset`, `riccatiFeedbackState`, `riccatiFeedbackControl`,
  `riccatiFeedbackU`, `riccatiFeedbackV`, `L^\infty` / `L^2` adaptedness, and identification of the
  closed-loop trajectory with `stateProcess` (`riccatiFeedbackState_eq_stateProcess`).
- **Hamiltonian decoupling, sufficiency, and uniqueness (`thm:4.4`, `eq:4.40`–`eq:4.42`)**:
  `riccatiAdjoint`, `riccatiFeedback_isUnifiedHamiltonianSolution`,
  `riccatiFeedback_isOpenLoopNashEquilibrium`, and `riccatiFeedback_unique_unifiedHamiltonian`.

## Main declarations

- `Papers.arxiv_2410_01741.stronglyMeasurable_matrix_inv`,
  `Papers.arxiv_2410_01741.stronglyMeasurable_Upsilon_inv`,
  `Papers.arxiv_2410_01741.HasBoundedInvUpsilon`,
  `Papers.arxiv_2410_01741.IsRiccatiSolution`,
  `Papers.arxiv_2410_01741.IsRiccatiOffsetSolution`
- `Papers.arxiv_2410_01741.riccatiOffsetProcess`,
  `Papers.arxiv_2410_01741.riccatiOffsetProcess_isRiccatiOffsetSolution`,
  `Papers.arxiv_2410_01741.isRiccatiOffsetSolution_unique_ae`
- `Papers.arxiv_2410_01741.riccatiFeedbackGain`,
  `Papers.arxiv_2410_01741.riccatiFeedbackOffset`,
  `Papers.arxiv_2410_01741.riccatiFeedbackState`,
  `Papers.arxiv_2410_01741.riccatiFeedbackControl`,
  `Papers.arxiv_2410_01741.riccatiFeedbackU`,
  `Papers.arxiv_2410_01741.riccatiFeedbackV`,
  `Papers.arxiv_2410_01741.riccatiFeedbackState_admissible`,
  `Papers.arxiv_2410_01741.riccatiFeedbackControl_admissible`,
  `Papers.arxiv_2410_01741.riccatiFeedbackU_admissible`,
  `Papers.arxiv_2410_01741.riccatiFeedbackV_admissible`,
  `Papers.arxiv_2410_01741.riccatiFeedbackState_eq_stateProcess`
- `Papers.arxiv_2410_01741.riccatiAdjoint`,
  `Papers.arxiv_2410_01741.riccatiFeedback_isUnifiedHamiltonianSolution`,
  `Papers.arxiv_2410_01741.riccatiFeedback_isOpenLoopNashEquilibrium`,
  `Papers.arxiv_2410_01741.riccatiFeedback_unique_unifiedHamiltonian`,
  `Papers.arxiv_2410_01741.riccatiFeedback_unique_openLoopNashEquilibrium`

## Source correspondence

- `Manuscript-Modified-Version20250620.tex`:
  - `\label{eq:4.32}`, `\label{eq:4.38}`: `riccatiFeedbackGain`,
    `riccatiFeedbackOffset`, `riccatiFeedbackControl`, `riccatiFeedbackU`, `riccatiFeedbackV`.
  - `\label{eq:4.33}`, `\label{eq:4.34}`: `HasBoundedInvUpsilon`, `IsRiccatiSolution`.
  - `\label{eq:4.35}`: `IsRiccatiOffsetSolution`, `riccatiOffsetProcess`,
    `riccatiOffsetProcess_isRiccatiOffsetSolution`, `isRiccatiOffsetSolution_unique_ae`.
  - `\label{eq:4.37}`, `\label{eq:4.39}`: `riccatiFeedbackState`,
    `riccatiFeedbackState_admissible`, `riccatiFeedbackState_eq_stateProcess`.
  - `\label{eq:4.40}`, `\label{eq:4.42}`: `riccatiAdjoint`,
    `riccatiFeedback_isUnifiedHamiltonianSolution`.
  - `\label{thm:4.4}`: `riccatiFeedback_isOpenLoopNashEquilibrium`,
    `riccatiFeedback_unique_unifiedHamiltonian`,
    `riccatiFeedback_unique_openLoopNashEquilibrium`.

## Formalization Notes

In `\label{thm:4.4}`, the statement omits almost-sure invertibility and essential boundedness of
$\Upsilon(T_{k+1})^{-1} \in L^\infty_{\mathbb{F}}(\mathcal{T}; \mathbb{R}^{(m+l) \times (m+l)})$
(which is needed for the feedback law `\label{eq:4.36}` to define an $L^2$-admissible control pair;
see `Papers/arxiv_2410_01741/README.md`, `## Formalization Notes`), and prints the state dimension
as $\mathbb{R}^{2n}$ rather than $\mathbb{R}^n$ on line 950 and $\Lambda^6_k x_k$ rather than
$\Lambda^6_k \boldsymbol{I}_n x_k$ in `\label{eq:4.42}`. `IsRiccatiSolution` bundles
`HasBoundedInvUpsilon` explicitly.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

/-! ### Section 1: Matrix-inverse measurability and Riccati solution predicates -/

section RiccatiPredicates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Pointwise nonsingular matrix inversion preserves strong measurability on finite square real
matrices. -/
theorem stronglyMeasurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι ι ℝ} (hA : StronglyMeasurable[m0] A) :
    StronglyMeasurable[m0] (fun ω ↦ (A ω)⁻¹) := by
  have hdet : StronglyMeasurable[m0] (fun ω ↦ (A ω).det) :=
    continuous_id.matrix_det.comp_stronglyMeasurable hA
  have hadj : StronglyMeasurable[m0] (fun ω ↦ (A ω).adjugate) :=
    continuous_id.matrix_adjugate.comp_stronglyMeasurable hA
  have hinv_det : StronglyMeasurable[m0] (fun ω ↦ ((A ω).det)⁻¹) := hdet.inv₀
  rw [stronglyMeasurable_matrix_iff]
  intro i j
  have hadj_ij := (stronglyMeasurable_matrix_iff.mp hadj) i j
  have heq : (fun ω ↦ (A ω)⁻¹ i j) = fun ω ↦ ((A ω).det)⁻¹ * (A ω).adjugate i j := by
    ext ω
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hinv_det.mul hadj_ij

private theorem stronglyMeasurable_transpose {ι κ : Type*} [Finite ι] [Finite κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} (hA : StronglyMeasurable[m0] A) :
    StronglyMeasurable[m0] (fun ω ↦ (A ω)ᵀ) :=
  stronglyMeasurable_matrix_iff.mpr fun j i ↦ (stronglyMeasurable_matrix_iff.mp hA) i j

private theorem stronglyMeasurable_matrixMul {ι κ ρ : Type*} [Finite ι] [Fintype κ] [Finite ρ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ ρ ℝ}
    (hA : StronglyMeasurable[m0] A) (hB : StronglyMeasurable[m0] B) :
    StronglyMeasurable[m0] (fun ω ↦ A ω * B ω) := by
  rw [stronglyMeasurable_matrix_iff]
  intro i r
  have heq : (fun ω ↦ (A ω * B ω) i r) = fun ω ↦ ∑ j : κ, A ω i j * B ω j r := by
    ext ω; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((stronglyMeasurable_matrix_iff.mp hA) i j).mul ((stronglyMeasurable_matrix_iff.mp hB) j r)

private theorem stronglyMeasurable_mulVec {ι κ : Type*} [Finite ι] [Fintype κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} {z : Ω → κ → ℝ}
    (hA : StronglyMeasurable[m0] A) (hz : StronglyMeasurable[m0] z) :
    StronglyMeasurable[m0] (fun ω ↦ A ω *ᵥ z ω) := by
  rw [stronglyMeasurable_pi_iff]
  intro i
  have heq : (fun ω ↦ (A ω *ᵥ z ω) i) = fun ω ↦ ∑ j : κ, A ω i j * z ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((stronglyMeasurable_matrix_iff.mp hA) i j).mul ((stronglyMeasurable_pi_iff.mp hz) j)

/-- Almost-sure invertibility and essential boundedness of the inverse of the Riccati control
operator $\Upsilon(T_{k+1})$ at every step `k : Fin N`. -/
def HasBoundedInvUpsilon (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) : Prop :=
  ∀ k : Fin N,
    (∀ᵐ ω ∂μ, IsUnit (riccatiUpsilon G μ T k ω).det) ∧
    MemLp (fun ω ↦ (riccatiUpsilon G μ T k ω)⁻¹) ∞ μ

/-- Definitional unfolding of `HasBoundedInvUpsilon`. -/
theorem hasBoundedInvUpsilon_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) :
    HasBoundedInvUpsilon G μ T ↔
      ∀ k : Fin N,
        (∀ᵐ ω ∂μ, IsUnit (riccatiUpsilon G μ T k ω).det) ∧
        MemLp (fun ω ↦ (riccatiUpsilon G μ T k ω)⁻¹) ∞ μ :=
  Iff.rfl

@[simp]
theorem hasBoundedInvUpsilon_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ} :
    HasBoundedInvUpsilon G μ T ↔
      ∀ k : Fin N,
        (∀ᵐ ω ∂μ, IsUnit (riccatiUpsilon G μ T k ω).det) ∧
        MemLp (fun ω ↦ (riccatiUpsilon G μ T k ω)⁻¹) ∞ μ :=
  Iff.rfl

/-- Almost-sure invertibility of `(riccatiUpsilon G μ T k ω).det` from `HasBoundedInvUpsilon`. -/
theorem HasBoundedInvUpsilon.ae_isUnit_det {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (h : HasBoundedInvUpsilon G μ T) (k : Fin N) :
    ∀ᵐ ω ∂μ, IsUnit (riccatiUpsilon G μ T k ω).det :=
  (hasBoundedInvUpsilon_iff.mp h k).1

/-- Essential boundedness of `(riccatiUpsilon G μ T k ·)⁻¹` from `HasBoundedInvUpsilon`. -/
theorem HasBoundedInvUpsilon.memLp_top_inv {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (h : HasBoundedInvUpsilon G μ T) (k : Fin N) :
    MemLp (fun ω ↦ (riccatiUpsilon G μ T k ω)⁻¹) ∞ μ :=
  (hasBoundedInvUpsilon_iff.mp h k).2

/-- Automatic `ℱ_{k-1}`-strong measurability of `(riccatiUpsilon G μ T k ·)⁻¹` under admissible
state and cost coefficients. -/
theorem stronglyMeasurable_Upsilon_inv {G : LinearQuadraticGame Ω mΩ N n m l}
    {μ : Measure Ω} (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) :
    StronglyMeasurable[G.filtration k.castSucc] (fun ω ↦ (riccatiUpsilon G μ T k ω)⁻¹) :=
  stronglyMeasurable_matrix_inv (stronglyMeasurable_riccatiUpsilon h21 h22 T k)

/-- Solution predicate for the non-symmetric stochastic difference Riccati equation with boundedly
invertible control operator $\Upsilon(T_{k+1})$. -/
def IsRiccatiSolution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) : Prop :=
  IsBoundedStateMatrix G.filtration μ T ∧
  HasBoundedInvUpsilon G μ T ∧
  T (Fin.last N) =ᵐ[μ] termWeightMat G ∧
  ∀ k : Fin N, T k.castSucc =ᵐ[μ] fun ω ↦
    riccatiDelta G μ T k ω -
      (riccatiScriptL G μ T k ω)ᵀ * (riccatiUpsilon G μ T k ω)⁻¹ * riccatiGamma G μ T k ω

/-- Definitional unfolding of `IsRiccatiSolution`. -/
theorem isRiccatiSolution_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) :
    IsRiccatiSolution G μ T ↔
      IsBoundedStateMatrix G.filtration μ T ∧
      HasBoundedInvUpsilon G μ T ∧
      T (Fin.last N) =ᵐ[μ] termWeightMat G ∧
      ∀ k : Fin N, T k.castSucc =ᵐ[μ] fun ω ↦
        riccatiDelta G μ T k ω -
          (riccatiScriptL G μ T k ω)ᵀ * (riccatiUpsilon G μ T k ω)⁻¹ *
            riccatiGamma G μ T k ω :=
  Iff.rfl

@[simp]
theorem isRiccatiSolution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ} :
    IsRiccatiSolution G μ T ↔
      IsBoundedStateMatrix G.filtration μ T ∧
      HasBoundedInvUpsilon G μ T ∧
      T (Fin.last N) =ᵐ[μ] termWeightMat G ∧
      ∀ k : Fin N, T k.castSucc =ᵐ[μ] fun ω ↦
        riccatiDelta G μ T k ω -
          (riccatiScriptL G μ T k ω)ᵀ * (riccatiUpsilon G μ T k ω)⁻¹ *
            riccatiGamma G μ T k ω :=
  Iff.rfl

/-- Solution predicate for the inhomogeneous Riccati offset backward stochastic difference
equation associated with `T`. -/
def IsRiccatiOffsetSolution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) : Prop :=
  IsAdmissibleState G.filtration μ φ ∧
  φ (Fin.last N) =ᵐ[μ] termWeightVec G ∧
  ∀ k : Fin N, φ k.castSucc =ᵐ[μ] fun ω ↦
    riccatiTheta G μ T φ k ω -
      (riccatiScriptL G μ T k ω)ᵀ *ᵥ ((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ riccatiPhi G μ T φ k ω)

/-- Definitional unfolding of `IsRiccatiOffsetSolution`. -/
theorem isRiccatiOffsetSolution_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) :
    IsRiccatiOffsetSolution G μ T φ ↔
      IsAdmissibleState G.filtration μ φ ∧
      φ (Fin.last N) =ᵐ[μ] termWeightVec G ∧
      ∀ k : Fin N, φ k.castSucc =ᵐ[μ] fun ω ↦
        riccatiTheta G μ T φ k ω -
          (riccatiScriptL G μ T k ω)ᵀ *ᵥ
            ((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ riccatiPhi G μ T φ k ω) :=
  Iff.rfl

@[simp]
theorem isRiccatiOffsetSolution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)} :
    IsRiccatiOffsetSolution G μ T φ ↔
      IsAdmissibleState G.filtration μ φ ∧
      φ (Fin.last N) =ᵐ[μ] termWeightVec G ∧
      ∀ k : Fin N, φ k.castSucc =ᵐ[μ] fun ω ↦
        riccatiTheta G μ T φ k ω -
          (riccatiScriptL G μ T k ω)ᵀ *ᵥ
            ((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ riccatiPhi G μ T φ k ω) :=
  Iff.rfl

/-! #### Existence and almost-sure uniqueness of the Riccati offset BSΔE -/

/-- Backward-recursive solution to the inhomogeneous Riccati offset backward stochastic difference
equation associated with `T`. -/
noncomputable def riccatiOffsetProcess (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) :
    Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ) :=
  Fin.reverseInduction
    (termWeightVec G)
    (fun k next ω ↦
      let mk := G.filtration k.castSucc
      let θk := vecLambda1 G k ω +
        (tildeA G k ω)ᵀ *ᵥ
          (μ[T k.succ | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[next | mk] ω) +
        (tildeD G k ω)ᵀ *ᵥ
          (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
            μ[fun ω' ↦ G.noise k ω' • next ω' | mk] ω)
      let Φk := vecLambda2 G k ω +
        (lambda1 G k ω)ᵀ *ᵥ
          (μ[T k.succ | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.σ k ω + μ[next | mk] ω) +
        (lambda3 G k ω)ᵀ *ᵥ
          (μ[fun ω' ↦ G.noise k ω' • T k.succ ω' | mk] ω *ᵥ G.b k ω +
            μ[fun ω' ↦ (G.noise k ω') ^ 2 • T k.succ ω' | mk] ω *ᵥ G.σ k ω +
            μ[fun ω' ↦ G.noise k ω' • next ω' | mk] ω)
      θk - (riccatiScriptL G μ T k ω)ᵀ *ᵥ ((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ Φk))

@[simp]
theorem riccatiOffsetProcess_last (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (ω : Ω) :
    riccatiOffsetProcess G μ T (Fin.last N) ω = termWeightVec G ω := by
  simp [riccatiOffsetProcess]

@[simp]
theorem riccatiOffsetProcess_castSucc (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    riccatiOffsetProcess G μ T k.castSucc ω =
      riccatiTheta G μ T (riccatiOffsetProcess G μ T) k ω -
        (riccatiScriptL G μ T k ω)ᵀ *ᵥ
          ((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ
            riccatiPhi G μ T (riccatiOffsetProcess G μ T) k ω) := by
  simp [riccatiOffsetProcess, riccatiTheta_def, riccatiPhi_def]

/-- Whenever `T` solves `IsRiccatiSolution`, `riccatiOffsetProcess G μ T` is an admissible solution
to `IsRiccatiOffsetSolution G μ T`. -/
theorem riccatiOffsetProcess_isRiccatiOffsetSolution {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsRiccatiSolution G μ T) :
    IsRiccatiOffsetSolution G μ T (riccatiOffsetProcess G μ T) := by
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, hT_inv, _, _⟩
  let φ := riccatiOffsetProcess G μ T
  have hφ_adm : IsAdmissibleState G.filtration μ φ := by
    refine isAdmissibleState_iff.mpr fun k ↦ Fin.reverseInduction ?_ ?_ k
    · have hlast : φ (Fin.last N) = termWeightVec G :=
        funext (riccatiOffsetProcess_last G μ T)
      rw [hlast]
      exact ⟨stronglyMeasurable_termWeightVec h22, memLp_two_termWeightVec h22⟩
    · intro j ih
      have hstep : φ j.castSucc = fun ω ↦
          riccatiTheta G μ T φ j ω -
            (riccatiScriptL G μ T j ω)ᵀ *ᵥ
              ((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ riccatiPhi G μ T φ j ω) :=
        funext (riccatiOffsetProcess_castSucc G μ T j)
      have ⟨_, _, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 j
      have hTk := (isBoundedStateMatrix_iff.mp hT_bdd j.succ).2
      have hT0 := hTk.condExp (m := G.filtration j.castSucc) le_top
      have hT1 := (hw.hasUnitCondVar j).memLp_top_condExp_smul_matrix
        (G.filtration.le j.castSucc) hTk
      have hT2 := (hw.hasUnitCondVar j).memLp_top_condExp_sq_smul_matrix hTk
      have hφ0 := ih.2.condExp (m := G.filtration j.castSucc) one_le_two
      have hφ1 := (hw.hasUnitCondVar j).memLp_two_condExp_smul_pi
        (G.filtration.le j.castSucc) ih.2
      have hθ_meas := stronglyMeasurable_riccatiTheta h21 h22 T φ j
      have hΦ_meas := stronglyMeasurable_riccatiPhi h21 h22 T φ j
      have hv0_lp := ((hT0.mulVec_of_memLp_top_memLp_two hb.2).add
        (hT1.mulVec_of_memLp_top_memLp_two hσ.2)).add hφ0
      have hv1_lp := ((hT1.mulVec_of_memLp_top_memLp_two hb.2).add
        (hT2.mulVec_of_memLp_top_memLp_two hσ.2)).add hφ1
      have hθ_lp : MemLp (riccatiTheta G μ T φ j) 2 μ := by
        rw [funext (riccatiTheta_def G μ T φ j)]
        exact ((memLp_two_vecLambda1 h22 j).add
          ((memLp_top_tildeA h21 j).transpose_matrix.mulVec_of_memLp_top_memLp_two hv0_lp)).add
          ((memLp_top_tildeD h21 j).transpose_matrix.mulVec_of_memLp_top_memLp_two hv1_lp)
      have hΦ_lp : MemLp (riccatiPhi G μ T φ j) 2 μ := by
        rw [funext (riccatiPhi_def G μ T φ j)]
        exact ((memLp_two_vecLambda2 h22 j).add
          ((memLp_top_lambda1 h21 j).transpose_matrix.mulVec_of_memLp_top_memLp_two hv0_lp)).add
          ((memLp_top_lambda3 h21 j).transpose_matrix.mulVec_of_memLp_top_memLp_two hv1_lp)
      have hUps_meas :=
        stronglyMeasurable_matrix_inv (stronglyMeasurable_riccatiUpsilon h21 h22 T j)
      have hL_meas := stronglyMeasurable_transpose (stronglyMeasurable_riccatiScriptL h21 h22 T j)
      have hL_lp := (memLp_top_riccatiScriptL hw h21 h22 hT_bdd j).transpose_matrix
      rw [hstep]
      exact ⟨hθ_meas.sub (stronglyMeasurable_mulVec hL_meas
          (stronglyMeasurable_mulVec hUps_meas hΦ_meas)),
        hθ_lp.sub (hL_lp.mulVec_of_memLp_top_memLp_two
          ((hT_inv.memLp_top_inv j).mulVec_of_memLp_top_memLp_two hΦ_lp))⟩
  exact isRiccatiOffsetSolution_iff.mpr
    ⟨hφ_adm, Filter.EventuallyEq.of_eq (funext (riccatiOffsetProcess_last G μ T)),
      fun k ↦ Filter.EventuallyEq.of_eq (funext (riccatiOffsetProcess_castSucc G μ T k))⟩

/-- Any two solutions to `IsRiccatiOffsetSolution G μ T` agree almost everywhere at every time
step. -/
theorem isRiccatiOffsetSolution_unique_ae {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l}
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ φ' : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hφ : IsRiccatiOffsetSolution G μ T φ) (hφ' : IsRiccatiOffsetSolution G μ T φ') :
    ∀ k : Fin (N + 1), φ k =ᵐ[μ] φ' k := by
  rcases isRiccatiOffsetSolution_iff.mp hφ with ⟨_, hlast1, hstep1⟩
  rcases isRiccatiOffsetSolution_iff.mp hφ' with ⟨_, hlast2, hstep2⟩
  intro k
  refine Fin.reverseInduction (hlast1.trans hlast2.symm) (fun j ih ↦ ?_) k
  let mk := G.filtration j.castSucc
  have hce0 := condExp_congr_ae (m := mk) ih
  have hce1 : μ[fun ω' ↦ G.noise j ω' • φ j.succ ω' | mk] =ᵐ[μ]
      μ[fun ω' ↦ G.noise j ω' • φ' j.succ ω' | mk] :=
    condExp_congr_ae (ih.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hrhs : (fun ω ↦
      riccatiTheta G μ T φ j ω -
        (riccatiScriptL G μ T j ω)ᵀ *ᵥ
          ((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ riccatiPhi G μ T φ j ω)) =ᵐ[μ]
    fun ω ↦
      riccatiTheta G μ T φ' j ω -
        (riccatiScriptL G μ T j ω)ᵀ *ᵥ
          ((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ riccatiPhi G μ T φ' j ω) := by
    filter_upwards [hce0, hce1] with ω h0 h1
    rw [riccatiTheta_def, riccatiTheta_def, riccatiPhi_def, riccatiPhi_def, h0, h1]
  exact (hstep1 j).trans (hrhs.trans (hstep2 j).symm)

end RiccatiPredicates

/-! ### Section 2: Closed-loop feedback control and state trajectory -/

section FeedbackSynthesis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Closed-loop Riccati state-feedback gain matrix $-\Upsilon(T_{k+1})^{-1}\Gamma(T_{k+1})$. -/
noncomputable def riccatiFeedbackGain (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    Matrix (Fin m ⊕ Fin l) (Fin n) ℝ :=
  -((riccatiUpsilon G μ T k ω)⁻¹ * riccatiGamma G μ T k ω)

/-- Definitional unfolding of `riccatiFeedbackGain`. -/
theorem riccatiFeedbackGain_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω) :
    riccatiFeedbackGain G μ T k ω =
      -((riccatiUpsilon G μ T k ω)⁻¹ * riccatiGamma G μ T k ω) := by rfl

/-- Closed-loop Riccati feedback offset vector
$-\Upsilon(T_{k+1})^{-1}\Phi(T_{k+1}, \phi_{k+1})$. -/
noncomputable def riccatiFeedbackOffset (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) (ω : Ω) :
    Fin m ⊕ Fin l → ℝ :=
  -((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ riccatiPhi G μ T φ k ω)

/-- Definitional unfolding of `riccatiFeedbackOffset`. -/
theorem riccatiFeedbackOffset_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (k : Fin N) (ω : Ω) :
    riccatiFeedbackOffset G μ T φ k ω =
      -((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ riccatiPhi G μ T φ k ω) := by rfl

/-- Closed-loop forward state trajectory generated by the Riccati state-feedback law starting at
initial state `ξ`. -/
noncomputable def riccatiFeedbackState (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) :
    Fin (N + 1) → Ω → (Fin n → ℝ) :=
  Fin.induction (fun _ ↦ ξ) fun k prev ω ↦
    let xk := prev ω
    let πk := -((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ
      (riccatiGamma G μ T k ω *ᵥ xk + riccatiPhi G μ T φ k ω))
    G.A k ω *ᵥ xk + lambda2 G k ω *ᵥ πk + G.b k ω +
      G.noise k ω • (G.D k ω *ᵥ xk + lambda4 G k ω *ᵥ πk + G.σ k ω)

@[simp]
theorem riccatiFeedbackState_zero (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (ω : Ω) :
    riccatiFeedbackState G μ T φ ξ 0 ω = ξ := by rfl

/-- Stacked open-loop control process induced along `riccatiFeedbackState` by the Riccati feedback
law. -/
noncomputable def riccatiFeedbackControl (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin N) (ω : Ω) : Fin m ⊕ Fin l → ℝ :=
  -((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ
    (riccatiGamma G μ T k ω *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω +
      riccatiPhi G μ T φ k ω))

/-- Definitional unfolding of `riccatiFeedbackControl`. -/
theorem riccatiFeedbackControl_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    riccatiFeedbackControl G μ T φ ξ k ω =
      -((riccatiUpsilon G μ T k ω)⁻¹ *ᵥ
        (riccatiGamma G μ T k ω *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω +
          riccatiPhi G μ T φ k ω)) := by rfl

@[simp]
theorem riccatiFeedbackState_succ (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    riccatiFeedbackState G μ T φ ξ k.succ ω =
      G.A k ω *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω +
        lambda2 G k ω *ᵥ riccatiFeedbackControl G μ T φ ξ k ω + G.b k ω +
        G.noise k ω •
          (G.D k ω *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω +
            lambda4 G k ω *ᵥ riccatiFeedbackControl G μ T φ ξ k ω + G.σ k ω) := by rfl

/-- Affine gain-offset decomposition of `riccatiFeedbackControl`. -/
theorem riccatiFeedbackControl_eq_gain_add_offset (G : LinearQuadraticGame Ω mΩ N n m l)
    (μ : Measure Ω) (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    riccatiFeedbackControl G μ T φ ξ k ω =
      riccatiFeedbackGain G μ T k ω *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω +
        riccatiFeedbackOffset G μ T φ k ω := by
  rw [riccatiFeedbackControl_def, riccatiFeedbackGain_def, riccatiFeedbackOffset_def,
    Matrix.mulVec_add, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add]

/-- Player 1's component of `riccatiFeedbackControl`. -/
noncomputable def riccatiFeedbackU (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin N) (ω : Ω) : Fin m → ℝ :=
  riccatiFeedbackControl G μ T φ ξ k ω ∘ Sum.inl

/-- Definitional unfolding of `riccatiFeedbackU`. -/
theorem riccatiFeedbackU_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    riccatiFeedbackU G μ T φ ξ k ω = riccatiFeedbackControl G μ T φ ξ k ω ∘ Sum.inl := by rfl

/-- Player 2's component of `riccatiFeedbackControl`. -/
noncomputable def riccatiFeedbackV (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin N) (ω : Ω) : Fin l → ℝ :=
  riccatiFeedbackControl G μ T φ ξ k ω ∘ Sum.inr

/-- Definitional unfolding of `riccatiFeedbackV`. -/
theorem riccatiFeedbackV_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    riccatiFeedbackV G μ T φ ξ k ω = riccatiFeedbackControl G μ T φ ξ k ω ∘ Sum.inr := by rfl

@[simp]
theorem sumElim_riccatiFeedbackUV (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) (k : Fin N) (ω : Ω) :
    Sum.elim (riccatiFeedbackU G μ T φ ξ k ω) (riccatiFeedbackV G μ T φ ξ k ω) =
      riccatiFeedbackControl G μ T φ ξ k ω := by
  ext i; cases i <;> rfl

/-- The closed-loop feedback trajectory `riccatiFeedbackState` coincides identically with the
open-loop forward state trajectory `stateProcess` driven by `(riccatiFeedbackU, riccatiFeedbackV)`.
-/
theorem riccatiFeedbackState_eq_stateProcess (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ) :
    riccatiFeedbackState G μ T φ ξ =
      stateProcess G ξ (riccatiFeedbackU G μ T φ ξ) (riccatiFeedbackV G μ T φ ξ) := by
  refine stateProcess_unique G ξ (riccatiFeedbackU G μ T φ ξ) (riccatiFeedbackV G μ T φ ξ)
    (riccatiFeedbackState G μ T φ ξ) (fun _ ↦ rfl) fun k ω ↦ ?_
  rw [riccatiFeedbackState_succ, stateStep_eq_compact, sumElim_riccatiFeedbackUV]

/-! #### Regularity of the feedback gain, offset, state, and controls -/

variable {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}

/-- `riccatiFeedbackGain G μ T` is an `ℱ_{k-1}`-adapted `L∞` feedback gain process. -/
theorem riccatiFeedbackGain_isBoundedFeedbackGain [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    (hT : IsRiccatiSolution G μ T) :
    IsBoundedFeedbackGain G.filtration μ (riccatiFeedbackGain G μ T) := by
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, hT_inv, _, _⟩
  refine isBoundedFeedbackGain_iff.mpr fun k ↦ ?_
  have hmeas := (stronglyMeasurable_matrixMul (stronglyMeasurable_Upsilon_inv h21 h22 T k)
    (stronglyMeasurable_riccatiGamma h21 h22 T k)).neg
  have hlp := ((hT_inv.memLp_top_inv k).matrixMul_of_memLp_top
    (memLp_top_riccatiGamma hw h21 h22 hT_bdd k)).neg
  exact ⟨hmeas, hlp⟩

/-- `riccatiFeedbackOffset G μ T φ` is an `ℱ_{k-1}`-adapted `L²` offset process. -/
theorem riccatiFeedbackOffset_admissible [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) :
    IsAdmissibleProcess G.filtration μ (riccatiFeedbackOffset G μ T φ) := by
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, hT_inv, _, _⟩
  rcases isRiccatiOffsetSolution_iff.mp hφ with ⟨hφ_adm, _, _⟩
  refine isAdmissibleProcess_iff.mpr fun k ↦ ?_
  have hmeas := (stronglyMeasurable_mulVec (stronglyMeasurable_Upsilon_inv h21 h22 T k)
    (stronglyMeasurable_riccatiPhi h21 h22 T φ k)).neg
  have hlp := ((hT_inv.memLp_top_inv k).mulVec_of_memLp_top_memLp_two
    (memLp_two_riccatiPhi hw h21 h22 hT_bdd hφ_adm k)).neg
  exact ⟨hmeas, hlp⟩

/-- Under `IsRiccatiSolution` and `IsRiccatiOffsetSolution`, `riccatiFeedbackState` belongs to
$L^2_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^n)$. -/
theorem riccatiFeedbackState_admissible [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsAdmissibleState G.filtration μ (riccatiFeedbackState G μ T φ ξ) := by
  have hK := isBoundedFeedbackGain_iff.mp (riccatiFeedbackGain_isBoundedFeedbackGain hw h21 h22 hT)
  have hc := isAdmissibleProcess_iff.mp (riccatiFeedbackOffset_admissible hw h21 h22 hT hφ)
  refine isAdmissibleState_iff.mpr fun k ↦ Fin.induction ?_ ?_ k
  · exact ⟨stronglyMeasurable_const, memLp_const ξ⟩
  · intro j ih
    have ⟨hA, hD, _, _, _, _, hb, hσ⟩ := admissibleStateCoeffs_iff.mp h21 j
    have hπ_eq : riccatiFeedbackControl G μ T φ ξ j = fun ω ↦
        riccatiFeedbackGain G μ T j ω *ᵥ riccatiFeedbackState G μ T φ ξ j.castSucc ω +
          riccatiFeedbackOffset G μ T φ j ω :=
      funext (riccatiFeedbackControl_eq_gain_add_offset G μ T φ ξ j)
    have hπ_meas : StronglyMeasurable[G.filtration j.castSucc]
        (riccatiFeedbackControl G μ T φ ξ j) := by
      rw [hπ_eq]
      exact (stronglyMeasurable_mulVec (hK j).1 ih.1).add (hc j).1
    have hπ_lp : MemLp (riccatiFeedbackControl G μ T φ ξ j) 2 μ := by
      rw [hπ_eq]
      exact ((hK j).2.mulVec_of_memLp_top_memLp_two ih.2).add (hc j).2
    have hdrift_meas : StronglyMeasurable[G.filtration j.castSucc]
        (fun ω ↦ G.A j ω *ᵥ riccatiFeedbackState G μ T φ ξ j.castSucc ω +
          lambda2 G j ω *ᵥ riccatiFeedbackControl G μ T φ ξ j ω + G.b j ω) :=
      ((stronglyMeasurable_mulVec hA.1 ih.1).add
        (stronglyMeasurable_mulVec (stronglyMeasurable_lambda2 h21 j) hπ_meas)).add hb.1
    have hdiff_meas : StronglyMeasurable[G.filtration j.castSucc]
        (fun ω ↦ G.D j ω *ᵥ riccatiFeedbackState G μ T φ ξ j.castSucc ω +
          lambda4 G j ω *ᵥ riccatiFeedbackControl G μ T φ ξ j ω + G.σ j ω) :=
      ((stronglyMeasurable_mulVec hD.1 ih.1).add
        (stronglyMeasurable_mulVec (stronglyMeasurable_lambda4 h21 j) hπ_meas)).add hσ.1
    have hdrift_lp : MemLp
        (fun ω ↦ G.A j ω *ᵥ riccatiFeedbackState G μ T φ ξ j.castSucc ω +
          lambda2 G j ω *ᵥ riccatiFeedbackControl G μ T φ ξ j ω + G.b j ω) 2 μ :=
      ((hA.2.mulVec_of_memLp_top_memLp_two ih.2).add
        ((memLp_top_lambda2 h21 j).mulVec_of_memLp_top_memLp_two hπ_lp)).add hb.2
    have hdiff_lp : MemLp
        (fun ω ↦ G.D j ω *ᵥ riccatiFeedbackState G μ T φ ξ j.castSucc ω +
          lambda4 G j ω *ᵥ riccatiFeedbackControl G μ T φ ξ j ω + G.σ j ω) 2 μ :=
      ((hD.2.mulVec_of_memLp_top_memLp_two ih.2).add
        ((memLp_top_lambda4 h21 j).mulVec_of_memLp_top_memLp_two hπ_lp)).add hσ.2
    have hle : G.filtration j.castSucc ≤ G.filtration j.succ :=
      G.filtration.mono (Fin.castSucc_le_succ j)
    refine ⟨(hdrift_meas.mono hle).add ((hw.stronglyMeasurable j).smul (hdiff_meas.mono hle)), ?_⟩
    exact hdrift_lp.add
      ((hw.hasUnitCondVar j).memLp_two_smul (G.filtration.le j.castSucc) hdiff_meas hdiff_lp)

/-- Under `IsRiccatiSolution` and `IsRiccatiOffsetSolution`, `riccatiFeedbackControl` belongs to
$L^2_{\mathbb{F}}(\mathcal{T}; \mathbb{R}^{m+l})$. -/
theorem riccatiFeedbackControl_admissible [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsAdmissibleProcess G.filtration μ (riccatiFeedbackControl G μ T φ ξ) := by
  have hx := isAdmissibleState_iff.mp (riccatiFeedbackState_admissible hw h21 h22 hT hφ ξ)
  have hK := isBoundedFeedbackGain_iff.mp (riccatiFeedbackGain_isBoundedFeedbackGain hw h21 h22 hT)
  have hc := isAdmissibleProcess_iff.mp (riccatiFeedbackOffset_admissible hw h21 h22 hT hφ)
  refine isAdmissibleProcess_iff.mpr fun k ↦ ?_
  have hπ_eq : riccatiFeedbackControl G μ T φ ξ k = fun ω ↦
      riccatiFeedbackGain G μ T k ω *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω +
        riccatiFeedbackOffset G μ T φ k ω :=
    funext (riccatiFeedbackControl_eq_gain_add_offset G μ T φ ξ k)
  rw [hπ_eq]
  exact ⟨(stronglyMeasurable_mulVec (hK k).1 (hx k.castSucc).1).add (hc k).1,
    ((hK k).2.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).add (hc k).2⟩

/-- Admissibility of Player 1's feedback control `riccatiFeedbackU`. -/
theorem riccatiFeedbackU_admissible [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsAdmissibleU G μ (riccatiFeedbackU G μ T φ ξ) := by
  have hπ := isAdmissibleProcess_iff.mp (riccatiFeedbackControl_admissible hw h21 h22 hT hφ ξ)
  refine isAdmissibleU_iff.mpr fun k ↦ ?_
  have hsum : (fun ω ↦ Sum.elim (riccatiFeedbackU G μ T φ ξ k ω)
      (riccatiFeedbackV G μ T φ ξ k ω)) = riccatiFeedbackControl G μ T φ ξ k :=
    funext (sumElim_riccatiFeedbackUV G μ T φ ξ k)
  have hm := (hπ k).1
  have hlp := (hπ k).2
  rw [← hsum, stronglyMeasurable_sumElim_iff] at hm
  rw [← hsum, memLp_two_sumElim_iff] at hlp
  exact ⟨hm.1, hlp.1⟩

/-- Admissibility of Player 2's feedback control `riccatiFeedbackV`. -/
theorem riccatiFeedbackV_admissible [IsFiniteMeasure μ]
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsAdmissibleV G μ (riccatiFeedbackV G μ T φ ξ) := by
  have hπ := isAdmissibleProcess_iff.mp (riccatiFeedbackControl_admissible hw h21 h22 hT hφ ξ)
  refine isAdmissibleV_iff.mpr fun k ↦ ?_
  have hsum : (fun ω ↦ Sum.elim (riccatiFeedbackU G μ T φ ξ k ω)
      (riccatiFeedbackV G μ T φ ξ k ω)) = riccatiFeedbackControl G μ T φ ξ k :=
    funext (sumElim_riccatiFeedbackUV G μ T φ ξ k)
  have hm := (hπ k).1
  have hlp := (hπ k).2
  rw [← hsum, stronglyMeasurable_sumElim_iff] at hm
  rw [← hsum, memLp_two_sumElim_iff] at hlp
  exact ⟨hm.2, hlp.2⟩

end FeedbackSynthesis

/-! ### Section 3: Unified Hamiltonian decoupling, sufficiency, and uniqueness -/

section MainRiccatiTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Affine stacked adjoint process $Y_k = T_k x_k + \phi_k$ associated with the Riccati feedback
state trajectory. -/
noncomputable def riccatiAdjoint (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin (N + 1)) (ω : Ω) : Fin n ⊕ Fin n → ℝ :=
  T k ω *ᵥ riccatiFeedbackState G μ T φ ξ k ω + φ k ω

/-- Definitional unfolding of `riccatiAdjoint`. -/
theorem riccatiAdjoint_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
    (φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) (ξ : Fin n → ℝ)
    (k : Fin (N + 1)) (ω : Ω) :
    riccatiAdjoint G μ T φ ξ k ω = T k ω *ᵥ riccatiFeedbackState G μ T φ ξ k ω + φ k ω := by
  rfl

/-- Admissibility of `riccatiAdjoint` in
$L^2_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^{2n})$. -/
theorem riccatiAdjoint_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsAdmissibleState G.filtration μ (riccatiAdjoint G μ T φ ξ) := by
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, _, _, _⟩
  rcases isRiccatiOffsetSolution_iff.mp hφ with ⟨hφ_adm, _, _⟩
  have hx := isAdmissibleState_iff.mp (riccatiFeedbackState_admissible hw h21 h22 hT hφ ξ)
  have hT' := isBoundedStateMatrix_iff.mp hT_bdd
  have hφ' := isAdmissibleState_iff.mp hφ_adm
  exact isAdmissibleState_iff.mpr fun k ↦
    ⟨(stronglyMeasurable_mulVec (hT' k).1 (hx k).1).add (hφ' k).1,
      ((hT' k).2.mulVec_of_memLp_top_memLp_two (hx k).2).add (hφ' k).2⟩

/-- Under `IsRiccatiSolution` and `IsRiccatiOffsetSolution`, the triple
`(riccatiFeedbackControl, riccatiFeedbackState, riccatiAdjoint)` solves the unified compact
stochastic Hamiltonian system `IsUnifiedHamiltonianSolution`. -/
theorem riccatiFeedback_isUnifiedHamiltonianSolution {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsUnifiedHamiltonianSolution G μ ξ
      (riccatiFeedbackControl G μ T φ ξ)
      (riccatiFeedbackState G μ T φ ξ)
      (riccatiAdjoint G μ T φ ξ) := by
  have hπ_adm := riccatiFeedbackControl_admissible hw h21 h22 hT hφ ξ
  have hx_adm := riccatiFeedbackState_admissible hw h21 h22 hT hφ ξ
  have hY_adm := riccatiAdjoint_admissible hw h21 h22 hT hφ ξ
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, hT_inv, hT_last, hT_step⟩
  rcases isRiccatiOffsetSolution_iff.mp hφ with ⟨hφ_adm, hφ_last, hφ_step⟩
  have hπ' := isAdmissibleProcess_iff.mp hπ_adm
  have hx' := isAdmissibleState_iff.mp hx_adm
  refine isUnifiedHamiltonianSolution_iff.mpr
    ⟨hπ_adm, hx_adm, hY_adm, Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl),
      fun k ↦ Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl), ?_, ?_, ?_⟩
  · filter_upwards [hT_last, hφ_last] with ω hTω hφω
    rw [riccatiAdjoint_def, hTω, hφω]
  · intro k
    have hadj := adjoint_rhs_affine_ansatz_ae hw h21 hT_bdd hφ_adm k
      (hx' k.castSucc).1 (hx' k.castSucc).2 (hπ' k).1 (hπ' k).2
    filter_upwards [hT_step k, hφ_step k, hadj] with ω hTω hφω hadjω
    dsimp only at hadjω ⊢
    have hY_eq : riccatiAdjoint G μ T φ ξ k.succ = fun ω' ↦
        T k.succ ω' *ᵥ
          (G.A k ω' *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω' +
            lambda2 G k ω' *ᵥ riccatiFeedbackControl G μ T φ ξ k ω' + G.b k ω' +
            G.noise k ω' •
              (G.D k ω' *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω' +
                lambda4 G k ω' *ᵥ riccatiFeedbackControl G μ T φ ξ k ω' + G.σ k ω')) +
          φ k.succ ω' := by
      ext ω' i; rfl
    rw [hY_eq, hadjω, riccatiAdjoint_def, hTω, hφω, riccatiFeedbackControl_def]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel
  · intro k
    have hstat := stationarity_lhs_affine_ansatz_ae hw h21 hT_bdd hφ_adm k
      (hx' k.castSucc).1 (hx' k.castSucc).2 (hπ' k).1 (hπ' k).2
    filter_upwards [hT_inv.ae_isUnit_det k, hstat] with ω hdet hstatω
    dsimp only at hstatω ⊢
    have hY_eq : riccatiAdjoint G μ T φ ξ k.succ = fun ω' ↦
        T k.succ ω' *ᵥ
          (G.A k ω' *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω' +
            lambda2 G k ω' *ᵥ riccatiFeedbackControl G μ T φ ξ k ω' + G.b k ω' +
            G.noise k ω' •
              (G.D k ω' *ᵥ riccatiFeedbackState G μ T φ ξ k.castSucc ω' +
                lambda4 G k ω' *ᵥ riccatiFeedbackControl G μ T φ ξ k ω' + G.σ k ω')) +
          φ k.succ ω' := by
      ext ω' i; rfl
    rw [hY_eq, hstatω, riccatiFeedbackControl_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    simp only [Pi.zero_apply]
    abel

/-- Sufficiency of the Riccati equations for open-loop Nash equilibrium synthesis: if `T` solves
`IsRiccatiSolution` and `φ` solves `IsRiccatiOffsetSolution`, then the state-feedback control pair
`(riccatiFeedbackU, riccatiFeedbackV)` along `riccatiFeedbackState` is an open-loop Nash
equilibrium for initial state `ξ`. -/
theorem riccatiFeedback_isOpenLoopNashEquilibrium {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) (ξ : Fin n → ℝ) :
    IsOpenLoopNashEquilibrium G μ ξ
      (riccatiFeedbackU G μ T φ ξ) (riccatiFeedbackV G μ T φ ξ) :=
  (isOpenLoopNashEquilibrium_of_isUnifiedHamiltonianSolution hw h21 h22 h23
    (riccatiFeedback_isUnifiedHamiltonianSolution hw h21 h22 hT hφ ξ)).1

/-- Almost-sure uniqueness of solutions to the unified compact Hamiltonian system under a
boundedly invertible Riccati solution `T` and offset solution `φ`: any solution `(π', x', Y')` to
`IsUnifiedHamiltonianSolution` coincides almost everywhere at every time step with
`(riccatiFeedbackControl, riccatiFeedbackState, riccatiAdjoint)`. -/
theorem riccatiFeedback_unique_unifiedHamiltonian {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ)
    {ξ : Fin n → ℝ}
    {π' : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    {x' : Fin (N + 1) → Ω → (Fin n → ℝ)}
    {Y' : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hU : IsUnifiedHamiltonianSolution G μ ξ π' x' Y') :
    (∀ k : Fin (N + 1), x' k =ᵐ[μ] riccatiFeedbackState G μ T φ ξ k) ∧
    (∀ k : Fin N, π' k =ᵐ[μ] riccatiFeedbackControl G μ T φ ξ k) ∧
    (∀ k : Fin (N + 1), Y' k =ᵐ[μ] riccatiAdjoint G μ T φ ξ k) := by
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, hT_inv, hT_last, hT_step⟩
  rcases isRiccatiOffsetSolution_iff.mp hφ with ⟨hφ_adm, hφ_last, hφ_step⟩
  rcases isUnifiedHamiltonianSolution_iff.mp hU with
    ⟨hπ'_adm, hx'_adm, _, hx'0, hx'_step, hY'_last, hY'_back, hY'_stat⟩
  have hπ'k := isAdmissibleProcess_iff.mp hπ'_adm
  have hx'k := isAdmissibleState_iff.mp hx'_adm
  -- Step 1: Backward induction showing `Y' k =ᵐ[μ] T k *ᵥ x' k + φ k` and feedback law for `π'`
  have hY'_affine : ∀ k : Fin (N + 1),
      Y' k =ᵐ[μ] fun ω ↦ T k ω *ᵥ x' k ω + φ k ω := by
    intro k
    refine Fin.reverseInduction ?_ ?_ k
    · filter_upwards [hY'_last, hT_last, hφ_last] with ω hYω hTω hφω
      rw [hYω, hTω, hφω]
    · intro j ih
      let mk := G.filtration j.castSucc
      let xnext : Ω → Fin n → ℝ := fun ω ↦
        G.A j ω *ᵥ x' j.castSucc ω + lambda2 G j ω *ᵥ π' j ω + G.b j ω +
          G.noise j ω •
            (G.D j ω *ᵥ x' j.castSucc ω + lambda4 G j ω *ᵥ π' j ω + G.σ j ω)
      let Yans : Ω → Fin n ⊕ Fin n → ℝ := fun ω ↦ T j.succ ω *ᵥ xnext ω + φ j.succ ω
      have hY_next : Y' j.succ =ᵐ[μ] Yans := by
        filter_upwards [ih, hx'_step j] with ω h1 h2
        rw [h1, h2]
      have hce0 : μ[Y' j.succ | mk] =ᵐ[μ] μ[Yans | mk] := condExp_congr_ae hY_next
      have hce1 : μ[fun ω' ↦ G.noise j ω' • Y' j.succ ω' | mk] =ᵐ[μ]
          μ[fun ω' ↦ G.noise j ω' • Yans ω' | mk] :=
        condExp_congr_ae (hY_next.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hadj := adjoint_rhs_affine_ansatz_ae hw h21 hT_bdd hφ_adm j
        (hx'k j.castSucc).1 (hx'k j.castSucc).2 (hπ'k j).1 (hπ'k j).2
      have hstat := stationarity_lhs_affine_ansatz_ae hw h21 hT_bdd hφ_adm j
        (hx'k j.castSucc).1 (hx'k j.castSucc).2 (hπ'k j).1 (hπ'k j).2
      have hπ'_fb : π' j =ᵐ[μ] fun ω ↦
          -((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ
            (riccatiGamma G μ T j ω *ᵥ x' j.castSucc ω + riccatiPhi G μ T φ j ω)) := by
        filter_upwards [hY'_stat j, hce0, hce1, hstat, hT_inv.ae_isUnit_det j] with
          ω h0 hc0 hc1 hs hdet
        dsimp only [mk] at h0 hc0 hc1 hs ⊢
        rw [hc0, hc1, hs] at h0
        have heq : riccatiUpsilon G μ T j ω *ᵥ π' j ω =
            -(riccatiGamma G μ T j ω *ᵥ x' j.castSucc ω + riccatiPhi G μ T φ j ω) := by
          ext i
          have hi := congr_fun h0 i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
          linarith
        calc
          π' j ω = ((riccatiUpsilon G μ T j ω)⁻¹ * riccatiUpsilon G μ T j ω) *ᵥ π' j ω := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
          _ = (riccatiUpsilon G μ T j ω)⁻¹ *ᵥ (riccatiUpsilon G μ T j ω *ᵥ π' j ω) := by
            rw [Matrix.mulVec_mulVec]
          _ = -((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ
              (riccatiGamma G μ T j ω *ᵥ x' j.castSucc ω + riccatiPhi G μ T φ j ω)) := by
            rw [heq, Matrix.mulVec_neg]
      filter_upwards [hY'_back j, hce0, hce1, hadj, hπ'_fb, hT_step j, hφ_step j] with
        ω hb hc0 hc1 ha hπf hTω hφω
      dsimp only [mk] at hb hc0 hc1 ha hπf ⊢
      rw [hb, hc0, hc1, ha, hπf, hTω, hφω]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
      abel
  -- Step 2: Extract feedback formula `π' j =ᵐ[μ] -Υ⁻¹ (Γ x' + Φ)` for every `j : Fin N`
  have hπ'_law : ∀ j : Fin N, π' j =ᵐ[μ] fun ω ↦
      -((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ
        (riccatiGamma G μ T j ω *ᵥ x' j.castSucc ω + riccatiPhi G μ T φ j ω)) := by
    intro j
    let mk := G.filtration j.castSucc
    let xnext : Ω → Fin n → ℝ := fun ω ↦
      G.A j ω *ᵥ x' j.castSucc ω + lambda2 G j ω *ᵥ π' j ω + G.b j ω +
        G.noise j ω •
          (G.D j ω *ᵥ x' j.castSucc ω + lambda4 G j ω *ᵥ π' j ω + G.σ j ω)
    let Yans : Ω → Fin n ⊕ Fin n → ℝ := fun ω ↦ T j.succ ω *ᵥ xnext ω + φ j.succ ω
    have hY_next : Y' j.succ =ᵐ[μ] Yans := by
      filter_upwards [hY'_affine j.succ, hx'_step j] with ω h1 h2
      rw [h1, h2]
    have hce0 : μ[Y' j.succ | mk] =ᵐ[μ] μ[Yans | mk] := condExp_congr_ae hY_next
    have hce1 : μ[fun ω' ↦ G.noise j ω' • Y' j.succ ω' | mk] =ᵐ[μ]
        μ[fun ω' ↦ G.noise j ω' • Yans ω' | mk] :=
      condExp_congr_ae (hY_next.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hstat := stationarity_lhs_affine_ansatz_ae hw h21 hT_bdd hφ_adm j
      (hx'k j.castSucc).1 (hx'k j.castSucc).2 (hπ'k j).1 (hπ'k j).2
    filter_upwards [hY'_stat j, hce0, hce1, hstat, hT_inv.ae_isUnit_det j] with
      ω h0 hc0 hc1 hs hdet
    dsimp only [mk] at h0 hc0 hc1 hs ⊢
    rw [hc0, hc1, hs] at h0
    have heq : riccatiUpsilon G μ T j ω *ᵥ π' j ω =
        -(riccatiGamma G μ T j ω *ᵥ x' j.castSucc ω + riccatiPhi G μ T φ j ω) := by
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    calc
      π' j ω = ((riccatiUpsilon G μ T j ω)⁻¹ * riccatiUpsilon G μ T j ω) *ᵥ π' j ω := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (riccatiUpsilon G μ T j ω)⁻¹ *ᵥ (riccatiUpsilon G μ T j ω *ᵥ π' j ω) := by
        rw [Matrix.mulVec_mulVec]
      _ = -((riccatiUpsilon G μ T j ω)⁻¹ *ᵥ
          (riccatiGamma G μ T j ω *ᵥ x' j.castSucc ω + riccatiPhi G μ T φ j ω)) := by
        rw [heq, Matrix.mulVec_neg]
  -- Step 3: Forward induction showing `x' k =ᵐ[μ] riccatiFeedbackState G μ T φ ξ k`
  have hx'_eq : ∀ k : Fin (N + 1), x' k =ᵐ[μ] riccatiFeedbackState G μ T φ ξ k := by
    intro k
    refine Fin.induction (hx'0.mono fun ω hω ↦ by rw [hω, riccatiFeedbackState_zero])
      (fun j ih ↦ ?_) k
    filter_upwards [hx'_step j, hπ'_law j, ih] with ω hxs hπl hxj
    have hπ_eq : π' j ω = riccatiFeedbackControl G μ T φ ξ j ω := by
      rw [hπl, hxj, riccatiFeedbackControl_def]
    rw [hxs, hxj, hπ_eq, riccatiFeedbackState_succ]
  have hπ'_eq : ∀ j : Fin N, π' j =ᵐ[μ] riccatiFeedbackControl G μ T φ ξ j := fun j ↦ by
    filter_upwards [hπ'_law j, hx'_eq j.castSucc] with ω hπl hxj
    rw [hπl, hxj, riccatiFeedbackControl_def]
  have hY'_eq : ∀ k : Fin (N + 1), Y' k =ᵐ[μ] riccatiAdjoint G μ T φ ξ k := fun k ↦ by
    filter_upwards [hY'_affine k, hx'_eq k] with ω hYa hxk
    rw [hYa, hxk, riccatiAdjoint_def]
  exact ⟨hx'_eq, hπ'_eq, hY'_eq⟩

/-- Almost-sure uniqueness of the open-loop Nash equilibrium under a boundedly invertible Riccati
solution `T` and offset solution `φ`: any open-loop Nash equilibrium `(u', v')` for initial state
`ξ` agrees almost everywhere at every time step with `(riccatiFeedbackU, riccatiFeedbackV)`, and
its forward state trajectory agrees almost everywhere with `riccatiFeedbackState`. -/
theorem riccatiFeedback_unique_openLoopNashEquilibrium {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ)
    {ξ : Fin n → ℝ}
    {u' : Fin N → Ω → (Fin m → ℝ)} {v' : Fin N → Ω → (Fin l → ℝ)}
    (hNash : IsOpenLoopNashEquilibrium G μ ξ u' v') :
    (∀ k : Fin N, u' k =ᵐ[μ] riccatiFeedbackU G μ T φ ξ k) ∧
    (∀ k : Fin N, v' k =ᵐ[μ] riccatiFeedbackV G μ T φ ξ k) ∧
    (∀ k : Fin (N + 1), stateProcess G ξ u' v' k =ᵐ[μ] riccatiFeedbackState G μ T φ ξ k) := by
  obtain ⟨x', Y', hU⟩ :=
    (isOpenLoopNashEquilibrium_iff_exists_unifiedHamiltonian hw h21 h22 h23 ξ u' v').mp hNash
  have ⟨hx'_eq, hπ'_eq, _⟩ := riccatiFeedback_unique_unifiedHamiltonian hw h21 hT hφ hU
  have hx'_state :=
    (isOpenLoopNashEquilibrium_of_isUnifiedHamiltonianSolution hw h21 h22 h23 hU).2
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (hπ'_eq k).mono fun ω hω ↦ funext fun i ↦ congr_fun hω (Sum.inl i)
  · exact (hπ'_eq k).mono fun ω hω ↦ funext fun j ↦ congr_fun hω (Sum.inr j)
  · exact (hx'_state k).symm.trans (hx'_eq k)

end MainRiccatiTheorems

end Papers.arxiv_2410_01741
