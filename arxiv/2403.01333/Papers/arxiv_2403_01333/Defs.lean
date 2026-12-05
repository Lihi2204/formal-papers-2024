module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.RobustControl.BoundedReal
public import PaperLib.Optimization.RobustControl.H2Norm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Core Definitions: Faulty Actuator Filter and Closed-Loop Dynamics
Core definitions and definitional lemmas from Section II (`preliminaries.tex`) and the normalized
state-space realization in Section III (`technical_results.tex`) of `arXiv:2403.01333v1`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder

/-- First-order low-pass fault filter transfer function $F(s) := \gamma_u / (s / \omega_c + 1)$. -/
noncomputable def scalarFaultFilterTransfer (γ_u ω_c : ℝ) (s : ℂ) : ℂ :=
  (γ_u : ℂ) / (s / (ω_c : ℂ) + 1)
/-- Definitional expansion of `scalarFaultFilterTransfer`. -/
theorem scalarFaultFilterTransfer_def (γ_u ω_c : ℝ) (s : ℂ) :
    scalarFaultFilterTransfer γ_u ω_c s = (γ_u : ℂ) / (s / (ω_c : ℂ) + 1) := rfl

variable {n_x n_u n_d n_z : Type*}

/-- Faulty actuator control output $\hat{\boldsymbol{u}} = \boldsymbol{x}_F + \boldsymbol{w}_a$. -/
def faultyControl (x_F w_a : n_u → ℝ) : n_u → ℝ := x_F + w_a
/-- Definitional expansion of `faultyControl`. -/
theorem faultyControl_def (x_F w_a : n_u → ℝ) : faultyControl x_F w_a = x_F + w_a := rfl
/-- Componentwise evaluation of `faultyControl`. -/
@[simp, grind =] theorem faultyControl_apply (x_F w_a : n_u → ℝ) (i : n_u) :
    faultyControl x_F w_a i = x_F i + w_a i := rfl

/-- Multi-input actuator filter vector field
$-\mathrm{diag}(\boldsymbol{\omega}_c)\boldsymbol{x}_F +
  \mathrm{diag}(\boldsymbol{\omega}_c)\boldsymbol{u}$. -/
def filterVectorField [Fintype n_u] [DecidableEq n_u] (ω_c x_F u : n_u → ℝ) : n_u → ℝ :=
  -(diagonal ω_c *ᵥ x_F) + diagonal ω_c *ᵥ u
/-- Definitional expansion of `filterVectorField`. -/
theorem filterVectorField_def [Fintype n_u] [DecidableEq n_u] (ω_c x_F u : n_u → ℝ) :
    filterVectorField ω_c x_F u = -(diagonal ω_c *ᵥ x_F) + diagonal ω_c *ᵥ u := rfl
/-- Componentwise evaluation of `filterVectorField`. -/
@[simp, grind =] theorem filterVectorField_apply [Fintype n_u] [DecidableEq n_u]
    (ω_c x_F u : n_u → ℝ) (i : n_u) :
    filterVectorField ω_c x_F u i = -(ω_c i * x_F i) + ω_c i * u i := by
  simp [filterVectorField, mulVec_diagonal]

/-- Time-domain ODE predicate for the multi-input actuator filter dynamics. -/
def IsFilterTrajectory [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (x_F u w_a u_hat : ℝ → n_u → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, (∀ i : n_u, HasDerivAt (fun τ ↦ x_F τ i) (filterVectorField ω_c (x_F t) (u t) i) t) ∧
    u_hat t = faultyControl (x_F t) (w_a t)
/-- Unfolding characterization of `IsFilterTrajectory`. -/
@[simp, grind =] theorem isFilterTrajectory_iff [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (x_F u w_a u_hat : ℝ → n_u → ℝ) (S : Set ℝ) :
    IsFilterTrajectory ω_c x_F u w_a u_hat S ↔
      ∀ t ∈ S, (∀ i : n_u, HasDerivAt (fun τ ↦ x_F τ i) (filterVectorField ω_c (x_F t) (u t) i) t) ∧
        u_hat t = faultyControl (x_F t) (w_a t) := Iff.rfl

/-- Open-loop LTI system $\dot{\boldsymbol{x}} = \boldsymbol{A}\boldsymbol{x} +
\boldsymbol{B}_u\boldsymbol{u} + \boldsymbol{B}_d\boldsymbol{d}$,
$\boldsymbol{z} = \boldsymbol{C}_z\boldsymbol{x}$. -/
@[ext] structure OpenLoopLTISystem (n_x n_u n_d n_z : Type*) where
  /-- Open-loop state matrix $\boldsymbol{A} \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix n_x n_x ℝ
  /-- Control input matrix $\boldsymbol{B}_u \in \mathbb{R}^{n_x \times n_u}$. -/
  B_u : Matrix n_x n_u ℝ
  /-- Exogenous disturbance input matrix $\boldsymbol{B}_d \in \mathbb{R}^{n_x \times n_d}$. -/
  B_d : Matrix n_x n_d ℝ
  /-- Controlled variable output matrix $\boldsymbol{C}_z \in \mathbb{R}^{n_z \times n_x}$. -/
  C_z : Matrix n_z n_x ℝ

/-- Controlled variable readout $\boldsymbol{z} = \boldsymbol{C}_z \boldsymbol{x}$. -/
def controlledOutput [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) : n_z → ℝ := sys.C_z *ᵥ x
/-- Definitional expansion of `controlledOutput`. -/
theorem controlledOutput_def [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) :
    controlledOutput sys x = sys.C_z *ᵥ x := rfl
/-- Componentwise evaluation of `controlledOutput`. -/
@[simp, grind =] theorem controlledOutput_apply [Fintype n_x]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) (k : n_z) :
    controlledOutput sys x k = (sys.C_z *ᵥ x) k := rfl

/-- Open-loop state vector field
$\boldsymbol{A}\boldsymbol{x} + \boldsymbol{B}_u\boldsymbol{u} + \boldsymbol{B}_d\boldsymbol{d}$. -/
def openLoopVectorField [Fintype n_x] [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) (u : n_u → ℝ) (d : n_d → ℝ) :
    n_x → ℝ := sys.A *ᵥ x + sys.B_u *ᵥ u + sys.B_d *ᵥ d
/-- Definitional expansion of `openLoopVectorField`. -/
theorem openLoopVectorField_def [Fintype n_x] [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) (u : n_u → ℝ) (d : n_d → ℝ) :
    openLoopVectorField sys x u d = sys.A *ᵥ x + sys.B_u *ᵥ u + sys.B_d *ᵥ d := rfl
/-- Componentwise evaluation of `openLoopVectorField`. -/
@[simp, grind =] theorem openLoopVectorField_apply [Fintype n_x] [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : n_x → ℝ) (u : n_u → ℝ) (d : n_d → ℝ) (i : n_x) :
    openLoopVectorField sys x u d i = (sys.A *ᵥ x) i + (sys.B_u *ᵥ u) i + (sys.B_d *ᵥ d) i := rfl

/-- Time-domain ODE predicate for the open-loop LTI system on $S \subseteq \mathbb{R}$. -/
def IsOpenLoopTrajectory [Fintype n_x] [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : ℝ → n_x → ℝ) (u_in : ℝ → n_u → ℝ)
    (d : ℝ → n_d → ℝ) (z : ℝ → n_z → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, (∀ i : n_x,
    HasDerivAt (fun τ ↦ x τ i) (openLoopVectorField sys (x t) (u_in t) (d t) i) t) ∧
    z t = controlledOutput sys (x t)
/-- Unfolding characterization of `IsOpenLoopTrajectory`. -/
@[simp, grind =] theorem isOpenLoopTrajectory_iff [Fintype n_x] [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (x : ℝ → n_x → ℝ) (u_in : ℝ → n_u → ℝ)
    (d : ℝ → n_d → ℝ) (z : ℝ → n_z → ℝ) (S : Set ℝ) :
    IsOpenLoopTrajectory sys x u_in d z S ↔
      ∀ t ∈ S,
        (∀ i : n_x, HasDerivAt (fun τ ↦ x τ i) (openLoopVectorField sys (x t) (u_in t) (d t) i) t) ∧
          z t = controlledOutput sys (x t) := Iff.rfl

/-- Full-state feedback control law $\boldsymbol{u} = \boldsymbol{K}\boldsymbol{x}$. -/
def stateFeedbackControl [Fintype n_x] (K : Matrix n_u n_x ℝ) (x : n_x → ℝ) : n_u → ℝ := K *ᵥ x
/-- Definitional expansion of `stateFeedbackControl`. -/
theorem stateFeedbackControl_def [Fintype n_x] (K : Matrix n_u n_x ℝ) (x : n_x → ℝ) :
    stateFeedbackControl K x = K *ᵥ x := rfl
/-- Auxiliary gain matrix $\boldsymbol{V} := \mathrm{diag}(\boldsymbol{\omega}_c)\boldsymbol{K}$. -/
def auxGainMatrix [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ) : Matrix n_u n_x ℝ := diagonal ω_c * K
/-- Definitional expansion of `auxGainMatrix`. -/
theorem auxGainMatrix_def [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ) : auxGainMatrix ω_c K = diagonal ω_c * K := rfl
/-- Entrywise evaluation of `auxGainMatrix`. -/
@[simp, grind =] theorem auxGainMatrix_apply [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (K : Matrix n_u n_x ℝ) (i : n_u) (j : n_x) :
    auxGainMatrix ω_c K i j = ω_c i * K i j := by simp [auxGainMatrix, diagonal_mul]
/-- Gain matrix $\boldsymbol{K} := \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$. -/
noncomputable def recoverGainMatrix [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) : Matrix n_u n_x ℝ := (diagonal ω_c)⁻¹ * V
/-- Definitional expansion of `recoverGainMatrix`. -/
theorem recoverGainMatrix_def [Fintype n_u] [DecidableEq n_u]
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) :
    recoverGainMatrix ω_c V = (diagonal ω_c)⁻¹ * V := rfl
/-- Augmented closed-loop state matrix $\boldsymbol{M}_{11}$. -/
def closedLoopA [DecidableEq n_u] (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ :=
  fromBlocks sys.A sys.B_u V (-diagonal ω_c)
/-- Definitional expansion of `closedLoopA`. -/
theorem closedLoopA_def [DecidableEq n_u] (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ) :
    closedLoopA sys ω_c V = fromBlocks sys.A sys.B_u V (-diagonal ω_c) := rfl
/-- Unweighted closed-loop exogenous input matrix $\boldsymbol{B}_{\mathrm{clp}}$. -/
def closedLoopB (sys : OpenLoopLTISystem n_x n_u n_d n_z) : Matrix (n_x ⊕ n_u) (n_d ⊕ n_u) ℝ :=
  fromBlocks sys.B_d sys.B_u 0 0
/-- Definitional expansion of `closedLoopB`. -/
theorem closedLoopB_def (sys : OpenLoopLTISystem n_x n_u n_d n_z) :
    closedLoopB sys = fromBlocks sys.B_d sys.B_u 0 0 := rfl
/-- Output matrix $\boldsymbol{M}_{21} = [\boldsymbol{C}_z \; \boldsymbol{0}]$. -/
def closedLoopC (sys : OpenLoopLTISystem n_x n_u n_d n_z) : Matrix n_z (n_x ⊕ n_u) ℝ :=
  fromCols sys.C_z 0
/-- Definitional expansion of `closedLoopC`. -/
theorem closedLoopC_def (sys : OpenLoopLTISystem n_x n_u n_d n_z) :
    closedLoopC sys = fromCols sys.C_z 0 := rfl
/-- Time-domain ODE predicate for the augmented closed-loop system on $S \subseteq \mathbb{R}$. -/
def IsClosedLoopTrajectory [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (ξ : ℝ → (n_x ⊕ n_u) → ℝ) (w : ℝ → (n_d ⊕ n_u) → ℝ) (z : ℝ → n_z → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, (∀ idx : n_x ⊕ n_u,
    HasDerivAt (fun τ ↦ ξ τ idx) ((closedLoopA sys ω_c V *ᵥ ξ t + closedLoopB sys *ᵥ w t) idx) t) ∧
    z t = closedLoopC sys *ᵥ ξ t
/-- Unfolding characterization of `IsClosedLoopTrajectory`. -/
@[simp, grind =] theorem isClosedLoopTrajectory_iff_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (ξ : ℝ → (n_x ⊕ n_u) → ℝ) (w : ℝ → (n_d ⊕ n_u) → ℝ) (z : ℝ → n_z → ℝ) (S : Set ℝ) :
    IsClosedLoopTrajectory sys ω_c V ξ w z S ↔
      ∀ t ∈ S, (∀ idx : n_x ⊕ n_u, HasDerivAt (fun τ ↦ ξ τ idx)
        ((closedLoopA sys ω_c V *ᵥ ξ t + closedLoopB sys *ᵥ w t) idx) t) ∧
        z t = closedLoopC sys *ᵥ ξ t := Iff.rfl
/-- Weighted exogenous input matrix $\boldsymbol{M}_{12}$. -/
def weightedClosedLoopB [Fintype n_u] [Fintype n_d] (sys : OpenLoopLTISystem n_x n_u n_d n_z)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) : Matrix (n_x ⊕ n_u) (n_d ⊕ n_u) ℝ :=
  fromBlocks (sys.B_d * W_d) (sys.B_u * W_a) 0 0
/-- Definitional expansion of `weightedClosedLoopB`. -/
theorem weightedClosedLoopB_def [Fintype n_u] [Fintype n_d]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) :
    weightedClosedLoopB sys W_d W_a = fromBlocks (sys.B_d * W_d) (sys.B_u * W_a) 0 0 := rfl
/-- Complex Laplace transfer matrix $\boldsymbol{G}(s)$ of the normalized closed-loop system. -/
noncomputable def closedLoopTransferMatrix
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (s : ℂ) : Matrix n_z (n_d ⊕ n_u) ℂ :=
  Matrix.transferMatrix (closedLoopA sys ω_c V) (weightedClosedLoopB sys W_d W_a)
    (closedLoopC sys) 0 s
/-- Definitional expansion of `closedLoopTransferMatrix`. -/
theorem closedLoopTransferMatrix_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (s : ℂ) :
    closedLoopTransferMatrix sys ω_c V W_d W_a s =
      Matrix.transferMatrix (closedLoopA sys ω_c V) (weightedClosedLoopB sys W_d W_a)
        (closedLoopC sys) 0 s := rfl
/-- Imaginary-axis closed-loop frequency-response matrix $\boldsymbol{G}(i\omega)$. -/
noncomputable def closedLoopFreqResponse
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (ω : ℝ) : Matrix n_z (n_d ⊕ n_u) ℂ :=
  Matrix.freqResponseMatrix (closedLoopA sys ω_c V) (weightedClosedLoopB sys W_d W_a)
    (closedLoopC sys) 0 ω
/-- Definitional expansion of `closedLoopFreqResponse`. -/
theorem closedLoopFreqResponse_def
    [Fintype n_x] [Fintype n_u] [Fintype n_d] [DecidableEq n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (ω_c : n_u → ℝ) (V : Matrix n_u n_x ℝ)
    (W_d : Matrix n_d n_d ℝ) (W_a : Matrix n_u n_u ℝ) (ω : ℝ) :
    closedLoopFreqResponse sys ω_c V W_d W_a ω =
      Matrix.freqResponseMatrix (closedLoopA sys ω_c V) (weightedClosedLoopB sys W_d W_a)
        (closedLoopC sys) 0 ω := rfl
/-- Lyapunov matrix $\boldsymbol{X} := \mathrm{blkdiag}(\boldsymbol{Y}, \boldsymbol{I})$. -/
def structuredLyapunov [DecidableEq n_u] (Y : Matrix n_x n_x ℝ) :
    Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ := fromBlocks Y 0 0 1
/-- Definitional expansion of `structuredLyapunov`. -/
theorem structuredLyapunov_def [DecidableEq n_u] (Y : Matrix n_x n_x ℝ) :
    structuredLyapunov (n_u := n_u) Y = fromBlocks Y 0 0 1 := rfl
/-- Linearized Lyapunov product matrix $\boldsymbol{P} := \boldsymbol{X}\boldsymbol{M}_{11}$. -/
def linearizedLyapunovProd [Fintype n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ :=
  fromBlocks (Y * sys.A) (Y * sys.B_u) V (-diagonal ω_c)
/-- Definitional expansion of `linearizedLyapunovProd`. -/
theorem linearizedLyapunovProd_def [Fintype n_x] [DecidableEq n_u]
    (sys : OpenLoopLTISystem n_x n_u n_d n_z) (Y : Matrix n_x n_x ℝ) (ω_c : n_u → ℝ)
    (V : Matrix n_u n_x ℝ) :
    linearizedLyapunovProd sys Y ω_c V = fromBlocks (Y * sys.A) (Y * sys.B_u) V (-diagonal ω_c) :=
  rfl

end Papers.arxiv_2403_01333
