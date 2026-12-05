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

public import Papers.arxiv_2410_01741.CompactForm
public import Papers.arxiv_2410_01741.VariationalInequality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic Hamiltonian Systems and Stationarity Conditions

This module formalizes Section 4.1 and the unified compact Hamiltonian system of Section 4.2 in
Yiwei Wu, Xun Li, and Qingxin Meng, *Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference
Games with Random Coefficients: Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`):

- `\label{eq:4.1}`, `\label{eq:4.2}`: `hamiltonian1`, `hamiltonian2`, pointwise forms
  `hamiltonian1Pointwise`, `hamiltonian2Pointwise`, almost-sure conditional-expectation pull-out
  bridges `hamiltonian1_ae_eq_pointwise`, `hamiltonian2_ae_eq_pointwise`, and directional derivative
  lemmas `hasDerivAt_hamiltonian1_x`, `hasDerivAt_hamiltonian1_u`, `hasDerivAt_hamiltonian2_x`,
  `hasDerivAt_hamiltonian2_v`.
- `\label{eq:4.3}`, `\label{eq:4.4}`: `dHamiltonian1Dx`, `dHamiltonian2Dx`,
  `IsAdjoint1Solution`, `IsAdjoint2Solution`, backward-recursive solutions `adjointProcess1`,
  `adjointProcess2`, admissibility, and almost-sure uniqueness.
- `\label{thm:4.1}`, `\label{eq:4.5}`–`\label{eq:4.11-revised}`: `dHamiltonian1Du`,
  `dHamiltonian2Dv`, duality identities `gateauxDeriv1_eq_sum_dHamiltonian1Du`,
  `gateauxDeriv2_eq_sum_dHamiltonian2Dv`, and stationarity characterizations
  `isOpenLoopNashEquilibrium_iff_stationarity`,
  `isOpenLoopNashEquilibrium_iff_stationarity_adjointProcess`.
- `\label{rmk:4.2}`, `\label{eq:4.14}`–`\label{eq:4.17}`: control inversion
  `dHamiltonian1Du_eq_zero_iff_control_formula`, `dHamiltonian2Dv_eq_zero_iff_control_formula`
  and pull-in identities `dHamiltonian1Du_ae_eq_pullIn`, `dHamiltonian2Dv_ae_eq_pullIn`.
- `\label{eq:4.19}`, `\label{rmk:4.30}`:
  `IsHamiltonianSystem1Solution`, `IsHamiltonianSystem2Solution`, `IsUnifiedHamiltonianSolution`,
  `isUnifiedHamiltonianSolution_iff_coupled`,
  `isOpenLoopNashEquilibrium_iff_exists_unifiedHamiltonian`, and
  `isOpenLoopNashEquilibrium_of_isUnifiedHamiltonianSolution`.

## Formalization Notes

In `\label{eq:4.2}`, the linear control term of Player 2's Hamiltonian is printed as
$\langle \sigma_k, v_k \rangle$ (where $\sigma_k \in \mathbb{R}^n$ is the diffusion inhomogeneity),
whereas Player 2's running linear control weight is $\theta_k \in \mathbb{R}^l$ as in
`\label{eq:2.5}` and `\label{eq:4.8}`; `hamiltonian2` uses `G.θ k ω`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-! ### Section 1: Hamiltonian functions and partial derivatives -/

section Hamiltonians

/-- Player 1's stochastic Hamiltonian evaluated at time step `k` on processes `(x, u, v, y1)`. -/
noncomputable def hamiltonian1 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (v : Fin N → Ω → (Fin l → ℝ)) (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) : ℝ :=
  μ[fun ω' ↦
    y1 k.succ ω' ⬝ᵥ (G.A k ω' *ᵥ x k.castSucc ω' + G.B k ω' *ᵥ u k ω' + G.C k ω' *ᵥ v k ω') +
    (G.noise k ω' • y1 k.succ ω') ⬝ᵥ
      (G.D k ω' *ᵥ x k.castSucc ω' + G.E k ω' *ᵥ u k ω' + G.F k ω' *ᵥ v k ω') |
    G.filtration k.castSucc] ω +
    (1 / 2 : ℝ) * ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω) +
    (1 / 2 : ℝ) * ((G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω) +
    ((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ x k.castSucc ω + G.q k ω ⬝ᵥ x k.castSucc ω + G.ρ k ω ⬝ᵥ u k ω

/-- Definitional unfolding of `hamiltonian1`. -/
theorem hamiltonian1_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (v : Fin N → Ω → (Fin l → ℝ)) (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) :
    hamiltonian1 G μ k x u v y1 ω =
      μ[fun ω' ↦
        y1 k.succ ω' ⬝ᵥ (G.A k ω' *ᵥ x k.castSucc ω' + G.B k ω' *ᵥ u k ω' + G.C k ω' *ᵥ v k ω') +
        (G.noise k ω' • y1 k.succ ω') ⬝ᵥ
          (G.D k ω' *ᵥ x k.castSucc ω' + G.E k ω' *ᵥ u k ω' + G.F k ω' *ᵥ v k ω') |
        G.filtration k.castSucc] ω +
        (1 / 2 : ℝ) * ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω) +
        (1 / 2 : ℝ) * ((G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω) +
        ((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ x k.castSucc ω +
        G.q k ω ⬝ᵥ x k.castSucc ω + G.ρ k ω ⬝ᵥ u k ω := by rfl

/-- Player 2's stochastic Hamiltonian evaluated at time step `k` on processes `(x, u, v, y2)`. -/
noncomputable def hamiltonian2 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (v : Fin N → Ω → (Fin l → ℝ)) (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) : ℝ :=
  μ[fun ω' ↦
    y2 k.succ ω' ⬝ᵥ (G.A k ω' *ᵥ x k.castSucc ω' + G.B k ω' *ᵥ u k ω' + G.C k ω' *ᵥ v k ω') +
    (G.noise k ω' • y2 k.succ ω') ⬝ᵥ
      (G.D k ω' *ᵥ x k.castSucc ω' + G.E k ω' *ᵥ u k ω' + G.F k ω' *ᵥ v k ω') |
    G.filtration k.castSucc] ω +
    (1 / 2 : ℝ) * ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω) +
    (1 / 2 : ℝ) * ((G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω) +
    ((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ x k.castSucc ω + G.p k ω ⬝ᵥ x k.castSucc ω + G.θ k ω ⬝ᵥ v k ω

/-- Definitional unfolding of `hamiltonian2`. -/
theorem hamiltonian2_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (v : Fin N → Ω → (Fin l → ℝ)) (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) :
    hamiltonian2 G μ k x u v y2 ω =
      μ[fun ω' ↦
        y2 k.succ ω' ⬝ᵥ (G.A k ω' *ᵥ x k.castSucc ω' + G.B k ω' *ᵥ u k ω' + G.C k ω' *ᵥ v k ω') +
        (G.noise k ω' • y2 k.succ ω') ⬝ᵥ
          (G.D k ω' *ᵥ x k.castSucc ω' + G.E k ω' *ᵥ u k ω' + G.F k ω' *ᵥ v k ω') |
        G.filtration k.castSucc] ω +
        (1 / 2 : ℝ) * ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω) +
        (1 / 2 : ℝ) * ((G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω) +
        ((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ x k.castSucc ω +
        G.p k ω ⬝ᵥ x k.castSucc ω + G.θ k ω ⬝ᵥ v k ω := by rfl

/-- Pointwise form of Player 1's Hamiltonian as a function of state and control vectors
`(xv, uv, vv)`, given the conditional-expectation vectors `(ey, eyw)`. -/
noncomputable def hamiltonian1Pointwise (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω)
    (ey eyw : Fin n → ℝ) (xv : Fin n → ℝ) (uv : Fin m → ℝ) (vv : Fin l → ℝ) : ℝ :=
  ey ⬝ᵥ (G.A k ω *ᵥ xv + G.B k ω *ᵥ uv + G.C k ω *ᵥ vv) +
    eyw ⬝ᵥ (G.D k ω *ᵥ xv + G.E k ω *ᵥ uv + G.F k ω *ᵥ vv) +
    (1 / 2 : ℝ) * ((G.Q k ω *ᵥ xv) ⬝ᵥ xv) + (1 / 2 : ℝ) * ((G.R k ω *ᵥ uv) ⬝ᵥ uv) +
    ((G.L k ω)ᵀ *ᵥ uv) ⬝ᵥ xv + G.q k ω ⬝ᵥ xv + G.ρ k ω ⬝ᵥ uv

/-- Definitional unfolding of `hamiltonian1Pointwise`. -/
theorem hamiltonian1Pointwise_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω)
    (ey eyw : Fin n → ℝ) (xv : Fin n → ℝ) (uv : Fin m → ℝ) (vv : Fin l → ℝ) :
    hamiltonian1Pointwise G k ω ey eyw xv uv vv =
      ey ⬝ᵥ (G.A k ω *ᵥ xv + G.B k ω *ᵥ uv + G.C k ω *ᵥ vv) +
        eyw ⬝ᵥ (G.D k ω *ᵥ xv + G.E k ω *ᵥ uv + G.F k ω *ᵥ vv) +
        (1 / 2 : ℝ) * ((G.Q k ω *ᵥ xv) ⬝ᵥ xv) + (1 / 2 : ℝ) * ((G.R k ω *ᵥ uv) ⬝ᵥ uv) +
        ((G.L k ω)ᵀ *ᵥ uv) ⬝ᵥ xv + G.q k ω ⬝ᵥ xv + G.ρ k ω ⬝ᵥ uv := by rfl

/-- Pointwise form of Player 2's Hamiltonian as a function of state and control vectors
`(xv, uv, vv)`, given the conditional-expectation vectors `(ey, eyw)`. -/
noncomputable def hamiltonian2Pointwise (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω)
    (ey eyw : Fin n → ℝ) (xv : Fin n → ℝ) (uv : Fin m → ℝ) (vv : Fin l → ℝ) : ℝ :=
  ey ⬝ᵥ (G.A k ω *ᵥ xv + G.B k ω *ᵥ uv + G.C k ω *ᵥ vv) +
    eyw ⬝ᵥ (G.D k ω *ᵥ xv + G.E k ω *ᵥ uv + G.F k ω *ᵥ vv) +
    (1 / 2 : ℝ) * ((G.P k ω *ᵥ xv) ⬝ᵥ xv) + (1 / 2 : ℝ) * ((G.S k ω *ᵥ vv) ⬝ᵥ vv) +
    ((G.M k ω)ᵀ *ᵥ vv) ⬝ᵥ xv + G.p k ω ⬝ᵥ xv + G.θ k ω ⬝ᵥ vv

/-- Definitional unfolding of `hamiltonian2Pointwise`. -/
theorem hamiltonian2Pointwise_def (G : LinearQuadraticGame Ω mΩ N n m l) (k : Fin N) (ω : Ω)
    (ey eyw : Fin n → ℝ) (xv : Fin n → ℝ) (uv : Fin m → ℝ) (vv : Fin l → ℝ) :
    hamiltonian2Pointwise G k ω ey eyw xv uv vv =
      ey ⬝ᵥ (G.A k ω *ᵥ xv + G.B k ω *ᵥ uv + G.C k ω *ᵥ vv) +
        eyw ⬝ᵥ (G.D k ω *ᵥ xv + G.E k ω *ᵥ uv + G.F k ω *ᵥ vv) +
        (1 / 2 : ℝ) * ((G.P k ω *ᵥ xv) ⬝ᵥ xv) + (1 / 2 : ℝ) * ((G.S k ω *ᵥ vv) ⬝ᵥ vv) +
        ((G.M k ω)ᵀ *ᵥ vv) ⬝ᵥ xv + G.p k ω ⬝ᵥ xv + G.θ k ω ⬝ᵥ vv := by rfl

/-- Almost-sure equivalence between Player 1's stochastic Hamiltonian `hamiltonian1` and its
pulled-out pointwise quadratic form `hamiltonian1Pointwise`. -/
theorem hamiltonian1_ae_eq_pointwise {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l} (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) {x y1 : Fin (N + 1) → Ω → (Fin n → ℝ)}
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hx : IsAdmissibleState G.filtration μ x) (hu : IsAdmissibleU G μ u)
    (hv : IsAdmissibleV G μ v) (hy1 : IsAdmissibleState G.filtration μ y1) :
    hamiltonian1 G μ k x u v y1 =ᵐ[μ] fun ω ↦
      hamiltonian1Pointwise G k ω (μ[y1 k.succ | G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω)
        (x k.castSucc ω) (u k ω) (v k ω) :=
  (condExp_hamiltonian_core_ae hw h21 k hx hu hv hy1).mono fun ω hω ↦ by
    dsimp only at hω ⊢; rw [hamiltonian1_def, hamiltonian1Pointwise_def, hω]

/-- Almost-sure equivalence between Player 2's stochastic Hamiltonian `hamiltonian2` and its
pulled-out pointwise quadratic form `hamiltonian2Pointwise`. -/
theorem hamiltonian2_ae_eq_pointwise {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l} (hw : UnitCondVarNoise μ G)
    (h21 : AdmissibleStateCoeffs μ G) (k : Fin N) {x y2 : Fin (N + 1) → Ω → (Fin n → ℝ)}
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hx : IsAdmissibleState G.filtration μ x) (hu : IsAdmissibleU G μ u)
    (hv : IsAdmissibleV G μ v) (hy2 : IsAdmissibleState G.filtration μ y2) :
    hamiltonian2 G μ k x u v y2 =ᵐ[μ] fun ω ↦
      hamiltonian2Pointwise G k ω (μ[y2 k.succ | G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω)
        (x k.castSucc ω) (u k ω) (v k ω) :=
  (condExp_hamiltonian_core_ae hw h21 k hx hu hv hy2).mono fun ω hω ↦ by
    dsimp only at hω ⊢; rw [hamiltonian2_def, hamiltonian2Pointwise_def, hω]

/-- State partial gradient $\partial_x H_1$ of Player 1's Hamiltonian. -/
noncomputable def dHamiltonian1Dx (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) : Fin n → ℝ :=
  let mk := G.filtration k.castSucc
  (G.A k ω)ᵀ *ᵥ μ[y1 k.succ | mk] ω + (G.D k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | mk] ω +
    G.Q k ω *ᵥ x k.castSucc ω + (G.L k ω)ᵀ *ᵥ u k ω + G.q k ω

/-- Definitional unfolding of `dHamiltonian1Dx`. -/
theorem dHamiltonian1Dx_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) :
    let mk := G.filtration k.castSucc
    dHamiltonian1Dx G μ k x u y1 ω =
      (G.A k ω)ᵀ *ᵥ μ[y1 k.succ | mk] ω +
        (G.D k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | mk] ω +
        G.Q k ω *ᵥ x k.castSucc ω + (G.L k ω)ᵀ *ᵥ u k ω + G.q k ω := by rfl

/-- Control partial gradient $\partial_u H_1$ of Player 1's Hamiltonian. -/
noncomputable def dHamiltonian1Du (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) : Fin m → ℝ :=
  let mk := G.filtration k.castSucc
  (G.B k ω)ᵀ *ᵥ μ[y1 k.succ | mk] ω + (G.E k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | mk] ω +
    G.L k ω *ᵥ x k.castSucc ω + G.R k ω *ᵥ u k ω + G.ρ k ω

/-- Definitional unfolding of `dHamiltonian1Du`. -/
theorem dHamiltonian1Du_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) :
    let mk := G.filtration k.castSucc
    dHamiltonian1Du G μ k x u y1 ω =
      (G.B k ω)ᵀ *ᵥ μ[y1 k.succ | mk] ω +
        (G.E k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | mk] ω +
        G.L k ω *ᵥ x k.castSucc ω + G.R k ω *ᵥ u k ω + G.ρ k ω := by rfl

/-- State partial gradient $\partial_x H_2$ of Player 2's Hamiltonian. -/
noncomputable def dHamiltonian2Dx (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) : Fin n → ℝ :=
  let mk := G.filtration k.castSucc
  (G.A k ω)ᵀ *ᵥ μ[y2 k.succ | mk] ω + (G.D k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | mk] ω +
    G.P k ω *ᵥ x k.castSucc ω + (G.M k ω)ᵀ *ᵥ v k ω + G.p k ω

/-- Definitional unfolding of `dHamiltonian2Dx`. -/
theorem dHamiltonian2Dx_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) :
    let mk := G.filtration k.castSucc
    dHamiltonian2Dx G μ k x v y2 ω =
      (G.A k ω)ᵀ *ᵥ μ[y2 k.succ | mk] ω +
        (G.D k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | mk] ω +
        G.P k ω *ᵥ x k.castSucc ω + (G.M k ω)ᵀ *ᵥ v k ω + G.p k ω := by rfl

/-- Control partial gradient $\partial_v H_2$ of Player 2's Hamiltonian. -/
noncomputable def dHamiltonian2Dv (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) : Fin l → ℝ :=
  let mk := G.filtration k.castSucc
  (G.C k ω)ᵀ *ᵥ μ[y2 k.succ | mk] ω + (G.F k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | mk] ω +
    G.M k ω *ᵥ x k.castSucc ω + G.S k ω *ᵥ v k ω + G.θ k ω

/-- Definitional unfolding of `dHamiltonian2Dv`. -/
theorem dHamiltonian2Dv_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) :
    let mk := G.filtration k.castSucc
    dHamiltonian2Dv G μ k x v y2 ω =
      (G.C k ω)ᵀ *ᵥ μ[y2 k.succ | mk] ω +
        (G.F k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | mk] ω +
        G.M k ω *ᵥ x k.castSucc ω + G.S k ω *ᵥ v k ω + G.θ k ω := by rfl

private theorem dotProduct_mulVec_eq_transpose {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (y : Fin d₁ → ℝ) (z : Fin d₂ → ℝ) :
    y ⬝ᵥ (M *ᵥ z) = (Mᵀ *ᵥ y) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem hasDerivAt_quad_poly (a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * b + t ^ 2 * c) b 0 := by
  have hd := (((hasDerivAt_const (0 : ℝ) a).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c))
  simpa using hd

private theorem half_quadForm_add_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = A) (a b : Fin d → ℝ) (t : ℝ) :
    (1 / 2 : ℝ) * ((A *ᵥ (a + t • b)) ⬝ᵥ (a + t • b)) =
      (1 / 2 : ℝ) * ((A *ᵥ a) ⬝ᵥ a) + t * ((A *ᵥ a) ⬝ᵥ b) +
        t ^ 2 * ((1 / 2 : ℝ) * ((A *ᵥ b) ⬝ᵥ b)) := by
  have hsymm : (A *ᵥ b) ⬝ᵥ a = (A *ᵥ a) ⬝ᵥ b := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm]
  ring

private theorem hasDerivAt_ham_x_core {d₁ d₂ : ℕ}
    (A D Q : Matrix (Fin d₁) (Fin d₁) ℝ) (L : Matrix (Fin d₂) (Fin d₁) ℝ)
    (ey eyw q x dx c₁ c₂ : Fin d₁ → ℝ) (u : Fin d₂ → ℝ) (c₀ : ℝ) (hQ : Qᵀ = Q) :
    HasDerivAt
      (fun t : ℝ ↦
        ey ⬝ᵥ (A *ᵥ (x + t • dx) + c₁) + eyw ⬝ᵥ (D *ᵥ (x + t • dx) + c₂) +
        (1 / 2 : ℝ) * ((Q *ᵥ (x + t • dx)) ⬝ᵥ (x + t • dx)) +
        ((Lᵀ *ᵥ u) ⬝ᵥ (x + t • dx)) + q ⬝ᵥ (x + t • dx) + c₀)
      ((Aᵀ *ᵥ ey + Dᵀ *ᵥ eyw + Q *ᵥ x + Lᵀ *ᵥ u + q) ⬝ᵥ dx) 0 := by
  have hA := dotProduct_mulVec_eq_transpose A ey dx
  have hD := dotProduct_mulVec_eq_transpose D eyw dx
  refine (hasDerivAt_quad_poly
    (ey ⬝ᵥ (A *ᵥ x + c₁) + eyw ⬝ᵥ (D *ᵥ x + c₂) + (1 / 2 : ℝ) * ((Q *ᵥ x) ⬝ᵥ x) +
      ((Lᵀ *ᵥ u) ⬝ᵥ x) + q ⬝ᵥ x + c₀)
    ((Aᵀ *ᵥ ey + Dᵀ *ᵥ eyw + Q *ᵥ x + Lᵀ *ᵥ u + q) ⬝ᵥ dx)
    ((1 / 2 : ℝ) * ((Q *ᵥ dx) ⬝ᵥ dx))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [half_quadForm_add_smul hQ]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hA, hD]
  ring

private theorem hasDerivAt_ham_u_core {d₁ d₂ : ℕ}
    (B E : Matrix (Fin d₁) (Fin d₂) ℝ) (L : Matrix (Fin d₂) (Fin d₁) ℝ)
    (R : Matrix (Fin d₂) (Fin d₂) ℝ) (ey eyw x c₁ c₂ : Fin d₁ → ℝ)
    (ρ u du : Fin d₂ → ℝ) (c₀ : ℝ) (hR : Rᵀ = R) :
    HasDerivAt
      (fun t : ℝ ↦
        ey ⬝ᵥ (B *ᵥ (u + t • du) + c₁) + eyw ⬝ᵥ (E *ᵥ (u + t • du) + c₂) +
        (1 / 2 : ℝ) * ((R *ᵥ (u + t • du)) ⬝ᵥ (u + t • du)) +
        ((Lᵀ *ᵥ (u + t • du)) ⬝ᵥ x) + ρ ⬝ᵥ (u + t • du) + c₀)
      ((Bᵀ *ᵥ ey + Eᵀ *ᵥ eyw + L *ᵥ x + R *ᵥ u + ρ) ⬝ᵥ du) 0 := by
  have hB := dotProduct_mulVec_eq_transpose B ey du
  have hE := dotProduct_mulVec_eq_transpose E eyw du
  have hL : (Lᵀ *ᵥ du) ⬝ᵥ x = (L *ᵥ x) ⬝ᵥ du := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  refine (hasDerivAt_quad_poly
    (ey ⬝ᵥ (B *ᵥ u + c₁) + eyw ⬝ᵥ (E *ᵥ u + c₂) + (1 / 2 : ℝ) * ((R *ᵥ u) ⬝ᵥ u) +
      ((Lᵀ *ᵥ u) ⬝ᵥ x) + ρ ⬝ᵥ u + c₀)
    ((Bᵀ *ᵥ ey + Eᵀ *ᵥ eyw + L *ᵥ x + R *ᵥ u + ρ) ⬝ᵥ du)
    ((1 / 2 : ℝ) * ((R *ᵥ du) ⬝ᵥ du))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [half_quadForm_add_smul hR]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hB, hE, hL]
  ring

/-- Directional derivative of Player 1's pointwise Hamiltonian in the state variable coincides with
the inner product against `dHamiltonian1Dx`. -/
theorem hasDerivAt_hamiltonian1_x (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ))
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) (dx : Fin n → ℝ)
    (hQ : (G.Q k ω)ᵀ = G.Q k ω) :
    HasDerivAt
      (fun t : ℝ ↦ hamiltonian1Pointwise G k ω
        (μ[y1 k.succ | G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω)
        (x k.castSucc ω + t • dx) (u k ω) (v k ω))
      (dHamiltonian1Dx G μ k x u y1 ω ⬝ᵥ dx) 0 := by
  let mk := G.filtration k.castSucc
  have h := hasDerivAt_ham_x_core (G.A k ω) (G.D k ω) (G.Q k ω) (G.L k ω)
    (μ[y1 k.succ | mk] ω) (μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | mk] ω)
    (G.q k ω) (x k.castSucc ω) dx (G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω)
    (G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω) (u k ω)
    ((1 / 2 : ℝ) * ((G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω) + G.ρ k ω ⬝ᵥ u k ω) hQ
  rw [dHamiltonian1Dx_def]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hamiltonian1Pointwise_def, add_assoc (G.A k ω *ᵥ _), add_assoc (G.D k ω *ᵥ _)]
  ring

/-- Directional derivative of Player 1's pointwise Hamiltonian in Player 1's control coincides with
the inner product against `dHamiltonian1Du`. -/
theorem hasDerivAt_hamiltonian1_u (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ))
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) (du : Fin m → ℝ)
    (hR : (G.R k ω)ᵀ = G.R k ω) :
    HasDerivAt
      (fun t : ℝ ↦ hamiltonian1Pointwise G k ω
        (μ[y1 k.succ | G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω)
        (x k.castSucc ω) (u k ω + t • du) (v k ω))
      (dHamiltonian1Du G μ k x u y1 ω ⬝ᵥ du) 0 := by
  let mk := G.filtration k.castSucc
  have h := hasDerivAt_ham_u_core (G.B k ω) (G.E k ω) (G.L k ω) (G.R k ω)
    (μ[y1 k.succ | mk] ω) (μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | mk] ω)
    (x k.castSucc ω) (G.A k ω *ᵥ x k.castSucc ω + G.C k ω *ᵥ v k ω)
    (G.D k ω *ᵥ x k.castSucc ω + G.F k ω *ᵥ v k ω) (G.ρ k ω) (u k ω) du
    ((1 / 2 : ℝ) * ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω) + G.q k ω ⬝ᵥ x k.castSucc ω) hR
  rw [dHamiltonian1Du_def]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hamiltonian1Pointwise_def,
    show G.A k ω *ᵥ x k.castSucc ω + G.B k ω *ᵥ (u k ω + t • du) + G.C k ω *ᵥ v k ω =
      G.B k ω *ᵥ (u k ω + t • du) + (G.A k ω *ᵥ x k.castSucc ω + G.C k ω *ᵥ v k ω) by abel,
    show G.D k ω *ᵥ x k.castSucc ω + G.E k ω *ᵥ (u k ω + t • du) + G.F k ω *ᵥ v k ω =
      G.E k ω *ᵥ (u k ω + t • du) + (G.D k ω *ᵥ x k.castSucc ω + G.F k ω *ᵥ v k ω) by abel]
  ring

/-- Directional derivative of Player 2's pointwise Hamiltonian in the state variable coincides with
the inner product against `dHamiltonian2Dx`. -/
theorem hasDerivAt_hamiltonian2_x (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ))
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) (dx : Fin n → ℝ)
    (hP : (G.P k ω)ᵀ = G.P k ω) :
    HasDerivAt
      (fun t : ℝ ↦ hamiltonian2Pointwise G k ω
        (μ[y2 k.succ | G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω)
        (x k.castSucc ω + t • dx) (u k ω) (v k ω))
      (dHamiltonian2Dx G μ k x v y2 ω ⬝ᵥ dx) 0 := by
  let mk := G.filtration k.castSucc
  have h := hasDerivAt_ham_x_core (G.A k ω) (G.D k ω) (G.P k ω) (G.M k ω)
    (μ[y2 k.succ | mk] ω) (μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | mk] ω)
    (G.p k ω) (x k.castSucc ω) dx (G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω)
    (G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω) (v k ω)
    ((1 / 2 : ℝ) * ((G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω) + G.θ k ω ⬝ᵥ v k ω) hP
  rw [dHamiltonian2Dx_def]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hamiltonian2Pointwise_def, add_assoc (G.A k ω *ᵥ _), add_assoc (G.D k ω *ᵥ _)]
  ring

/-- Directional derivative of Player 2's pointwise Hamiltonian in Player 2's control coincides with
the inner product against `dHamiltonian2Dv`. -/
theorem hasDerivAt_hamiltonian2_v (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (k : Fin N) (x : Fin (N + 1) → Ω → (Fin n → ℝ))
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) (ω : Ω) (dv : Fin l → ℝ)
    (hS : (G.S k ω)ᵀ = G.S k ω) :
    HasDerivAt
      (fun t : ℝ ↦ hamiltonian2Pointwise G k ω
        (μ[y2 k.succ | G.filtration k.castSucc] ω)
        (μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω)
        (x k.castSucc ω) (u k ω) (v k ω + t • dv))
      (dHamiltonian2Dv G μ k x v y2 ω ⬝ᵥ dv) 0 := by
  let mk := G.filtration k.castSucc
  have h := hasDerivAt_ham_u_core (G.C k ω) (G.F k ω) (G.M k ω) (G.S k ω)
    (μ[y2 k.succ | mk] ω) (μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | mk] ω)
    (x k.castSucc ω) (G.A k ω *ᵥ x k.castSucc ω + G.B k ω *ᵥ u k ω)
    (G.D k ω *ᵥ x k.castSucc ω + G.E k ω *ᵥ u k ω) (G.θ k ω) (v k ω) dv
    ((1 / 2 : ℝ) * ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω) + G.p k ω ⬝ᵥ x k.castSucc ω) hS
  rw [dHamiltonian2Dv_def]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hamiltonian2Pointwise_def,
    show G.A k ω *ᵥ x k.castSucc ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ (v k ω + t • dv) =
      G.C k ω *ᵥ (v k ω + t • dv) + (G.A k ω *ᵥ x k.castSucc ω + G.B k ω *ᵥ u k ω) by abel,
    show G.D k ω *ᵥ x k.castSucc ω + G.E k ω *ᵥ u k ω + G.F k ω *ᵥ (v k ω + t • dv) =
      G.F k ω *ᵥ (v k ω + t • dv) + (G.D k ω *ᵥ x k.castSucc ω + G.E k ω *ᵥ u k ω) by abel]
  ring

end Hamiltonians

/-! ### Section 2: Adjoint backward stochastic difference equations -/

section AdjointBSDE

private theorem stronglyMeasurable_transpose {ι κ : Type*} [Finite ι] [Finite κ]
    {m0 : MeasurableSpace Ω} {A : Ω → Matrix ι κ ℝ} (hA : StronglyMeasurable[m0] A) :
    StronglyMeasurable[m0] (fun ω ↦ (A ω)ᵀ) :=
  stronglyMeasurable_matrix_iff.mpr fun j i ↦ (stronglyMeasurable_matrix_iff.mp hA) i j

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

private theorem linear_comb_regularity {d₀ d₁ d₂ : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m0 : MeasurableSpace Ω} (hm0 : m0 ≤ mΩ) {w_noise : Ω → ℝ}
    (hw : HasUnitCondVar μ m0 w_noise)
    {M₁ M₂ : Ω → Matrix (Fin d₁) (Fin d₀) ℝ}
    {M₃ : Ω → Matrix (Fin d₀) (Fin d₁) ℝ} {M₄ : Ω → Matrix (Fin d₀) (Fin d₂) ℝ}
    {y a : Ω → Fin d₁ → ℝ} {b : Ω → Fin d₂ → ℝ} {c : Ω → Fin d₀ → ℝ}
    (hM1 : StronglyMeasurable[m0] M₁ ∧ MemLp M₁ ∞ μ)
    (hM2 : StronglyMeasurable[m0] M₂ ∧ MemLp M₂ ∞ μ)
    (hM3 : StronglyMeasurable[m0] M₃ ∧ MemLp M₃ ∞ μ)
    (hM4 : StronglyMeasurable[m0] M₄ ∧ MemLp M₄ ∞ μ)
    (hy : MemLp y 2 μ) (ha : StronglyMeasurable[m0] a ∧ MemLp a 2 μ)
    (hb : StronglyMeasurable[m0] b ∧ MemLp b 2 μ)
    (hc : StronglyMeasurable[m0] c ∧ MemLp c 2 μ) :
    let f : Ω → Fin d₀ → ℝ := fun ω ↦
      (M₁ ω)ᵀ *ᵥ μ[y | m0] ω + (M₂ ω)ᵀ *ᵥ μ[fun ω' ↦ w_noise ω' • y ω' | m0] ω +
      M₃ ω *ᵥ a ω + M₄ ω *ᵥ b ω + c ω
    StronglyMeasurable[m0] f ∧ MemLp f 2 μ := by
  have hey_lp := hy.condExp (m := m0) one_le_two
  have heyw_lp := hw.memLp_two_condExp_smul_pi hm0 hy
  refine ⟨((((stronglyMeasurable_mulVec (stronglyMeasurable_transpose hM1.1)
      stronglyMeasurable_condExp).add
    (stronglyMeasurable_mulVec (stronglyMeasurable_transpose hM2.1)
      stronglyMeasurable_condExp)).add
    (stronglyMeasurable_mulVec hM3.1 ha.1)).add
    (stronglyMeasurable_mulVec hM4.1 hb.1)).add hc.1, ?_⟩
  exact ((((hM1.2.transpose_matrix.mulVec_of_memLp_top_memLp_two hey_lp).add
    (hM2.2.transpose_matrix.mulVec_of_memLp_top_memLp_two heyw_lp)).add
    (hM3.2.mulVec_of_memLp_top_memLp_two ha.2)).add
    (hM4.2.mulVec_of_memLp_top_memLp_two hb.2)).add hc.2

/-- Predicate stating that `y1` solves Player 1's adjoint backward stochastic difference equation
associated with `(x, u)`. -/
def IsAdjoint1Solution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) : Prop :=
  IsAdmissibleState G.filtration μ y1 ∧
  y1 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ∧
  ∀ k : Fin N, y1 k.castSucc =ᵐ[μ] dHamiltonian1Dx G μ k x u y1

@[simp]
theorem isAdjoint1Solution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {u : Fin N → Ω → (Fin m → ℝ)}
    {y1 : Fin (N + 1) → Ω → (Fin n → ℝ)} :
    IsAdjoint1Solution G μ x u y1 ↔
      IsAdmissibleState G.filtration μ y1 ∧
      y1 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ∧
      ∀ k : Fin N, y1 k.castSucc =ᵐ[μ] dHamiltonian1Dx G μ k x u y1 :=
  Iff.rfl

/-- Predicate stating that `y2` solves Player 2's adjoint backward stochastic difference equation
associated with `(x, v)`. -/
def IsAdjoint2Solution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) : Prop :=
  IsAdmissibleState G.filtration μ y2 ∧
  y2 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) ∧
  ∀ k : Fin N, y2 k.castSucc =ᵐ[μ] dHamiltonian2Dx G μ k x v y2

@[simp]
theorem isAdjoint2Solution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {y2 : Fin (N + 1) → Ω → (Fin n → ℝ)} :
    IsAdjoint2Solution G μ x v y2 ↔
      IsAdmissibleState G.filtration μ y2 ∧
      y2 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) ∧
      ∀ k : Fin N, y2 k.castSucc =ᵐ[μ] dHamiltonian2Dx G μ k x v y2 :=
  Iff.rfl

/-- Backward-recursive solution to Player 1's adjoint equation. -/
noncomputable def adjointProcess1 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ)) :
    Fin (N + 1) → Ω → (Fin n → ℝ) :=
  Fin.reverseInduction
    (fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω)
    (fun k next ω ↦
      let mk := G.filtration k.castSucc
      (G.A k ω)ᵀ *ᵥ μ[next | mk] ω + (G.D k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • next ω' | mk] ω +
        G.Q k ω *ᵥ x k.castSucc ω + (G.L k ω)ᵀ *ᵥ u k ω + G.q k ω)

/-- Terminal value of `adjointProcess1`. -/
@[simp] theorem adjointProcess1_last (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ)) (ω : Ω) :
    adjointProcess1 G μ x u (Fin.last N) ω = G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω := by
  simp [adjointProcess1]

/-- One-step backward recurrence satisfied pointwise by `adjointProcess1`. -/
@[simp] theorem adjointProcess1_castSucc (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ)) (k : Fin N) (ω : Ω) :
    adjointProcess1 G μ x u k.castSucc ω =
      dHamiltonian1Dx G μ k x u (adjointProcess1 G μ x u) ω := by
  simp [adjointProcess1, dHamiltonian1Dx_def]

/-- Backward-recursive solution to Player 2's adjoint equation. -/
noncomputable def adjointProcess2 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    Fin (N + 1) → Ω → (Fin n → ℝ) :=
  Fin.reverseInduction (fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) fun k next ω ↦
    let mk := G.filtration k.castSucc
    (G.A k ω)ᵀ *ᵥ μ[next | mk] ω + (G.D k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • next ω' | mk] ω +
      G.P k ω *ᵥ x k.castSucc ω + (G.M k ω)ᵀ *ᵥ v k ω + G.p k ω

/-- Terminal value of `adjointProcess2`. -/
@[simp] theorem adjointProcess2_last (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    adjointProcess2 G μ x v (Fin.last N) ω = G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω := by
  simp [adjointProcess2]

/-- One-step backward recurrence satisfied pointwise by `adjointProcess2`. -/
@[simp] theorem adjointProcess2_castSucc (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (k : Fin N) (ω : Ω) :
    adjointProcess2 G μ x v k.castSucc ω =
      dHamiltonian2Dx G μ k x v (adjointProcess2 G μ x v) ω := by
  simp [adjointProcess2, dHamiltonian2Dx_def]

/-- Under unit conditional variance noise and admissible state and cost coefficients,
`adjointProcess1` is an admissible solution to Player 1's adjoint equation. -/
theorem adjointProcess1_isAdjoint1Solution {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {u : Fin N → Ω → (Fin m → ℝ)}
    (hx : IsAdmissibleState G.filtration μ x) (hu : IsAdmissibleU G μ u) :
    IsAdjoint1Solution G μ x u (adjointProcess1 G μ x u) := by
  have hx' := isAdmissibleState_iff.mp hx
  have hu' := isAdmissibleU_iff.mp hu
  have ⟨hGN, _, hgN, _, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  refine isAdjoint1Solution_iff.mpr
    ⟨?_, Filter.EventuallyEq.of_eq (funext (adjointProcess1_last G μ x u)),
      fun k ↦ Filter.EventuallyEq.of_eq (funext (adjointProcess1_castSucc G μ x u k))⟩
  refine isAdmissibleState_iff.mpr fun k ↦ Fin.reverseInduction ?_ ?_ k
  · rw [show adjointProcess1 G μ x u (Fin.last N) =
        fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω from funext (adjointProcess1_last G μ x u)]
    exact ⟨(stronglyMeasurable_mulVec hGN.1 (hx' (Fin.last N)).1).add hgN.1,
      (hGN.2.1.mulVec_of_memLp_top_memLp_two (hx' (Fin.last N)).2).add hgN.2⟩
  · intro j ih
    have ⟨hA, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 j
    have ⟨hQ, _, hL, _, _, _, hq, _, _, _⟩ := hrun j
    rw [funext (adjointProcess1_castSucc G μ x u j),
      funext (dHamiltonian1Dx_def G μ j x u (adjointProcess1 G μ x u))]
    exact linear_comb_regularity (G.filtration.le j.castSucc) (hw.hasUnitCondVar j) hA hD
      ⟨hQ.1, hQ.2.1⟩ ⟨stronglyMeasurable_transpose hL.1, hL.2.transpose_matrix⟩
      ih.2 (hx' j.castSucc) (hu' j) hq

/-- Under unit conditional variance noise and admissible state and cost coefficients,
`adjointProcess2` is an admissible solution to Player 2's adjoint equation. -/
theorem adjointProcess2_isAdjoint2Solution {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hx : IsAdmissibleState G.filtration μ x) (hv : IsAdmissibleV G μ v) :
    IsAdjoint2Solution G μ x v (adjointProcess2 G μ x v) := by
  have hx' := isAdmissibleState_iff.mp hx
  have hv' := isAdmissibleV_iff.mp hv
  have ⟨_, hHN, _, hhN, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  refine isAdjoint2Solution_iff.mpr
    ⟨?_, Filter.EventuallyEq.of_eq (funext (adjointProcess2_last G μ x v)),
      fun k ↦ Filter.EventuallyEq.of_eq (funext (adjointProcess2_castSucc G μ x v k))⟩
  refine isAdmissibleState_iff.mpr fun k ↦ Fin.reverseInduction ?_ ?_ k
  · rw [show adjointProcess2 G μ x v (Fin.last N) =
        fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω from funext (adjointProcess2_last G μ x v)]
    exact ⟨(stronglyMeasurable_mulVec hHN.1 (hx' (Fin.last N)).1).add hhN.1,
      (hHN.2.1.mulVec_of_memLp_top_memLp_two (hx' (Fin.last N)).2).add hhN.2⟩
  · intro j ih
    have ⟨hA, hD, _, _, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 j
    have ⟨_, hP, _, hM, _, _, _, hp, _, _⟩ := hrun j
    rw [funext (adjointProcess2_castSucc G μ x v j),
      funext (dHamiltonian2Dx_def G μ j x v (adjointProcess2 G μ x v))]
    exact linear_comb_regularity (G.filtration.le j.castSucc) (hw.hasUnitCondVar j) hA hD
      ⟨hP.1, hP.2.1⟩ ⟨stronglyMeasurable_transpose hM.1, hM.2.transpose_matrix⟩
      ih.2 (hx' j.castSucc) (hv' j) hp

/-- Any two solutions to Player 1's adjoint equation agree almost everywhere at every time step. -/
theorem isAdjoint1Solution_unique_ae {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {u : Fin N → Ω → (Fin m → ℝ)}
    {y1 y1' : Fin (N + 1) → Ω → (Fin n → ℝ)}
    (hy1 : IsAdjoint1Solution G μ x u y1) (hy1' : IsAdjoint1Solution G μ x u y1') :
    ∀ k : Fin (N + 1), y1 k =ᵐ[μ] y1' k := by
  have ⟨_, hlast1, hstep1⟩ := isAdjoint1Solution_iff.mp hy1
  have ⟨_, hlast2, hstep2⟩ := isAdjoint1Solution_iff.mp hy1'
  refine Fin.reverseInduction (hlast1.trans hlast2.symm) fun j ih ↦ ?_
  have hey := condExp_congr_ae (m := G.filtration j.castSucc) ih
  have heyw := condExp_congr_ae (m := G.filtration j.castSucc)
    (ih.mono fun ω hω ↦ congrArg (G.noise j ω • ·) hω)
  have hrhs : dHamiltonian1Dx G μ j x u y1 =ᵐ[μ] dHamiltonian1Dx G μ j x u y1' := by
    filter_upwards [hey, heyw] with ω h1 h2; rw [dHamiltonian1Dx_def, dHamiltonian1Dx_def, h1, h2]
  exact (hstep1 j).trans (hrhs.trans (hstep2 j).symm)

/-- Any two solutions to Player 2's adjoint equation agree almost everywhere at every time step. -/
theorem isAdjoint2Solution_unique_ae {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {y2 y2' : Fin (N + 1) → Ω → (Fin n → ℝ)}
    (hy2 : IsAdjoint2Solution G μ x v y2) (hy2' : IsAdjoint2Solution G μ x v y2') :
    ∀ k : Fin (N + 1), y2 k =ᵐ[μ] y2' k := by
  have ⟨_, hlast1, hstep1⟩ := isAdjoint2Solution_iff.mp hy2
  have ⟨_, hlast2, hstep2⟩ := isAdjoint2Solution_iff.mp hy2'
  refine Fin.reverseInduction (hlast1.trans hlast2.symm) fun j ih ↦ ?_
  have hey := condExp_congr_ae (m := G.filtration j.castSucc) ih
  have heyw := condExp_congr_ae (m := G.filtration j.castSucc)
    (ih.mono fun ω hω ↦ congrArg (G.noise j ω • ·) hω)
  have hrhs : dHamiltonian2Dx G μ j x v y2 =ᵐ[μ] dHamiltonian2Dx G μ j x v y2' := by
    filter_upwards [hey, heyw] with ω h1 h2; rw [dHamiltonian2Dx_def, dHamiltonian2Dx_def, h1, h2]
  exact (hstep1 j).trans (hrhs.trans (hstep2 j).symm)

end AdjointBSDE

/-! ### Section 3: Duality identities and stationarity conditions -/

section Stationarity

private theorem sum_fin_sub_telescope {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (f k.succ - f k.castSucc) = f (Fin.last K) - f 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin K, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin K, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
    rw [hcongr, ih (fun i ↦ f i.castSucc),
      show (Fin.last K).succ = Fin.last (K + 1) from Fin.ext rfl,
      show (0 : Fin (K + 1)).castSucc = (0 : Fin (K + 2)) from Fin.ext rfl]
    ring

private theorem ae_eq_zero_of_integral_dotProduct_self_eq_zero {d : ℕ} {μ : Measure Ω}
    {η : Ω → Fin d → ℝ} (hη : MemLp η 2 μ) (hint : ∫ ω, η ω ⬝ᵥ η ω ∂μ = 0) :
    η =ᵐ[μ] 0 := by
  have hnonneg : ∀ ω, 0 ≤ η ω ⬝ᵥ η ω := fun ω ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (η ω i)
  have hzero : (fun ω ↦ η ω ⬝ᵥ η ω) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg (hη.integrable_dotProduct_of_memLp_two hη)).mp hint
  filter_upwards [hzero] with ω hω
  ext i
  have hi : η ω i * η ω i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (η ω j)).mp hω i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private theorem ae_eq_zero_of_forall_admissible_sum_eq_zero {d : ℕ} {μ : Measure Ω}
    {ℱ : Filtration (Fin (N + 1)) mΩ} {η : Fin N → Ω → Fin d → ℝ}
    (hη : IsAdmissibleProcess ℱ μ η)
    (hzero : ∀ w : Fin N → Ω → Fin d → ℝ, IsAdmissibleProcess ℱ μ w →
      ∑ k : Fin N, ∫ ω, η k ω ⬝ᵥ w k ω ∂μ = 0) :
    ∀ k : Fin N, η k =ᵐ[μ] 0 := by
  intro k₀
  have hη' := isAdmissibleProcess_iff.mp hη
  let w : Fin N → Ω → Fin d → ℝ := fun k ω ↦ if k = k₀ then η k₀ ω else 0
  have hw_adm : IsAdmissibleProcess ℱ μ w := by
    refine isAdmissibleProcess_iff.mpr fun k ↦ ?_
    by_cases hk : k = k₀
    · subst hk; simpa [w] using hη' k
    · have h0 : w k = 0 := by funext ω; simp [w, hk]
      rw [h0]
      exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  have h0 := hzero w hw_adm
  have hsingle : ∑ k : Fin N, ∫ ω, η k ω ⬝ᵥ w k ω ∂μ = ∫ ω, η k₀ ω ⬝ᵥ η k₀ ω ∂μ := by
    rw [Finset.sum_eq_single k₀]
    · simp [w]
    · intro k _ hk; simp [w, hk]
    · intro hk; exact (hk (Finset.mem_univ k₀)).elim
  rw [hsingle] at h0
  exact ae_eq_zero_of_integral_dotProduct_self_eq_zero (hη' k₀).2 h0

private theorem duality_sum_eq {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {noise : Fin N → Ω → ℝ}
    {A D Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B E : Fin N → Ω → Matrix (Fin n) (Fin d) ℝ}
    {L : Fin N → Ω → Matrix (Fin d) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin d) (Fin d) ℝ}
    {GN : Ω → Matrix (Fin n) (Fin n) ℝ} {gN : Ω → Fin n → ℝ}
    {q : Fin N → Ω → Fin n → ℝ} {ρ : Fin N → Ω → Fin d → ℝ}
    {x xw y : Fin (N + 1) → Ω → Fin n → ℝ} {u w : Fin N → Ω → Fin d → ℝ}
    (hnoise : ∀ k : Fin N, HasUnitCondVar μ (ℱ k.castSucc) (noise k))
    (hA : ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (A k) ∧ MemLp (A k) ∞ μ)
    (hD : ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (D k) ∧ MemLp (D k) ∞ μ)
    (hB : ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (B k) ∧ MemLp (B k) ∞ μ)
    (hE : ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (E k) ∧ MemLp (E k) ∞ μ)
    (hGN : MemLp GN ∞ μ) (hgN : MemLp gN 2 μ)
    (hQ : ∀ k : Fin N, MemLp (Q k) ∞ μ) (hL : ∀ k : Fin N, MemLp (L k) ∞ μ)
    (hR : ∀ k : Fin N, MemLp (R k) ∞ μ)
    (hq : ∀ k : Fin N, MemLp (q k) 2 μ) (hρ : ∀ k : Fin N, MemLp (ρ k) 2 μ)
    (hx : IsAdmissibleState ℱ μ x) (hxw : IsAdmissibleState ℱ μ xw)
    (hy : IsAdmissibleState ℱ μ y)
    (hu : IsAdmissibleProcess ℱ μ u) (hw : IsAdmissibleProcess ℱ μ w)
    (hxw0 : ∀ ω, xw 0 ω = 0)
    (hxw_step : ∀ (k : Fin N) (ω : Ω), xw k.succ ω =
      A k ω *ᵥ xw k.castSucc ω + B k ω *ᵥ w k ω +
        noise k ω • (D k ω *ᵥ xw k.castSucc ω + E k ω *ᵥ w k ω))
    (hy_last : y (Fin.last N) =ᵐ[μ] fun ω ↦ GN ω *ᵥ x (Fin.last N) ω + gN ω)
    (hy_step : ∀ k : Fin N, y k.castSucc =ᵐ[μ] fun ω ↦
      (A k ω)ᵀ *ᵥ μ[y k.succ | ℱ k.castSucc] ω +
      (D k ω)ᵀ *ᵥ μ[fun ω' ↦ noise k ω' • y k.succ ω' | ℱ k.castSucc] ω +
      Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) :
    ∫ ω, ((GN ω *ᵥ x (Fin.last N) ω + gN ω) ⬝ᵥ xw (Fin.last N) ω +
      ∑ k : Fin N,
        ((Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) ⬝ᵥ xw k.castSucc ω +
          (L k ω *ᵥ x k.castSucc ω + R k ω *ᵥ u k ω + ρ k ω) ⬝ᵥ w k ω)) ∂μ =
    ∑ k : Fin N, ∫ ω,
      ((B k ω)ᵀ *ᵥ μ[y k.succ | ℱ k.castSucc] ω +
        (E k ω)ᵀ *ᵥ μ[fun ω' ↦ noise k ω' • y k.succ ω' | ℱ k.castSucc] ω +
        L k ω *ᵥ x k.castSucc ω + R k ω *ᵥ u k ω + ρ k ω) ⬝ᵥ w k ω ∂μ := by
  have hx' := isAdmissibleState_iff.mp hx
  have hxw' := isAdmissibleState_iff.mp hxw
  have hy' := isAdmissibleState_iff.mp hy
  have hu' := isAdmissibleProcess_iff.mp hu
  have hw' := isAdmissibleProcess_iff.mp hw
  have hrun_int1 : ∀ k : Fin N, Integrable
      (fun ω ↦ (Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) ⬝ᵥ xw k.castSucc ω) μ :=
    fun k ↦ ((((hQ k).mulVec_of_memLp_top_memLp_two (hx' k.castSucc).2).add
      ((hL k).transpose_matrix.mulVec_of_memLp_top_memLp_two (hu' k).2)).add
        (hq k)).integrable_dotProduct_of_memLp_two (hxw' k.castSucc).2
  have hrun_int2 : ∀ k : Fin N, Integrable
      (fun ω ↦ (L k ω *ᵥ x k.castSucc ω + R k ω *ᵥ u k ω + ρ k ω) ⬝ᵥ w k ω) μ :=
    fun k ↦ ((((hL k).mulVec_of_memLp_top_memLp_two (hx' k.castSucc).2).add
      ((hR k).mulVec_of_memLp_top_memLp_two (hu' k).2)).add
        (hρ k)).integrable_dotProduct_of_memLp_two (hw' k).2
  have hstep_int : ∀ k : Fin N,
      (∫ ω, y k.succ ω ⬝ᵥ xw k.succ ω ∂μ) - (∫ ω, y k.castSucc ω ⬝ᵥ xw k.castSucc ω ∂μ) =
      -(∫ ω, (Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) ⬝ᵥ xw k.castSucc ω ∂μ) +
        ∫ ω, ((B k ω)ᵀ *ᵥ μ[y k.succ | ℱ k.castSucc] ω +
          (E k ω)ᵀ *ᵥ μ[fun ω' ↦ noise k ω' • y k.succ ω' | ℱ k.castSucc] ω) ⬝ᵥ w k ω ∂μ := by
    intro k
    let mk := ℱ k.castSucc
    let ey := μ[y k.succ | mk]
    let eyw := μ[fun ω' ↦ noise k ω' • y k.succ ω' | mk]
    have hey_lp : MemLp ey 2 μ := (hy' k.succ).2.condExp one_le_two
    have heyw_lp : MemLp eyw 2 μ :=
      (hnoise k).memLp_two_condExp_smul_pi (ℱ.le k.castSucc) (hy' k.succ).2
    let zdrift : Ω → Fin n → ℝ := fun ω ↦ A k ω *ᵥ xw k.castSucc ω + B k ω *ᵥ w k ω
    let zdiff : Ω → Fin n → ℝ := fun ω ↦ D k ω *ᵥ xw k.castSucc ω + E k ω *ᵥ w k ω
    have hzdrift_m : StronglyMeasurable[mk] zdrift :=
      (stronglyMeasurable_mulVec (hA k).1 (hxw' k.castSucc).1).add
        (stronglyMeasurable_mulVec (hB k).1 (hw' k).1)
    have hzdiff_m : StronglyMeasurable[mk] zdiff :=
      (stronglyMeasurable_mulVec (hD k).1 (hxw' k.castSucc).1).add
        (stronglyMeasurable_mulVec (hE k).1 (hw' k).1)
    have hzdrift_lp : MemLp zdrift 2 μ :=
      ((hA k).2.mulVec_of_memLp_top_memLp_two (hxw' k.castSucc).2).add
        ((hB k).2.mulVec_of_memLp_top_memLp_two (hw' k).2)
    have hzdiff_lp : MemLp zdiff 2 μ :=
      ((hD k).2.mulVec_of_memLp_top_memLp_two (hxw' k.castSucc).2).add
        ((hE k).2.mulVec_of_memLp_top_memLp_two (hw' k).2)
    have hsplit : ∀ ω, y k.succ ω ⬝ᵥ xw k.succ ω =
        zdrift ω ⬝ᵥ y k.succ ω + zdiff ω ⬝ᵥ (noise k ω • y k.succ ω) := by
      intro ω
      rw [hxw_step k ω]
      change y k.succ ω ⬝ᵥ (zdrift ω + noise k ω • zdiff ω) = _
      rw [dotProduct_add, dotProduct_smul, dotProduct_comm (y k.succ ω),
        dotProduct_comm (y k.succ ω), ← dotProduct_smul]
    have hi_diff : Integrable (fun ω ↦ zdiff ω ⬝ᵥ (noise k ω • y k.succ ω)) μ := by
      have heq : (fun ω ↦ zdiff ω ⬝ᵥ (noise k ω • y k.succ ω)) =
          fun ω ↦ (noise k ω • zdiff ω) ⬝ᵥ y k.succ ω := by
        funext ω; simp [dotProduct_smul, smul_dotProduct]
      rw [heq]
      exact ((hnoise k).memLp_two_smul (ℱ.le k.castSucc) hzdiff_m
        hzdiff_lp).integrable_dotProduct_of_memLp_two (hy' k.succ).2
    have h3_int : Integrable
        (fun ω ↦ ((A k ω)ᵀ *ᵥ ey ω + (D k ω)ᵀ *ᵥ eyw ω) ⬝ᵥ xw k.castSucc ω) μ :=
      (((hA k).2.transpose_matrix.mulVec_of_memLp_top_memLp_two hey_lp).add
        ((hD k).2.transpose_matrix.mulVec_of_memLp_top_memLp_two
          heyw_lp)).integrable_dotProduct_of_memLp_two (hxw' k.castSucc).2
    have h4_int : Integrable
        (fun ω ↦ ((B k ω)ᵀ *ᵥ ey ω + (E k ω)ᵀ *ᵥ eyw ω) ⬝ᵥ w k ω) μ :=
      (((hB k).2.transpose_matrix.mulVec_of_memLp_top_memLp_two hey_lp).add
        ((hE k).2.transpose_matrix.mulVec_of_memLp_top_memLp_two
          heyw_lp)).integrable_dotProduct_of_memLp_two (hw' k).2
    have hnext : ∫ ω, y k.succ ω ⬝ᵥ xw k.succ ω ∂μ =
        ∫ ω, ((A k ω)ᵀ *ᵥ ey ω + (D k ω)ᵀ *ᵥ eyw ω) ⬝ᵥ xw k.castSucc ω ∂μ +
        ∫ ω, ((B k ω)ᵀ *ᵥ ey ω + (E k ω)ᵀ *ᵥ eyw ω) ⬝ᵥ w k ω ∂μ := by
      simp_rw [hsplit]
      rw [integral_add (hzdrift_lp.integrable_dotProduct_of_memLp_two (hy' k.succ).2) hi_diff,
        integral_dotProduct_condExp_eq (ℱ.le k.castSucc) hzdrift_m hzdrift_lp (hy' k.succ).2,
        (hnoise k).integral_dotProduct_smul_eq (ℱ.le k.castSucc) hzdiff_m hzdiff_lp (hy' k.succ).2,
        ← integral_add (hzdrift_lp.integrable_dotProduct_of_memLp_two hey_lp)
          (hzdiff_lp.integrable_dotProduct_of_memLp_two heyw_lp),
        ← integral_add h3_int h4_int]
      congr 1 with ω
      simp only [zdrift, zdiff, add_dotProduct]
      rw [dotProduct_comm _ (ey ω), dotProduct_comm _ (ey ω), dotProduct_comm _ (eyw ω),
        dotProduct_comm _ (eyw ω), dotProduct_mulVec_eq_transpose, dotProduct_mulVec_eq_transpose,
        dotProduct_mulVec_eq_transpose, dotProduct_mulVec_eq_transpose]
      ring
    have hcurr : ∫ ω, y k.castSucc ω ⬝ᵥ xw k.castSucc ω ∂μ =
        ∫ ω, ((A k ω)ᵀ *ᵥ ey ω + (D k ω)ᵀ *ᵥ eyw ω) ⬝ᵥ xw k.castSucc ω ∂μ +
        ∫ ω, (Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) ⬝ᵥ xw k.castSucc ω ∂μ := by
      have hae : (fun ω ↦ y k.castSucc ω ⬝ᵥ xw k.castSucc ω) =ᵐ[μ] fun ω ↦
          ((A k ω)ᵀ *ᵥ ey ω + (D k ω)ᵀ *ᵥ eyw ω) ⬝ᵥ xw k.castSucc ω +
          (Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) ⬝ᵥ xw k.castSucc ω := by
        filter_upwards [hy_step k] with ω hω
        rw [hω]; simp only [add_dotProduct, ey, eyw, mk]; ring
      rw [integral_congr_ae hae, integral_add h3_int (hrun_int1 k)]
    linarith
  have htel := sum_fin_sub_telescope (fun k ↦ ∫ ω, y k ω ⬝ᵥ xw k ω ∂μ)
  have h0 : ∫ ω, y 0 ω ⬝ᵥ xw 0 ω ∂μ = 0 := by simp [hxw0]
  have hlast : ∫ ω, y (Fin.last N) ω ⬝ᵥ xw (Fin.last N) ω ∂μ =
      ∫ ω, (GN ω *ᵥ x (Fin.last N) ω + gN ω) ⬝ᵥ xw (Fin.last N) ω ∂μ :=
    integral_congr_ae (hy_last.mono fun ω hω ↦ by simp [hω])
  rw [h0, hlast, sub_zero] at htel
  have hterm_int : Integrable (fun ω ↦ (GN ω *ᵥ x (Fin.last N) ω + gN ω) ⬝ᵥ xw (Fin.last N) ω) μ :=
    ((hGN.mulVec_of_memLp_top_memLp_two (hx' (Fin.last N)).2).add
      hgN).integrable_dotProduct_of_memLp_two (hxw' (Fin.last N)).2
  have hrun_int : ∀ k : Fin N, Integrable
      (fun ω ↦ (Q k ω *ᵥ x k.castSucc ω + (L k ω)ᵀ *ᵥ u k ω + q k ω) ⬝ᵥ xw k.castSucc ω +
        (L k ω *ᵥ x k.castSucc ω + R k ω *ᵥ u k ω + ρ k ω) ⬝ᵥ w k ω) μ :=
    fun k ↦ (hrun_int1 k).add (hrun_int2 k)
  rw [integral_add hterm_int (integrable_finsetSum Finset.univ fun k _ ↦ hrun_int k),
    integral_finsetSum Finset.univ fun k _ ↦ hrun_int k, ← htel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hstep_int k, integral_add (hrun_int1 k) (hrun_int2 k)]
  have hey_lp := (hy' k.succ).2.condExp (m := ℱ k.castSucc) one_le_two
  have heyw_lp := (hnoise k).memLp_two_condExp_smul_pi (ℱ.le k.castSucc) (hy' k.succ).2
  have hbe_int : Integrable
      (fun ω ↦ ((B k ω)ᵀ *ᵥ μ[y k.succ | ℱ k.castSucc] ω +
        (E k ω)ᵀ *ᵥ μ[fun ω' ↦ noise k ω' • y k.succ ω' | ℱ k.castSucc] ω) ⬝ᵥ w k ω) μ :=
    (((hB k).2.transpose_matrix.mulVec_of_memLp_top_memLp_two hey_lp).add
      ((hE k).2.transpose_matrix.mulVec_of_memLp_top_memLp_two
        heyw_lp)).integrable_dotProduct_of_memLp_two (hw' k).2
  have hcomb :
      (∫ ω, ((B k ω)ᵀ *ᵥ μ[y k.succ | ℱ k.castSucc] ω +
          (E k ω)ᵀ *ᵥ μ[fun ω' ↦ noise k ω' • y k.succ ω' | ℱ k.castSucc] ω) ⬝ᵥ w k ω ∂μ) +
        ∫ ω, (L k ω *ᵥ x k.castSucc ω + R k ω *ᵥ u k ω + ρ k ω) ⬝ᵥ w k ω ∂μ =
      ∫ ω, ((B k ω)ᵀ *ᵥ μ[y k.succ | ℱ k.castSucc] ω +
          (E k ω)ᵀ *ᵥ μ[fun ω' ↦ noise k ω' • y k.succ ω' | ℱ k.castSucc] ω +
          L k ω *ᵥ x k.castSucc ω + R k ω *ᵥ u k ω + ρ k ω) ⬝ᵥ w k ω ∂μ := by
    rw [← integral_add hbe_int (hrun_int2 k)]
    congr 1 with ω; simp only [add_dotProduct]; ring
  linarith

/-- Duality representation of Player 1's Gâteaux derivative in terms of the adjoint process `y1`
and the control gradient `dHamiltonian1Du`. -/
theorem gateauxDeriv1_eq_sum_dHamiltonian1Du {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u w : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {y1 : Fin (N + 1) → Ω → (Fin n → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hw_adm : IsAdmissibleU G μ w)
    (hy1 : IsAdjoint1Solution G μ (stateProcess G ξ u v) u y1) :
    gateauxDeriv1 G μ ξ u v w =
      ∑ k : Fin N, ∫ ω, dHamiltonian1Du G μ k (stateProcess G ξ u v) u y1 ω ⬝ᵥ w k ω ∂μ := by
  have hx := stateProcess_admissible hw h21 ξ hu hv
  have hv0 : IsAdmissibleV G μ 0 := (isAdmissibleV_def G μ 0).mpr (isAdmissibleProcess_zero _ _)
  have hxw := homStateProcess_admissible hw h21 hw_adm hv0
  have ⟨hy1_adm, hy1_last, hy1_step⟩ := isAdjoint1Solution_iff.mp hy1
  have ⟨hGN, _, hgN, _, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have h21' := admissibleStateCoeffs_iff.mp h21
  rw [gateauxDeriv1_def]
  simp_rw [gateauxDeriv1Integrand_def, dHamiltonian1Du_def]
  exact duality_sum_eq (fun k ↦ hw.hasUnitCondVar k)
    (fun k ↦ (h21' k).1) (fun k ↦ (h21' k).2.1) (fun k ↦ (h21' k).2.2.1)
    (fun k ↦ (h21' k).2.2.2.1) hGN.2.1 hgN.2
    (fun k ↦ (hrun k).1.2.1) (fun k ↦ (hrun k).2.2.1.2) (fun k ↦ (hrun k).2.2.2.2.1.2.1)
    (fun k ↦ (hrun k).2.2.2.2.2.2.1.2) (fun k ↦ (hrun k).2.2.2.2.2.2.2.2.1.2)
    hx hxw hy1_adm ((isAdmissibleU_def G μ u).mp hu) ((isAdmissibleU_def G μ w).mp hw_adm)
    (homStateProcess_zero G w 0)
    (fun k ω ↦ by simp [homStateProcess_succ]) hy1_last
    (fun k ↦ (hy1_step k).mono fun ω hω ↦ by rw [hω, dHamiltonian1Dx_def])

/-- Duality representation of Player 2's Gâteaux derivative in terms of the adjoint process `y2`
and the control gradient `dHamiltonian2Dv`. -/
theorem gateauxDeriv2_eq_sum_dHamiltonian2Dv {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v z : Fin N → Ω → (Fin l → ℝ)}
    {y2 : Fin (N + 1) → Ω → (Fin n → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) (hz_adm : IsAdmissibleV G μ z)
    (hy2 : IsAdjoint2Solution G μ (stateProcess G ξ u v) v y2) :
    gateauxDeriv2 G μ ξ u v z =
      ∑ k : Fin N, ∫ ω, dHamiltonian2Dv G μ k (stateProcess G ξ u v) v y2 ω ⬝ᵥ z k ω ∂μ := by
  have hx := stateProcess_admissible hw h21 ξ hu hv
  have hu0 : IsAdmissibleU G μ 0 := (isAdmissibleU_def G μ 0).mpr (isAdmissibleProcess_zero _ _)
  have hxz := homStateProcess_admissible hw h21 hu0 hz_adm
  have ⟨hy2_adm, hy2_last, hy2_step⟩ := isAdjoint2Solution_iff.mp hy2
  have ⟨_, hHN, _, hhN, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have h21' := admissibleStateCoeffs_iff.mp h21
  rw [gateauxDeriv2_def]
  simp_rw [gateauxDeriv2Integrand_def, dHamiltonian2Dv_def]
  exact duality_sum_eq (fun k ↦ hw.hasUnitCondVar k)
    (fun k ↦ (h21' k).1) (fun k ↦ (h21' k).2.1) (fun k ↦ (h21' k).2.2.2.2.1)
    (fun k ↦ (h21' k).2.2.2.2.2.1) hHN.2.1 hhN.2
    (fun k ↦ (hrun k).2.1.2.1) (fun k ↦ (hrun k).2.2.2.1.2) (fun k ↦ (hrun k).2.2.2.2.2.1.2.1)
    (fun k ↦ (hrun k).2.2.2.2.2.2.2.1.2) (fun k ↦ (hrun k).2.2.2.2.2.2.2.2.2.2)
    hx hxz hy2_adm ((isAdmissibleV_def G μ v).mp hv) ((isAdmissibleV_def G μ z).mp hz_adm)
    (homStateProcess_zero G 0 z)
    (fun k ω ↦ by simp [homStateProcess_succ]) hy2_last
    (fun k ↦ (hy2_step k).mono fun ω hω ↦ by rw [hω, dHamiltonian2Dx_def])

/-- Necessary and sufficient stationarity conditions for an open-loop Nash equilibrium in terms of
arbitrary adjoint solutions `(y1, y2)`. -/
theorem isOpenLoopNashEquilibrium_iff_stationarity {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {y1 y2 : Fin (N + 1) → Ω → (Fin n → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v)
    (hy1 : IsAdjoint1Solution G μ (stateProcess G ξ u v) u y1)
    (hy2 : IsAdjoint2Solution G μ (stateProcess G ξ u v) v y2) :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      (∀ k : Fin N, dHamiltonian1Du G μ k (stateProcess G ξ u v) u y1 =ᵐ[μ] 0) ∧
      (∀ k : Fin N, dHamiltonian2Dv G μ k (stateProcess G ξ u v) v y2 =ᵐ[μ] 0) := by
  rw [isOpenLoopNashEquilibrium_iff_gateauxDeriv_zero hw h21 h22 h23 ξ hu hv]
  have hx := isAdmissibleState_iff.mp (stateProcess_admissible hw h21 ξ hu hv)
  have hu' := isAdmissibleU_iff.mp hu
  have hv' := isAdmissibleV_iff.mp hv
  have hy1' := isAdmissibleState_iff.mp (isAdjoint1Solution_iff.mp hy1).1
  have hy2' := isAdmissibleState_iff.mp (isAdjoint2Solution_iff.mp hy2).1
  have ⟨_, _, _, _, hrun⟩ := admissibleCostCoeffs_iff.mp h22
  have hd1_adm : IsAdmissibleProcess G.filtration μ
      (fun k ↦ dHamiltonian1Du G μ k (stateProcess G ξ u v) u y1) := by
    refine isAdmissibleProcess_iff.mpr fun k ↦ ?_
    have ⟨_, _, hB, hE, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
    have ⟨_, _, hL, _, hR, _, _, _, hρ, _⟩ := hrun k
    rw [funext (dHamiltonian1Du_def G μ k (stateProcess G ξ u v) u y1)]
    exact linear_comb_regularity (G.filtration.le k.castSucc) (hw.hasUnitCondVar k) hB hE hL
      ⟨hR.1, hR.2.1⟩ (hy1' k.succ).2 (hx k.castSucc) (hu' k) hρ
  have hd2_adm : IsAdmissibleProcess G.filtration μ
      (fun k ↦ dHamiltonian2Dv G μ k (stateProcess G ξ u v) v y2) := by
    refine isAdmissibleProcess_iff.mpr fun k ↦ ?_
    have ⟨_, _, _, _, hC, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
    have ⟨_, _, _, hM, _, hS, _, _, _, hθ⟩ := hrun k
    rw [funext (dHamiltonian2Dv_def G μ k (stateProcess G ξ u v) v y2)]
    exact linear_comb_regularity (G.filtration.le k.castSucc) (hw.hasUnitCondVar k) hC hF hM
      ⟨hS.1, hS.2.1⟩ (hy2' k.succ).2 (hx k.castSucc) (hv' k) hθ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨ae_eq_zero_of_forall_admissible_sum_eq_zero hd1_adm fun w hw_adm ↦ ?_,
      ae_eq_zero_of_forall_admissible_sum_eq_zero hd2_adm fun z hz_adm ↦ ?_⟩
    · have hwU : IsAdmissibleU G μ w := (isAdmissibleU_def G μ w).mpr hw_adm
      rw [← gateauxDeriv1_eq_sum_dHamiltonian1Du hw h21 h22 ξ hu hv hwU hy1]
      exact h1 w hwU
    · have hzV : IsAdmissibleV G μ z := (isAdmissibleV_def G μ z).mpr hz_adm
      rw [← gateauxDeriv2_eq_sum_dHamiltonian2Dv hw h21 h22 ξ hu hv hzV hy2]
      exact h2 z hzV
  · rintro ⟨h1, h2⟩
    refine ⟨fun w hw_adm ↦ ?_, fun z hz_adm ↦ ?_⟩
    · rw [gateauxDeriv1_eq_sum_dHamiltonian1Du hw h21 h22 ξ hu hv hw_adm hy1]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hae : (fun ω ↦ dHamiltonian1Du G μ k (stateProcess G ξ u v) u y1 ω ⬝ᵥ w k ω) =ᵐ[μ]
          fun _ ↦ (0 : ℝ) := (h1 k).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hae, integral_zero]
    · rw [gateauxDeriv2_eq_sum_dHamiltonian2Dv hw h21 h22 ξ hu hv hz_adm hy2]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hae : (fun ω ↦ dHamiltonian2Dv G μ k (stateProcess G ξ u v) v y2 ω ⬝ᵥ z k ω) =ᵐ[μ]
          fun _ ↦ (0 : ℝ) := (h2 k).mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hae, integral_zero]

/-- Stationarity characterization of an open-loop Nash equilibrium stated directly on the
constructed backward-recursive adjoint processes `adjointProcess1` and `adjointProcess2`. -/
theorem isOpenLoopNashEquilibrium_iff_stationarity_adjointProcess {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      (∀ k : Fin N,
        dHamiltonian1Du G μ k (stateProcess G ξ u v) u
          (adjointProcess1 G μ (stateProcess G ξ u v) u) =ᵐ[μ] 0) ∧
      (∀ k : Fin N,
        dHamiltonian2Dv G μ k (stateProcess G ξ u v) v
          (adjointProcess2 G μ (stateProcess G ξ u v) v) =ᵐ[μ] 0) := by
  have hx := stateProcess_admissible hw h21 ξ hu hv
  exact isOpenLoopNashEquilibrium_iff_stationarity hw h21 h22 h23 ξ hu hv
    (adjointProcess1_isAdjoint1Solution hw h21 h22 hx hu)
    (adjointProcess2_isAdjoint2Solution hw h21 h22 hx hv)

end Stationarity

/-! ### Section 4: Control inversion formulas and conditional-expectation pull-in -/

section ControlFormulas

private theorem mulVec_add_eq_zero_iff_eq_neg_inv {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosDef) (u a : Fin d → ℝ) :
    R *ᵥ u + a = 0 ↔ u = -R⁻¹ *ᵥ a := by
  have hunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  constructor
  · intro h
    have h1 : R *ᵥ u = -a := eq_neg_of_add_eq_zero_left h
    calc
      u = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (R⁻¹ * R) *ᵥ u := by rw [Matrix.nonsing_inv_mul R hunit]
      _ = R⁻¹ *ᵥ (R *ᵥ u) := (Matrix.mulVec_mulVec u R⁻¹ R).symm
      _ = R⁻¹ *ᵥ (-a) := by rw [h1]
      _ = -R⁻¹ *ᵥ a := by rw [Matrix.mulVec_neg, Matrix.neg_mulVec]
  · intro h
    rw [h, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv R hunit, Matrix.one_mulVec, neg_add_cancel]

private theorem condExp_pullIn_pair {d₀ d₁ : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m0 : MeasurableSpace Ω} {w_noise : Ω → ℝ} (hw : HasUnitCondVar μ m0 w_noise)
    {M₁ M₂ : Ω → Matrix (Fin d₁) (Fin d₀) ℝ} {y : Ω → Fin d₁ → ℝ}
    (hM1 : StronglyMeasurable[m0] M₁ ∧ MemLp M₁ ∞ μ)
    (hM2 : StronglyMeasurable[m0] M₂ ∧ MemLp M₂ ∞ μ)
    (hy : MemLp y 2 μ) :
    (fun ω ↦ (M₁ ω)ᵀ *ᵥ μ[y | m0] ω + (M₂ ω)ᵀ *ᵥ μ[fun ω' ↦ w_noise ω' • y ω' | m0] ω) =ᵐ[μ]
      μ[fun ω' ↦ (M₁ ω')ᵀ *ᵥ y ω' + (M₂ ω')ᵀ *ᵥ (w_noise ω' • y ω') | m0] := by
  have h1_int : Integrable (fun ω' ↦ (M₁ ω')ᵀ *ᵥ y ω') μ :=
    (hM1.2.transpose_matrix.mulVec_of_memLp_top_memLp_two hy).integrable one_le_two
  have h2_int : Integrable (fun ω' ↦ (M₂ ω')ᵀ *ᵥ (w_noise ω' • y ω')) μ := by
    have heq : (fun ω' ↦ (M₂ ω')ᵀ *ᵥ (w_noise ω' • y ω')) =
        fun ω' ↦ w_noise ω' • ((M₂ ω')ᵀ *ᵥ y ω') := by
      funext ω'; exact Matrix.mulVec_smul _ _ _
    rw [heq]
    exact hw.integrable_smul_of_memLp_two (hM2.2.transpose_matrix.mulVec_of_memLp_top_memLp_two hy)
  have h1 := condExp_mulVec_of_stronglyMeasurable_left (m := m0)
    (stronglyMeasurable_transpose hM1.1) h1_int (hy.integrable one_le_two)
  have h2 := condExp_mulVec_of_stronglyMeasurable_left (m := m0)
    (stronglyMeasurable_transpose hM2.1) h2_int (hw.integrable_smul_of_memLp_two hy)
  have hsum_eq : (fun ω' ↦ (M₁ ω')ᵀ *ᵥ y ω' + (M₂ ω')ᵀ *ᵥ (w_noise ω' • y ω')) =
      (fun ω' ↦ (M₁ ω')ᵀ *ᵥ y ω') + (fun ω' ↦ (M₂ ω')ᵀ *ᵥ (w_noise ω' • y ω')) := by
    funext ω'; rfl
  have hadd := condExp_add h1_int h2_int m0
  rw [← hsum_eq] at hadd
  filter_upwards [h1, h2, hadd] with ω h1ω h2ω haddω
  rw [haddω, Pi.add_apply, h1ω, h2ω]

/-- Under uniform convexity, vanishing of Player 1's control gradient is equivalent to expressing
`u_k` via `-(R_k)⁻¹`. -/
theorem dHamiltonian1Du_eq_zero_iff_control_formula {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h23 : UniformConvexity G) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) :
    dHamiltonian1Du G μ k x u y1 =ᵐ[μ] 0 ↔
      u k =ᵐ[μ] fun ω ↦ -(G.R k ω)⁻¹ *ᵥ
        ((G.B k ω)ᵀ *ᵥ μ[y1 k.succ | G.filtration k.castSucc] ω +
          (G.E k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω +
          G.L k ω *ᵥ x k.castSucc ω + G.ρ k ω) := by
  rcases uniformConvexity_iff.mp h23 with ⟨δ, hδ, _, hrun⟩
  have hpt (ω : Ω) := mulVec_add_eq_zero_iff_eq_neg_inv
    (Matrix.posDef_of_sub_smul_one_posSemidef hδ (hrun k ω).1) (u k ω)
    ((G.B k ω)ᵀ *ᵥ μ[y1 k.succ | G.filtration k.castSucc] ω +
      (G.E k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω +
      G.L k ω *ᵥ x k.castSucc ω + G.ρ k ω)
  have heq (ω : Ω) : dHamiltonian1Du G μ k x u y1 ω = G.R k ω *ᵥ u k ω +
      ((G.B k ω)ᵀ *ᵥ μ[y1 k.succ | G.filtration k.castSucc] ω +
        (G.E k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω +
        G.L k ω *ᵥ x k.castSucc ω + G.ρ k ω) := by rw [dHamiltonian1Du_def]; abel
  exact ⟨fun h ↦ h.mono fun ω hω ↦ (hpt ω).mp ((heq ω).symm.trans hω),
    fun h ↦ h.mono fun ω hω ↦ (heq ω).trans ((hpt ω).mpr hω)⟩

/-- Under uniform convexity, vanishing of Player 2's control gradient is equivalent to expressing
`v_k` via `-(S_k)⁻¹`. -/
theorem dHamiltonian2Dv_eq_zero_iff_control_formula {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h23 : UniformConvexity G) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) :
    dHamiltonian2Dv G μ k x v y2 =ᵐ[μ] 0 ↔
      v k =ᵐ[μ] fun ω ↦ -(G.S k ω)⁻¹ *ᵥ
        ((G.C k ω)ᵀ *ᵥ μ[y2 k.succ | G.filtration k.castSucc] ω +
          (G.F k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω +
          G.M k ω *ᵥ x k.castSucc ω + G.θ k ω) := by
  rcases uniformConvexity_iff.mp h23 with ⟨δ, hδ, _, hrun⟩
  have hpt (ω : Ω) := mulVec_add_eq_zero_iff_eq_neg_inv
    (Matrix.posDef_of_sub_smul_one_posSemidef hδ (hrun k ω).2.1) (v k ω)
    ((G.C k ω)ᵀ *ᵥ μ[y2 k.succ | G.filtration k.castSucc] ω +
      (G.F k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω +
      G.M k ω *ᵥ x k.castSucc ω + G.θ k ω)
  have heq (ω : Ω) : dHamiltonian2Dv G μ k x v y2 ω = G.S k ω *ᵥ v k ω +
      ((G.C k ω)ᵀ *ᵥ μ[y2 k.succ | G.filtration k.castSucc] ω +
        (G.F k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω +
        G.M k ω *ᵥ x k.castSucc ω + G.θ k ω) := by rw [dHamiltonian2Dv_def]; abel
  exact ⟨fun h ↦ h.mono fun ω hω ↦ (hpt ω).mp ((heq ω).symm.trans hω),
    fun h ↦ h.mono fun ω hω ↦ (heq ω).trans ((hpt ω).mpr hω)⟩

/-- Pulling `B_kᵀ` and `E_kᵀ` inside the conditional expectation in `dHamiltonian1Du`. -/
theorem dHamiltonian1Du_ae_eq_pullIn {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (u : Fin N → Ω → (Fin m → ℝ))
    {y1 : Fin (N + 1) → Ω → (Fin n → ℝ)} (hy1 : IsAdmissibleState G.filtration μ y1) :
    dHamiltonian1Du G μ k x u y1 =ᵐ[μ] fun ω ↦
      μ[fun ω' ↦ (G.B k ω')ᵀ *ᵥ y1 k.succ ω' + (G.E k ω')ᵀ *ᵥ (G.noise k ω' • y1 k.succ ω') |
        G.filtration k.castSucc] ω +
      G.L k ω *ᵥ x k.castSucc ω + G.R k ω *ᵥ u k ω + G.ρ k ω := by
  have ⟨_, _, hB, hE, _, _, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hpair := condExp_pullIn_pair (hw.hasUnitCondVar k) hB hE
    (isAdmissibleState_iff.mp hy1 k.succ).2
  filter_upwards [hpair] with ω hω
  rw [dHamiltonian1Du_def, hω]

/-- Pulling `C_kᵀ` and `F_kᵀ` inside the conditional expectation in `dHamiltonian2Dv`. -/
theorem dHamiltonian2Dv_ae_eq_pullIn {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (k : Fin N)
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    {y2 : Fin (N + 1) → Ω → (Fin n → ℝ)} (hy2 : IsAdmissibleState G.filtration μ y2) :
    dHamiltonian2Dv G μ k x v y2 =ᵐ[μ] fun ω ↦
      μ[fun ω' ↦ (G.C k ω')ᵀ *ᵥ y2 k.succ ω' + (G.F k ω')ᵀ *ᵥ (G.noise k ω' • y2 k.succ ω') |
        G.filtration k.castSucc] ω +
      G.M k ω *ᵥ x k.castSucc ω + G.S k ω *ᵥ v k ω + G.θ k ω := by
  have ⟨_, _, _, _, hC, hF, _, _⟩ := admissibleStateCoeffs_iff.mp h21 k
  have hpair := condExp_pullIn_pair (hw.hasUnitCondVar k) hC hF
    (isAdmissibleState_iff.mp hy2 k.succ).2
  filter_upwards [hpair] with ω hω
  rw [dHamiltonian2Dv_def, hω]

end ControlFormulas

/-! ### Section 5: Coupled Hamiltonian FBSΔEs and unified compact system -/

section UnifiedHamiltonian

/-- Solution predicate for Player 1's coupled forward-backward stochastic Hamiltonian system. -/
def IsHamiltonianSystem1Solution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (y1 : Fin (N + 1) → Ω → (Fin n → ℝ)) : Prop :=
  IsAdmissibleU G μ u ∧ IsAdmissibleState G.filtration μ x ∧ IsAdmissibleState G.filtration μ y1 ∧
  x 0 =ᵐ[μ] (fun _ ↦ ξ) ∧ (∀ k : Fin N, x k.succ =ᵐ[μ] stateStep G u v k (x k.castSucc)) ∧
  y1 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ∧
  (∀ k : Fin N, y1 k.castSucc =ᵐ[μ] dHamiltonian1Dx G μ k x u y1) ∧
  (∀ k : Fin N, dHamiltonian1Du G μ k x u y1 =ᵐ[μ] 0)

@[simp]
theorem isHamiltonianSystem1Solution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {ξ : Fin n → ℝ} {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {y1 : Fin (N + 1) → Ω → (Fin n → ℝ)} :
    IsHamiltonianSystem1Solution G μ ξ u v x y1 ↔
      IsAdmissibleU G μ u ∧ IsAdmissibleState G.filtration μ x ∧
      IsAdmissibleState G.filtration μ y1 ∧ x 0 =ᵐ[μ] (fun _ ↦ ξ) ∧
      (∀ k : Fin N, x k.succ =ᵐ[μ] stateStep G u v k (x k.castSucc)) ∧
      y1 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ∧
      (∀ k : Fin N, y1 k.castSucc =ᵐ[μ] dHamiltonian1Dx G μ k x u y1) ∧
      (∀ k : Fin N, dHamiltonian1Du G μ k x u y1 =ᵐ[μ] 0) := Iff.rfl

/-- Solution predicate for Player 2's coupled forward-backward stochastic Hamiltonian system. -/
def IsHamiltonianSystem2Solution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) : Prop :=
  IsAdmissibleV G μ v ∧ IsAdmissibleState G.filtration μ x ∧ IsAdmissibleState G.filtration μ y2 ∧
  x 0 =ᵐ[μ] (fun _ ↦ ξ) ∧ (∀ k : Fin N, x k.succ =ᵐ[μ] stateStep G u v k (x k.castSucc)) ∧
  y2 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) ∧
  (∀ k : Fin N, y2 k.castSucc =ᵐ[μ] dHamiltonian2Dx G μ k x v y2) ∧
  (∀ k : Fin N, dHamiltonian2Dv G μ k x v y2 =ᵐ[μ] 0)

@[simp]
theorem isHamiltonianSystem2Solution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {ξ : Fin n → ℝ} {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {y2 : Fin (N + 1) → Ω → (Fin n → ℝ)} :
    IsHamiltonianSystem2Solution G μ ξ u v x y2 ↔
      IsAdmissibleV G μ v ∧ IsAdmissibleState G.filtration μ x ∧
      IsAdmissibleState G.filtration μ y2 ∧ x 0 =ᵐ[μ] (fun _ ↦ ξ) ∧
      (∀ k : Fin N, x k.succ =ᵐ[μ] stateStep G u v k (x k.castSucc)) ∧
      y2 (Fin.last N) =ᵐ[μ] (fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) ∧
      (∀ k : Fin N, y2 k.castSucc =ᵐ[μ] dHamiltonian2Dx G μ k x v y2) ∧
      (∀ k : Fin N, dHamiltonian2Dv G μ k x v y2 =ᵐ[μ] 0) := Iff.rfl

/-- Solution predicate for the unified compact stochastic Hamiltonian system written on the stacked
control `π : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)` and stacked adjoint
`Y : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)`. -/
def IsUnifiedHamiltonianSolution (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (π : Fin N → Ω → (Fin m ⊕ Fin l → ℝ))
    (x : Fin (N + 1) → Ω → (Fin n → ℝ)) (Y : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)) : Prop :=
  IsAdmissibleProcess G.filtration μ π ∧ IsAdmissibleState G.filtration μ x ∧
  IsAdmissibleState G.filtration μ Y ∧ x 0 =ᵐ[μ] (fun _ ↦ ξ) ∧
  (∀ k : Fin N, x k.succ =ᵐ[μ] fun ω ↦
    G.A k ω *ᵥ x k.castSucc ω + lambda2 G k ω *ᵥ π k ω + G.b k ω +
      G.noise k ω • (G.D k ω *ᵥ x k.castSucc ω + lambda4 G k ω *ᵥ π k ω + G.σ k ω)) ∧
  Y (Fin.last N) =ᵐ[μ] (fun ω ↦ termWeightMat G ω *ᵥ x (Fin.last N) ω + termWeightVec G ω) ∧
  (∀ k : Fin N, Y k.castSucc =ᵐ[μ] fun ω ↦
    let mk := G.filtration k.castSucc
    (tildeA G k ω)ᵀ *ᵥ μ[Y k.succ | mk] ω +
      (tildeD G k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • Y k.succ ω' | mk] ω +
      lambda5 G k ω *ᵥ x k.castSucc ω + (lambda6 G k ω)ᵀ *ᵥ π k ω + vecLambda1 G k ω) ∧
  (∀ k : Fin N, (fun ω ↦
    let mk := G.filtration k.castSucc
    (lambda1 G k ω)ᵀ *ᵥ μ[Y k.succ | mk] ω +
      (lambda3 G k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • Y k.succ ω' | mk] ω +
      (lambda6 G k ω * stackId n) *ᵥ x k.castSucc ω +
      lambda7 G k ω *ᵥ π k ω + vecLambda2 G k ω) =ᵐ[μ] 0)

@[simp]
theorem isUnifiedHamiltonianSolution_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {ξ : Fin n → ℝ} {π : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)} {Y : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)} :
    IsUnifiedHamiltonianSolution G μ ξ π x Y ↔
      IsAdmissibleProcess G.filtration μ π ∧ IsAdmissibleState G.filtration μ x ∧
      IsAdmissibleState G.filtration μ Y ∧ x 0 =ᵐ[μ] (fun _ ↦ ξ) ∧
      (∀ k : Fin N, x k.succ =ᵐ[μ] fun ω ↦
        G.A k ω *ᵥ x k.castSucc ω + lambda2 G k ω *ᵥ π k ω + G.b k ω +
          G.noise k ω • (G.D k ω *ᵥ x k.castSucc ω + lambda4 G k ω *ᵥ π k ω + G.σ k ω)) ∧
      Y (Fin.last N) =ᵐ[μ] (fun ω ↦ termWeightMat G ω *ᵥ x (Fin.last N) ω + termWeightVec G ω) ∧
      (∀ k : Fin N, Y k.castSucc =ᵐ[μ] fun ω ↦
        let mk := G.filtration k.castSucc
        (tildeA G k ω)ᵀ *ᵥ μ[Y k.succ | mk] ω +
          (tildeD G k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • Y k.succ ω' | mk] ω +
          lambda5 G k ω *ᵥ x k.castSucc ω + (lambda6 G k ω)ᵀ *ᵥ π k ω + vecLambda1 G k ω) ∧
      (∀ k : Fin N, (fun ω ↦
        let mk := G.filtration k.castSucc
        (lambda1 G k ω)ᵀ *ᵥ μ[Y k.succ | mk] ω +
          (lambda3 G k ω)ᵀ *ᵥ μ[fun ω' ↦ G.noise k ω' • Y k.succ ω' | mk] ω +
          (lambda6 G k ω * stackId n) *ᵥ x k.castSucc ω +
          lambda7 G k ω *ᵥ π k ω + vecLambda2 G k ω) =ᵐ[μ] 0) := Iff.rfl

private theorem sumElim_add {α β : Type*} (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b + Sum.elim c d = Sum.elim (a + c) (b + d) := by ext x; cases x <;> rfl

private theorem smul_sumElim {α β : Type*} (r : ℝ) (a : α → ℝ) (b : β → ℝ) :
    r • Sum.elim a b = Sum.elim (r • a) (r • b) := by ext x; cases x <;> rfl

private theorem sumElim_ae_eq_iff {α β : Type*} {μ : Measure Ω}
    {f₁ f₂ : Ω → α → ℝ} {g₁ g₂ : Ω → β → ℝ} :
    (fun ω ↦ Sum.elim (f₁ ω) (g₁ ω)) =ᵐ[μ] (fun ω ↦ Sum.elim (f₂ ω) (g₂ ω)) ↔
      f₁ =ᵐ[μ] f₂ ∧ g₁ =ᵐ[μ] g₂ :=
  ⟨fun h ↦ ⟨h.mono fun ω hω ↦ funext fun i ↦ congr_fun hω (Sum.inl i),
      h.mono fun ω hω ↦ funext fun j ↦ congr_fun hω (Sum.inr j)⟩,
    fun ⟨hf, hg⟩ ↦ by filter_upwards [hf, hg] with ω h1 h2; rw [h1, h2]⟩

private theorem sumElim_ae_eq_zero_iff {α β : Type*} {μ : Measure Ω}
    {f : Ω → α → ℝ} {g : Ω → β → ℝ} :
    (fun ω ↦ Sum.elim (f ω) (g ω)) =ᵐ[μ] 0 ↔ f =ᵐ[μ] 0 ∧ g =ᵐ[μ] 0 := by
  have hzero : (0 : Ω → α ⊕ β → ℝ) = fun ω ↦ Sum.elim ((0 : Ω → α → ℝ) ω) ((0 : Ω → β → ℝ) ω) := by
    funext ω x; cases x <;> rfl
  rw [hzero]
  exact sumElim_ae_eq_iff

private theorem stateProcess_ae_eq_of_ae_recurrence {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} {ξ : Fin n → ℝ}
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    {x : Fin (N + 1) → Ω → (Fin n → ℝ)}
    (h0 : x 0 =ᵐ[μ] fun _ ↦ ξ)
    (hstep : ∀ k : Fin N, x k.succ =ᵐ[μ] stateStep G u v k (x k.castSucc)) :
    ∀ k : Fin (N + 1), x k =ᵐ[μ] stateProcess G ξ u v k := by
  intro k
  refine Fin.induction (h0.mono fun ω hω ↦ by simp [hω]) (fun j ih ↦ ?_) k
  filter_upwards [hstep j, ih] with ω h1 h2
  rw [h1, stateStep_def, h2, stateProcess_succ]

/-- Exact equivalence between the unified compact Hamiltonian system on stacked controls and
adjoints and the coupled pair of player-wise Hamiltonian systems. -/
theorem isUnifiedHamiltonianSolution_iff_coupled {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l} (hw : UnitCondVarNoise μ G)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (x y1 y2 : Fin (N + 1) → Ω → (Fin n → ℝ)) :
    IsUnifiedHamiltonianSolution G μ ξ (fun k ω ↦ Sum.elim (u k ω) (v k ω)) x
        (fun k ω ↦ Sum.elim (y1 k ω) (y2 k ω)) ↔
      IsHamiltonianSystem1Solution G μ ξ u v x y1 ∧
      IsHamiltonianSystem2Solution G μ ξ u v x y2 := by
  have hπ_adm : IsAdmissibleProcess G.filtration μ (fun k ω ↦ Sum.elim (u k ω) (v k ω)) ↔
      IsAdmissibleU G μ u ∧ IsAdmissibleV G μ v := by
    simp only [isAdmissibleProcess_iff, isAdmissibleU_iff, isAdmissibleV_iff,
      stronglyMeasurable_sumElim_iff, memLp_two_sumElim_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2.1⟩, fun k ↦ ⟨(h k).1.2, (h k).2.2⟩⟩,
      fun ⟨h1, h2⟩ k ↦ ⟨⟨(h1 k).1, (h2 k).1⟩, ⟨(h1 k).2, (h2 k).2⟩⟩⟩
  have hY_adm : IsAdmissibleState G.filtration μ (fun k ω ↦ Sum.elim (y1 k ω) (y2 k ω)) ↔
      IsAdmissibleState G.filtration μ y1 ∧ IsAdmissibleState G.filtration μ y2 := by
    simp only [isAdmissibleState_iff, stronglyMeasurable_sumElim_iff, memLp_two_sumElim_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2.1⟩, fun k ↦ ⟨(h k).1.2, (h k).2.2⟩⟩,
      fun ⟨h1, h2⟩ k ↦ ⟨⟨(h1 k).1, (h2 k).1⟩, ⟨(h1 k).2, (h2 k).2⟩⟩⟩
  have hfwd : ∀ k : Fin N,
      (fun ω ↦ G.A k ω *ᵥ x k.castSucc ω + lambda2 G k ω *ᵥ Sum.elim (u k ω) (v k ω) + G.b k ω +
        G.noise k ω •
          (G.D k ω *ᵥ x k.castSucc ω + lambda4 G k ω *ᵥ Sum.elim (u k ω) (v k ω) + G.σ k ω)) =
      stateStep G u v k (x k.castSucc) :=
    fun k ↦ funext fun ω ↦ (stateStep_eq_compact G u v k (x k.castSucc) ω).symm
  have hterm :
      ((fun ω ↦ Sum.elim (y1 (Fin.last N) ω) (y2 (Fin.last N) ω)) =ᵐ[μ]
        fun ω ↦ termWeightMat G ω *ᵥ x (Fin.last N) ω + termWeightVec G ω) ↔
      (y1 (Fin.last N) =ᵐ[μ] fun ω ↦ G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω) ∧
      (y2 (Fin.last N) =ᵐ[μ] fun ω ↦ G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) := by
    rw [show (fun ω ↦ termWeightMat G ω *ᵥ x (Fin.last N) ω + termWeightVec G ω) =
        fun ω ↦ Sum.elim (G.G_N ω *ᵥ x (Fin.last N) ω + G.g_N ω)
          (G.H_N ω *ᵥ x (Fin.last N) ω + G.h_N ω) from
      funext fun ω ↦ by rw [termWeightMat_mulVec, termWeightVec_def, sumElim_add]]
    exact sumElim_ae_eq_iff
  have hcond_split :
      IsAdmissibleState G.filtration μ y1 → IsAdmissibleState G.filtration μ y2 →
      ∀ k : Fin N,
        ((fun ω ↦
          let mk := G.filtration k.castSucc
          (tildeA G k ω)ᵀ *ᵥ μ[fun ω' ↦ Sum.elim (y1 k.succ ω') (y2 k.succ ω') | mk] ω +
            (tildeD G k ω)ᵀ *ᵥ
              μ[fun ω' ↦ G.noise k ω' • Sum.elim (y1 k.succ ω') (y2 k.succ ω') | mk] ω +
            lambda5 G k ω *ᵥ x k.castSucc ω +
            (lambda6 G k ω)ᵀ *ᵥ Sum.elim (u k ω) (v k ω) + vecLambda1 G k ω) =ᵐ[μ]
          fun ω ↦ Sum.elim (dHamiltonian1Dx G μ k x u y1 ω)
            (dHamiltonian2Dx G μ k x v y2 ω)) ∧
        ((fun ω ↦
          let mk := G.filtration k.castSucc
          (lambda1 G k ω)ᵀ *ᵥ μ[fun ω' ↦ Sum.elim (y1 k.succ ω') (y2 k.succ ω') | mk] ω +
            (lambda3 G k ω)ᵀ *ᵥ
              μ[fun ω' ↦ G.noise k ω' • Sum.elim (y1 k.succ ω') (y2 k.succ ω') | mk] ω +
            (lambda6 G k ω * stackId n) *ᵥ x k.castSucc ω +
            lambda7 G k ω *ᵥ Sum.elim (u k ω) (v k ω) + vecLambda2 G k ω) =ᵐ[μ]
          fun ω ↦ Sum.elim (dHamiltonian1Du G μ k x u y1 ω)
            (dHamiltonian2Dv G μ k x v y2 ω)) := by
    intro hy1 hy2 k
    have hy1k := (isAdmissibleState_iff.mp hy1 k.succ).2
    have hy2k := (isAdmissibleState_iff.mp hy2 k.succ).2
    have hce1 := condExp_sumElim_ae_eq (m0 := G.filtration k.castSucc)
      (hy1k.integrable one_le_two) (hy2k.integrable one_le_two)
    have hce2 :
        μ[fun ω' ↦ G.noise k ω' • Sum.elim (y1 k.succ ω') (y2 k.succ ω') |
          G.filtration k.castSucc] =ᵐ[μ]
        fun ω ↦ Sum.elim
          (μ[fun ω' ↦ G.noise k ω' • y1 k.succ ω' | G.filtration k.castSucc] ω)
          (μ[fun ω' ↦ G.noise k ω' • y2 k.succ ω' | G.filtration k.castSucc] ω) := by
      rw [show (fun ω' ↦ G.noise k ω' • Sum.elim (y1 k.succ ω') (y2 k.succ ω')) =
          fun ω' ↦ Sum.elim (G.noise k ω' • y1 k.succ ω') (G.noise k ω' • y2 k.succ ω') from
        funext fun ω' ↦ smul_sumElim _ _ _]
      exact condExp_sumElim_ae_eq
        ((hw.hasUnitCondVar k).integrable_smul_of_memLp_two hy1k)
        ((hw.hasUnitCondVar k).integrable_smul_of_memLp_two hy2k)
    refine ⟨?_, ?_⟩
    · filter_upwards [hce1, hce2] with ω h1ω h2ω
      dsimp only
      rw [h1ω, h2ω, tildeA_transpose_mulVec_elim, tildeD_transpose_mulVec_elim, lambda5_mulVec,
        lambda6_transpose_mulVec_elim, vecLambda1_def, sumElim_add, sumElim_add, sumElim_add,
        sumElim_add]
      congr 1
    · filter_upwards [hce1, hce2] with ω h1ω h2ω
      dsimp only
      rw [h1ω, h2ω, lambda1_transpose_mulVec_elim, lambda3_transpose_mulVec_elim,
        lambda6_mul_stackId_mulVec, lambda7_mulVec_elim, vecLambda2_def, sumElim_add,
        sumElim_add, sumElim_add, sumElim_add]
      congr 1
  simp only [isUnifiedHamiltonianSolution_iff, isHamiltonianSystem1Solution_iff,
    isHamiltonianSystem2Solution_iff, hπ_adm, hY_adm, hfwd, hterm]
  constructor
  · rintro ⟨⟨hu, hv⟩, hx, ⟨hy1, hy2⟩, hx0, hxstep, ⟨hterm1, hterm2⟩, hback, hstat⟩
    have hsplit := hcond_split hy1 hy2
    have hback12 : ∀ k : Fin N,
        y1 k.castSucc =ᵐ[μ] dHamiltonian1Dx G μ k x u y1 ∧
        y2 k.castSucc =ᵐ[μ] dHamiltonian2Dx G μ k x v y2 := fun k ↦
      sumElim_ae_eq_iff.mp ((hback k).trans (hsplit k).1)
    have hstat12 : ∀ k : Fin N,
        dHamiltonian1Du G μ k x u y1 =ᵐ[μ] 0 ∧ dHamiltonian2Dv G μ k x v y2 =ᵐ[μ] 0 := fun k ↦
      sumElim_ae_eq_zero_iff.mp ((hsplit k).2.symm.trans (hstat k))
    exact ⟨⟨hu, hx, hy1, hx0, hxstep, hterm1, fun k ↦ (hback12 k).1, fun k ↦ (hstat12 k).1⟩,
      ⟨hv, hx, hy2, hx0, hxstep, hterm2, fun k ↦ (hback12 k).2, fun k ↦ (hstat12 k).2⟩⟩
  · rintro ⟨⟨hu, hx, hy1, hx0, hxstep, hterm1, hback1, hstat1⟩,
      ⟨hv, _, hy2, _, _, hterm2, hback2, hstat2⟩⟩
    have hsplit := hcond_split hy1 hy2
    refine ⟨⟨hu, hv⟩, hx, ⟨hy1, hy2⟩, hx0, hxstep, ⟨hterm1, hterm2⟩, ?_, ?_⟩
    · intro k; exact (sumElim_ae_eq_iff.mpr ⟨hback1 k, hback2 k⟩).trans (hsplit k).1.symm
    · intro k; exact (hsplit k).2.trans (sumElim_ae_eq_zero_iff.mpr ⟨hstat1 k, hstat2 k⟩)

/-- Characterization of open-loop Nash equilibria via existence of state and adjoint processes
solving the unified compact Hamiltonian system. -/
theorem isOpenLoopNashEquilibrium_iff_exists_unifiedHamiltonian {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      ∃ x Y, IsUnifiedHamiltonianSolution G μ ξ (fun k ω ↦ Sum.elim (u k ω) (v k ω)) x Y := by
  constructor
  · intro hNash
    have ⟨hu, hv, _, _⟩ := isOpenLoopNashEquilibrium_iff.mp hNash
    let x := stateProcess G ξ u v
    have hx := stateProcess_admissible hw h21 ξ hu hv
    let y1 := adjointProcess1 G μ x u
    let y2 := adjointProcess2 G μ x v
    have hy1 := adjointProcess1_isAdjoint1Solution hw h21 h22 hx hu
    have hy2 := adjointProcess2_isAdjoint2Solution hw h21 h22 hx hv
    have ⟨hstat1, hstat2⟩ :=
      (isOpenLoopNashEquilibrium_iff_stationarity hw h21 h22 h23 ξ hu hv hy1 hy2).mp hNash
    refine ⟨x, fun k ω ↦ Sum.elim (y1 k ω) (y2 k ω), ?_⟩
    rw [isUnifiedHamiltonianSolution_iff_coupled hw]
    have hx0 : x 0 =ᵐ[μ] fun _ ↦ ξ := Filter.EventuallyEq.of_eq (funext (stateProcess_zero G ξ u v))
    have hxstep : ∀ k : Fin N, x k.succ =ᵐ[μ] stateStep G u v k (x k.castSucc) := fun k ↦
      Filter.EventuallyEq.of_eq (funext fun ω ↦ by rw [stateStep_def]; exact stateProcess_succ ..)
    exact ⟨isHamiltonianSystem1Solution_iff.mpr
        ⟨hu, hx, (isAdjoint1Solution_iff.mp hy1).1, hx0, hxstep,
          (isAdjoint1Solution_iff.mp hy1).2.1, (isAdjoint1Solution_iff.mp hy1).2.2, hstat1⟩,
      isHamiltonianSystem2Solution_iff.mpr
        ⟨hv, hx, (isAdjoint2Solution_iff.mp hy2).1, hx0, hxstep,
          (isAdjoint2Solution_iff.mp hy2).2.1, (isAdjoint2Solution_iff.mp hy2).2.2, hstat2⟩⟩
  · rintro ⟨x, Y, hU⟩
    let y1 : Fin (N + 1) → Ω → (Fin n → ℝ) := fun k ω i ↦ Y k ω (Sum.inl i)
    let y2 : Fin (N + 1) → Ω → (Fin n → ℝ) := fun k ω i ↦ Y k ω (Sum.inr i)
    rw [show Y = fun k ω ↦ Sum.elim (y1 k ω) (y2 k ω) by funext k ω i; cases i <;> rfl,
      isUnifiedHamiltonianSolution_iff_coupled hw] at hU
    rcases hU with ⟨hH1, hH2⟩
    rcases isHamiltonianSystem1Solution_iff.mp hH1 with
      ⟨hu, _, hy1_adm, hx0, hxstep, hy1_last, hy1_back, hy1_stat⟩
    rcases isHamiltonianSystem2Solution_iff.mp hH2 with
      ⟨hv, _, hy2_adm, _, _, hy2_last, hy2_back, hy2_stat⟩
    have hx_ae := stateProcess_ae_eq_of_ae_recurrence hx0 hxstep
    have hy1 : IsAdjoint1Solution G μ (stateProcess G ξ u v) u y1 :=
      isAdjoint1Solution_iff.mpr ⟨hy1_adm,
        by filter_upwards [hy1_last, hx_ae (Fin.last N)] with ω h1 h2; rw [h1, h2],
        fun k ↦ by
          filter_upwards [hy1_back k, hx_ae k.castSucc] with ω h1 h2
          rw [h1, dHamiltonian1Dx_def, dHamiltonian1Dx_def, h2]⟩
    have hy2 : IsAdjoint2Solution G μ (stateProcess G ξ u v) v y2 :=
      isAdjoint2Solution_iff.mpr ⟨hy2_adm,
        by filter_upwards [hy2_last, hx_ae (Fin.last N)] with ω h1 h2; rw [h1, h2],
        fun k ↦ by
          filter_upwards [hy2_back k, hx_ae k.castSucc] with ω h1 h2
          rw [h1, dHamiltonian2Dx_def, dHamiltonian2Dx_def, h2]⟩
    refine (isOpenLoopNashEquilibrium_iff_stationarity hw h21 h22 h23 ξ hu hv hy1 hy2).mpr ⟨?_, ?_⟩
    · intro k; filter_upwards [hy1_stat k, hx_ae k.castSucc] with ω h1 h2
      rw [dHamiltonian1Du_def, ← h2]; exact h1
    · intro k; filter_upwards [hy2_stat k, hx_ae k.castSucc] with ω h1 h2
      rw [dHamiltonian2Dv_def, ← h2]; exact h1

/-- Any solution `(π, x, Y)` to the unified compact Hamiltonian system yields an open-loop Nash
equilibrium `(u, v)` obtained by splitting `π`, whose forward state process agrees almost
everywhere with `x`. -/
theorem isOpenLoopNashEquilibrium_of_isUnifiedHamiltonianSolution {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G) {ξ : Fin n → ℝ}
    {π : Fin N → Ω → (Fin m ⊕ Fin l → ℝ)} {x : Fin (N + 1) → Ω → (Fin n → ℝ)}
    {Y : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)} (hU : IsUnifiedHamiltonianSolution G μ ξ π x Y) :
    let u : Fin N → Ω → (Fin m → ℝ) := fun k ω ↦ π k ω ∘ Sum.inl
    let v : Fin N → Ω → (Fin l → ℝ) := fun k ω ↦ π k ω ∘ Sum.inr
    IsOpenLoopNashEquilibrium G μ ξ u v ∧
      ∀ k : Fin (N + 1), x k =ᵐ[μ] stateProcess G ξ u v k := by
  intro u v
  rw [show π = fun k ω ↦ Sum.elim (u k ω) (v k ω) by funext k ω i; cases i <;> rfl] at hU
  refine ⟨(isOpenLoopNashEquilibrium_iff_exists_unifiedHamiltonian hw h21 h22 h23 ξ u v).mpr
    ⟨x, Y, hU⟩, ?_⟩
  rcases isUnifiedHamiltonianSolution_iff.mp hU with ⟨_, _, _, hx0, hxstep, _, _, _⟩
  refine stateProcess_ae_eq_of_ae_recurrence hx0 fun k ↦ ?_
  filter_upwards [hxstep k] with ω hω
  rw [hω, stateStep_eq_compact]

end UnifiedHamiltonian

end Papers.arxiv_2410_01741
