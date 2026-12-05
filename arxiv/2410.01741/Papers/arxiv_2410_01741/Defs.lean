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

public import PaperLib.Probability.Martingale.UnitCondVar
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Problem Statement for Discrete-Time LQ Stochastic Non-Zero-Sum Difference Games

This module formalizes Section 2 of Yiwei Wu, Xun Li, and Qingxin Meng,
*Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference Games with Random Coefficients:
Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`):

- The finite-horizon filtered probability space $(\Omega, \mathcal{F}, \mathbb{F}, \mathbb{P})$
  modeled via Mathlib's `MeasureTheory.Filtration (Fin (N + 1)) mΩ`, where level `k : Fin (N + 1)`
  represents $\mathcal{F}_{k-1}$ (`0` represents $\mathcal{F}_{-1}$, `k.castSucc` represents
  $\mathcal{F}_{k-1}$, `k.succ` represents $\mathcal{F}_k$, and `Fin.last N` represents
  $\mathcal{F}_{N-1}$).
- The two-player linear-quadratic stochastic difference game carrier `LinearQuadraticGame`,
  standing noise hypotheses (`MartingaleDiffNoise` and the generalized `UnitCondVarNoise`), and
  Assumptions 2.1–2.3 (`AdmissibleStateCoeffs`, `AdmissibleCostCoeffs`, `UniformConvexity`).
- Admissible control and state process spaces (`IsAdmissibleU`, `IsAdmissibleV`,
  `IsAdmissibleState`, `IsBoundedStateMatrix`, `IsBoundedFeedbackGain`).
- Existence, uniqueness, admissibility, and affine-perturbation identities for the forward state
  equation (`stateProcess`) and homogeneous state equation (`homStateProcess`).
- The quadratic cost functionals (`cost1`, `cost2`) and homogeneous quadratic costs (`homCost1`,
  `homCost2`), their integrability, and Problem 2.2 (`IsOpenLoopNashEquilibrium`) together with
  its equivalence to the infimum formulation (`isOpenLoopNashEquilibrium_iff_sInf`).

## Main declarations

- `Papers.arxiv_2410_01741.LinearQuadraticGame`
- `Papers.arxiv_2410_01741.MartingaleDiffNoise`,
  `Papers.arxiv_2410_01741.UnitCondVarNoise`
- `Papers.arxiv_2410_01741.AdmissibleStateCoeffs`,
  `Papers.arxiv_2410_01741.AdmissibleCostCoeffs`,
  `Papers.arxiv_2410_01741.UniformConvexity`
- `Papers.arxiv_2410_01741.IsAdmissibleProcess`,
  `Papers.arxiv_2410_01741.IsAdmissibleU`, `Papers.arxiv_2410_01741.IsAdmissibleV`,
  `Papers.arxiv_2410_01741.IsAdmissibleState`,
  `Papers.arxiv_2410_01741.IsBoundedStateMatrix`,
  `Papers.arxiv_2410_01741.IsBoundedFeedbackGain`
- `Papers.arxiv_2410_01741.stateProcess`, `Papers.arxiv_2410_01741.stateProcess_unique`,
  `Papers.arxiv_2410_01741.stateProcess_admissible`
- `Papers.arxiv_2410_01741.homStateProcess`,
  `Papers.arxiv_2410_01741.homStateProcess_admissible`,
  `Papers.arxiv_2410_01741.stateProcess_add_smul_u`,
  `Papers.arxiv_2410_01741.stateProcess_add_smul_v`
- `Papers.arxiv_2410_01741.cost1`, `Papers.arxiv_2410_01741.cost2`,
  `Papers.arxiv_2410_01741.homCost1`, `Papers.arxiv_2410_01741.homCost2`,
  `Papers.arxiv_2410_01741.cost1Integrand_integrable`,
  `Papers.arxiv_2410_01741.cost2Integrand_integrable`
- `Papers.arxiv_2410_01741.IsOpenLoopNashEquilibrium`,
  `Papers.arxiv_2410_01741.isOpenLoopNashEquilibrium_iff_sInf`

## Source correspondence

- `Manuscript-Modified-Version20250620.tex`:
  - `\label{eq:martingale_diff}`: `MartingaleDiffNoise`, `UnitCondVarNoise`.
  - `\label{eq:2.1}`: `stateProcess`, `stateProcess_unique`, `stateProcess_admissible`.
  - `\label{eq:2.2}`, `\label{eq:2.3}`: `IsAdmissibleU`, `IsAdmissibleV`.
  - `\label{eq:2.4}`, `\label{eq:2.5}`: `cost1`, `cost2`, `cost1Integrand_integrable`,
    `cost2Integrand_integrable`.
  - `\label{ass:2.1}`: `AdmissibleStateCoeffs`.
  - `\label{ass:2.2}`: `AdmissibleCostCoeffs`.
  - `\label{ass:2.3}`: `UniformConvexity`.
  - `\label{pro:2.2}`: `IsOpenLoopNashEquilibrium`,
    `isOpenLoopNashEquilibrium_iff_sInf`.
  - `\label{eq:2.8}`, `\label{eq:2.10}`: `homStateProcess`, `homCost1`,
    `homCost2`.

## Formalization Notes

None in Section 2; see `Papers/arxiv_2410_01741/README.md` (`## Formalization Notes`) for Section 4
discrepancies.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

/-! ### Section 1: Game carrier and standing assumptions -/

/-- A discrete-time finite-horizon two-person linear-quadratic stochastic difference game with
random coefficients on a measurable space `(Ω, mΩ)`. The filtration `filtration k` represents
$\mathcal{F}_{k-1}$ for `k : Fin (N + 1)`. -/
structure LinearQuadraticGame (Ω : Type*) (mΩ : MeasurableSpace Ω) (N n m l : ℕ) where
  /-- Filtration `ℱ_k = filtration (k + 1)` with initial σ-algebra `ℱ_{-1} = filtration 0`. -/
  filtration : Filtration (Fin (N + 1)) mΩ
  /-- Scalar driving noise process `{ω_k}_{k=0}^{N-1}`. -/
  noise : Fin N → Ω → ℝ
  /-- Drift state coefficient matrix `A_k`. -/
  A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ
  /-- Drift Player-1 control coefficient matrix `B_k`. -/
  B : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ
  /-- Drift Player-2 control coefficient matrix `C_k`. -/
  C : Fin N → Ω → Matrix (Fin n) (Fin l) ℝ
  /-- Diffusion state coefficient matrix `D_k`. -/
  D : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ
  /-- Diffusion Player-1 control coefficient matrix `E_k`. -/
  E : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ
  /-- Diffusion Player-2 control coefficient matrix `F_k`. -/
  F : Fin N → Ω → Matrix (Fin n) (Fin l) ℝ
  /-- Inhomogeneous drift vector `b_k`. -/
  b : Fin N → Ω → (Fin n → ℝ)
  /-- Inhomogeneous diffusion vector `σ_k`. -/
  σ : Fin N → Ω → (Fin n → ℝ)
  /-- Player-1 running state weight matrix `Q_k`. -/
  Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ
  /-- Player-1 running cross weight matrix `L_k`. -/
  L : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ
  /-- Player-1 running control weight matrix `R_k`. -/
  R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ
  /-- Player-1 terminal state weight matrix `G_N`. -/
  G_N : Ω → Matrix (Fin n) (Fin n) ℝ
  /-- Player-1 terminal linear state weight `g_N`. -/
  g_N : Ω → (Fin n → ℝ)
  /-- Player-1 running linear state weight `q_k`. -/
  q : Fin N → Ω → (Fin n → ℝ)
  /-- Player-1 running linear control weight `ρ_k`. -/
  ρ : Fin N → Ω → (Fin m → ℝ)
  /-- Player-2 running state weight matrix `P_k`. -/
  P : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ
  /-- Player-2 running cross weight matrix `M_k`. -/
  M : Fin N → Ω → Matrix (Fin l) (Fin n) ℝ
  /-- Player-2 running control weight matrix `S_k`. -/
  S : Fin N → Ω → Matrix (Fin l) (Fin l) ℝ
  /-- Player-2 terminal state weight matrix `H_N`. -/
  H_N : Ω → Matrix (Fin n) (Fin n) ℝ
  /-- Player-2 terminal linear state weight `h_N`. -/
  h_N : Ω → (Fin n → ℝ)
  /-- Player-2 running linear state weight `p_k`. -/
  p : Fin N → Ω → (Fin n → ℝ)
  /-- Player-2 running linear control weight `θ_k`. -/
  θ : Fin N → Ω → (Fin l → ℝ)

section Assumptions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Standing noise condition requiring each `ω_k` to be `ℱ_k`-strongly measurable with unit
conditional second moment given `ℱ_{k-1}`. This strictly generalizes the martingale-difference
fourth-moment condition and suffices for all variational, Hamiltonian, and Riccati results. -/
def UnitCondVarNoise (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) : Prop :=
  ∀ k : Fin N,
    StronglyMeasurable[G.filtration k.succ] (G.noise k) ∧
    HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k)

/-- Definitional unfolding of `UnitCondVarNoise`. -/
theorem unitCondVarNoise_def (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) :
    UnitCondVarNoise μ G ↔
      ∀ k : Fin N,
        StronglyMeasurable[G.filtration k.succ] (G.noise k) ∧
        HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k) :=
  Iff.rfl

@[simp]
theorem unitCondVarNoise_iff {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l} :
    UnitCondVarNoise μ G ↔
      ∀ k : Fin N,
        StronglyMeasurable[G.filtration k.succ] (G.noise k) ∧
        HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k) :=
  Iff.rfl

/-- Strong measurability of `G.noise k` with respect to `ℱ_k`. -/
theorem UnitCondVarNoise.stronglyMeasurable {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h : UnitCondVarNoise μ G) (k : Fin N) :
    StronglyMeasurable[G.filtration k.succ] (G.noise k) :=
  (h k).1

/-- Unit conditional variance of `G.noise k` given `ℱ_{k-1}`. -/
theorem UnitCondVarNoise.hasUnitCondVar {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h : UnitCondVarNoise μ G) (k : Fin N) :
    HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k) :=
  (h k).2

/-- Full martingale-difference noise condition: each `ω_k` is `ℱ_k`-strongly measurable,
satisfies `𝔼[ω_k | ℱ_{k-1}] = 0` and `𝔼[ω_k² | ℱ_{k-1}] = 1` almost everywhere, and has finite
fourth moment `ω_k ∈ L⁴(μ)`. -/
def MartingaleDiffNoise (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) : Prop :=
  ∀ k : Fin N,
    StronglyMeasurable[G.filtration k.succ] (G.noise k) ∧
    μ[G.noise k | G.filtration k.castSucc] =ᵐ[μ] 0 ∧
    HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k) ∧
    MemLp (G.noise k) 4 μ

/-- Definitional unfolding of `MartingaleDiffNoise`. -/
theorem martingaleDiffNoise_def (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) :
    MartingaleDiffNoise μ G ↔
      ∀ k : Fin N,
        StronglyMeasurable[G.filtration k.succ] (G.noise k) ∧
        μ[G.noise k | G.filtration k.castSucc] =ᵐ[μ] 0 ∧
        HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k) ∧
        MemLp (G.noise k) 4 μ :=
  Iff.rfl

@[simp]
theorem martingaleDiffNoise_iff {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l} :
    MartingaleDiffNoise μ G ↔
      ∀ k : Fin N,
        StronglyMeasurable[G.filtration k.succ] (G.noise k) ∧
        μ[G.noise k | G.filtration k.castSucc] =ᵐ[μ] 0 ∧
        HasUnitCondVar μ (G.filtration k.castSucc) (G.noise k) ∧
        MemLp (G.noise k) 4 μ :=
  Iff.rfl

/-- Every martingale-difference noise satisfies `UnitCondVarNoise`. -/
theorem MartingaleDiffNoise.unitCondVarNoise {μ : Measure Ω}
    {G : LinearQuadraticGame Ω mΩ N n m l} (h : MartingaleDiffNoise μ G) :
    UnitCondVarNoise μ G :=
  fun k ↦ ⟨(h k).1, (h k).2.2.1⟩

/-- Adaptedness and `L∞`/`L²` regularity of the state-equation coefficient processes:
`A_k, B_k, C_k, D_k, E_k, F_k` are `ℱ_{k-1}`-strongly measurable and essentially bounded, while
`b_k, σ_k` are `ℱ_{k-1}`-strongly measurable and square integrable. -/
def AdmissibleStateCoeffs (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) : Prop :=
  ∀ k : Fin N,
    let mk := G.filtration k.castSucc
    (StronglyMeasurable[mk] (G.A k) ∧ MemLp (G.A k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.D k) ∧ MemLp (G.D k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.B k) ∧ MemLp (G.B k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.E k) ∧ MemLp (G.E k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.C k) ∧ MemLp (G.C k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.F k) ∧ MemLp (G.F k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.b k) ∧ MemLp (G.b k) 2 μ) ∧
    (StronglyMeasurable[mk] (G.σ k) ∧ MemLp (G.σ k) 2 μ)

/-- Definitional unfolding of `AdmissibleStateCoeffs`. -/
theorem admissibleStateCoeffs_def (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) :
    AdmissibleStateCoeffs μ G ↔
      ∀ k : Fin N,
        let mk := G.filtration k.castSucc
        (StronglyMeasurable[mk] (G.A k) ∧ MemLp (G.A k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.D k) ∧ MemLp (G.D k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.B k) ∧ MemLp (G.B k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.E k) ∧ MemLp (G.E k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.C k) ∧ MemLp (G.C k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.F k) ∧ MemLp (G.F k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.b k) ∧ MemLp (G.b k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.σ k) ∧ MemLp (G.σ k) 2 μ) :=
  Iff.rfl

@[simp]
theorem admissibleStateCoeffs_iff {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l} :
    AdmissibleStateCoeffs μ G ↔
      ∀ k : Fin N,
        let mk := G.filtration k.castSucc
        (StronglyMeasurable[mk] (G.A k) ∧ MemLp (G.A k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.D k) ∧ MemLp (G.D k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.B k) ∧ MemLp (G.B k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.E k) ∧ MemLp (G.E k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.C k) ∧ MemLp (G.C k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.F k) ∧ MemLp (G.F k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.b k) ∧ MemLp (G.b k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.σ k) ∧ MemLp (G.σ k) 2 μ) :=
  Iff.rfl

/-- Adaptedness, `L∞`/`L²` regularity, and pointwise symmetry of the cost weighting coefficients:
`G_N, H_N, Q_k, P_k, L_k, M_k, R_k, S_k` are adapted and essentially bounded (with
`G_N, H_N, Q_k, P_k, R_k, S_k` symmetric), and `g_N, h_N, q_k, p_k, ρ_k, θ_k` are adapted and
square integrable. -/
def AdmissibleCostCoeffs (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) : Prop :=
  let mN := G.filtration (Fin.last N)
  (StronglyMeasurable[mN] G.G_N ∧ MemLp G.G_N ∞ μ ∧ ∀ ω, (G.G_N ω)ᵀ = G.G_N ω) ∧
  (StronglyMeasurable[mN] G.H_N ∧ MemLp G.H_N ∞ μ ∧ ∀ ω, (G.H_N ω)ᵀ = G.H_N ω) ∧
  (StronglyMeasurable[mN] G.g_N ∧ MemLp G.g_N 2 μ) ∧
  (StronglyMeasurable[mN] G.h_N ∧ MemLp G.h_N 2 μ) ∧
  ∀ k : Fin N,
    let mk := G.filtration k.castSucc
    (StronglyMeasurable[mk] (G.Q k) ∧ MemLp (G.Q k) ∞ μ ∧ ∀ ω, (G.Q k ω)ᵀ = G.Q k ω) ∧
    (StronglyMeasurable[mk] (G.P k) ∧ MemLp (G.P k) ∞ μ ∧ ∀ ω, (G.P k ω)ᵀ = G.P k ω) ∧
    (StronglyMeasurable[mk] (G.L k) ∧ MemLp (G.L k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.M k) ∧ MemLp (G.M k) ∞ μ) ∧
    (StronglyMeasurable[mk] (G.R k) ∧ MemLp (G.R k) ∞ μ ∧ ∀ ω, (G.R k ω)ᵀ = G.R k ω) ∧
    (StronglyMeasurable[mk] (G.S k) ∧ MemLp (G.S k) ∞ μ ∧ ∀ ω, (G.S k ω)ᵀ = G.S k ω) ∧
    (StronglyMeasurable[mk] (G.q k) ∧ MemLp (G.q k) 2 μ) ∧
    (StronglyMeasurable[mk] (G.p k) ∧ MemLp (G.p k) 2 μ) ∧
    (StronglyMeasurable[mk] (G.ρ k) ∧ MemLp (G.ρ k) 2 μ) ∧
    (StronglyMeasurable[mk] (G.θ k) ∧ MemLp (G.θ k) 2 μ)

/-- Definitional unfolding of `AdmissibleCostCoeffs`. -/
theorem admissibleCostCoeffs_def (μ : Measure Ω) (G : LinearQuadraticGame Ω mΩ N n m l) :
    AdmissibleCostCoeffs μ G ↔
      let mN := G.filtration (Fin.last N)
      (StronglyMeasurable[mN] G.G_N ∧ MemLp G.G_N ∞ μ ∧ ∀ ω, (G.G_N ω)ᵀ = G.G_N ω) ∧
      (StronglyMeasurable[mN] G.H_N ∧ MemLp G.H_N ∞ μ ∧ ∀ ω, (G.H_N ω)ᵀ = G.H_N ω) ∧
      (StronglyMeasurable[mN] G.g_N ∧ MemLp G.g_N 2 μ) ∧
      (StronglyMeasurable[mN] G.h_N ∧ MemLp G.h_N 2 μ) ∧
      ∀ k : Fin N,
        let mk := G.filtration k.castSucc
        (StronglyMeasurable[mk] (G.Q k) ∧ MemLp (G.Q k) ∞ μ ∧ ∀ ω, (G.Q k ω)ᵀ = G.Q k ω) ∧
        (StronglyMeasurable[mk] (G.P k) ∧ MemLp (G.P k) ∞ μ ∧ ∀ ω, (G.P k ω)ᵀ = G.P k ω) ∧
        (StronglyMeasurable[mk] (G.L k) ∧ MemLp (G.L k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.M k) ∧ MemLp (G.M k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.R k) ∧ MemLp (G.R k) ∞ μ ∧ ∀ ω, (G.R k ω)ᵀ = G.R k ω) ∧
        (StronglyMeasurable[mk] (G.S k) ∧ MemLp (G.S k) ∞ μ ∧ ∀ ω, (G.S k ω)ᵀ = G.S k ω) ∧
        (StronglyMeasurable[mk] (G.q k) ∧ MemLp (G.q k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.p k) ∧ MemLp (G.p k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.ρ k) ∧ MemLp (G.ρ k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.θ k) ∧ MemLp (G.θ k) 2 μ) :=
  Iff.rfl

@[simp]
theorem admissibleCostCoeffs_iff {μ : Measure Ω} {G : LinearQuadraticGame Ω mΩ N n m l} :
    AdmissibleCostCoeffs μ G ↔
      let mN := G.filtration (Fin.last N)
      (StronglyMeasurable[mN] G.G_N ∧ MemLp G.G_N ∞ μ ∧ ∀ ω, (G.G_N ω)ᵀ = G.G_N ω) ∧
      (StronglyMeasurable[mN] G.H_N ∧ MemLp G.H_N ∞ μ ∧ ∀ ω, (G.H_N ω)ᵀ = G.H_N ω) ∧
      (StronglyMeasurable[mN] G.g_N ∧ MemLp G.g_N 2 μ) ∧
      (StronglyMeasurable[mN] G.h_N ∧ MemLp G.h_N 2 μ) ∧
      ∀ k : Fin N,
        let mk := G.filtration k.castSucc
        (StronglyMeasurable[mk] (G.Q k) ∧ MemLp (G.Q k) ∞ μ ∧ ∀ ω, (G.Q k ω)ᵀ = G.Q k ω) ∧
        (StronglyMeasurable[mk] (G.P k) ∧ MemLp (G.P k) ∞ μ ∧ ∀ ω, (G.P k ω)ᵀ = G.P k ω) ∧
        (StronglyMeasurable[mk] (G.L k) ∧ MemLp (G.L k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.M k) ∧ MemLp (G.M k) ∞ μ) ∧
        (StronglyMeasurable[mk] (G.R k) ∧ MemLp (G.R k) ∞ μ ∧ ∀ ω, (G.R k ω)ᵀ = G.R k ω) ∧
        (StronglyMeasurable[mk] (G.S k) ∧ MemLp (G.S k) ∞ μ ∧ ∀ ω, (G.S k ω)ᵀ = G.S k ω) ∧
        (StronglyMeasurable[mk] (G.q k) ∧ MemLp (G.q k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.p k) ∧ MemLp (G.p k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.ρ k) ∧ MemLp (G.ρ k) 2 μ) ∧
        (StronglyMeasurable[mk] (G.θ k) ∧ MemLp (G.θ k) 2 μ) :=
  Iff.rfl

/-- Uniform convexity condition on the quadratic cost weights: positive semidefiniteness of the
terminal weights `G_N, H_N`, uniform spectral lower bounds `R_k ≥ δ I` and `S_k ≥ δ I` for some
`δ > 0`, and positive semidefiniteness of the Schur complements `Q_k - L_kᵀ R_k⁻¹ L_k` and
`P_k - M_kᵀ S_k⁻¹ M_k`. -/
def UniformConvexity (G : LinearQuadraticGame Ω mΩ N n m l) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (∀ ω, (G.G_N ω).PosSemidef ∧ (G.H_N ω).PosSemidef) ∧
    ∀ (k : Fin N) (ω : Ω),
      (G.R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
      (G.S k ω - δ • (1 : Matrix (Fin l) (Fin l) ℝ)).PosSemidef ∧
      (G.Q k ω - (G.L k ω)ᵀ * (G.R k ω)⁻¹ * G.L k ω).PosSemidef ∧
      (G.P k ω - (G.M k ω)ᵀ * (G.S k ω)⁻¹ * G.M k ω).PosSemidef

/-- Definitional unfolding of `UniformConvexity`. -/
theorem uniformConvexity_def (G : LinearQuadraticGame Ω mΩ N n m l) :
    UniformConvexity G ↔
      ∃ δ : ℝ, 0 < δ ∧
        (∀ ω, (G.G_N ω).PosSemidef ∧ (G.H_N ω).PosSemidef) ∧
        ∀ (k : Fin N) (ω : Ω),
          (G.R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
          (G.S k ω - δ • (1 : Matrix (Fin l) (Fin l) ℝ)).PosSemidef ∧
          (G.Q k ω - (G.L k ω)ᵀ * (G.R k ω)⁻¹ * G.L k ω).PosSemidef ∧
          (G.P k ω - (G.M k ω)ᵀ * (G.S k ω)⁻¹ * G.M k ω).PosSemidef :=
  Iff.rfl

@[simp]
theorem uniformConvexity_iff {G : LinearQuadraticGame Ω mΩ N n m l} :
    UniformConvexity G ↔
      ∃ δ : ℝ, 0 < δ ∧
        (∀ ω, (G.G_N ω).PosSemidef ∧ (G.H_N ω).PosSemidef) ∧
        ∀ (k : Fin N) (ω : Ω),
          (G.R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
          (G.S k ω - δ • (1 : Matrix (Fin l) (Fin l) ℝ)).PosSemidef ∧
          (G.Q k ω - (G.L k ω)ᵀ * (G.R k ω)⁻¹ * G.L k ω).PosSemidef ∧
          (G.P k ω - (G.M k ω)ᵀ * (G.S k ω)⁻¹ * G.M k ω).PosSemidef :=
  Iff.rfl

end Assumptions

/-! ### Section 2: Admissible process spaces -/

section AdmissibleSpaces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Membership in $L^2_{\mathbb{F}}(\mathcal{T}; E)$: `f_k` is `ℱ_{k-1}`-strongly measurable and
belongs to `L²(μ)` for every `k ∈ Fin N`. -/
def IsAdmissibleProcess {E : Type*} [NormedAddCommGroup E]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω) (f : Fin N → Ω → E) : Prop :=
  ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (f k) ∧ MemLp (f k) 2 μ

/-- Definitional unfolding of `IsAdmissibleProcess`. -/
theorem isAdmissibleProcess_def {E : Type*} [NormedAddCommGroup E]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω) (f : Fin N → Ω → E) :
    IsAdmissibleProcess ℱ μ f ↔
      ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (f k) ∧ MemLp (f k) 2 μ :=
  Iff.rfl

@[simp]
theorem isAdmissibleProcess_iff {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω} {f : Fin N → Ω → E} :
    IsAdmissibleProcess ℱ μ f ↔
      ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (f k) ∧ MemLp (f k) 2 μ :=
  Iff.rfl

/-- Zero process is admissible in $L^2_{\mathbb{F}}(\mathcal{T}; E)$. -/
theorem isAdmissibleProcess_zero {E : Type*} [NormedAddCommGroup E]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω) :
    IsAdmissibleProcess ℱ μ (0 : Fin N → Ω → E) :=
  fun _ ↦ ⟨stronglyMeasurable_const, MemLp.zero⟩

/-- Sum of two admissible processes is admissible. -/
theorem IsAdmissibleProcess.add {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω} {f g : Fin N → Ω → E}
    (hf : IsAdmissibleProcess ℱ μ f) (hg : IsAdmissibleProcess ℱ μ g) :
    IsAdmissibleProcess ℱ μ (fun k ω ↦ f k ω + g k ω) :=
  fun k ↦ ⟨(hf k).1.add (hg k).1, (hf k).2.add (hg k).2⟩

/-- Difference of two admissible processes is admissible. -/
theorem IsAdmissibleProcess.sub {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω} {f g : Fin N → Ω → E}
    (hf : IsAdmissibleProcess ℱ μ f) (hg : IsAdmissibleProcess ℱ μ g) :
    IsAdmissibleProcess ℱ μ (fun k ω ↦ f k ω - g k ω) :=
  fun k ↦ ⟨(hf k).1.sub (hg k).1, (hf k).2.sub (hg k).2⟩

/-- Scalar multiple of an admissible process is admissible. -/
theorem IsAdmissibleProcess.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω} {f : Fin N → Ω → E}
    (c : ℝ) (hf : IsAdmissibleProcess ℱ μ f) :
    IsAdmissibleProcess ℱ μ (fun k ω ↦ c • f k ω) :=
  fun k ↦ ⟨(hf k).1.const_smul c, (hf k).2.const_smul c⟩

/-- Admissible control space $\mathcal{U} = L^2_{\mathbb{F}}(\mathcal{T}; \mathbb{R}^m)$ for
Player 1. -/
def IsAdmissibleU (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (u : Fin N → Ω → (Fin m → ℝ)) : Prop :=
  IsAdmissibleProcess G.filtration μ u

/-- Definitional unfolding of `IsAdmissibleU`. -/
theorem isAdmissibleU_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (u : Fin N → Ω → (Fin m → ℝ)) :
    IsAdmissibleU G μ u ↔ IsAdmissibleProcess G.filtration μ u :=
  Iff.rfl

@[simp]
theorem isAdmissibleU_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {u : Fin N → Ω → (Fin m → ℝ)} :
    IsAdmissibleU G μ u ↔
      ∀ k : Fin N, StronglyMeasurable[G.filtration k.castSucc] (u k) ∧ MemLp (u k) 2 μ :=
  Iff.rfl

/-- Admissible control space $\mathcal{V} = L^2_{\mathbb{F}}(\mathcal{T}; \mathbb{R}^l)$ for
Player 2. -/
def IsAdmissibleV (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (v : Fin N → Ω → (Fin l → ℝ)) : Prop :=
  IsAdmissibleProcess G.filtration μ v

/-- Definitional unfolding of `IsAdmissibleV`. -/
theorem isAdmissibleV_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (v : Fin N → Ω → (Fin l → ℝ)) :
    IsAdmissibleV G μ v ↔ IsAdmissibleProcess G.filtration μ v :=
  Iff.rfl

@[simp]
theorem isAdmissibleV_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {v : Fin N → Ω → (Fin l → ℝ)} :
    IsAdmissibleV G μ v ↔
      ∀ k : Fin N, StronglyMeasurable[G.filtration k.castSucc] (v k) ∧ MemLp (v k) 2 μ :=
  Iff.rfl

/-- Membership in $L^2_{\mathbb{F}}(\overline{\mathcal{T}}; E)$: `x_k` is `ℱ_{k-1}`-strongly
measurable and belongs to `L²(μ)` for every `k ∈ Fin (N + 1)`. -/
def IsAdmissibleState {E : Type*} [NormedAddCommGroup E]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω) (x : Fin (N + 1) → Ω → E) : Prop :=
  ∀ k : Fin (N + 1), StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 μ

/-- Definitional unfolding of `IsAdmissibleState`. -/
theorem isAdmissibleState_def {E : Type*} [NormedAddCommGroup E]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω) (x : Fin (N + 1) → Ω → E) :
    IsAdmissibleState ℱ μ x ↔
      ∀ k : Fin (N + 1), StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 μ :=
  Iff.rfl

@[simp]
theorem isAdmissibleState_iff {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω} {x : Fin (N + 1) → Ω → E} :
    IsAdmissibleState ℱ μ x ↔
      ∀ k : Fin (N + 1), StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 μ :=
  Iff.rfl

/-- Membership in $L^\infty_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^{\iota \times \kappa})$
under the Frobenius norm: `T_k` is `ℱ_{k-1}`-strongly measurable and essentially bounded for all
`k ∈ Fin (N + 1)`. -/
def IsBoundedStateMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix ι κ ℝ) : Prop :=
  ∀ k : Fin (N + 1), StronglyMeasurable[ℱ k] (T k) ∧ MemLp (T k) ∞ μ

/-- Definitional unfolding of `IsBoundedStateMatrix`. -/
theorem isBoundedStateMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω)
    (T : Fin (N + 1) → Ω → Matrix ι κ ℝ) :
    IsBoundedStateMatrix ℱ μ T ↔
      ∀ k : Fin (N + 1), StronglyMeasurable[ℱ k] (T k) ∧ MemLp (T k) ∞ μ :=
  Iff.rfl

@[simp]
theorem isBoundedStateMatrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω}
    {T : Fin (N + 1) → Ω → Matrix ι κ ℝ} :
    IsBoundedStateMatrix ℱ μ T ↔
      ∀ k : Fin (N + 1), StronglyMeasurable[ℱ k] (T k) ∧ MemLp (T k) ∞ μ :=
  Iff.rfl

/-- Membership in $L^\infty_{\mathbb{F}}(\mathcal{T}; \mathbb{R}^{\iota \times \kappa})$ under
the Frobenius norm: `K_k` is `ℱ_{k-1}`-strongly measurable and essentially bounded for all
`k ∈ Fin N`. -/
def IsBoundedFeedbackGain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix ι κ ℝ) : Prop :=
  ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (K k) ∧ MemLp (K k) ∞ μ

/-- Definitional unfolding of `IsBoundedFeedbackGain`. -/
theorem isBoundedFeedbackGain_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ℱ : Filtration (Fin (N + 1)) mΩ) (μ : Measure Ω)
    (K : Fin N → Ω → Matrix ι κ ℝ) :
    IsBoundedFeedbackGain ℱ μ K ↔
      ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (K k) ∧ MemLp (K k) ∞ μ :=
  Iff.rfl

@[simp]
theorem isBoundedFeedbackGain_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ℱ : Filtration (Fin (N + 1)) mΩ} {μ : Measure Ω}
    {K : Fin N → Ω → Matrix ι κ ℝ} :
    IsBoundedFeedbackGain ℱ μ K ↔
      ∀ k : Fin N, StronglyMeasurable[ℱ k.castSucc] (K k) ∧ MemLp (K k) ∞ μ :=
  Iff.rfl

end AdmissibleSpaces

/-! ### Section 3: State equation and homogeneous state equation -/

section StateEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- One-step transition of the controlled stochastic difference state equation. -/
def stateStep (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (k : Fin N) (x : Ω → (Fin n → ℝ)) (ω : Ω) : Fin n → ℝ :=
  G.A k ω *ᵥ x ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω + G.b k ω +
    G.noise k ω • (G.D k ω *ᵥ x ω + G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω + G.σ k ω)

/-- Definitional unfolding of `stateStep`. -/
theorem stateStep_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (k : Fin N) (x : Ω → (Fin n → ℝ)) (ω : Ω) :
    stateStep G u v k x ω =
      G.A k ω *ᵥ x ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω + G.b k ω +
        G.noise k ω • (G.D k ω *ᵥ x ω + G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω + G.σ k ω) := by
  rfl

/-- Unique forward solution $x^{(\xi, \mathbf{u}, \mathbf{v})}$ to the controlled linear stochastic
difference equation starting at deterministic initial state `ξ : Fin n → ℝ`. -/
def stateProcess (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    Fin (N + 1) → Ω → (Fin n → ℝ) :=
  Fin.induction (fun _ ↦ ξ) (fun k prev ↦ stateStep G u v k prev)

@[simp]
theorem stateProcess_zero (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    stateProcess G ξ u v 0 ω = ξ := by
  rfl

@[simp]
theorem stateProcess_succ (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (k : Fin N) (ω : Ω) :
    stateProcess G ξ u v k.succ ω =
      G.A k ω *ᵥ stateProcess G ξ u v k.castSucc ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω +
        G.b k ω + G.noise k ω • (G.D k ω *ᵥ stateProcess G ξ u v k.castSucc ω +
          G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω + G.σ k ω) := by
  rfl

/-- Any process satisfying the initial condition and one-step recurrence of the forward state
equation coincides pointwise with `stateProcess`. -/
theorem stateProcess_unique (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (x : Fin (N + 1) → Ω → (Fin n → ℝ))
    (h0 : ∀ ω, x 0 ω = ξ)
    (hstep : ∀ (k : Fin N) (ω : Ω), x k.succ ω = stateStep G u v k (x k.castSucc) ω) :
    x = stateProcess G ξ u v := by
  funext k
  refine Fin.induction ?_ ?_ k
  · funext ω; exact h0 ω
  · intro j ih
    funext ω
    rw [hstep j ω, ih]
    rfl

private theorem stronglyMeasurable_mulVec {ι κ : Type*} [Finite ι] [Fintype κ]
    {m0 : MeasurableSpace Ω} {M : Ω → Matrix ι κ ℝ} {x : Ω → κ → ℝ}
    (hM : StronglyMeasurable[m0] M) (hx : StronglyMeasurable[m0] x) :
    StronglyMeasurable[m0] (fun ω ↦ M ω *ᵥ x ω) := by
  rw [stronglyMeasurable_pi_iff]
  intro i
  have hM' := stronglyMeasurable_matrix_iff.mp hM
  have hx' := stronglyMeasurable_pi_iff.mp hx
  have heq : (fun ω ↦ (M ω *ᵥ x ω) i) = fun ω ↦ ∑ j : κ, M ω i j * x ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hM' i j).mul (hx' j)

/-- Under `UnitCondVarNoise` and `AdmissibleStateCoeffs`, the forward state process corresponding
to any admissible control pair `(u, v)` belongs to
$L^2_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^n)$. -/
theorem stateProcess_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    IsAdmissibleState G.filtration μ (stateProcess G ξ u v) := by
  intro k
  refine Fin.induction ?_ ?_ k
  · exact ⟨stronglyMeasurable_const, memLp_const ξ⟩
  · intro j ih
    have ⟨hA, hD, hB, hE, hC, hF, hb, hσ⟩ := h21 j
    have hdrift_meas : StronglyMeasurable[G.filtration j.castSucc]
        (fun ω ↦ G.A j ω *ᵥ stateProcess G ξ u v j.castSucc ω +
          G.B j ω *ᵥ u j ω + G.C j ω *ᵥ v j ω + G.b j ω) :=
      (((stronglyMeasurable_mulVec hA.1 ih.1).add (stronglyMeasurable_mulVec hB.1 (hu j).1)).add
        (stronglyMeasurable_mulVec hC.1 (hv j).1)).add hb.1
    have hdiff_meas : StronglyMeasurable[G.filtration j.castSucc]
        (fun ω ↦ G.D j ω *ᵥ stateProcess G ξ u v j.castSucc ω +
          G.E j ω *ᵥ u j ω + G.F j ω *ᵥ v j ω + G.σ j ω) :=
      (((stronglyMeasurable_mulVec hD.1 ih.1).add (stronglyMeasurable_mulVec hE.1 (hu j).1)).add
        (stronglyMeasurable_mulVec hF.1 (hv j).1)).add hσ.1
    have hdrift_lp : MemLp
        (fun ω ↦ G.A j ω *ᵥ stateProcess G ξ u v j.castSucc ω +
          G.B j ω *ᵥ u j ω + G.C j ω *ᵥ v j ω + G.b j ω) 2 μ :=
      (((hA.2.mulVec_of_memLp_top_memLp_two ih.2).add
        (hB.2.mulVec_of_memLp_top_memLp_two (hu j).2)).add
        (hC.2.mulVec_of_memLp_top_memLp_two (hv j).2)).add hb.2
    have hdiff_lp : MemLp
        (fun ω ↦ G.D j ω *ᵥ stateProcess G ξ u v j.castSucc ω +
          G.E j ω *ᵥ u j ω + G.F j ω *ᵥ v j ω + G.σ j ω) 2 μ :=
      (((hD.2.mulVec_of_memLp_top_memLp_two ih.2).add
        (hE.2.mulVec_of_memLp_top_memLp_two (hu j).2)).add
        (hF.2.mulVec_of_memLp_top_memLp_two (hv j).2)).add hσ.2
    have hle : G.filtration j.castSucc ≤ G.filtration j.succ :=
      G.filtration.mono (Fin.castSucc_le_succ j)
    refine ⟨(hdrift_meas.mono hle).add ((hw.stronglyMeasurable j).smul (hdiff_meas.mono hle)), ?_⟩
    exact hdrift_lp.add
      ((hw.hasUnitCondVar j).memLp_two_smul (G.filtration.le j.castSucc) hdiff_meas hdiff_lp)

/-- One-step transition of the homogeneous linear stochastic difference state equation. -/
def homStateStep (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ))
    (k : Fin N) (x : Ω → (Fin n → ℝ)) (ω : Ω) : Fin n → ℝ :=
  G.A k ω *ᵥ x ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω +
    G.noise k ω • (G.D k ω *ᵥ x ω + G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω)

/-- Unique forward solution $x^{(\mathbf{u}, \mathbf{v})}$ to the homogeneous stochastic difference
equation with zero initial state and zero inhomogeneous forcing terms. -/
def homStateProcess (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    Fin (N + 1) → Ω → (Fin n → ℝ) :=
  Fin.induction (fun _ ↦ 0) (fun k prev ↦ homStateStep G u v k prev)

@[simp]
theorem homStateProcess_zero (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    homStateProcess G u v 0 ω = 0 := by
  rfl

@[simp]
theorem homStateProcess_succ (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (k : Fin N) (ω : Ω) :
    homStateProcess G u v k.succ ω =
      G.A k ω *ᵥ homStateProcess G u v k.castSucc ω + G.B k ω *ᵥ u k ω + G.C k ω *ᵥ v k ω +
        G.noise k ω • (G.D k ω *ᵥ homStateProcess G u v k.castSucc ω +
          G.E k ω *ᵥ u k ω + G.F k ω *ᵥ v k ω) := by
  rfl

/-- Under `UnitCondVarNoise` and `AdmissibleStateCoeffs`, the homogeneous state process belongs to
$L^2_{\mathbb{F}}(\overline{\mathcal{T}}; \mathbb{R}^n)$. -/
theorem homStateProcess_admissible {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    IsAdmissibleState G.filtration μ (homStateProcess G u v) := by
  intro k
  refine Fin.induction ?_ ?_ k
  · exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  · intro j ih
    have ⟨hA, hD, hB, hE, hC, hF, _, _⟩ := h21 j
    have hdrift_meas : StronglyMeasurable[G.filtration j.castSucc]
        (fun ω ↦ G.A j ω *ᵥ homStateProcess G u v j.castSucc ω +
          G.B j ω *ᵥ u j ω + G.C j ω *ᵥ v j ω) :=
      ((stronglyMeasurable_mulVec hA.1 ih.1).add (stronglyMeasurable_mulVec hB.1 (hu j).1)).add
        (stronglyMeasurable_mulVec hC.1 (hv j).1)
    have hdiff_meas : StronglyMeasurable[G.filtration j.castSucc]
        (fun ω ↦ G.D j ω *ᵥ homStateProcess G u v j.castSucc ω +
          G.E j ω *ᵥ u j ω + G.F j ω *ᵥ v j ω) :=
      ((stronglyMeasurable_mulVec hD.1 ih.1).add (stronglyMeasurable_mulVec hE.1 (hu j).1)).add
        (stronglyMeasurable_mulVec hF.1 (hv j).1)
    have hdrift_lp : MemLp
        (fun ω ↦ G.A j ω *ᵥ homStateProcess G u v j.castSucc ω +
          G.B j ω *ᵥ u j ω + G.C j ω *ᵥ v j ω) 2 μ :=
      ((hA.2.mulVec_of_memLp_top_memLp_two ih.2).add
        (hB.2.mulVec_of_memLp_top_memLp_two (hu j).2)).add
        (hC.2.mulVec_of_memLp_top_memLp_two (hv j).2)
    have hdiff_lp : MemLp
        (fun ω ↦ G.D j ω *ᵥ homStateProcess G u v j.castSucc ω +
          G.E j ω *ᵥ u j ω + G.F j ω *ᵥ v j ω) 2 μ :=
      ((hD.2.mulVec_of_memLp_top_memLp_two ih.2).add
        (hE.2.mulVec_of_memLp_top_memLp_two (hu j).2)).add
        (hF.2.mulVec_of_memLp_top_memLp_two (hv j).2)
    have hle : G.filtration j.castSucc ≤ G.filtration j.succ :=
      G.filtration.mono (Fin.castSucc_le_succ j)
    refine ⟨(hdrift_meas.mono hle).add ((hw.stronglyMeasurable j).smul (hdiff_meas.mono hle)), ?_⟩
    exact hdrift_lp.add
      ((hw.hasUnitCondVar j).memLp_two_smul (G.filtration.le j.castSucc) hdiff_meas hdiff_lp)

/-- Affine perturbation identity for Player 1: perturbing `u` by `ε • w` shifts the state
trajectory by `ε • homStateProcess G w 0`. -/
theorem stateProcess_add_smul_u (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u w : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ε : ℝ)
    (k : Fin (N + 1)) (ω : Ω) :
    stateProcess G ξ (fun j ω' ↦ u j ω' + ε • w j ω') v k ω =
      stateProcess G ξ u v k ω + ε • homStateProcess G w 0 k ω := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [stateProcess_succ, homStateProcess_succ, ih, Pi.zero_apply, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_zero, add_zero, smul_add, smul_comm (G.noise j ω) ε]
    abel

/-- Affine perturbation identity for Player 2: perturbing `v` by `ε • z` shifts the state
trajectory by `ε • homStateProcess G 0 z`. -/
theorem stateProcess_add_smul_v (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v z : Fin N → Ω → (Fin l → ℝ)) (ε : ℝ)
    (k : Fin (N + 1)) (ω : Ω) :
    stateProcess G ξ u (fun j ω' ↦ v j ω' + ε • z j ω') k ω =
      stateProcess G ξ u v k ω + ε • homStateProcess G 0 z k ω := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [stateProcess_succ, homStateProcess_succ, ih, Pi.zero_apply, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_zero, add_zero, smul_add, smul_comm (G.noise j ω) ε]
    abel

/-- Linearity of `homStateProcess` in addition of Player 1's controls when `v = 0`. -/
theorem homStateProcess_add_u (G : LinearQuadraticGame Ω mΩ N n m l)
    (w₁ w₂ : Fin N → Ω → (Fin m → ℝ)) (k : Fin (N + 1)) (ω : Ω) :
    homStateProcess G (fun j ω' ↦ w₁ j ω' + w₂ j ω') 0 k ω =
      homStateProcess G w₁ 0 k ω + homStateProcess G w₂ 0 k ω := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [homStateProcess_succ, ih, Pi.zero_apply, Matrix.mulVec_add,
      Matrix.mulVec_zero, add_zero, smul_add]
    abel

/-- Linearity of `homStateProcess` in addition of Player 2's controls when `u = 0`. -/
theorem homStateProcess_add_v (G : LinearQuadraticGame Ω mΩ N n m l)
    (z₁ z₂ : Fin N → Ω → (Fin l → ℝ)) (k : Fin (N + 1)) (ω : Ω) :
    homStateProcess G 0 (fun j ω' ↦ z₁ j ω' + z₂ j ω') k ω =
      homStateProcess G 0 z₁ k ω + homStateProcess G 0 z₂ k ω := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [homStateProcess_succ, ih, Pi.zero_apply, Matrix.mulVec_add,
      Matrix.mulVec_zero, add_zero, smul_add]
    abel

/-- Linearity of `homStateProcess` in scalar multiplication of Player 1's control. -/
theorem homStateProcess_smul_u (G : LinearQuadraticGame Ω mΩ N n m l)
    (w : Fin N → Ω → (Fin m → ℝ)) (c : ℝ) (k : Fin (N + 1)) (ω : Ω) :
    homStateProcess G (fun j ω' ↦ c • w j ω') 0 k ω =
      c • homStateProcess G w 0 k ω := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [homStateProcess_succ, ih, Pi.zero_apply, Matrix.mulVec_smul, Matrix.mulVec_zero,
      add_zero, smul_add, smul_comm (G.noise j ω) c]

/-- Linearity of `homStateProcess` in scalar multiplication of Player 2's control. -/
theorem homStateProcess_smul_v (G : LinearQuadraticGame Ω mΩ N n m l)
    (z : Fin N → Ω → (Fin l → ℝ)) (c : ℝ) (k : Fin (N + 1)) (ω : Ω) :
    homStateProcess G 0 (fun j ω' ↦ c • z j ω') k ω =
      c • homStateProcess G 0 z k ω := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    simp only [homStateProcess_succ, ih, Pi.zero_apply, Matrix.mulVec_smul, Matrix.mulVec_zero,
      add_zero, smul_add, smul_comm (G.noise j ω) c]

end StateEquation

/-! ### Section 4: Cost functionals and open-loop Nash equilibrium -/

section CostAndNash

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ}

/-- Pointwise quadratic cost integrand inside the expectation of Player 1's cost functional. -/
def cost1Integrand (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) : ℝ :=
  let x := stateProcess G ξ u v
  (G.G_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
    2 * (G.g_N ω ⬝ᵥ x (Fin.last N) ω) +
    ∑ k : Fin N,
      ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
        2 * (((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ x k.castSucc ω) +
        (G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω +
        2 * (G.q k ω ⬝ᵥ x k.castSucc ω) +
        2 * (G.ρ k ω ⬝ᵥ u k ω))

/-- Definitional unfolding of `cost1Integrand`. -/
theorem cost1Integrand_def (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    cost1Integrand G ξ u v ω =
      let x := stateProcess G ξ u v
      (G.G_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
        2 * (G.g_N ω ⬝ᵥ x (Fin.last N) ω) +
        ∑ k : Fin N,
          ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
            2 * (((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ x k.castSucc ω) +
            (G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω +
            2 * (G.q k ω ⬝ᵥ x k.castSucc ω) +
            2 * (G.ρ k ω ⬝ᵥ u k ω)) := by
  rfl

/-- Player 1's quadratic cost functional $\mathcal{J}_1(0, \xi; \mathbf{u}, \mathbf{v})$. -/
noncomputable def cost1 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, cost1Integrand G ξ u v ω ∂μ

/-- Definitional unfolding of `cost1`. -/
theorem cost1_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    cost1 G μ ξ u v = (1 / 2 : ℝ) * ∫ ω, cost1Integrand G ξ u v ω ∂μ := by
  rfl

/-- Pointwise quadratic cost integrand inside the expectation of Player 2's cost functional. -/
def cost2Integrand (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) : ℝ :=
  let x := stateProcess G ξ u v
  (G.H_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
    2 * (G.h_N ω ⬝ᵥ x (Fin.last N) ω) +
    ∑ k : Fin N,
      ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
        2 * (((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ x k.castSucc ω) +
        (G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω +
        2 * (G.p k ω ⬝ᵥ x k.castSucc ω) +
        2 * (G.θ k ω ⬝ᵥ v k ω))

/-- Definitional unfolding of `cost2Integrand`. -/
theorem cost2Integrand_def (G : LinearQuadraticGame Ω mΩ N n m l) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    cost2Integrand G ξ u v ω =
      let x := stateProcess G ξ u v
      (G.H_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
        2 * (G.h_N ω ⬝ᵥ x (Fin.last N) ω) +
        ∑ k : Fin N,
          ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
            2 * (((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ x k.castSucc ω) +
            (G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω +
            2 * (G.p k ω ⬝ᵥ x k.castSucc ω) +
            2 * (G.θ k ω ⬝ᵥ v k ω)) := by
  rfl

/-- Player 2's quadratic cost functional $\mathcal{J}_2(0, \xi; \mathbf{u}, \mathbf{v})$. -/
noncomputable def cost2 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, cost2Integrand G ξ u v ω ∂μ

/-- Definitional unfolding of `cost2`. -/
theorem cost2_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω) (ξ : Fin n → ℝ)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    cost2 G μ ξ u v = (1 / 2 : ℝ) * ∫ ω, cost2Integrand G ξ u v ω ∂μ := by
  rfl

/-- Pointwise homogeneous quadratic cost integrand for Player 1. -/
def homCost1Integrand (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) : ℝ :=
  let x := homStateProcess G u v
  (G.G_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
    ∑ k : Fin N,
      ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
        2 * (((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ x k.castSucc ω) +
        (G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω)

/-- Definitional unfolding of `homCost1Integrand`. -/
theorem homCost1Integrand_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    homCost1Integrand G u v ω =
      let x := homStateProcess G u v
      (G.G_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
        ∑ k : Fin N,
          ((G.Q k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
            2 * (((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ x k.castSucc ω) +
            (G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω) := by
  rfl

/-- Player 1's homogeneous quadratic cost functional
$\mathcal{J}_1^0(0, 0; \mathbf{u}, \mathbf{v})$. -/
noncomputable def homCost1 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, homCost1Integrand G u v ω ∂μ

/-- Definitional unfolding of `homCost1`. -/
theorem homCost1_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    homCost1 G μ u v = (1 / 2 : ℝ) * ∫ ω, homCost1Integrand G u v ω ∂μ := by
  rfl

/-- Pointwise homogeneous quadratic cost integrand for Player 2. -/
def homCost2Integrand (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) : ℝ :=
  let x := homStateProcess G u v
  (G.H_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
    ∑ k : Fin N,
      ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
        2 * (((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ x k.castSucc ω) +
        (G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω)

/-- Definitional unfolding of `homCost2Integrand`. -/
theorem homCost2Integrand_def (G : LinearQuadraticGame Ω mΩ N n m l)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) (ω : Ω) :
    homCost2Integrand G u v ω =
      let x := homStateProcess G u v
      (G.H_N ω *ᵥ x (Fin.last N) ω) ⬝ᵥ x (Fin.last N) ω +
        ∑ k : Fin N,
          ((G.P k ω *ᵥ x k.castSucc ω) ⬝ᵥ x k.castSucc ω +
            2 * (((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ x k.castSucc ω) +
            (G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω) := by
  rfl

/-- Player 2's homogeneous quadratic cost functional
$\mathcal{J}_2^0(0, 0; \mathbf{u}, \mathbf{v})$. -/
noncomputable def homCost2 (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, homCost2Integrand G u v ω ∂μ

/-- Definitional unfolding of `homCost2`. -/
theorem homCost2_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    homCost2 G μ u v = (1 / 2 : ℝ) * ∫ ω, homCost2Integrand G u v ω ∂μ := by
  rfl

/-- Under `UnitCondVarNoise`, `AdmissibleStateCoeffs`, and `AdmissibleCostCoeffs`, Player 1's
cost integrand is integrable for every admissible control pair. -/
theorem cost1Integrand_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    Integrable (cost1Integrand G ξ u v) μ := by
  have hx := stateProcess_admissible hw h21 ξ hu hv
  have ⟨hGN, _, hgN, _, hrun⟩ := h22
  have hterm1 : Integrable (fun ω ↦ (G.G_N ω *ᵥ stateProcess G ξ u v (Fin.last N) ω) ⬝ᵥ
      stateProcess G ξ u v (Fin.last N) ω) μ :=
    (hGN.2.1.mulVec_of_memLp_top_memLp_two (hx (Fin.last N)).2).integrable_dotProduct_of_memLp_two
      (hx (Fin.last N)).2
  have hterm2 : Integrable (fun ω ↦ 2 * (G.g_N ω ⬝ᵥ stateProcess G ξ u v (Fin.last N) ω)) μ :=
    (hgN.2.integrable_dotProduct_of_memLp_two (hx (Fin.last N)).2).const_mul 2
  refine (hterm1.add hterm2).add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  have ⟨hQ, _, hL, _, hR, _, hq, _, hρ, _⟩ := hrun k
  have h1 : Integrable (fun ω ↦ (G.Q k ω *ᵥ stateProcess G ξ u v k.castSucc ω) ⬝ᵥ
      stateProcess G ξ u v k.castSucc ω) μ :=
    (hQ.2.1.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).integrable_dotProduct_of_memLp_two
      (hx k.castSucc).2
  have h2 : Integrable (fun ω ↦ 2 * (((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ
      stateProcess G ξ u v k.castSucc ω)) μ :=
    ((hL.2.transpose_matrix.mulVec_of_memLp_top_memLp_two
      (hu k).2).integrable_dotProduct_of_memLp_two (hx k.castSucc).2).const_mul 2
  have h3 : Integrable (fun ω ↦ (G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω) μ :=
    (hR.2.1.mulVec_of_memLp_top_memLp_two (hu k).2).integrable_dotProduct_of_memLp_two (hu k).2
  have h4 : Integrable (fun ω ↦ 2 * (G.q k ω ⬝ᵥ stateProcess G ξ u v k.castSucc ω)) μ :=
    (hq.2.integrable_dotProduct_of_memLp_two (hx k.castSucc).2).const_mul 2
  have h5 : Integrable (fun ω ↦ 2 * (G.ρ k ω ⬝ᵥ u k ω)) μ :=
    (hρ.2.integrable_dotProduct_of_memLp_two (hu k).2).const_mul 2
  exact (((h1.add h2).add h3).add h4).add h5

/-- Under `UnitCondVarNoise`, `AdmissibleStateCoeffs`, and `AdmissibleCostCoeffs`, Player 2's
cost integrand is integrable for every admissible control pair. -/
theorem cost2Integrand_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    (ξ : Fin n → ℝ) {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    Integrable (cost2Integrand G ξ u v) μ := by
  have hx := stateProcess_admissible hw h21 ξ hu hv
  have ⟨_, hHN, _, hhN, hrun⟩ := h22
  have hterm1 : Integrable (fun ω ↦ (G.H_N ω *ᵥ stateProcess G ξ u v (Fin.last N) ω) ⬝ᵥ
      stateProcess G ξ u v (Fin.last N) ω) μ :=
    (hHN.2.1.mulVec_of_memLp_top_memLp_two (hx (Fin.last N)).2).integrable_dotProduct_of_memLp_two
      (hx (Fin.last N)).2
  have hterm2 : Integrable (fun ω ↦ 2 * (G.h_N ω ⬝ᵥ stateProcess G ξ u v (Fin.last N) ω)) μ :=
    (hhN.2.integrable_dotProduct_of_memLp_two (hx (Fin.last N)).2).const_mul 2
  refine (hterm1.add hterm2).add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  have ⟨_, hP, _, hM, _, hS, _, hp, _, hθ⟩ := hrun k
  have h1 : Integrable (fun ω ↦ (G.P k ω *ᵥ stateProcess G ξ u v k.castSucc ω) ⬝ᵥ
      stateProcess G ξ u v k.castSucc ω) μ :=
    (hP.2.1.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).integrable_dotProduct_of_memLp_two
      (hx k.castSucc).2
  have h2 : Integrable (fun ω ↦ 2 * (((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ
      stateProcess G ξ u v k.castSucc ω)) μ :=
    ((hM.2.transpose_matrix.mulVec_of_memLp_top_memLp_two
      (hv k).2).integrable_dotProduct_of_memLp_two (hx k.castSucc).2).const_mul 2
  have h3 : Integrable (fun ω ↦ (G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω) μ :=
    (hS.2.1.mulVec_of_memLp_top_memLp_two (hv k).2).integrable_dotProduct_of_memLp_two (hv k).2
  have h4 : Integrable (fun ω ↦ 2 * (G.p k ω ⬝ᵥ stateProcess G ξ u v k.castSucc ω)) μ :=
    (hp.2.integrable_dotProduct_of_memLp_two (hx k.castSucc).2).const_mul 2
  have h5 : Integrable (fun ω ↦ 2 * (G.θ k ω ⬝ᵥ v k ω)) μ :=
    (hθ.2.integrable_dotProduct_of_memLp_two (hv k).2).const_mul 2
  exact (((h1.add h2).add h3).add h4).add h5

/-- Integrability of Player 1's homogeneous quadratic cost integrand. -/
theorem homCost1Integrand_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    Integrable (homCost1Integrand G u v) μ := by
  have hx := homStateProcess_admissible hw h21 hu hv
  have ⟨hGN, _, _, _, hrun⟩ := h22
  have hterm1 : Integrable (fun ω ↦ (G.G_N ω *ᵥ homStateProcess G u v (Fin.last N) ω) ⬝ᵥ
      homStateProcess G u v (Fin.last N) ω) μ :=
    (hGN.2.1.mulVec_of_memLp_top_memLp_two (hx (Fin.last N)).2).integrable_dotProduct_of_memLp_two
      (hx (Fin.last N)).2
  refine hterm1.add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  have ⟨hQ, _, hL, _, hR, _, _, _, _, _⟩ := hrun k
  have h1 : Integrable (fun ω ↦ (G.Q k ω *ᵥ homStateProcess G u v k.castSucc ω) ⬝ᵥ
      homStateProcess G u v k.castSucc ω) μ :=
    (hQ.2.1.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).integrable_dotProduct_of_memLp_two
      (hx k.castSucc).2
  have h2 : Integrable (fun ω ↦ 2 * (((G.L k ω)ᵀ *ᵥ u k ω) ⬝ᵥ
      homStateProcess G u v k.castSucc ω)) μ :=
    ((hL.2.transpose_matrix.mulVec_of_memLp_top_memLp_two
      (hu k).2).integrable_dotProduct_of_memLp_two (hx k.castSucc).2).const_mul 2
  have h3 : Integrable (fun ω ↦ (G.R k ω *ᵥ u k ω) ⬝ᵥ u k ω) μ :=
    (hR.2.1.mulVec_of_memLp_top_memLp_two (hu k).2).integrable_dotProduct_of_memLp_two (hu k).2
  exact (h1.add h2).add h3

/-- Integrability of Player 2's homogeneous quadratic cost integrand. -/
theorem homCost2Integrand_integrable {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G) (h22 : AdmissibleCostCoeffs μ G)
    {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)}
    (hu : IsAdmissibleU G μ u) (hv : IsAdmissibleV G μ v) :
    Integrable (homCost2Integrand G u v) μ := by
  have hx := homStateProcess_admissible hw h21 hu hv
  have ⟨_, hHN, _, _, hrun⟩ := h22
  have hterm1 : Integrable (fun ω ↦ (G.H_N ω *ᵥ homStateProcess G u v (Fin.last N) ω) ⬝ᵥ
      homStateProcess G u v (Fin.last N) ω) μ :=
    (hHN.2.1.mulVec_of_memLp_top_memLp_two (hx (Fin.last N)).2).integrable_dotProduct_of_memLp_two
      (hx (Fin.last N)).2
  refine hterm1.add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  have ⟨_, hP, _, hM, _, hS, _, _, _, _⟩ := hrun k
  have h1 : Integrable (fun ω ↦ (G.P k ω *ᵥ homStateProcess G u v k.castSucc ω) ⬝ᵥ
      homStateProcess G u v k.castSucc ω) μ :=
    (hP.2.1.mulVec_of_memLp_top_memLp_two (hx k.castSucc).2).integrable_dotProduct_of_memLp_two
      (hx k.castSucc).2
  have h2 : Integrable (fun ω ↦ 2 * (((G.M k ω)ᵀ *ᵥ v k ω) ⬝ᵥ
      homStateProcess G u v k.castSucc ω)) μ :=
    ((hM.2.transpose_matrix.mulVec_of_memLp_top_memLp_two
      (hv k).2).integrable_dotProduct_of_memLp_two (hx k.castSucc).2).const_mul 2
  have h3 : Integrable (fun ω ↦ (G.S k ω *ᵥ v k ω) ⬝ᵥ v k ω) μ :=
    (hS.2.1.mulVec_of_memLp_top_memLp_two (hv k).2).integrable_dotProduct_of_memLp_two (hv k).2
  exact (h1.add h2).add h3

/-- An admissible control pair `(u, v) ∈ 𝒰 × 𝒱` is an open-loop Nash equilibrium for initial state
`ξ` if `u` minimizes `cost1 G μ ξ · v` over `𝒰` and `v` minimizes `cost2 G μ ξ u ·` over `𝒱`. -/
def IsOpenLoopNashEquilibrium (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) : Prop :=
  IsAdmissibleU G μ u ∧
  IsAdmissibleV G μ v ∧
  (∀ u', IsAdmissibleU G μ u' → cost1 G μ ξ u v ≤ cost1 G μ ξ u' v) ∧
  (∀ v', IsAdmissibleV G μ v' → cost2 G μ ξ u v ≤ cost2 G μ ξ u v')

/-- Definitional unfolding of `IsOpenLoopNashEquilibrium`. -/
theorem isOpenLoopNashEquilibrium_def (G : LinearQuadraticGame Ω mΩ N n m l) (μ : Measure Ω)
    (ξ : Fin n → ℝ) (u : Fin N → Ω → (Fin m → ℝ)) (v : Fin N → Ω → (Fin l → ℝ)) :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      IsAdmissibleU G μ u ∧
      IsAdmissibleV G μ v ∧
      (∀ u', IsAdmissibleU G μ u' → cost1 G μ ξ u v ≤ cost1 G μ ξ u' v) ∧
      (∀ v', IsAdmissibleV G μ v' → cost2 G μ ξ u v ≤ cost2 G μ ξ u v') :=
  Iff.rfl

@[simp]
theorem isOpenLoopNashEquilibrium_iff {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {ξ : Fin n → ℝ} {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)} :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      IsAdmissibleU G μ u ∧
      IsAdmissibleV G μ v ∧
      (∀ u', IsAdmissibleU G μ u' → cost1 G μ ξ u v ≤ cost1 G μ ξ u' v) ∧
      (∀ v', IsAdmissibleV G μ v' → cost2 G μ ξ u v ≤ cost2 G μ ξ u v') :=
  Iff.rfl

/-- Equivalence between `IsOpenLoopNashEquilibrium` and the infimum formulation of unilateral
minimization for both players. -/
theorem isOpenLoopNashEquilibrium_iff_sInf {G : LinearQuadraticGame Ω mΩ N n m l} {μ : Measure Ω}
    {ξ : Fin n → ℝ} {u : Fin N → Ω → (Fin m → ℝ)} {v : Fin N → Ω → (Fin l → ℝ)} :
    IsOpenLoopNashEquilibrium G μ ξ u v ↔
      IsAdmissibleU G μ u ∧
      IsAdmissibleV G μ v ∧
      BddBelow ((fun u' ↦ cost1 G μ ξ u' v) '' {u' | IsAdmissibleU G μ u'}) ∧
      cost1 G μ ξ u v = sInf ((fun u' ↦ cost1 G μ ξ u' v) '' {u' | IsAdmissibleU G μ u'}) ∧
      BddBelow ((fun v' ↦ cost2 G μ ξ u v') '' {v' | IsAdmissibleV G μ v'}) ∧
      cost2 G μ ξ u v = sInf ((fun v' ↦ cost2 G μ ξ u v') '' {v' | IsAdmissibleV G μ v'}) := by
  constructor
  · rintro ⟨hu, hv, h1, h2⟩
    have hbdd1 : BddBelow ((fun u' ↦ cost1 G μ ξ u' v) '' {u' | IsAdmissibleU G μ u'}) :=
      ⟨cost1 G μ ξ u v, by rintro _ ⟨u', hu', rfl⟩; exact h1 u' hu'⟩
    have hbdd2 : BddBelow ((fun v' ↦ cost2 G μ ξ u v') '' {v' | IsAdmissibleV G μ v'}) :=
      ⟨cost2 G μ ξ u v, by rintro _ ⟨v', hv', rfl⟩; exact h2 v' hv'⟩
    refine ⟨hu, hv, hbdd1, ?_, hbdd2, ?_⟩
    · refine le_antisymm ?_ (csInf_le hbdd1 ⟨u, hu, rfl⟩)
      exact le_csInf ⟨_, ⟨u, hu, rfl⟩⟩ (by rintro _ ⟨u', hu', rfl⟩; exact h1 u' hu')
    · refine le_antisymm ?_ (csInf_le hbdd2 ⟨v, hv, rfl⟩)
      exact le_csInf ⟨_, ⟨v, hv, rfl⟩⟩ (by rintro _ ⟨v', hv', rfl⟩; exact h2 v' hv')
  · rintro ⟨hu, hv, hbdd1, heq1, hbdd2, heq2⟩
    refine ⟨hu, hv, ?_, ?_⟩
    · intro u' hu'
      rw [heq1]
      exact csInf_le hbdd1 ⟨u', hu', rfl⟩
    · intro v' hv'
      rw [heq2]
      exact csInf_le hbdd2 ⟨v', hv', rfl⟩

end CostAndNash

end Papers.arxiv_2410_01741
