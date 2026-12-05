module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.Defs

import Mathlib.Tactic.FinCases

/-!
# Decentralized Primal-Dual Algorithms `FSPDA-SA` and `FSPDA-STORM`

This module formalizes the two decentralized stochastic primal-dual algorithms developed in
`arXiv:2410.18774` on `EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms: the
stochastic gradient descent-ascent variant `FSPDA-SA` and the recursive momentum variance-reduced
variant `FSPDA-STORM`, together with their agent-wise neighborhood aggregation formulas, canonical
recursive trajectories, second-order `EXTRA` primal reduction, mean-field fixed-point and dual
gradient-tracking characterizations, asynchronous idle catch-up identities, and concrete
counterexamples on $K_2$ witnessing the compiled-source sign and scaling transcription
discrepancies in the summary algorithm boxes.

## Main declarations

- **Lagrangian primal gradients and `FSPDA-SA` recursion**: `lagPrimalGrad`, `smul_lagPrimalGrad`,
  `stocLagPrimalGrad`, `smul_stocLagPrimalGrad`, `fspdaSaPrimalStep`,
  `fspdaSaPrimalStep_eq_sub_stocLagPrimalGrad`, `fspdaSaDualStep`, `fspdaSaHatDualStep`,
  `toEuclideanLin_transpose_fspdaSaDualStep`, `agentBlock_fspdaSaPrimalStep`,
  `agentBlock_fspdaSaHatDualStep`, `IsFspdaSaRun`, `fspdaSaTraj`, `isFspdaSaRun_fspdaSaTraj`,
  `IsFspdaSaRun.eq_fspdaSaTraj`, `fspdaSa_extra_second_order`, `fspdaSa_extra_deterministic`.
- **Mean-field fixed-point analysis and dual gradient-tracking vector**:
  `netAvg_fspdaSaPrimalStep`, `dual_fixed_iff`, `dual_meaning_iff`, `dualTrackVec`,
  `toEuclideanLin_consensusMat_dualTrackVec`, `weightedNormSq_consensusMat_dualTrackVec`.
- **Recursive momentum variance-reduced `FSPDA-STORM` recursion**: `FspdaStormState`,
  `fspdaStormStep`, `agentBlock_fspdaStormStep_mx`, `agentBlock_fspdaStormStep_mlam`, `netAvgMom`,
  `netAvg_fspdaStormStep_x`, `netAvgMom_storm_step`, `IsFspdaStormRun`, `fspdaStormTraj`,
  `isFspdaStormRun_fspdaStormTraj`, `IsFspdaStormRun.eq_fspdaStormTraj`.
- **Complete-graph orientation, counterexamples, and asynchronous catch-up**:
  `completeOrientation`, `isOrientationOf_completeOrientation`,
  `fspdaSa_literal_eq8b_counterexample`, `fspdaStorm_literal_eq10_counterexample`,
  `fspdaSa_async_idle_catchup`, `fspdaSa_async_gossip_step`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`):
- Section 2:
  `lagPrimalGrad`, `stocLagPrimalGrad`, `fspdaSaPrimalStep`, `fspdaSaDualStep`,
  `fspdaSaHatDualStep`, `agentBlock_fspdaSaPrimalStep`, `agentBlock_fspdaSaHatDualStep`,
  `IsFspdaSaRun`, `fspdaSaTraj`.
- Section 2 and Appendix D
  (`\label{eq:net_avgmom}`, lines 1802–1830): `FspdaStormState`, `fspdaStormStep`,
  `agentBlock_fspdaStormStep_mx`, `agentBlock_fspdaStormStep_mlam`, `netAvgMom`,
  `netAvg_fspdaStormStep_x`, `netAvgMom_storm_step`, `IsFspdaStormRun`, `fspdaStormTraj`.
- Section 2.1: `fspdaSa_extra_second_order`,
  `fspdaSa_extra_deterministic`.
- Section 3.1:
  `netAvg_fspdaSaPrimalStep`, `dual_fixed_iff`, `dual_meaning_iff`, `dualTrackVec`,
  `toEuclideanLin_consensusMat_dualTrackVec`, `weightedNormSq_consensusMat_dualTrackVec`.
- Appendix A: `fspdaSa_async_idle_catchup`, `fspdaSa_async_gossip_step`.

## Formalization Notes

- In Section 2 (`\label{eq:fspdasa_dual}`, Eq. (8b)), propagating the reversed sign from
  `\label{eq:local-compute}` into $\widehat{\bm{\lambda}} = \mathbf{A}^\top \bm{\lambda}$ writes
  $\widehat{\bm{\lambda}}_i^{t+1} = \widehat{\bm{\lambda}}_i^t + \beta \sum_{j \in
  \mathcal{N}_i(\xi_a^t)} \mathbf{C}_{ij}(\xi_a^t)(\mathbf{x}_j^t - \mathbf{x}_i^t)$. From
  $\bm{\lambda}^{t+1} = \bm{\lambda}^t + \beta \mathbf{A}(\xi_a^t)\mathbf{x}^t$, left-multiplying by
  $\mathbf{A}^\top$ yields $\widehat{\bm{\lambda}}_i^{t+1} = \widehat{\bm{\lambda}}_i^t + \beta
  \sum_{j \in \mathcal{N}_i(\xi_a^t)} \mathbf{C}_{ij}(\xi_a^t)(\mathbf{x}_i^t - \mathbf{x}_j^t) =
  \widehat{\bm{\lambda}}_i^t - \beta \sum_{j \in \mathcal{N}_i(\xi_a^t)}
  \mathbf{C}_{ij}(\xi_a^t)(\mathbf{x}_j^t - \mathbf{x}_i^t)$ (`agentBlock_fspdaSaHatDualStep`). On
  $K_2$ with zero objectives and active edges, the literal `+` sign in Eq. (8b) violates the
  second-order `EXTRA` reduction `\label{eq:fspda_single}` at $t = 0$, breaks consensus after
  reaching $\mathbf{x}^1 = \mathbf{0}$, and strictly amplifies the initial consensus error by step
  $t = 4$ (`fspdaSa_literal_eq8b_counterexample`).
- In Section 2 (`\label{eq:fspda-vr}`, Eqs. (10c)–(10d)), the expanded local momentum formulas omit
  the $1/\alpha$ scaling on $\eta$ and $\gamma$, write $+\nabla f_i(\mathbf{x}_i^t; \xi_i^{t+1})$
  in place of $-\nabla f_i(\mathbf{x}_i^t; \xi_i^{t+1})$ inside the $(1 - a_x)$ control variate,
  and reverse the dual/Laplacian signs relative to the stacked STORM system
  `\label{eq:fspdavr_mom_main}` and Appendix D (lines 1804–1815), which all convergence proofs
  analyze (`agentBlock_fspdaStormStep_mx`, `agentBlock_fspdaStormStep_mlam`). On $K_2$ with
  quadratic objectives at an exact KKT saddle stationary state where `fspdaStormStep` stays fixed
  at $\mathbf{m}_x = \mathbf{0}$, the literal Eq. (10c) formula produces a nonzero momentum update
  (`fspdaStorm_literal_eq10_counterexample`).
-/

@[expose] public section

noncomputable section

open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. Lagrangian Primal Gradients, `FSPDA-SA` Recursion, and `EXTRA` Reduction -/

/-- Scaled deterministic primal augmented Lagrangian gradient
$\nabla_{\mathbf{x}} \mathcal{L}(\mathbf{x}, \bm{\lambda}) := \nabla \mathbf{f}(\mathbf{x}) +
\frac{\eta}{\alpha}\mathbf{A}^\top \bm{\lambda} +
\frac{\gamma}{\alpha}\mathbf{A}^\top \mathbf{R}\mathbf{A}\mathbf{x}$. -/
def lagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  stackedGrad gradf x + (η / α) • Aᵀ.toEuclideanLin lam + (γ / α) • (Aᵀ * R * A).toEuclideanLin x

/-- Definitional unfolding of `lagPrimalGrad`. -/
theorem lagPrimalGrad_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    lagPrimalGrad α η γ gradf A R x lam =
      stackedGrad gradf x + (η / α) • Aᵀ.toEuclideanLin lam +
        (γ / α) • (Aᵀ * R * A).toEuclideanLin x := rfl

/-- Scaling `lagPrimalGrad` by a nonzero primal step size $\alpha$ clears the $1/\alpha$ penalty
denominators. -/
theorem smul_lagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} {α : ℝ}
    (hα : α ≠ 0) (η γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    α • lagPrimalGrad α η γ gradf A R x lam =
      α • stackedGrad gradf x + η • Aᵀ.toEuclideanLin lam + γ • (Aᵀ * R * A).toEuclideanLin x := by
  simp only [lagPrimalGrad_def, smul_add, smul_smul, mul_div_cancel₀ _ hα]

/-- Network average of `lagPrimalGrad` when $\mathbf{A}^\top$ has zero column-block average. -/
theorem netAvg_lagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    netAvg (lagPrimalGrad α η γ gradf A R x lam) = netAvg (stackedGrad gradf x) := by
  rw [lagPrimalGrad_def, netAvg_add, netAvg_add, netAvg_smul, netAvg_smul, hA0 lam,
    Matrix.mul_assoc, toEuclideanLin_mul, hA0 _, smul_zero, smul_zero, add_zero, add_zero]

/-- Scaled stochastic primal augmented Lagrangian gradient
$\nabla_{\mathbf{x}} \mathcal{L}(\mathbf{x}, \bm{\lambda}; \xi) := \mathbf{g} +
\frac{\eta}{\alpha}\mathbf{A}^\top \bm{\lambda} +
\frac{\gamma}{\alpha}\mathbf{A}^\top \mathbf{A}(\xi_a)\mathbf{x}$. -/
def stocLagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η γ : ℝ)
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (ξ_a : E × Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (lam : EuclideanSpace ℝ (E × Fin d)) : EuclideanSpace ℝ (Fin n × Fin d) :=
  g + (η / α) • Aᵀ.toEuclideanLin lam + (γ / α) • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x

/-- Definitional unfolding of `stocLagPrimalGrad`. -/
theorem stocLagPrimalGrad_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η γ : ℝ)
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (ξ_a : E × Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (lam : EuclideanSpace ℝ (E × Fin d)) :
    stocLagPrimalGrad α η γ g A ξ_a x lam =
      g + (η / α) • Aᵀ.toEuclideanLin lam +
        (γ / α) • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x := rfl

/-- Scaling `stocLagPrimalGrad` by a nonzero primal step size $\alpha$ clears the $1/\alpha$
penalty denominators. -/
theorem smul_stocLagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} {α : ℝ}
    (hα : α ≠ 0) (η γ : ℝ) (g : EuclideanSpace ℝ (Fin n × Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (ξ_a : E × Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    α • stocLagPrimalGrad α η γ g A ξ_a x lam =
      α • g + η • Aᵀ.toEuclideanLin lam + γ • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x := by
  simp only [stocLagPrimalGrad_def, smul_add, smul_smul, mul_div_cancel₀ _ hα]

/-- Network average of `stocLagPrimalGrad` when $\mathbf{A}^\top$ has zero column-block average. -/
theorem netAvg_stocLagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η γ : ℝ)
    (g : EuclideanSpace ℝ (Fin n × Fin d)) {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (ξ_a : E × Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (lam : EuclideanSpace ℝ (E × Fin d)) :
    netAvg (stocLagPrimalGrad α η γ g A ξ_a x lam) = netAvg g := by
  rw [stocLagPrimalGrad_def, netAvg_add, netAvg_add, netAvg_smul, netAvg_smul, hA0 lam,
    toEuclideanLin_mul, hA0 _, smul_zero, smul_zero, add_zero, add_zero]

/-- Agent-wise block expansion of `stocLagPrimalGrad` on an oriented graph incidence matrix. -/
theorem agentBlock_stocLagPrimalGrad {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    (α η γ : ℝ) (g : EuclideanSpace ℝ (Fin n × Fin d))
    (ξ_a : (Fin n × Fin n) × Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (lam : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)) (i : Fin n) :
    agentBlock (stocLagPrimalGrad α η γ g (graphIncidence D d) ξ_a x lam) i =
      agentBlock g i + (η / α) • agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin lam) i +
        (γ / α) • ∑ j ∈ G.neighborFinset i,
          (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x i - agentBlock x j) := by
  rw [stocLagPrimalGrad_def, agentBlock_add, agentBlock_add, agentBlock_smul, agentBlock_smul,
    (agentBlock_graphIncidence_randIncidence hD ξ_a x i).1]

/-- One-step primal update of `FSPDA-SA`:
$\mathbf{x}^{t+1} = \mathbf{x}^t - \alpha \mathbf{g}^t - \eta \mathbf{A}^\top \bm{\lambda}^t -
\gamma \mathbf{A}^\top \mathbf{A}(\xi_a^t)\mathbf{x}^t$. -/
def fspdaSaPrimalStep {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α η γ : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  x - α • g - η • Aᵀ.toEuclideanLin lam - γ • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x

/-- Definitional unfolding of `fspdaSaPrimalStep`. -/
theorem fspdaSaPrimalStep_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α η γ : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    fspdaSaPrimalStep α η γ A x lam g ξ_a =
      x - α • g - η • Aᵀ.toEuclideanLin lam - γ • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x := rfl

/-- When $\alpha \ne 0$, `fspdaSaPrimalStep` coincides with a stochastic gradient descent step
$\mathbf{x} - \alpha \nabla_{\mathbf{x}} \mathcal{L}(\mathbf{x}, \bm{\lambda}; \xi)$. -/
theorem fspdaSaPrimalStep_eq_sub_stocLagPrimalGrad {E : Type*} [Fintype E] [DecidableEq E]
    {n d : ℕ} {α : ℝ} (hα : α ≠ 0) (η γ : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    fspdaSaPrimalStep α η γ A x lam g ξ_a =
      x - α • stocLagPrimalGrad α η γ g A ξ_a x lam := by
  rw [smul_stocLagPrimalGrad hα, fspdaSaPrimalStep_def]
  abel

/-- One-step edge-space dual update of `FSPDA-SA`:
$\bm{\lambda}^{t+1} = \bm{\lambda}^t + \beta \mathbf{A}(\xi_a^t)\mathbf{x}^t$. -/
def fspdaSaDualStep {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (β : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ξ_a : E × Fin d → ℝ) : EuclideanSpace ℝ (E × Fin d) :=
  lam + β • (randIncidence A ξ_a).toEuclideanLin x

/-- Definitional unfolding of `fspdaSaDualStep`. -/
theorem fspdaSaDualStep_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (β : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ξ_a : E × Fin d → ℝ) :
    fspdaSaDualStep β A x lam ξ_a = lam + β • (randIncidence A ξ_a).toEuclideanLin x := rfl

/-- One-step primal-space projected dual update
$\widehat{\bm{\lambda}}^{t+1} = \widehat{\bm{\lambda}}^t +
\beta \mathbf{A}^\top \mathbf{A}(\xi_a^t)\mathbf{x}^t$ for
$\widehat{\bm{\lambda}} = \mathbf{A}^\top \bm{\lambda}$. -/
def fspdaSaHatDualStep {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (β : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x hat_lam : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  hat_lam + β • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x

/-- Definitional unfolding of `fspdaSaHatDualStep`. -/
theorem fspdaSaHatDualStep_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (β : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x hat_lam : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    fspdaSaHatDualStep β A x hat_lam ξ_a =
      hat_lam + β • (Aᵀ * randIncidence A ξ_a).toEuclideanLin x := rfl

/-- Left-multiplying the edge-space dual step `fspdaSaDualStep` by $\mathbf{A}^\top$ yields the
projected primal-space dual step `fspdaSaHatDualStep`. -/
@[simp] theorem toEuclideanLin_transpose_fspdaSaDualStep {E : Type*} [Fintype E] [DecidableEq E]
    {n d : ℕ} (β : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ξ_a : E × Fin d → ℝ) :
    Aᵀ.toEuclideanLin (fspdaSaDualStep β A x lam ξ_a) =
      fspdaSaHatDualStep β A x (Aᵀ.toEuclideanLin lam) ξ_a := by
  rw [fspdaSaDualStep_def, fspdaSaHatDualStep_def, map_add, map_smul, toEuclideanLin_mul]

/-- Agent-wise neighborhood formula for the `FSPDA-SA` primal update on an oriented graph:
$[\mathbf{x}^{t+1}]_i = \mathbf{x}_i^t - \alpha \mathbf{g}_i^t - \eta [\mathbf{A}^\top
\bm{\lambda}^t]_i + \gamma \sum_{j \in \mathcal{N}_i}
\mathbf{C}_{ij}(\xi_a^t)(\mathbf{x}_j^t - \mathbf{x}_i^t)$. -/
theorem agentBlock_fspdaSaPrimalStep {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    (α η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (lam : EuclideanSpace ℝ ((Fin n × Fin n) × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d))
    (ξ_a : (Fin n × Fin n) × Fin d → ℝ) (i : Fin n) :
    agentBlock (fspdaSaPrimalStep α η γ (graphIncidence D d) x lam g ξ_a) i =
      agentBlock x i - α • agentBlock g i -
        η • agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin lam) i +
        γ • ∑ j ∈ G.neighborFinset i,
          (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x j - agentBlock x i) := by
  have h := agentBlock_graphIncidence_randIncidence hD ξ_a x i
  rw [fspdaSaPrimalStep_def, agentBlock_sub, agentBlock_sub, agentBlock_sub, agentBlock_smul,
    agentBlock_smul, agentBlock_smul, h.1, h.2, smul_neg, sub_neg_eq_add]

/-- Agent-wise neighborhood formula for the projected dual update `fspdaSaHatDualStep` on an
oriented graph: $[\widehat{\bm{\lambda}}^{t+1}]_i = \widehat{\bm{\lambda}}_i^t + \beta \sum_{j \in
\mathcal{N}_i} \mathbf{C}_{ij}(\xi_a^t)(\mathbf{x}_i^t - \mathbf{x}_j^t) =
\widehat{\bm{\lambda}}_i^t - \beta \sum_{j \in \mathcal{N}_i}
\mathbf{C}_{ij}(\xi_a^t)(\mathbf{x}_j^t - \mathbf{x}_i^t)$. -/
theorem agentBlock_fspdaSaHatDualStep {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    (β : ℝ) (x hat_lam : EuclideanSpace ℝ (Fin n × Fin d))
    (ξ_a : (Fin n × Fin n) × Fin d → ℝ) (i : Fin n) :
    agentBlock (fspdaSaHatDualStep β (graphIncidence D d) x hat_lam ξ_a) i =
      agentBlock hat_lam i + β • ∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x i - agentBlock x j) ∧
    agentBlock (fspdaSaHatDualStep β (graphIncidence D d) x hat_lam ξ_a) i =
      agentBlock hat_lam i - β • ∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D ξ_a i j).toEuclideanLin (agentBlock x j - agentBlock x i) := by
  have h := agentBlock_graphIncidence_randIncidence hD ξ_a x i
  refine ⟨?_, ?_⟩
  · rw [fspdaSaHatDualStep_def, agentBlock_add, agentBlock_smul, h.1]
  · rw [fspdaSaHatDualStep_def, agentBlock_add, agentBlock_smul, h.1, h.2, smul_neg,
      sub_eq_add_neg]

/-- Trajectory predicate asserting that $(\mathbf{x}^t, \bm{\lambda}^t)_{t \ge 0}$ evolves
according to the `FSPDA-SA` primal-dual recursion driven by gradient sequence `g` and mask
sequence `ξ_a`. -/
def IsFspdaSaRun {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α β η γ : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)) (lam : ℕ → EuclideanSpace ℝ (E × Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : ℕ → E × Fin d → ℝ) : Prop :=
  ∀ t : ℕ,
    x (t + 1) = fspdaSaPrimalStep α η γ A (x t) (lam t) (g t) (ξ_a t) ∧
    lam (t + 1) = fspdaSaDualStep β A (x t) (lam t) (ξ_a t)

/-- Definitional unfolding of `IsFspdaSaRun`. -/
theorem isFspdaSaRun_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α β η γ : ℝ) (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)) (lam : ℕ → EuclideanSpace ℝ (E × Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : ℕ → E × Fin d → ℝ) :
    IsFspdaSaRun α β η γ A x lam g ξ_a =
      ∀ t : ℕ,
        x (t + 1) = fspdaSaPrimalStep α η γ A (x t) (lam t) (g t) (ξ_a t) ∧
        lam (t + 1) = fspdaSaDualStep β A (x t) (lam t) (ξ_a t) := rfl

/-- Equivalence characterization of `IsFspdaSaRun`. -/
@[simp, grind =] theorem isFspdaSaRun_iff {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {α β η γ : ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {lam : ℕ → EuclideanSpace ℝ (E × Fin d)}
    {g : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {ξ_a : ℕ → E × Fin d → ℝ} :
    IsFspdaSaRun α β η γ A x lam g ξ_a ↔
      ∀ t : ℕ,
        x (t + 1) = fspdaSaPrimalStep α η γ A (x t) (lam t) (g t) (ξ_a t) ∧
        lam (t + 1) = fspdaSaDualStep β A (x t) (lam t) (ξ_a t) := Iff.rfl

/-- Canonical recursive primal-dual trajectory $(\mathbf{x}^t, \bm{\lambda}^t)_{t \ge 0}$ of
`FSPDA-SA` initialized at `(x₀, lam₀)` and driven by per-agent stochastic gradient samples `ζ` and
edge-coordinate masks `ξ_a`. -/
def fspdaSaTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (E × Fin d)
  | 0 => (x₀, lam₀)
  | t + 1 =>
    let cur := fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t
    (fspdaSaPrimalStep α η γ A cur.1 cur.2 (stackedStocGrad stocGrad cur.1 (ζ t)) (ξ_a t),
      fspdaSaDualStep β A cur.1 cur.2 (ξ_a t))

/-- Initial state of `fspdaSaTraj` at $t = 0$. -/
@[simp] theorem fspdaSaTraj_zero {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) :
    fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a 0 = (x₀, lam₀) := rfl

/-- Primal component of `fspdaSaTraj` at step $t + 1$. -/
@[simp] theorem fspdaSaTraj_succ_fst {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) (t : ℕ) :
    (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a (t + 1)).1 =
      fspdaSaPrimalStep α η γ A
        (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).1
        (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).2
        (stackedStocGrad stocGrad (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).1 (ζ t))
        (ξ_a t) := rfl

/-- Dual component of `fspdaSaTraj` at step $t + 1$. -/
@[simp] theorem fspdaSaTraj_succ_snd {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) (t : ℕ) :
    (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a (t + 1)).2 =
      fspdaSaDualStep β A
        (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).1
        (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).2
        (ξ_a t) := rfl

/-- The canonical recursive trajectory `fspdaSaTraj` satisfies `IsFspdaSaRun`. -/
theorem isFspdaSaRun_fspdaSaTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n × Fin d)) (lam₀ : EuclideanSpace ℝ (E × Fin d))
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) :
    IsFspdaSaRun α β η γ A
      (fun t ↦ (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).1)
      (fun t ↦ (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).2)
      (fun t ↦ stackedStocGrad stocGrad
        (fspdaSaTraj α β η γ stocGrad A x₀ lam₀ ζ ξ_a t).1 (ζ t))
      ξ_a := fun _ ↦ ⟨rfl, rfl⟩

/-- Uniqueness of `FSPDA-SA` trajectories: any sequence pair `(x, lam)` satisfying `IsFspdaSaRun`
with `stackedStocGrad` coincides with `fspdaSaTraj` from `(x 0, lam 0)`. -/
theorem IsFspdaSaRun.eq_fspdaSaTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] {α β η γ : ℝ}
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {lam : ℕ → EuclideanSpace ℝ (E × Fin d)}
    {ζ : ℕ → ∀ i : Fin n, Ξ_i i} {ξ_a : ℕ → E × Fin d → ℝ}
    (hrun : IsFspdaSaRun α β η γ A x lam
      (fun t ↦ stackedStocGrad stocGrad (x t) (ζ t)) ξ_a) (t : ℕ) :
    (x t, lam t) = fspdaSaTraj α β η γ stocGrad A (x 0) (lam 0) ζ ξ_a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases hrun t with ⟨hx, hlam⟩
    have hx' : x t = (fspdaSaTraj α β η γ stocGrad A (x 0) (lam 0) ζ ξ_a t).1 :=
      congrArg Prod.fst ih
    have hlam' : lam t = (fspdaSaTraj α β η γ stocGrad A (x 0) (lam 0) ζ ξ_a t).2 :=
      congrArg Prod.snd ih
    ext <;> simp [hx, hlam, hx', hlam']

/-- Second-order primal-only `EXTRA`-type recursion eliminating the dual sequence $\bm{\lambda}^t$
from any `FSPDA-SA` trajectory. -/
theorem fspdaSa_extra_second_order {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {α β η γ : ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {lam : ℕ → EuclideanSpace ℝ (E × Fin d)}
    {g : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {ξ_a : ℕ → E × Fin d → ℝ}
    (hrun : IsFspdaSaRun α β η γ A x lam g ξ_a) (t : ℕ) :
    x (t + 2) =
      ((2 : ℝ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) -
          γ • (Aᵀ * randIncidence A (ξ_a (t + 1)))).toEuclideanLin (x (t + 1)) -
        ((1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) -
          (γ - η * β) • (Aᵀ * randIncidence A (ξ_a t))).toEuclideanLin (x t) -
        α • (g (t + 1) - g t) := by
  have ht := (hrun t).1
  have hd := (hrun t).2
  have ht1 := (hrun (t + 1)).1
  have hsub : x (t + 2) - x (t + 1) =
      (x (t + 1) - x t) - α • (g (t + 1) - g t) -
        η • (Aᵀ.toEuclideanLin (lam (t + 1)) - Aᵀ.toEuclideanLin (lam t)) -
        γ • (Aᵀ * randIncidence A (ξ_a (t + 1))).toEuclideanLin (x (t + 1)) +
        γ • (Aᵀ * randIncidence A (ξ_a t)).toEuclideanLin (x t) := by
    rw [ht1, ht, fspdaSaPrimalStep_def, fspdaSaPrimalStep_def, smul_sub, smul_sub]
    abel
  have hlam_diff : Aᵀ.toEuclideanLin (lam (t + 1)) - Aᵀ.toEuclideanLin (lam t) =
      β • (Aᵀ * randIncidence A (ξ_a t)).toEuclideanLin (x t) := by
    rw [hd, toEuclideanLin_transpose_fspdaSaDualStep, fspdaSaHatDualStep_def, add_sub_cancel_left]
  rw [hlam_diff, smul_smul] at hsub
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [show (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).toEuclideanLin = LinearMap.id from
    Matrix.toLpLin_one 2]
  simp only [LinearMap.id_apply, two_smul, sub_smul]
  calc x (t + 2) = (x (t + 2) - x (t + 1)) + x (t + 1) := (sub_add_cancel _ _).symm
    _ = _ := by rw [hsub]; abel

/-- When every edge-coordinate entry is active ($\xi_a \equiv 1$), `randIncidence A` reduces to the
deterministic matrix `A`. -/
@[simp] theorem randIncidence_ones {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) : randIncidence A (fun _ ↦ 1) = A := by
  ext i j
  simp [randIncidence_apply]

/-- Deterministic static-graph specialization of the second-order `EXTRA` recursion: when all edges
and coordinates are active ($\xi_a \equiv 1$) and gradients are deterministic on an oriented graph
$(G, D)$, $\mathbf{A}^\top \mathbf{A}$ reduces to $\mathbf{L}_G \otimes \mathbf{I}_d$. -/
theorem fspdaSa_extra_deterministic {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    {α β η γ : ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)}
    {lam : ℕ → EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)}
    (hrun : IsFspdaSaRun α β η γ (graphIncidence D d) x lam
      (fun t ↦ stackedGrad gradf (x t)) (fun _ _ ↦ 1)) (t : ℕ) :
    x (t + 2) =
      ((2 : ℝ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) -
          γ • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).toEuclideanLin (x (t + 1)) -
        ((1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) -
          (γ - η * β) • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).toEuclideanLin (x t) -
        α • (stackedGrad gradf (x (t + 1)) - stackedGrad gradf (x t)) := by
  have h := fspdaSa_extra_second_order hrun t
  rwa [randIncidence_ones, graphIncidence_transpose_mul_self hD] at h

/-! ### 2. Fixed-Point Iteration Characterization and Dual Gradient-Tracking Vector -/

/-- One-step evolution of the network average $\bar{\mathbf{x}}^{t+1} = \bar{\mathbf{x}}^t -
\frac{\alpha}{n}\sum_{i=1}^n \mathbf{g}_i^t$ under `FSPDA-SA` whenever $\mathbf{A}^\top$ has zero
column-block average. -/
theorem netAvg_fspdaSaPrimalStep {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α η γ : ℝ) {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    netAvg (fspdaSaPrimalStep α η γ A x lam g ξ_a) =
      netAvg x - (α / (n : ℝ)) • ∑ i : Fin n, agentBlock g i := by
  rw [fspdaSaPrimalStep_def, netAvg_sub, netAvg_sub, netAvg_sub, netAvg_smul, netAvg_smul,
    netAvg_smul, hA0 lam, toEuclideanLin_mul, hA0 _, smul_zero, smul_zero, sub_zero, sub_zero,
    netAvg_def g, smul_smul, div_eq_mul_inv]

/-- Mean-field dual fixed-point equivalence: for $\beta \ne 0$ and strictly positive diagonal
selection probabilities $\mathbf{R} = \mathrm{diag}(r)$, $\bm{\lambda} + \beta \mathbf{R}\mathbf{A}
\mathbf{x} = \bm{\lambda}$ holds iff $\mathbf{R}\mathbf{A}\mathbf{x} = \mathbf{0}$, which holds iff
$\mathbf{A}\mathbf{x} = \mathbf{0}$. -/
theorem dual_fixed_iff {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {β : ℝ} (hβ : β ≠ 0) {r : E × Fin d → ℝ} (hr : ∀ e, 0 < r e)
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    (lam + β • (maskDiag r * A).toEuclideanLin x = lam ↔ (maskDiag r * A).toEuclideanLin x = 0) ∧
      ((maskDiag r * A).toEuclideanLin x = 0 ↔ A.toEuclideanLin x = 0) :=
  ⟨by simp [hβ], toEuclideanLin_maskDiag_mul_eq_zero_iff hr A x⟩

/-- Consensus preservation of the mean-field primal step from a consensual state
$\mathbf{x} = \mathbf{1}_\otimes \mathbf{z}$ is equivalent to the dual variable tracking the
difference $\eta \mathbf{A}^\top \bm{\lambda} = \alpha (\mathbf{1}_\otimes \nabla F(\mathbf{z}) -
\nabla \mathbf{f}(\mathbf{1}_\otimes \mathbf{z}))$ between global and local gradients. -/
theorem dual_meaning_iff {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α η : ℝ) {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    (let x := oneTensor n z
      let x_next := x - α • stackedGrad gradf x - η • Aᵀ.toEuclideanLin lam
      x_next - x = oneTensor n (netAvg x_next - netAvg x)) ↔
    η • Aᵀ.toEuclideanLin lam =
      α • (oneTensor n (globalGrad gradf z) - stackedGrad gradf (oneTensor n z)) := by
  dsimp only
  have havg :
      netAvg (oneTensor n z - α • stackedGrad gradf (oneTensor n z) - η • Aᵀ.toEuclideanLin lam) -
        netAvg (oneTensor n z) = -(α • globalGrad gradf z) := by
    rw [netAvg_sub, netAvg_sub, netAvg_smul, netAvg_smul, hA0 lam, smul_zero, sub_zero,
      netAvg_stackedGrad_oneTensor, sub_right_comm, sub_self, zero_sub]
  have hdiff :
      (oneTensor n z - α • stackedGrad gradf (oneTensor n z) - η • Aᵀ.toEuclideanLin lam) -
        oneTensor n z = -(α • stackedGrad gradf (oneTensor n z)) - η • Aᵀ.toEuclideanLin lam := by
    abel
  have hone_neg : oneTensor n (-(α • globalGrad gradf z)) =
      -(α • oneTensor n (globalGrad gradf z)) := by
    rw [← neg_smul, oneTensor_smul, neg_smul]
  rw [havg, hdiff, hone_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [smul_sub]
    calc η • Aᵀ.toEuclideanLin lam
        = -((-(α • stackedGrad gradf (oneTensor n z)) - η • Aᵀ.toEuclideanLin lam) +
            α • stackedGrad gradf (oneTensor n z)) := by abel
      _ = -(-(α • oneTensor n (globalGrad gradf z)) +
            α • stackedGrad gradf (oneTensor n z)) := by rw [h]
      _ = α • oneTensor n (globalGrad gradf z) -
            α • stackedGrad gradf (oneTensor n z) := by abel
  · rw [smul_sub] at h
    calc -(α • stackedGrad gradf (oneTensor n z)) - η • Aᵀ.toEuclideanLin lam
        = -(α • stackedGrad gradf (oneTensor n z)) -
            (α • oneTensor n (globalGrad gradf z) -
              α • stackedGrad gradf (oneTensor n z)) := by rw [h]
      _ = -(α • oneTensor n (globalGrad gradf z)) := by abel

/-- Dual gradient-tracking error vector
$\mathbf{v} := \mathbf{A}^\top \bm{\lambda} +
\frac{\alpha}{\eta}\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}})$. -/
def dualTrackVec {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  Aᵀ.toEuclideanLin lam + (α / η) • stackedGrad gradf (oneTensor n (netAvg x))

/-- Definitional unfolding of `dualTrackVec`. -/
theorem dualTrackVec_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ} (α η : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    dualTrackVec α η gradf A x lam =
      Aᵀ.toEuclideanLin lam + (α / η) • stackedGrad gradf (oneTensor n (netAvg x)) := rfl

/-- Centering projection $\mathbf{K}\mathbf{v}$ of `dualTrackVec` equals the deviation of
$\mathbf{A}^\top \bm{\lambda}$ from
$\frac{\alpha}{\eta}(\mathbf{1}_\otimes \nabla F(\bar{\mathbf{x}}) -
\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}}))$. -/
theorem toEuclideanLin_consensusMat_dualTrackVec {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (hn : 0 < n)
    (α η : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {lam : EuclideanSpace ℝ (E × Fin d)} (hlam0 : netAvg (Aᵀ.toEuclideanLin lam) = 0)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (consensusMat n d).toEuclideanLin (dualTrackVec α η gradf A x lam) =
      Aᵀ.toEuclideanLin lam - (α / η) •
        (oneTensor n (globalGrad gradf (netAvg x)) -
          stackedGrad gradf (oneTensor n (netAvg x))) := by
  rw [dualTrackVec_def, map_add, map_smul,
    toEuclideanLin_consensusMat_eq_self_of_netAvg_eq_zero hn hlam0,
    toEuclideanLin_consensusMat_of_pos hn, netAvg_stackedGrad_oneTensor, smul_sub, smul_sub]
  abel

/-- The $\mathbf{K}$-seminorm $\|\mathbf{v}\|_{\mathbf{K}}^2$ measures the squared Euclidean
gradient-tracking residual of $\mathbf{A}^\top \bm{\lambda}$. -/
theorem weightedNormSq_consensusMat_dualTrackVec {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (hn : 0 < n)
    (α η : ℝ) (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {lam : EuclideanSpace ℝ (E × Fin d)} (hlam0 : netAvg (Aᵀ.toEuclideanLin lam) = 0)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
        (dualTrackVec α η gradf A x lam) =
      ‖Aᵀ.toEuclideanLin lam - (α / η) •
        (oneTensor n (globalGrad gradf (netAvg x)) -
          stackedGrad gradf (oneTensor n (netAvg x)))‖ ^ 2 := by
  rw [← norm_sq_toEuclideanLin_consensusMat,
    toEuclideanLin_consensusMat_dualTrackVec hn α η gradf hlam0 x]

/-! ### 3. Recursive Momentum Variance-Reduced Algorithm `FSPDA-STORM` -/

/-- Four-tuple iterate state $(\mathbf{x}, \bm{\lambda}, \mathbf{m}_x, \mathbf{m}_\lambda)$ of
`FSPDA-STORM`. -/
@[ext] structure FspdaStormState (E : Type*) (n d : ℕ) where
  /-- Stacked primal iterate $\mathbf{x} \in \mathbb{R}^{nd}$. -/
  x : EuclideanSpace ℝ (Fin n × Fin d)
  /-- Edge-space dual iterate $\bm{\lambda} \in \mathbb{R}^{|E|d}$. -/
  lam : EuclideanSpace ℝ (E × Fin d)
  /-- Recursive primal STORM momentum estimator $\mathbf{m}_x \in \mathbb{R}^{nd}$. -/
  mx : EuclideanSpace ℝ (Fin n × Fin d)
  /-- Recursive dual STORM momentum estimator $\mathbf{m}_\lambda \in \mathbb{R}^{|E|d}$. -/
  mlam : EuclideanSpace ℝ (E × Fin d)

/-- One-step transition of `FSPDA-STORM` driven by fresh per-agent data sample `ζ_next` and random
edge-coordinate mask `ξ_a_next`. -/
def fspdaStormStep {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    FspdaStormState E n d :=
  let x_next := s.x - α • s.mx
  let lam_next := s.lam + β • s.mlam
  let g_new := stackedStocGrad stocGrad x_next ζ_next
  let g_old := stackedStocGrad stocGrad s.x ζ_next
  let mx_next := stocLagPrimalGrad α η γ g_new A ξ_a_next x_next lam_next +
    (1 - a_x) • (s.mx - stocLagPrimalGrad α η γ g_old A ξ_a_next s.x s.lam)
  let mlam_next := (randIncidence A ξ_a_next).toEuclideanLin x_next +
    (1 - a_lam) • (s.mlam - (randIncidence A ξ_a_next).toEuclideanLin s.x)
  ⟨x_next, lam_next, mx_next, mlam_next⟩

/-- Definitional unfolding of `fspdaStormStep`. -/
theorem fspdaStormStep_def {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next =
      let x_next := s.x - α • s.mx
      let lam_next := s.lam + β • s.mlam
      let g_new := stackedStocGrad stocGrad x_next ζ_next
      let g_old := stackedStocGrad stocGrad s.x ζ_next
      let mx_next := stocLagPrimalGrad α η γ g_new A ξ_a_next x_next lam_next +
        (1 - a_x) • (s.mx - stocLagPrimalGrad α η γ g_old A ξ_a_next s.x s.lam)
      let mlam_next := (randIncidence A ξ_a_next).toEuclideanLin x_next +
        (1 - a_lam) • (s.mlam - (randIncidence A ξ_a_next).toEuclideanLin s.x)
      ⟨x_next, lam_next, mx_next, mlam_next⟩ := rfl

/-- Primal iterate update $\mathbf{x}^{t+1} = \mathbf{x}^t - \alpha \mathbf{m}_x^t$ of
`fspdaStormStep`. -/
@[simp] theorem fspdaStormStep_x {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next).x = s.x - α • s.mx := rfl

/-- Dual iterate update $\bm{\lambda}^{t+1} = \bm{\lambda}^t + \beta \mathbf{m}_\lambda^t$ of
`fspdaStormStep`. -/
@[simp] theorem fspdaStormStep_lam {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next).lam =
      s.lam + β • s.mlam := rfl

/-- Primal STORM momentum update of `fspdaStormStep`. -/
theorem fspdaStormStep_mx {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next).mx =
      stocLagPrimalGrad α η γ (stackedStocGrad stocGrad (s.x - α • s.mx) ζ_next) A ξ_a_next
          (s.x - α • s.mx) (s.lam + β • s.mlam) +
        (1 - a_x) • (s.mx - stocLagPrimalGrad α η γ (stackedStocGrad stocGrad s.x ζ_next) A
          ξ_a_next s.x s.lam) := rfl

/-- Dual STORM momentum update of `fspdaStormStep`. -/
theorem fspdaStormStep_mlam {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next).mlam =
      (randIncidence A ξ_a_next).toEuclideanLin (s.x - α • s.mx) +
        (1 - a_lam) • (s.mlam - (randIncidence A ξ_a_next).toEuclideanLin s.x) := rfl

/-- Agent-wise neighborhood formula for the `FSPDA-STORM` primal momentum update on an oriented
graph $(G, D)$. -/
theorem agentBlock_fspdaStormStep_mx {n d : ℕ} {Ξ_i : Fin n → Type*}
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (s : FspdaStormState (Fin n × Fin n) n d)
    (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : (Fin n × Fin n) × Fin d → ℝ) (i : Fin n) :
    let x_next := s.x - α • s.mx
    let lam_next := s.lam + β • s.mlam
    agentBlock
        (fspdaStormStep α β η γ a_x a_lam stocGrad (graphIncidence D d) s ζ_next ξ_a_next).mx i =
      (stocGrad i (agentBlock x_next i) (ζ_next i) +
        (η / α) • agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin lam_next) i +
        (γ / α) • ∑ j ∈ G.neighborFinset i,
          (edgeCoordMask D ξ_a_next i j).toEuclideanLin
            (agentBlock x_next i - agentBlock x_next j)) +
      (1 - a_x) • (agentBlock s.mx i -
        (stocGrad i (agentBlock s.x i) (ζ_next i) +
          (η / α) • agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin s.lam) i +
          (γ / α) • ∑ j ∈ G.neighborFinset i,
            (edgeCoordMask D ξ_a_next i j).toEuclideanLin
              (agentBlock s.x i - agentBlock s.x j))) := by
  dsimp only
  rw [fspdaStormStep_mx, agentBlock_add, agentBlock_smul, agentBlock_sub,
    agentBlock_stocLagPrimalGrad hD, agentBlock_stocLagPrimalGrad hD,
    agentBlock_stackedStocGrad, agentBlock_stackedStocGrad]

/-- Agent-wise neighborhood formula for the projected dual STORM momentum
$\mathbf{A}^\top \mathbf{m}_\lambda^{t+1}$ on an oriented graph $(G, D)$. -/
theorem agentBlock_fspdaStormStep_mlam {n d : ℕ} {Ξ_i : Fin n → Type*}
    {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (s : FspdaStormState (Fin n × Fin n) n d)
    (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : (Fin n × Fin n) × Fin d → ℝ) (i : Fin n) :
    let x_next := s.x - α • s.mx
    agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin
        (fspdaStormStep α β η γ a_x a_lam stocGrad (graphIncidence D d) s ζ_next ξ_a_next).mlam)
        i =
      (∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D ξ_a_next i j).toEuclideanLin (agentBlock x_next i - agentBlock x_next j)) +
      (1 - a_lam) • (agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin s.mlam) i -
        ∑ j ∈ G.neighborFinset i,
          (edgeCoordMask D ξ_a_next i j).toEuclideanLin (agentBlock s.x i - agentBlock s.x j)) := by
  dsimp only
  rw [fspdaStormStep_mlam, map_add, map_smul, map_sub (graphIncidence D d)ᵀ.toEuclideanLin,
    ← toEuclideanLin_mul, ← toEuclideanLin_mul, agentBlock_add, agentBlock_smul, agentBlock_sub,
    (agentBlock_graphIncidence_randIncidence hD ξ_a_next (s.x - α • s.mx) i).1,
    (agentBlock_graphIncidence_randIncidence hD ξ_a_next s.x i).1]

/-- Network-average primal STORM momentum
$\overline{\mathbf{m}}_x := \frac{1}{n}\sum_{i=1}^n \mathbf{m}_{x, i} \in \mathbb{R}^d$. -/
def netAvgMom {n d : ℕ} (mx : EuclideanSpace ℝ (Fin n × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  netAvg mx

/-- Definitional unfolding of `netAvgMom`. -/
theorem netAvgMom_def {n d : ℕ} (mx : EuclideanSpace ℝ (Fin n × Fin d)) :
    netAvgMom mx = netAvg mx := rfl

/-- Network-average primal iterate update $\bar{\mathbf{x}}^{t+1} = \bar{\mathbf{x}}^t -
\alpha \overline{\mathbf{m}}_x^t$ of `FSPDA-STORM`. -/
theorem netAvg_fspdaStormStep_x {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    netAvg (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next).x =
      netAvg s.x - α • netAvgMom s.mx := by
  rw [fspdaStormStep_x, netAvg_sub, netAvg_smul, netAvgMom_def]

/-- Network-average primal STORM momentum recursion eliminating the dual and graph-penalty terms
whenever $\mathbf{A}^\top$ has zero column-block average. -/
theorem netAvgMom_storm_step {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (s : FspdaStormState E n d) (ζ_next : ∀ i : Fin n, Ξ_i i) (ξ_a_next : E × Fin d → ℝ) :
    netAvgMom (fspdaStormStep α β η γ a_x a_lam stocGrad A s ζ_next ξ_a_next).mx =
      netAvg (stackedStocGrad stocGrad (s.x - α • s.mx) ζ_next) +
        (1 - a_x) • (netAvgMom s.mx - netAvg (stackedStocGrad stocGrad s.x ζ_next)) := by
  rw [netAvgMom_def, fspdaStormStep_mx, netAvg_add, netAvg_smul, netAvg_sub,
    netAvg_stocLagPrimalGrad α η γ _ hA0, netAvg_stocLagPrimalGrad α η γ _ hA0, netAvgMom_def]

/-- Trajectory predicate asserting that $(s^t)_{t \ge 0}$ evolves according to `fspdaStormStep`
driven by sample sequences `ζ` and `ξ_a`. -/
def IsFspdaStormRun {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : ℕ → FspdaStormState E n d) (ζ : ℕ → ∀ i : Fin n, Ξ_i i)
    (ξ_a : ℕ → E × Fin d → ℝ) : Prop :=
  ∀ t : ℕ, s (t + 1) = fspdaStormStep α β η γ a_x a_lam stocGrad A (s t) (ζ (t + 1)) (ξ_a (t + 1))

/-- Definitional unfolding of `IsFspdaStormRun`. -/
theorem isFspdaStormRun_def {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s : ℕ → FspdaStormState E n d) (ζ : ℕ → ∀ i : Fin n, Ξ_i i)
    (ξ_a : ℕ → E × Fin d → ℝ) :
    IsFspdaStormRun α β η γ a_x a_lam stocGrad A s ζ ξ_a =
      ∀ t : ℕ,
        s (t + 1) =
          fspdaStormStep α β η γ a_x a_lam stocGrad A (s t) (ζ (t + 1)) (ξ_a (t + 1)) := rfl

/-- Equivalence characterization of `IsFspdaStormRun`. -/
@[simp, grind =] theorem isFspdaStormRun_iff {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] {α β η γ a_x a_lam : ℝ}
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {s : ℕ → FspdaStormState E n d} {ζ : ℕ → ∀ i : Fin n, Ξ_i i}
    {ξ_a : ℕ → E × Fin d → ℝ} :
    IsFspdaStormRun α β η γ a_x a_lam stocGrad A s ζ ξ_a ↔
      ∀ t : ℕ,
        s (t + 1) =
          fspdaStormStep α β η γ a_x a_lam stocGrad A (s t) (ζ (t + 1)) (ξ_a (t + 1)) := Iff.rfl

/-- Canonical recursive state trajectory $(s^t)_{t \ge 0}$ of `FSPDA-STORM` initialized at `s₀` and
driven by sample sequences `(ζ (t + 1), ξ_a (t + 1))`. -/
def fspdaStormTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*} [Fintype E] [DecidableEq E]
    (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d)
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) :
    ℕ → FspdaStormState E n d
  | 0 => s₀
  | t + 1 =>
    fspdaStormStep α β η γ a_x a_lam stocGrad A
      (fspdaStormTraj α β η γ a_x a_lam stocGrad A s₀ ζ ξ_a t) (ζ (t + 1)) (ξ_a (t + 1))

/-- Initial state of `fspdaStormTraj` at $t = 0$. -/
@[simp] theorem fspdaStormTraj_zero {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d)
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) :
    fspdaStormTraj α β η γ a_x a_lam stocGrad A s₀ ζ ξ_a 0 = s₀ := rfl

/-- Step equation of `fspdaStormTraj` at $t + 1$. -/
@[simp] theorem fspdaStormTraj_succ {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d)
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) (t : ℕ) :
    fspdaStormTraj α β η γ a_x a_lam stocGrad A s₀ ζ ξ_a (t + 1) =
      fspdaStormStep α β η γ a_x a_lam stocGrad A
        (fspdaStormTraj α β η γ a_x a_lam stocGrad A s₀ ζ ξ_a t) (ζ (t + 1)) (ξ_a (t + 1)) := rfl

/-- The canonical recursive trajectory `fspdaStormTraj` satisfies `IsFspdaStormRun`. -/
theorem isFspdaStormRun_fspdaStormTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] (α β η γ a_x a_lam : ℝ)
    (stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (s₀ : FspdaStormState E n d)
    (ζ : ℕ → ∀ i : Fin n, Ξ_i i) (ξ_a : ℕ → E × Fin d → ℝ) :
    IsFspdaStormRun α β η γ a_x a_lam stocGrad A
      (fspdaStormTraj α β η γ a_x a_lam stocGrad A s₀ ζ ξ_a) ζ ξ_a := fun _ ↦ rfl

/-- Uniqueness of `FSPDA-STORM` trajectories: any state sequence satisfying `IsFspdaStormRun`
coincides with `fspdaStormTraj` from `s 0`. -/
theorem IsFspdaStormRun.eq_fspdaStormTraj {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [Fintype E] [DecidableEq E] {α β η γ a_x a_lam : ℝ}
    {stocGrad : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {s : ℕ → FspdaStormState E n d}
    {ζ : ℕ → ∀ i : Fin n, Ξ_i i} {ξ_a : ℕ → E × Fin d → ℝ}
    (hrun : IsFspdaStormRun α β η γ a_x a_lam stocGrad A s ζ ξ_a) (t : ℕ) :
    s t = fspdaStormTraj α β η γ a_x a_lam stocGrad A (s 0) ζ ξ_a t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hrun t, ih, fspdaStormTraj_succ]

/-! ### 4. Complete-Graph Orientation and Compiled-Source Transcription Counterexamples -/

/-- Canonical acyclic orientation $i < j$ of the complete simple graph on `Fin n`. -/
def completeOrientation (n : ℕ) : Digraph (Fin n) where
  Adj i j := i < j

/-- Definitional unfolding of `completeOrientation`. -/
theorem completeOrientation_def (n : ℕ) : completeOrientation n = ⟨(· < ·)⟩ := rfl

/-- Adjacency in `completeOrientation n` is strict index inequality $i < j$. -/
@[simp, grind =] theorem completeOrientation_adj {n : ℕ} (i j : Fin n) :
    (completeOrientation n).Adj i j ↔ i < j := Iff.rfl

instance instDecidableRelCompleteOrientation (n : ℕ) :
    DecidableRel (completeOrientation n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i < j))

/-- `completeOrientation n` is an orientation of the complete simple graph `⊤` on `Fin n`. -/
theorem isOrientationOf_completeOrientation (n : ℕ) :
    (completeOrientation n).IsOrientationOf (⊤ : SimpleGraph (Fin n)) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Digraph.inf_adj, Digraph.reverse_adj, completeOrientation_adj, Digraph.bot_adj,
      iff_false, not_and]
    exact lt_asymm
  · ext i j
    simp only [Digraph.sup_adj, Digraph.reverse_adj, completeOrientation_adj,
      SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, ne_iff_lt_or_gt]

private def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ c

@[simp] private theorem vec1_apply (c : ℝ) (k : Fin 1) : vec1 c k = c := rfl
@[simp] private theorem vec1_zero : vec1 0 = 0 := by ext; rfl
private theorem vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by ext; rfl
private theorem vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by ext; rfl
private theorem vec1_smul (r a : ℝ) : r • vec1 a = vec1 (r * a) := by ext; rfl

private def pairVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  ofAgentBlocks ![vec1 a, vec1 b]

@[simp] private theorem pairVec_zero : pairVec 0 0 = 0 := by
  ext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> rfl

@[simp] private theorem agentBlock_pairVec_zero (a b : ℝ) :
    agentBlock (pairVec a b) 0 = vec1 a := by simp [pairVec]

@[simp] private theorem agentBlock_pairVec_one (a b : ℝ) :
    agentBlock (pairVec a b) 1 = vec1 b := by simp [pairVec]

private theorem pairVec_apply_zero (a b : ℝ) : pairVec a b (0, 0) = a := rfl
private theorem pairVec_apply_one (a b : ℝ) : pairVec a b (1, 0) = b := rfl

private theorem weightedNormSq_consensusMat_pairVec (a b : ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (pairVec a b) =
      (a - (a + b) / 2) ^ 2 + (b - (a + b) / 2) ^ 2 := by
  rw [weightedNormSq_consensusMat_eq_sum (by decide), Fin.sum_univ_two]
  have havg : netAvg (pairVec a b) = vec1 ((a + b) / 2) := by
    ext k
    fin_cases k
    simp only [netAvg_apply, Fin.sum_univ_two, pairVec, ofAgentBlocks_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec1_apply]
    ring
  have hnorm : ∀ c : ℝ, ‖vec1 c‖ ^ 2 = c ^ 2 := fun c ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, vec1_apply, Real.norm_eq_abs, sq_abs]
  rw [havg, agentBlock_pairVec_zero, agentBlock_pairVec_one, vec1_sub, vec1_sub, hnorm, hnorm]

private theorem edgeCoordMask_complete_two_ones {i j : Fin 2} (hne : i ≠ j) :
    edgeCoordMask (completeOrientation 2)
      (fun _ : (Fin 2 × Fin 2) × Fin 1 ↦ (1 : ℝ)) i j = 1 := by
  ext k l
  fin_cases k
  fin_cases l
  simp only [edgeCoordMask_def, maskDiag_apply, completeOrientation_adj, Matrix.one_apply,
    ↓reduceIte]
  rcases lt_or_gt_of_ne hne with hij | hji
  · simp [hij]
  · simp [lt_asymm hji, hji]

private theorem k2_neighbor_sum_ones (x : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    (∑ j ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0,
        (edgeCoordMask (completeOrientation 2) (fun _ ↦ 1) 0 j).toEuclideanLin
          (agentBlock x j - agentBlock x 0) =
      agentBlock x 1 - agentBlock x 0) ∧
    (∑ j ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 1,
        (edgeCoordMask (completeOrientation 2) (fun _ ↦ 1) 1 j).toEuclideanLin
          (agentBlock x j - agentBlock x 1) =
      agentBlock x 0 - agentBlock x 1) := by
  have hn0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have hn1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [hn0, Finset.sum_singleton, edgeCoordMask_complete_two_ones h01,
      Matrix.toEuclideanLin, Matrix.toLpLin_one]; rfl
  · rw [hn1, Finset.sum_singleton, edgeCoordMask_complete_two_ones h01.symm,
      Matrix.toEuclideanLin, Matrix.toLpLin_one]; rfl

private def litSaStepK2 (α η γ β : ℝ)
    (p : EuclideanSpace ℝ (Fin 2 × Fin 1) × EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    EuclideanSpace ℝ (Fin 2 × Fin 1) × EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  (ofAgentBlocks fun i ↦
      agentBlock p.1 i - α • (0 : EuclideanSpace ℝ (Fin 1)) - η • agentBlock p.2 i +
        γ • ∑ j ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset i,
          (edgeCoordMask (completeOrientation 2) (fun _ ↦ 1) i j).toEuclideanLin
            (agentBlock p.1 j - agentBlock p.1 i),
    ofAgentBlocks fun i ↦
      agentBlock p.2 i +
        β • ∑ j ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset i,
          (edgeCoordMask (completeOrientation 2) (fun _ ↦ 1) i j).toEuclideanLin
            (agentBlock p.1 j - agentBlock p.1 i))

private theorem litSaStepK2_pairVec (α η γ β a b la lb : ℝ) :
    litSaStepK2 α η γ β (pairVec a b, pairVec la lb) =
      (pairVec (a - η * la + γ * (b - a)) (b - η * lb + γ * (a - b)),
        pairVec (la + β * (b - a)) (lb + β * (a - b))) := by
  rcases k2_neighbor_sum_ones (pairVec a b) with ⟨hs0, hs1⟩
  refine Prod.ext (netVec_ext_agentBlock fun i ↦ ?_) (netVec_ext_agentBlock fun i ↦ ?_)
  · fin_cases i
    · dsimp only [litSaStepK2]
      rw [Fin.zero_eta, agentBlock_ofAgentBlocks, hs0, agentBlock_pairVec_zero,
        agentBlock_pairVec_one, agentBlock_pairVec_zero, agentBlock_pairVec_zero, smul_zero,
        sub_zero, vec1_sub, vec1_smul, vec1_smul, vec1_sub, vec1_add]
    · dsimp only [litSaStepK2]
      rw [Fin.mk_one, agentBlock_ofAgentBlocks, hs1, agentBlock_pairVec_one,
        agentBlock_pairVec_zero, agentBlock_pairVec_one, agentBlock_pairVec_one, smul_zero,
        sub_zero, vec1_sub, vec1_smul, vec1_smul, vec1_sub, vec1_add]
  · fin_cases i
    · dsimp only [litSaStepK2]
      rw [Fin.zero_eta, agentBlock_ofAgentBlocks, hs0, agentBlock_pairVec_zero,
        agentBlock_pairVec_one, agentBlock_pairVec_zero, agentBlock_pairVec_zero, vec1_sub,
        vec1_smul, vec1_add]
    · dsimp only [litSaStepK2]
      rw [Fin.mk_one, agentBlock_ofAgentBlocks, hs1, agentBlock_pairVec_one,
        agentBlock_pairVec_zero, agentBlock_pairVec_one, agentBlock_pairVec_one, vec1_sub,
        vec1_smul, vec1_add]

private theorem single_zero_eq_vec1 (c : ℝ) :
    EuclideanSpace.single (0 : Fin 1) c = vec1 c := by
  ext k
  fin_cases k
  simp [vec1]

/-- Counterexample on $K_2$ ($n = 2, d = 1$, zero objectives, active deterministic mask
$\xi_a \equiv 1$, positive step sizes $\alpha = 1/10, \gamma = 1/2, \eta = 1/2, \beta = 1$)
demonstrating that coupling the `FSPDA-SA` primal update with the literal $+\beta \sum_{j \in
\mathcal{N}_i} \mathbf{C}_{ij}(\xi_a)(\mathbf{x}_j - \mathbf{x}_i)$ sign in the projected dual
update violates the second-order `EXTRA` identity at $t = 0$, breaks consensus after reaching
$\mathbf{x}^1 = \mathbf{0}$, and strictly amplifies the initial consensus error by step $t = 4$. -/
theorem fspdaSa_literal_eq8b_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let D := completeOrientation 2
    let A := graphIncidence D 1
    let α : ℝ := 1 / 10
    let γ : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    let β : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      ofAgentBlocks ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)]
    let step :
        EuclideanSpace ℝ (Fin 2 × Fin 1) × EuclideanSpace ℝ (Fin 2 × Fin 1) →
          EuclideanSpace ℝ (Fin 2 × Fin 1) × EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      fun p ↦
        (ofAgentBlocks fun i ↦
            agentBlock p.1 i - α • (0 : EuclideanSpace ℝ (Fin 1)) - η • agentBlock p.2 i +
              γ • ∑ j ∈ G.neighborFinset i,
                (edgeCoordMask D (fun _ ↦ 1) i j).toEuclideanLin
                  (agentBlock p.1 j - agentBlock p.1 i),
          ofAgentBlocks fun i ↦
            agentBlock p.2 i +
              β • ∑ j ∈ G.neighborFinset i,
                (edgeCoordMask D (fun _ ↦ 1) i j).toEuclideanLin
                  (agentBlock p.1 j - agentBlock p.1 i))
    let x_lit : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun t ↦ (step^[t] (x₀, 0)).1
    x₀ (0, 0) = 1 ∧ x₀ (1, 0) = -1 ∧
      x_lit 2 ≠
        ((2 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) -
            γ • (Aᵀ * randIncidence A (fun _ ↦ 1))).toEuclideanLin (x_lit 1) -
          ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) -
            (γ - η * β) • (Aᵀ * randIncidence A (fun _ ↦ 1))).toEuclideanLin (x_lit 0) ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (x_lit 1) = 0 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (x_lit 1) <
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (x_lit 2) ∧
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq x₀ <
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (x_lit 4) := by
  dsimp only
  have hx₀ : (ofAgentBlocks
      ![EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)]) = pairVec 1 (-1) := by
    rw [single_zero_eq_vec1, single_zero_eq_vec1]
    rfl
  have hstep_eq :
      (fun p : EuclideanSpace ℝ (Fin 2 × Fin 1) × EuclideanSpace ℝ (Fin 2 × Fin 1) ↦
        (ofAgentBlocks fun i ↦
            agentBlock p.1 i - (1 / 10 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) -
              (1 / 2 : ℝ) • agentBlock p.2 i +
              (1 / 2 : ℝ) • ∑ j ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset i,
                (edgeCoordMask (completeOrientation 2) (fun _ ↦ 1) i j).toEuclideanLin
                  (agentBlock p.1 j - agentBlock p.1 i),
          ofAgentBlocks fun i ↦
            agentBlock p.2 i +
              (1 : ℝ) • ∑ j ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset i,
                (edgeCoordMask (completeOrientation 2) (fun _ ↦ 1) i j).toEuclideanLin
                  (agentBlock p.1 j - agentBlock p.1 i))) =
      litSaStepK2 (1 / 10) (1 / 2) (1 / 2) 1 := rfl
  rw [hx₀, hstep_eq]
  have ht0 : (litSaStepK2 (1 / 10) (1 / 2) (1 / 2) 1)^[0] (pairVec 1 (-1), 0) =
      (pairVec 1 (-1), 0) := rfl
  have ht1 : (litSaStepK2 (1 / 10) (1 / 2) (1 / 2) 1)^[1] (pairVec 1 (-1), 0) =
      (pairVec 0 0, pairVec (-2) 2) := by
    rw [Function.iterate_one, ← pairVec_zero, litSaStepK2_pairVec]
    norm_num
  have ht2 : (litSaStepK2 (1 / 10) (1 / 2) (1 / 2) 1)^[2] (pairVec 1 (-1), 0) =
      (pairVec 1 (-1), pairVec (-2) 2) := by
    rw [Function.iterate_succ_apply' _ 1, ht1, litSaStepK2_pairVec]
    norm_num
  have ht3 : (litSaStepK2 (1 / 10) (1 / 2) (1 / 2) 1)^[3] (pairVec 1 (-1), 0) =
      (pairVec 1 (-1), pairVec (-4) 4) := by
    rw [Function.iterate_succ_apply' _ 2, ht2, litSaStepK2_pairVec]
    norm_num
  have ht4 : (litSaStepK2 (1 / 10) (1 / 2) (1 / 2) 1)^[4] (pairVec 1 (-1), 0) =
      (pairVec 2 (-2), pairVec (-6) 6) := by
    rw [Function.iterate_succ_apply' _ 3, ht3, litSaStepK2_pairVec]
    norm_num
  rw [ht0, ht1, ht2, ht4]
  simp only [pairVec_apply_zero, pairVec_apply_one, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairVec_zero, map_zero, zero_sub,
      show (1 / 2 : ℝ) - (1 / 2 : ℝ) * 1 = 0 by norm_num, zero_smul, sub_zero,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    intro heq
    have h0 := congr_fun (congrArg WithLp.ofLp heq) (0, 0)
    simp only [WithLp.ofLp_neg, Pi.neg_apply, pairVec_apply_zero] at h0
    linarith
  · rw [weightedNormSq_consensusMat_pairVec]
    norm_num
  · rw [weightedNormSq_consensusMat_pairVec, weightedNormSq_consensusMat_pairVec]
    norm_num
  · rw [weightedNormSq_consensusMat_pairVec, weightedNormSq_consensusMat_pairVec]
    norm_num

/-- Counterexample on $K_2$ ($n = 2, d = 1$, quadratic local objectives
$f_0(z) = \frac{1}{2}(z_0 - 1)^2$ and $f_1(z) = \frac{1}{2}(z_0 + 1)^2$, deterministic gradients,
active mask $\xi_a \equiv 1$, $\alpha = 1/2, \eta = 1, \gamma = 1/2, \beta = 1/10, a_x = 1/2,
a_\lambda = 1/2$) demonstrating that at an exact global augmented-Lagrangian saddle and KKT
stationary state `s₀` where `lagPrimalGrad = 0` and `fspdaStormStep` fixes `s₀`, the literal
unscaled control-variate formula for the local primal momentum evaluates to a nonzero vector. -/
theorem fspdaStorm_literal_eq10_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let D := completeOrientation 2
    let A := graphIncidence D 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun z ↦ (z 0 - 1) ^ 2 / 2, fun z ↦ (z 0 + 1) ^ 2 / 2]
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      ![fun z ↦ EuclideanSpace.single 0 (z 0 - 1), fun z ↦ EuclideanSpace.single 0 (z 0 + 1)]
    let stocGrad : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun i z _ ↦ gradf i z
    let α : ℝ := 1 / 2
    let η : ℝ := 1
    let γ : ℝ := 1 / 2
    let β : ℝ := 1 / 10
    let a_x : ℝ := 1 / 2
    let a_lam : ℝ := 1 / 2
    let lam₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) × Fin 1) :=
      EuclideanSpace.single ((0, 1), 0) (-(1 / 2 : ℝ))
    let s₀ : FspdaStormState (Fin 2 × Fin 2) 2 1 := ⟨0, lam₀, 0, 0⟩
    let hat_lam₀ := Aᵀ.toEuclideanLin s₀.lam
    let x_next := s₀.x - α • s₀.mx
    let hat_lam_next := hat_lam₀ + β • Aᵀ.toEuclideanLin s₀.mlam
    let mx_lit : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      ofAgentBlocks fun i ↦
        (1 - a_x) • (agentBlock s₀.mx i + gradf i (agentBlock s₀.x i) -
            η • agentBlock hat_lam₀ i +
            γ • ∑ j ∈ G.neighborFinset i,
              (edgeCoordMask D (fun _ ↦ 1) i j).toEuclideanLin
                (agentBlock s₀.x j - agentBlock s₀.x i)) +
          gradf i (agentBlock x_next i) - η • agentBlock hat_lam_next i +
          γ • ∑ j ∈ G.neighborFinset i,
            (edgeCoordMask D (fun _ ↦ 1) i j).toEuclideanLin
              (agentBlock x_next j - agentBlock x_next i)
    Aᵀ.toEuclideanLin lam₀ =
        (α / η) • ofAgentBlocks ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)] ∧
      IsAugLagSaddlePoint f (η / α) (γ / α) A (maskDiag fun _ ↦ 1) s₀.x s₀.lam ∧
      lagPrimalGrad α η γ gradf A (maskDiag fun _ ↦ 1) s₀.x s₀.lam = 0 ∧
      fspdaStormStep α β η γ a_x a_lam stocGrad A s₀ (fun _ ↦ ()) (fun _ ↦ 1) = s₀ ∧
      mx_lit ≠ 0 := by
  dsimp only
  let D := completeOrientation 2
  let A := graphIncidence D 1
  let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    ![fun z ↦ EuclideanSpace.single 0 (z 0 - 1), fun z ↦ EuclideanSpace.single 0 (z 0 + 1)]
  let lam₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) × Fin 1) :=
    EuclideanSpace.single ((0, 1), 0) (-(1 / 2 : ℝ))
  have hp1 : (ofAgentBlocks
      ![EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)]) = pairVec 1 (-1) := by
    rw [single_zero_eq_vec1, single_zero_eq_vec1]
    rfl
  have hR1 : maskDiag (fun _ : (Fin 2 × Fin 2) × Fin 1 ↦ (1 : ℝ)) = 1 := by
    ext p q
    simp [maskDiag_apply, Matrix.one_apply]
  have hAT : Aᵀ.toEuclideanLin lam₀ = (1 / 2 / (1 : ℝ)) • pairVec 1 (-1) := by
    ext ⟨i, k⟩
    fin_cases k
    have hT : Aᵀ = D.incMatrix ℝ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [A]
      rw [graphIncidence_def, transpose_liftIncidence, Matrix.transpose_transpose]
    change Aᵀ.toEuclideanLin lam₀ (i, 0) = _
    rw [hT, toEuclideanLin_kronecker_one_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Digraph.incMatrix_apply, D, completeOrientation_adj,
      lam₀, PiLp.single_apply]
    fin_cases i <;> norm_num [pairVec_apply_zero, pairVec_apply_one]
  have hgrad0 : stackedGrad gradf 0 = pairVec (-1) 1 := by
    ext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;>
      simp [stackedGrad_def, gradf, pairVec_apply_zero, pairVec_apply_one]
  have hlag0 : lagPrimalGrad (1 / 2) 1 (1 / 2) gradf A (maskDiag fun _ ↦ 1) 0 lam₀ = 0 := by
    rw [lagPrimalGrad_def, map_zero, smul_zero, add_zero, hgrad0, hAT]
    ext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;> simp [pairVec_apply_zero, pairVec_apply_one]
  have hsaddle : IsAugLagSaddlePoint
      (![fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 - 1) ^ 2 / 2,
        fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 + 1) ^ 2 / 2])
      (1 / (1 / 2)) (1 / 2 / (1 / 2)) A (maskDiag fun _ ↦ 1) 0 lam₀ := by
    rw [isAugLagSaddlePoint_iff, hR1]
    refine ⟨fun lam ↦ ?_, fun x ↦ ?_⟩
    · simp [augLag_def]
    · simp only [augLag_def, Matrix.one_mul, map_zero, inner_zero_right, mul_zero,
        add_zero, Fin.sum_univ_two, agentBlock_zero, PiLp.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, agentBlock_apply]
      rw [inner_toEuclideanLin_right, hAT, real_inner_self_eq_norm_sq]
      have hinn : inner ℝ ((1 / 2 / (1 : ℝ)) • pairVec 1 (-1)) x =
          (x (0, 0) - x (1, 0)) / 2 := by
        rw [real_inner_smul_left, PiLp.inner_apply, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
          pairVec_apply_zero, pairVec_apply_one]
        ring
      rw [hinn]
      have hsq : 0 ≤ ‖A.toEuclideanLin x‖ ^ 2 := sq_nonneg _
      have hquad : (0 - 1 : ℝ) ^ 2 / 2 + (0 + 1) ^ 2 / 2 ≤
          ((x (0, 0) - 1) ^ 2 / 2 + (x (1, 0) + 1) ^ 2 / 2) +
            1 / (1 / 2) * ((x (0, 0) - x (1, 0)) / 2) := by
        have hsum_sq : 0 ≤ x (0, 0) ^ 2 + x (1, 0) ^ 2 := by positivity
        linarith
      linarith
  have hstep : fspdaStormStep (1 / 2) (1 / 10) 1 (1 / 2) (1 / 2) (1 / 2)
      (fun i z (_ : Unit) ↦ gradf i z) A ⟨0, lam₀, 0, 0⟩ (fun _ ↦ ()) (fun _ ↦ 1) =
      ⟨0, lam₀, 0, 0⟩ := by
    have hstoc_eq : stackedStocGrad (fun i z (_ : Unit) ↦ gradf i z) 0 (fun _ ↦ ()) =
        pairVec (-1) 1 := by
      rw [← hgrad0]
      rfl
    have hstoc_lag0 : stocLagPrimalGrad (1 / 2) 1 (1 / 2) (pairVec (-1) 1) A (fun _ ↦ 1) 0 lam₀ =
        0 := by
      rw [stocLagPrimalGrad_def, map_zero, smul_zero, add_zero, hAT]
      ext ⟨i, k⟩
      fin_cases i <;> fin_cases k <;> simp [pairVec_apply_zero, pairVec_apply_one]
    refine FspdaStormState.ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · rw [fspdaStormStep_mx]
      simp only [smul_zero, sub_zero, add_zero, hstoc_eq, hstoc_lag0]
    · rw [fspdaStormStep_mlam]
      simp
  refine ⟨by rw [hp1, hAT], hsaddle, hlag0, hstep, ?_⟩
  intro hlit0
  have hblk := congrArg (fun v ↦ agentBlock v 0) hlit0
  rw [agentBlock_ofAgentBlocks, agentBlock_zero] at hblk
  simp only [agentBlock_zero, smul_zero, sub_zero, map_zero, Finset.sum_const_zero,
    add_zero, zero_add, one_smul] at hblk
  dsimp only [A, D, lam₀] at hAT
  rw [hAT] at hblk
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hblk
  simp only [Matrix.cons_val_zero, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, agentBlock_smul,
    agentBlock_pairVec_zero, vec1_apply] at hcoord
  norm_num at hcoord

/-! ### 5. Asynchronous Idle Catch-Up and Gossip-Step Equivalence -/

/-- Asynchronous idle catch-up identity: if agent `i` has zero active incident edge-coordinate
masks and zero local stochastic gradient across `k` consecutive iterations `t₀, …, t₀ + k - 1`,
then under `IsFspdaSaRun` its projected dual state stays invariant and its local primal state
accumulates `-((k : ℝ) * η) • widehat{λ}_i^{t₀}`. -/
theorem fspdaSa_async_idle_catchup {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    {α β η γ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)}
    {lam : ℕ → EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)}
    {g : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {ξ_a : ℕ → (Fin n × Fin n) × Fin d → ℝ}
    (hrun : IsFspdaSaRun α β η γ (graphIncidence D d) x lam g ξ_a)
    (i : Fin n) (t₀ k : ℕ)
    (hidle_edge : ∀ s < k, ∀ j ∈ G.neighborFinset i, edgeCoordMask D (ξ_a (t₀ + s)) i j = 0)
    (hidle_grad : ∀ s < k, agentBlock (g (t₀ + s)) i = 0) :
    agentBlock (x (t₀ + k)) i =
        agentBlock (x t₀) i -
          ((k : ℝ) * η) • agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin (lam t₀)) i ∧
      agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin (lam (t₀ + k))) i =
        agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin (lam t₀)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihx, ihlam⟩ := ih (fun s hs ↦ hidle_edge s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hidle_grad s (Nat.lt_succ_of_lt hs))
    obtain ⟨hx_step, hlam_step⟩ := hrun (t₀ + k)
    have hsum0_ji : ∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D (ξ_a (t₀ + k)) i j).toEuclideanLin
          (agentBlock (x (t₀ + k)) j - agentBlock (x (t₀ + k)) i) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hidle_edge k (Nat.lt_succ_self k) j hj, map_zero, LinearMap.zero_apply]
    have hsum0_ij : ∑ j ∈ G.neighborFinset i,
        (edgeCoordMask D (ξ_a (t₀ + k)) i j).toEuclideanLin
          (agentBlock (x (t₀ + k)) i - agentBlock (x (t₀ + k)) j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hidle_edge k (Nat.lt_succ_self k) j hj, map_zero, LinearMap.zero_apply]
    have hhat_step : (graphIncidence D d)ᵀ.toEuclideanLin (lam (t₀ + (k + 1))) =
        fspdaSaHatDualStep β (graphIncidence D d) (x (t₀ + k))
          ((graphIncidence D d)ᵀ.toEuclideanLin (lam (t₀ + k))) (ξ_a (t₀ + k)) := by
      rw [← Nat.add_assoc, hlam_step, toEuclideanLin_transpose_fspdaSaDualStep]
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_assoc, hx_step, agentBlock_fspdaSaPrimalStep hD α η γ (x (t₀ + k))
        (lam (t₀ + k)) (g (t₀ + k)) (ξ_a (t₀ + k)) i, hsum0_ji, smul_zero, add_zero,
        hidle_grad k (Nat.lt_succ_self k), smul_zero, sub_zero, ihx, ihlam, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, add_smul, sub_sub]
    · rw [hhat_step, (agentBlock_fspdaSaHatDualStep hD β (x (t₀ + k))
        ((graphIncidence D d)ᵀ.toEuclideanLin (lam (t₀ + k))) (ξ_a (t₀ + k)) i).1,
        hsum0_ij, smul_zero, add_zero, ihlam]

/-- Asynchronous gossip-with-SG step equivalence: if agent `i` is idle on `[t_i, t_i')`
(`t_i ≤ t_i'`) and performs a sparse gossip and stochastic-gradient step at iteration `t_i'`, then
its state at `t_i' + 1` matches the `d_i = 1 + t_i' - t_i` catch-up update in a single local step.
-/
theorem fspdaSa_async_gossip_step {n d : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel G.Adj] (hD : D.IsOrientationOf G)
    {α β η γ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n × Fin d)}
    {lam : ℕ → EuclideanSpace ℝ ((Fin n × Fin n) × Fin d)}
    {g : ℕ → EuclideanSpace ℝ (Fin n × Fin d)} {ξ_a : ℕ → (Fin n × Fin n) × Fin d → ℝ}
    (hrun : IsFspdaSaRun α β η γ (graphIncidence D d) x lam g ξ_a)
    {i : Fin n} {t_i t_i' : ℕ} (hle : t_i ≤ t_i')
    (hidle_edge : ∀ s < t_i' - t_i, ∀ j ∈ G.neighborFinset i,
      edgeCoordMask D (ξ_a (t_i + s)) i j = 0)
    (hidle_grad : ∀ s < t_i' - t_i, agentBlock (g (t_i + s)) i = 0) :
    agentBlock (x (t_i' + 1)) i =
        agentBlock (x t_i) i -
          γ • ∑ j ∈ G.neighborFinset i,
            (edgeCoordMask D (ξ_a t_i') i j).toEuclideanLin
              (agentBlock (x t_i') i - agentBlock (x t_i') j) -
          ((1 + ((t_i' - t_i : ℕ) : ℝ)) * η) •
            agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin (lam t_i)) i -
          α • agentBlock (g t_i') i ∧
      agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin (lam (t_i' + 1))) i =
        agentBlock ((graphIncidence D d)ᵀ.toEuclideanLin (lam t_i)) i +
          β • ∑ j ∈ G.neighborFinset i,
            (edgeCoordMask D (ξ_a t_i') i j).toEuclideanLin
              (agentBlock (x t_i') i - agentBlock (x t_i') j) := by
  obtain ⟨hx_idle, hlam_idle⟩ :=
    fspdaSa_async_idle_catchup hD hrun i t_i (t_i' - t_i) hidle_edge hidle_grad
  rw [Nat.add_sub_of_le hle] at hx_idle hlam_idle
  obtain ⟨hx_step, hlam_step⟩ := hrun t_i'
  have hsum_neg : ∑ j ∈ G.neighborFinset i,
      (edgeCoordMask D (ξ_a t_i') i j).toEuclideanLin
        (agentBlock (x t_i') j - agentBlock (x t_i') i) =
    -∑ j ∈ G.neighborFinset i,
      (edgeCoordMask D (ξ_a t_i') i j).toEuclideanLin
        (agentBlock (x t_i') i - agentBlock (x t_i') j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_neg, neg_sub]
  refine ⟨?_, ?_⟩
  · rw [hx_step, agentBlock_fspdaSaPrimalStep hD α η γ (x t_i') (lam t_i') (g t_i')
      (ξ_a t_i') i, hsum_neg, smul_neg, hx_idle, hlam_idle, add_mul, one_mul, add_smul]
    abel
  · rw [hlam_step, toEuclideanLin_transpose_fspdaSaDualStep,
      (agentBlock_fspdaSaHatDualStep hD β (x t_i')
        ((graphIncidence D d)ᵀ.toEuclideanLin (lam t_i')) (ξ_a t_i') i).1, hlam_idle]

end Papers.arxiv_2410_18774
