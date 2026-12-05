module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, Emmanuel Moulay,
   Patrick Coirault, and Jérôme Le Ny, "An ADMM-Based Approach to Quadratically-Regularized
   Distributed Optimal Transport on Graphs", arXiv:2410.05509 (IEEE.tex, 2025-07-06),
   https://arxiv.org/abs/2410.05509. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Two-Block Alternating Direction Method of Multipliers (ADMM)

This module formalizes the two-block Alternating Direction Method of Multipliers (ADMM) review,
convergence theory, limit-point optimality, strong-convexity primal convergence, extended-real
indicator representations, and polyhedral saddle-point existence for
Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, and Jérôme Le Ny,
*"An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs"*,
`arXiv:2410.05509` (`IEEE.tex`, 2025-07-06), Section II-B and Section III-B (Step 1).

## Main declarations

- **Problem formulation, augmented Lagrangian, saddle points, and ADMM dynamics**:
  `Papers.arxiv_2410_05509.twoBlockFeasibleSet`, `Papers.arxiv_2410_05509.IsTwoBlockOptimal`,
  `Papers.arxiv_2410_05509.twoBlockLagrangian`,
  `Papers.arxiv_2410_05509.twoBlockAugLagrangian`,
  `Papers.arxiv_2410_05509.IsTwoBlockSaddlePoint`,
  `Papers.arxiv_2410_05509.IsTwoBlockADMMSeq`,
  `Papers.arxiv_2410_05509.IsTwoBlockSaddlePoint.feasible`,
  `Papers.arxiv_2410_05509.IsTwoBlockSaddlePoint.isTwoBlockOptimal`.
- **Variational optimality, Lyapunov Fejér descent, and ADMM convergence**:
  `Papers.arxiv_2410_05509.twoBlockLyapunov`,
  `Papers.arxiv_2410_05509.twoBlockADMM_variational_x₁`,
  `Papers.arxiv_2410_05509.twoBlockADMM_variational_x₂`,
  `Papers.arxiv_2410_05509.antitone_twoBlockLyapunov`,
  `Papers.arxiv_2410_05509.twoBlockLyapunov_descent`,
  `Papers.arxiv_2410_05509.tendsto_twoBlockADMM_residual`,
  `Papers.arxiv_2410_05509.tendsto_twoBlockADMM_dualResidual_B₂`,
  `Papers.arxiv_2410_05509.tendsto_twoBlockADMM_dualResidual_adjoint`,
  `Papers.arxiv_2410_05509.tendsto_twoBlockADMM_obj`,
  `Papers.arxiv_2410_05509.exists_tendsto_twoBlockADMM_dual`,
  `Papers.arxiv_2410_05509.twoBlockADMM_convergence`,
  `Papers.arxiv_2410_05509.twoBlockADMM_matrix_convergence`.
- **Limit-point optimality, strong-convexity primal convergence, indicator representation, and
  polyhedral Lagrange multipliers**:
  `Papers.arxiv_2410_05509.isTwoBlockOptimal_of_tendsto_subseq`,
  `Papers.arxiv_2410_05509.isTwoBlockSaddlePoint_of_tendsto_subseq`,
  `Papers.arxiv_2410_05509.tendsto_twoBlockADMM_x₁_of_strongConvex`,
  `Papers.arxiv_2410_05509.setIndicatorEReal`,
  `Papers.arxiv_2410_05509.isProper_coe_add_setIndicatorEReal`,
  `Papers.arxiv_2410_05509.lowerSemicontinuous_coe_add_setIndicatorEReal`,
  `Papers.arxiv_2410_05509.convex_epigraph_coe_add_setIndicatorEReal`,
  `Papers.arxiv_2410_05509.exists_polyhedral_eq_lagrange_multiplier`,
  `Papers.arxiv_2410_05509.exists_isTwoBlockSaddlePoint_of_polyhedral`.
- **Concrete `Fin 2` benchmarks**:
  `Papers.arxiv_2410_05509.exists_fin2_twoBlockADMM_witness`,
  `Papers.arxiv_2410_05509.exists_fin2_feasible_not_isTwoBlockSaddlePoint`,
  `Papers.arxiv_2410_05509.not_isProper_coe_add_setIndicatorEReal_empty_fin2`.

## Source correspondence

- `IEEE.tex` Eq. `\eqref{ADMM}` (lines 420–430): `Papers.arxiv_2410_05509.twoBlockFeasibleSet`
  and `Papers.arxiv_2410_05509.IsTwoBlockOptimal`.
- `IEEE.tex` unnumbered augmented Lagrangian and Eqs. `\eqref{dynamic1}`–`\eqref{dynamic3}`
  (lines 431–458): `Papers.arxiv_2410_05509.twoBlockLagrangian`,
  `Papers.arxiv_2410_05509.twoBlockAugLagrangian`,
  `Papers.arxiv_2410_05509.IsTwoBlockSaddlePoint`, and
  `Papers.arxiv_2410_05509.IsTwoBlockADMMSeq`.
- `IEEE.tex`  (lines 462–489, citing Boyd et al. Appendix A):
  `Papers.arxiv_2410_05509.twoBlockLyapunov`,
  `Papers.arxiv_2410_05509.antitone_twoBlockLyapunov`,
  `Papers.arxiv_2410_05509.twoBlockLyapunov_descent`,
  `Papers.arxiv_2410_05509.twoBlockADMM_convergence`, and matrix specialization
  `Papers.arxiv_2410_05509.twoBlockADMM_matrix_convergence` (where dual convergence
  $\boldsymbol{\lambda}^k \to \boldsymbol{\lambda}^\ast$ to an optimal dual point is formalized via
  `∃ lamOpt, IsTwoBlockSaddlePoint ... lamOpt ∧ Tendsto lam atTop (𝓝 lamOpt)`).
- `IEEE.tex` limit-point optimality remark (lines 491–495, citing Bertsekas and Tsitsiklis
  Proposition 4.2) and strong convexity discussion (lines 403–407, 500–501, 610):
  `Papers.arxiv_2410_05509.isTwoBlockOptimal_of_tendsto_subseq`,
  `Papers.arxiv_2410_05509.isTwoBlockSaddlePoint_of_tendsto_subseq`, and
  `Papers.arxiv_2410_05509.tendsto_twoBlockADMM_x₁_of_strongConvex`.
- `IEEE.tex` Eq. `\eqref{g_i}` indicator representation and linear-constraint saddle-point
  applicability (lines 643–667): `Papers.arxiv_2410_05509.setIndicatorEReal`, its
  proper/closed/convex regularity theorems,
  `Papers.arxiv_2410_05509.exists_polyhedral_eq_lagrange_multiplier`, and
  `Papers.arxiv_2410_05509.exists_isTwoBlockSaddlePoint_of_polyhedral`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2410_05509

/-! ### 1. Core Two-Block ADMM Definitions and Saddle-Point Properties -/

section CoreDefs

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Feasible set $\{(x_1, x_2) \in \Omega_1 \times \Omega_2 \mid B_1 x_1 + B_2 x_2 = b\}$ of a
linearly coupled two-block optimization problem. -/
def twoBlockFeasibleSet (Ω₁ : Set E₁) (Ω₂ : Set E₂)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) : Set (E₁ × E₂) :=
  {p | p.1 ∈ Ω₁ ∧ p.2 ∈ Ω₂ ∧ B₁ p.1 + B₂ p.2 = b}

/-- Definitional formula for `Optimization.twoBlockFeasibleSet`. -/
theorem twoBlockFeasibleSet_def (Ω₁ : Set E₁) (Ω₂ : Set E₂)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) :
    twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b = {p | p.1 ∈ Ω₁ ∧ p.2 ∈ Ω₂ ∧ B₁ p.1 + B₂ p.2 = b} := rfl

@[simp, grind =]
theorem mem_twoBlockFeasibleSet_iff {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F} {p : E₁ × E₂} :
    p ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b ↔ p.1 ∈ Ω₁ ∧ p.2 ∈ Ω₂ ∧ B₁ p.1 + B₂ p.2 = b := Iff.rfl

/-- Primal optimality of $(x_1, x_2)$ for minimizing $g_1(x_1) + g_2(x_2)$ over
$(x_1, x_2) \in \Omega_1 \times \Omega_2$ subject to $B_1 x_1 + B_2 x_2 = b$. -/
def IsTwoBlockOptimal (Ω₁ : Set E₁) (Ω₂ : Set E₂) (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁ : E₁) (x₂ : E₂) : Prop :=
  (x₁, x₂) ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b ∧
    ∀ y₁ y₂, (y₁, y₂) ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b → g₁ x₁ + g₂ x₂ ≤ g₁ y₁ + g₂ y₂

/-- Definitional formula for `Optimization.IsTwoBlockOptimal`. -/
theorem isTwoBlockOptimal_def (Ω₁ : Set E₁) (Ω₂ : Set E₂) (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁ : E₁) (x₂ : E₂) :
    IsTwoBlockOptimal Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁ x₂ =
      ((x₁, x₂) ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b ∧
        ∀ y₁ y₂, (y₁, y₂) ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b →
          g₁ x₁ + g₂ x₂ ≤ g₁ y₁ + g₂ y₂) := rfl

@[simp, grind =]
theorem isTwoBlockOptimal_iff {Ω₁ : Set E₁} {Ω₂ : Set E₂} {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ}
    {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F} {x₁ : E₁} {x₂ : E₂} :
    IsTwoBlockOptimal Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁ x₂ ↔
      (x₁, x₂) ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b ∧
        ∀ y₁ y₂, (y₁, y₂) ∈ twoBlockFeasibleSet Ω₁ Ω₂ B₁ B₂ b →
          g₁ x₁ + g₂ x₂ ≤ g₁ y₁ + g₂ y₂ := Iff.rfl

/-- Unaugmented Lagrangian $\mathcal{L}_0(x_1, x_2, \lambda) = g_1(x_1) + g_2(x_2) +
\langle \lambda, B_1 x_1 + B_2 x_2 - b \rangle$ of the two-block optimization problem. -/
def twoBlockLagrangian (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁ : E₁) (x₂ : E₂) (lam : F) : ℝ :=
  g₁ x₁ + g₂ x₂ + ⟪lam, B₁ x₁ + B₂ x₂ - b⟫_ℝ

/-- Definitional formula for `Optimization.twoBlockLagrangian`. -/
theorem twoBlockLagrangian_def (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁ : E₁) (x₂ : E₂) (lam : F) :
    twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lam =
      g₁ x₁ + g₂ x₂ + ⟪lam, B₁ x₁ + B₂ x₂ - b⟫_ℝ := rfl

@[simp, grind =]
theorem twoBlockLagrangian_apply (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁ : E₁) (x₂ : E₂) (lam : F) :
    twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lam =
      g₁ x₁ + g₂ x₂ + ⟪lam, B₁ x₁ + B₂ x₂ - b⟫_ℝ := rfl

/-- Augmented Lagrangian $\mathcal{L}_\delta(x_1, x_2, \lambda) = \mathcal{L}_0(x_1, x_2, \lambda)
+ \frac{\delta}{2}\|B_1 x_1 + B_2 x_2 - b\|^2$ with penalty parameter $\delta \in \mathbb{R}$. -/
noncomputable def twoBlockAugLagrangian (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (δ : ℝ) (x₁ : E₁) (x₂ : E₂) (lam : F) : ℝ :=
  twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lam + (δ / 2) * ‖B₁ x₁ + B₂ x₂ - b‖ ^ 2

/-- Definitional formula for `Optimization.twoBlockAugLagrangian`. -/
theorem twoBlockAugLagrangian_def (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (δ : ℝ) (x₁ : E₁) (x₂ : E₂) (lam : F) :
    twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ x₁ x₂ lam =
      twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lam + (δ / 2) * ‖B₁ x₁ + B₂ x₂ - b‖ ^ 2 := rfl

@[simp, grind =]
theorem twoBlockAugLagrangian_apply (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (δ : ℝ) (x₁ : E₁) (x₂ : E₂) (lam : F) :
    twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ x₁ x₂ lam =
      g₁ x₁ + g₂ x₂ + ⟪lam, B₁ x₁ + B₂ x₂ - b⟫_ℝ + (δ / 2) * ‖B₁ x₁ + B₂ x₂ - b‖ ^ 2 := rfl

/-- Saddle-point predicate for $\mathcal{L}_0$ on $\Omega_1 \times \Omega_2 \times F$:
$\mathcal{L}_0(x_1^\ast, x_2^\ast, \lambda) \le \mathcal{L}_0(x_1^\ast, x_2^\ast, \lambda^\ast)
\le \mathcal{L}_0(x_1, x_2, \lambda^\ast)$ for all $x_1 \in \Omega_1$, $x_2 \in \Omega_2$, and
$\lambda \in F$. -/
def IsTwoBlockSaddlePoint (Ω₁ : Set E₁) (Ω₂ : Set E₂) (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁Star : E₁) (x₂Star : E₂) (lamStar : F) :
    Prop :=
  x₁Star ∈ Ω₁ ∧ x₂Star ∈ Ω₂ ∧
    (∀ lam : F, twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lam ≤
      twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar) ∧
    (∀ x₁ ∈ Ω₁, ∀ x₂ ∈ Ω₂, twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar ≤
      twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lamStar)

/-- Definitional formula for `Optimization.IsTwoBlockSaddlePoint`. -/
theorem isTwoBlockSaddlePoint_def (Ω₁ : Set E₁) (Ω₂ : Set E₂) (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (x₁Star : E₁) (x₂Star : E₂) (lamStar : F) :
    IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar =
      (x₁Star ∈ Ω₁ ∧ x₂Star ∈ Ω₂ ∧
        (∀ lam : F, twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lam ≤
          twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar) ∧
        (∀ x₁ ∈ Ω₁, ∀ x₂ ∈ Ω₂, twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar ≤
          twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lamStar)) := rfl

@[simp, grind =]
theorem isTwoBlockSaddlePoint_iff {Ω₁ : Set E₁} {Ω₂ : Set E₂} {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ}
    {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F} {x₁Star : E₁} {x₂Star : E₂} {lamStar : F} :
    IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar ↔
      x₁Star ∈ Ω₁ ∧ x₂Star ∈ Ω₂ ∧
        (∀ lam : F, twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lam ≤
          twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar) ∧
        (∀ x₁ ∈ Ω₁, ∀ x₂ ∈ Ω₂, twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar ≤
          twoBlockLagrangian g₁ g₂ B₁ B₂ b x₁ x₂ lamStar) := Iff.rfl

/-- Sequence predicate for two-block ADMM: at each iteration $k \in \mathbb{N}$,
$x_1(k + 1) \in \Omega_1$ minimizes $\mathcal{L}_\delta(\cdot, x_2(k), \lambda(k))$ on $\Omega_1$,
$x_2(k + 1) \in \Omega_2$ minimizes $\mathcal{L}_\delta(x_1(k + 1), \cdot, \lambda(k))$ on
$\Omega_2$, and $\lambda(k + 1) = \lambda(k) + \delta (B_1 x_1(k + 1) + B_2 x_2(k + 1) - b)$. -/
def IsTwoBlockADMMSeq (Ω₁ : Set E₁) (Ω₂ : Set E₂) (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (δ : ℝ)
    (x₁ : ℕ → E₁) (x₂ : ℕ → E₂) (lam : ℕ → F) : Prop :=
  ∀ k : ℕ,
    x₁ (k + 1) ∈ Ω₁ ∧
    (∀ u ∈ Ω₁, twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) (x₂ k) (lam k) ≤
      twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ u (x₂ k) (lam k)) ∧
    x₂ (k + 1) ∈ Ω₂ ∧
    (∀ v ∈ Ω₂, twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) (x₂ (k + 1)) (lam k) ≤
      twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) v (lam k)) ∧
    lam (k + 1) = lam k + δ • (B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b)

/-- Definitional formula for `Optimization.IsTwoBlockADMMSeq`. -/
theorem isTwoBlockADMMSeq_def (Ω₁ : Set E₁) (Ω₂ : Set E₂) (g₁ : E₁ → ℝ) (g₂ : E₂ → ℝ)
    (B₁ : E₁ →L[ℝ] F) (B₂ : E₂ →L[ℝ] F) (b : F) (δ : ℝ)
    (x₁ : ℕ → E₁) (x₂ : ℕ → E₂) (lam : ℕ → F) :
    IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam =
      (∀ k : ℕ,
        x₁ (k + 1) ∈ Ω₁ ∧
        (∀ u ∈ Ω₁, twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) (x₂ k) (lam k) ≤
          twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ u (x₂ k) (lam k)) ∧
        x₂ (k + 1) ∈ Ω₂ ∧
        (∀ v ∈ Ω₂, twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) (x₂ (k + 1)) (lam k) ≤
          twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) v (lam k)) ∧
        lam (k + 1) = lam k + δ • (B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b)) := rfl

@[simp, grind =]
theorem isTwoBlockADMMSeq_iff {Ω₁ : Set E₁} {Ω₂ : Set E₂} {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ}
    {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F} {δ : ℝ}
    {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {lam : ℕ → F} :
    IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam ↔
      ∀ k : ℕ,
        x₁ (k + 1) ∈ Ω₁ ∧
        (∀ u ∈ Ω₁, twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) (x₂ k) (lam k) ≤
          twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ u (x₂ k) (lam k)) ∧
        x₂ (k + 1) ∈ Ω₂ ∧
        (∀ v ∈ Ω₂, twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) (x₂ (k + 1)) (lam k) ≤
          twoBlockAugLagrangian g₁ g₂ B₁ B₂ b δ (x₁ (k + 1)) v (lam k)) ∧
        lam (k + 1) = lam k + δ • (B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b) := Iff.rfl

/-- Every saddle point $(x_1^\ast, x_2^\ast, \lambda^\ast)$ of the unaugmented Lagrangian satisfies
the linear coupling constraint $B_1 x_1^\ast + B_2 x_2^\ast = b$. -/
theorem IsTwoBlockSaddlePoint.feasible {Ω₁ : Set E₁} {Ω₂ : Set E₂} {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ}
    {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F} {x₁Star : E₁} {x₂Star : E₂} {lamStar : F}
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar) :
    B₁ x₁Star + B₂ x₂Star = b := by
  let r : F := B₁ x₁Star + B₂ x₂Star - b
  have hdual := hSP.2.2.1 (lamStar + r)
  rw [twoBlockLagrangian_apply, twoBlockLagrangian_apply] at hdual
  change g₁ x₁Star + g₂ x₂Star + ⟪lamStar + r, r⟫_ℝ ≤
    g₁ x₁Star + g₂ x₂Star + ⟪lamStar, r⟫_ℝ at hdual
  rw [inner_add_left, real_inner_self_eq_norm_sq] at hdual
  have hr_le : ‖r‖ ^ 2 ≤ 0 := by linarith [hdual]
  have hr_zero : ‖r‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hr_le (sq_nonneg ‖r‖))
  exact sub_eq_zero.mp (norm_eq_zero.mp hr_zero)

/-- Every saddle point $(x_1^\ast, x_2^\ast, \lambda^\ast)$ of the unaugmented Lagrangian has a
globally optimal primal pair $(x_1^\ast, x_2^\ast)$. -/
theorem IsTwoBlockSaddlePoint.isTwoBlockOptimal {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ} {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F}
    {x₁Star : E₁} {x₂Star : E₂} {lamStar : F}
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar) :
    IsTwoBlockOptimal Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star := by
  refine ⟨⟨hSP.1, hSP.2.1, hSP.feasible⟩, fun y₁ y₂ hy ↦ ?_⟩
  have hprimal := hSP.2.2.2 y₁ hy.1 y₂ hy.2.1
  simpa [hSP.feasible, hy.2.2] using hprimal

/-- If $(x_1^\ast, x_2^\ast, \lambda^\ast)$ is a saddle point and $(\bar x_1, \bar x_2)$ is any
primal optimal solution, then $(\bar x_1, \bar x_2, \lambda^\ast)$ is also a saddle point. -/
theorem IsTwoBlockSaddlePoint.of_isTwoBlockOptimal {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ} {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F}
    {x₁Star x₁Bar : E₁} {x₂Star x₂Bar : E₂} {lamStar : F}
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hOpt : IsTwoBlockOptimal Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Bar x₂Bar) :
    IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Bar x₂Bar lamStar := by
  have hStarOpt := hSP.isTwoBlockOptimal
  have hval : g₁ x₁Bar + g₂ x₂Bar = g₁ x₁Star + g₂ x₂Star :=
    le_antisymm (hOpt.2 x₁Star x₂Star hStarOpt.1) (hStarOpt.2 x₁Bar x₂Bar hOpt.1)
  refine ⟨hOpt.1.1, hOpt.1.2.1, fun lam ↦ by simp [hOpt.1.2.2], fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hprimal := hSP.2.2.2 x₁ hx₁ x₂ hx₂
  simp only [twoBlockLagrangian_apply, hOpt.1.2.2, hSP.feasible, sub_self, inner_zero_right,
    add_zero] at hprimal ⊢
  linarith

end CoreDefs

/-! ### 2. Variational Inequalities, Lyapunov Descent, and ADMM Convergence -/

section LyapunovDef

variable {E₂ F : Type*}
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- ADMM Lyapunov function
$V(x_2, \lambda) = \delta^{-1} \|\lambda - \lambda^\ast\|^2 + \delta \|B_2(x_2 - x_2^\ast)\|^2$. -/
noncomputable def twoBlockLyapunov (B₂ : E₂ →L[ℝ] F) (δ : ℝ) (x₂Star : E₂) (lamStar : F)
    (x₂ : E₂) (lam : F) : ℝ :=
  δ⁻¹ * ‖lam - lamStar‖ ^ 2 + δ * ‖B₂ (x₂ - x₂Star)‖ ^ 2

/-- Definitional formula for `Optimization.twoBlockLyapunov`. -/
theorem twoBlockLyapunov_def (B₂ : E₂ →L[ℝ] F) (δ : ℝ) (x₂Star : E₂) (lamStar : F)
    (x₂ : E₂) (lam : F) :
    twoBlockLyapunov B₂ δ x₂Star lamStar x₂ lam =
      δ⁻¹ * ‖lam - lamStar‖ ^ 2 + δ * ‖B₂ (x₂ - x₂Star)‖ ^ 2 := rfl

@[simp, grind =]
theorem twoBlockLyapunov_apply (B₂ : E₂ →L[ℝ] F) (δ : ℝ) (x₂Star : E₂) (lamStar : F)
    (x₂ : E₂) (lam : F) :
    twoBlockLyapunov B₂ δ x₂Star lamStar x₂ lam =
      δ⁻¹ * ‖lam - lamStar‖ ^ 2 + δ * ‖B₂ (x₂ - x₂Star)‖ ^ 2 := rfl

end LyapunovDef

section ConvergenceAndLimits

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω₁ : Set E₁} {Ω₂ : Set E₂} {g₁ : E₁ → ℝ} {g₂ : E₂ → ℝ}
  {B₁ : E₁ →L[ℝ] F} {B₂ : E₂ →L[ℝ] F} {b : F} {δ : ℝ}
  {x₁Star : E₁} {x₂Star : E₂} {lamStar : F}
  {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {lam : ℕ → F}

private lemma variational_ineq_of_quad_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hΩ : Convex ℝ Ω) {g : E → ℝ} {μ : ℝ}
    (hg : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g ((1 - θ) • x + θ • y) ≤
        (1 - θ) * g x + θ * g y - (μ / 2) * θ * (1 - θ) * ‖x - y‖ ^ 2)
    {B : E →L[ℝ] F} {c dual : F} {x' : E} (hx' : x' ∈ Ω)
    (hmin : ∀ w ∈ Ω, g x' + ⟪dual, B x' + c⟫_ℝ + (δ / 2) * ‖B x' + c‖ ^ 2 ≤
      g w + ⟪dual, B w + c⟫_ℝ + (δ / 2) * ‖B w + c‖ ^ 2)
    {u : E} (hu : u ∈ Ω) :
    (μ / 2) * ‖x' - u‖ ^ 2 + g x' - g u + ⟪dual + δ • (B x' + c), B (x' - u)⟫_ℝ ≤ 0 := by
  set A : ℝ := (μ / 2) * ‖x' - u‖ ^ 2 + g x' - g u + ⟪dual + δ • (B x' + c), B (x' - u)⟫_ℝ
  set C : ℝ := (μ / 2) * ‖x' - u‖ ^ 2 + (δ / 2) * ‖B (u - x')‖ ^ 2
  have hstep : ∀ θ : ℝ, 0 < θ → θ < 1 → A ≤ C * θ := fun θ hθ0 hθ1 ↦ by
    set w : E := (1 - θ) • x' + θ • u
    have hw_mem : w ∈ Ω := hΩ hx' hu (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
    have hgw := hg x' hx' u hu θ hθ0.le hθ1.le
    have hBw : B w + c = (B x' + c) + θ • B (u - x') := by
      simp only [w, map_add, map_smul, map_sub, sub_smul, one_smul, smul_sub]; abel
    have hsq : ‖B w + c‖ ^ 2 = ‖B x' + c‖ ^ 2 + 2 * θ * ⟪B x' + c, B (u - x')⟫_ℝ +
        θ ^ 2 * ‖B (u - x')‖ ^ 2 := by
      rw [hBw, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hθ0.le]; ring
    have hinn : ⟪dual, B w + c⟫_ℝ = ⟪dual, B x' + c⟫_ℝ + θ * ⟪dual, B (u - x')⟫_ℝ := by
      rw [hBw, inner_add_right, real_inner_smul_right]
    have hpair : ⟪dual + δ • (B x' + c), B (x' - u)⟫_ℝ =
        -(⟪dual, B (u - x')⟫_ℝ + δ * ⟪B x' + c, B (u - x')⟫_ℝ) := by
      rw [show B (x' - u) = -B (u - x') by rw [← map_neg, neg_sub], inner_neg_right,
        inner_add_left, real_inner_smul_left]
    have hopt := hmin w hw_mem
    rw [hsq, hinn] at hopt
    change g w ≤ _ at hgw
    refine le_of_mul_le_mul_left ?_ hθ0
    dsimp only [A, C]; rw [hpair]; nlinarith [hopt, hgw]
  by_contra hA_pos
  push Not at hA_pos
  set M : ℝ := |C| + 1
  have hM_pos : 0 < M := by positivity
  set θ : ℝ := min (1 / 2) (A / (2 * M))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hA_pos (by positivity))
  have hθ_lt : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCθ : C * θ ≤ M * (A / (2 * M)) :=
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_abs_self C]) hθ_pos.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le)
  have hMA : M * (A / (2 * M)) = A / 2 := by field_simp [hM_pos.ne']
  linarith [hstep θ hθ_pos hθ_lt, hCθ, hMA]

private lemma convexOn_quad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {g : E → ℝ} (hg : ConvexOn ℝ Ω g) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g ((1 - θ) • x + θ • y) ≤
        (1 - θ) * g x + θ * g y - ((0 : ℝ) / 2) * θ * (1 - θ) * ‖x - y‖ ^ 2 :=
  fun _ hx _ hy θ h0 h1 ↦ by
    simpa [smul_eq_mul] using hg.2 hx hy (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 θ)

/-- First-block variational optimality inequality for two-block ADMM: for every $u \in \Omega_1$,
$g_1(x_1(k + 1)) - g_1(u) + \langle \lambda(k + 1) - \delta B_2(x_2(k + 1) - x_2(k)),
B_1(x_1(k + 1) - u) \rangle \le 0$. -/
theorem twoBlockADMM_variational_x₁ (hg₁ : ConvexOn ℝ Ω₁ g₁)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) (k : ℕ) {u : E₁} (hu : u ∈ Ω₁) :
    g₁ (x₁ (k + 1)) - g₁ u +
      ⟪lam (k + 1) - δ • B₂ (x₂ (k + 1) - x₂ k), B₁ (x₁ (k + 1) - u)⟫_ℝ ≤ 0 := by
  obtain ⟨hx₁, hmin₁, _, _, hlam⟩ := hSeq k
  have hvar := variational_ineq_of_quad_min (δ := δ) hg₁.1 (convexOn_quad_zero hg₁)
    (B := B₁) (c := B₂ (x₂ k) - b) (dual := lam k) hx₁ (fun w hw ↦ by
      have hw' := hmin₁ w hw
      simp only [twoBlockAugLagrangian_apply, add_sub_assoc] at hw'
      linarith) hu
  have hdual : lam k + δ • (B₁ (x₁ (k + 1)) + (B₂ (x₂ k) - b)) =
      lam (k + 1) - δ • B₂ (x₂ (k + 1) - x₂ k) := by
    rw [hlam, map_sub]; module
  rw [hdual] at hvar; linarith

/-- Second-block variational optimality inequality for two-block ADMM: for every $v \in \Omega_2$,
$g_2(x_2(k + 1)) - g_2(v) + \langle \lambda(k + 1), B_2(x_2(k + 1) - v) \rangle \le 0$. -/
theorem twoBlockADMM_variational_x₂ (hg₂ : ConvexOn ℝ Ω₂ g₂)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) (k : ℕ) {v : E₂} (hv : v ∈ Ω₂) :
    g₂ (x₂ (k + 1)) - g₂ v + ⟪lam (k + 1), B₂ (x₂ (k + 1) - v)⟫_ℝ ≤ 0 := by
  obtain ⟨_, _, hx₂, hmin₂, hlam⟩ := hSeq k
  have hvar := variational_ineq_of_quad_min (δ := δ) hg₂.1 (convexOn_quad_zero hg₂)
    (B := B₂) (c := B₁ (x₁ (k + 1)) - b) (dual := lam k) hx₂
    (fun w hw ↦ by
      have hw' := hmin₂ w hw
      have hcomm : ∀ z : E₂, B₁ (x₁ (k + 1)) + B₂ z - b = B₂ z + (B₁ (x₁ (k + 1)) - b) :=
        fun _ ↦ by abel
      simp only [twoBlockAugLagrangian_apply, hcomm] at hw'; linarith) hv
  have hdual : lam k + δ • (B₂ (x₂ (k + 1)) + (B₁ (x₁ (k + 1)) - b)) = lam (k + 1) := by
    rw [hlam]; congr 2; abel
  rw [hdual] at hvar; linarith

private lemma lyapunov_one_step_strong {μ : ℝ} (hΩ₁ : Convex ℝ Ω₁)
    (hg₁ : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g₁ ((1 - θ) • x + θ • y) ≤
        (1 - θ) * g₁ x + θ * g₁ y - (μ / 2) * θ * (1 - θ) * ‖x - y‖ ^ 2)
    (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) (k : ℕ) :
    μ * ‖x₁ (k + 1) - x₁Star‖ ^ 2 +
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 1)) (lam (k + 1)) +
      δ * ‖B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b‖ ^ 2 +
      δ * ‖B₂ (x₂ (k + 1) - x₂ k)‖ ^ 2 -
      2 * δ * ⟪B₂ (x₂ (k + 1) - x₂ k), B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b⟫_ℝ ≤
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ k) (lam k) := by
  obtain ⟨hx₁, hmin₁, hx₂, _, hlam⟩ := hSeq k
  set r : F := B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b
  set d : F := B₂ (x₂ (k + 1) - x₂ k)
  set e₁ : F := B₂ (x₂ (k + 1) - x₂Star)
  set e₀ : F := B₂ (x₂ k - x₂Star)
  have hvar₁ : (μ / 2) * ‖x₁ (k + 1) - x₁Star‖ ^ 2 + g₁ (x₁ (k + 1)) - g₁ x₁Star +
      ⟪lam (k + 1) - δ • d, B₁ (x₁ (k + 1) - x₁Star)⟫_ℝ ≤ 0 := by
    have hv := variational_ineq_of_quad_min (δ := δ) hΩ₁ hg₁ (B := B₁) (c := B₂ (x₂ k) - b)
      (dual := lam k) hx₁ (fun w hw ↦ by
        have hw' := hmin₁ w hw
        simp only [twoBlockAugLagrangian_apply, add_sub_assoc] at hw'
        linarith) hSP.1
    have hdual : lam k + δ • (B₁ (x₁ (k + 1)) + (B₂ (x₂ k) - b)) = lam (k + 1) - δ • d := by
      dsimp only [d]; rw [hlam, map_sub]; module
    rwa [hdual] at hv
  have hvar₂ := twoBlockADMM_variational_x₂ hg₂ hSeq k hSP.2.1
  have hsad : g₁ x₁Star + g₂ x₂Star - g₁ (x₁ (k + 1)) - g₂ (x₂ (k + 1)) - ⟪lamStar, r⟫_ℝ ≤ 0 := by
    have hp := hSP.2.2.2 (x₁ (k + 1)) hx₁ (x₂ (k + 1)) hx₂
    simp only [twoBlockLagrangian_apply, hSP.feasible, sub_self, inner_zero_right, add_zero] at hp
    dsimp only [r]; linarith
  have hB₁_diff : B₁ (x₁ (k + 1) - x₁Star) = r - e₁ := by
    dsimp only [r, e₁]; rw [← hSP.feasible, map_sub, map_sub]; abel
  have hinner_comb : ⟪lam (k + 1) - δ • d, B₁ (x₁ (k + 1) - x₁Star)⟫_ℝ +
      ⟪lam (k + 1), e₁⟫_ℝ - ⟪lamStar, r⟫_ℝ =
      ⟪lam (k + 1) - lamStar, r⟫_ℝ - δ * ⟪d, r⟫_ℝ + δ * ⟪d, e₁⟫_ℝ := by
    rw [hB₁_diff]
    have h1 : ⟪lam (k + 1) - δ • d, r - e₁⟫_ℝ =
        ⟪lam (k + 1), r⟫_ℝ - ⟪lam (k + 1), e₁⟫_ℝ - δ * ⟪d, r⟫_ℝ + δ * ⟪d, e₁⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right (lam (k + 1)) r e₁,
        inner_sub_right d r e₁]; ring
    have h2 : ⟪lam (k + 1) - lamStar, r⟫_ℝ = ⟪lam (k + 1), r⟫_ℝ - ⟪lamStar, r⟫_ℝ :=
      inner_sub_left (lam (k + 1)) lamStar r
    linarith [h1, h2]
  have hsum : (μ / 2) * ‖x₁ (k + 1) - x₁Star‖ ^ 2 +
      ⟪lam (k + 1) - lamStar, r⟫_ℝ - δ * ⟪d, r⟫_ℝ + δ * ⟪d, e₁⟫_ℝ ≤ 0 := by
    change g₂ (x₂ (k + 1)) - g₂ x₂Star + ⟪lam (k + 1), e₁⟫_ℝ ≤ 0 at hvar₂
    linarith [hvar₁, hvar₂, hsad, hinner_comb]
  have hlam_sq : δ⁻¹ * ‖lam k - lamStar‖ ^ 2 =
      δ⁻¹ * ‖lam (k + 1) - lamStar‖ ^ 2 - 2 * ⟪lam (k + 1) - lamStar, r⟫_ℝ + δ * ‖r‖ ^ 2 := by
    have hdiff : lam k - lamStar = (lam (k + 1) - lamStar) - δ • r := by
      dsimp only [r]; rw [hlam]; abel
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hδ.le]
    field_simp [hδ.ne']
  have he_sq : δ * ‖e₀‖ ^ 2 = δ * ‖e₁‖ ^ 2 - 2 * δ * ⟪d, e₁⟫_ℝ + δ * ‖d‖ ^ 2 := by
    have hdiff : e₀ = e₁ - d := by dsimp only [e₀, e₁, d]; rw [← map_sub]; congr 1; abel
    rw [hdiff, norm_sub_sq_real e₁ d, real_inner_comm e₁ d]; ring
  simp only [twoBlockLyapunov_apply]
  change μ * ‖x₁ (k + 1) - x₁Star‖ ^ 2 + (δ⁻¹ * ‖lam (k + 1) - lamStar‖ ^ 2 + δ * ‖e₁‖ ^ 2) +
      δ * ‖r‖ ^ 2 + δ * ‖d‖ ^ 2 - 2 * δ * ⟪d, r⟫_ℝ ≤ δ⁻¹ * ‖lam k - lamStar‖ ^ 2 + δ * ‖e₀‖ ^ 2
  linarith [hsum, hlam_sq, he_sq]

/-- The ADMM Lyapunov sequence $k \mapsto V(x_2(k), \lambda(k))$ is antitone on all of $\mathbb{N}$
(from $k = 0$ onward). -/
theorem antitone_twoBlockLyapunov (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Antitone (fun k ↦ twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ k) (lam k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := lyapunov_one_step_strong hg₁.1 (convexOn_quad_zero hg₁) hg₂ hδ hSP hSeq k
  set r : F := B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b
  set d : F := B₂ (x₂ (k + 1) - x₂ k)
  have hcomp : δ * ‖r‖ ^ 2 + δ * ‖d‖ ^ 2 - 2 * δ * ⟪d, r⟫_ℝ = δ * ‖r - d‖ ^ 2 := by
    rw [norm_sub_sq_real r d, real_inner_comm r d]; ring
  linarith [mul_nonneg hδ.le (sq_nonneg ‖r - d‖)]

/-- Fundamental two-block ADMM residual descent inequality: for all $k \in \mathbb{N}$,
$V(x_2(k + 2), \lambda(k + 2)) + \delta \|B_1 x_1(k + 2) + B_2 x_2(k + 2) - b\|^2
+ \delta \|B_2(x_2(k + 2) - x_2(k + 1))\|^2 \le V(x_2(k + 1), \lambda(k + 1))$. -/
theorem twoBlockLyapunov_descent (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) (k : ℕ) :
    twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 2)) (lam (k + 2)) +
      δ * ‖B₁ (x₁ (k + 2)) + B₂ (x₂ (k + 2)) - b‖ ^ 2 +
      δ * ‖B₂ (x₂ (k + 2) - x₂ (k + 1))‖ ^ 2 ≤
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 1)) (lam (k + 1)) := by
  have hstep := lyapunov_one_step_strong hg₁.1 (convexOn_quad_zero hg₁) hg₂ hδ hSP hSeq (k + 1)
  have hv₁ := twoBlockADMM_variational_x₂ hg₂ hSeq k (hSeq (k + 1)).2.2.1
  have hv₂ := twoBlockADMM_variational_x₂ hg₂ hSeq (k + 1) (hSeq k).2.2.1
  have hcross_nonpos :
      δ * ⟪B₂ (x₂ (k + 2) - x₂ (k + 1)), B₁ (x₁ (k + 2)) + B₂ (x₂ (k + 2)) - b⟫_ℝ ≤ 0 := by
    rw [show B₂ (x₂ (k + 1) - x₂ (k + 2)) = -B₂ (x₂ (k + 2) - x₂ (k + 1)) by
      rw [← map_neg, neg_sub], inner_neg_right] at hv₁
    have hsum : ⟪lam (k + 2) - lam (k + 1), B₂ (x₂ (k + 2) - x₂ (k + 1))⟫_ℝ ≤ 0 := by
      rw [inner_sub_left]; linarith [hv₁, hv₂]
    rw [show lam (k + 2) - lam (k + 1) = δ • (B₁ (x₁ (k + 2)) + B₂ (x₂ (k + 2)) - b) by
      rw [(hSeq (k + 1)).2.2.2.2, add_sub_cancel_left], real_inner_smul_left, real_inner_comm]
      at hsum
    exact hsum
  linarith [hstep, hcross_nonpos]

private lemma tendsto_twoBlockLyapunov (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂)
    (hδ : 0 < δ) (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    ∃ L : ℝ, Tendsto (fun k ↦ twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ k) (lam k))
      atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciInf (antitone_twoBlockLyapunov hg₁ hg₂ hδ hSP hSeq)
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp only; rw [twoBlockLyapunov_apply]; positivity⟩⟩

private lemma tendsto_zero_of_mul_norm_sq_le {G : Type*} [NormedAddCommGroup G]
    (u : ℕ → G) {φ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ k, c * ‖u k‖ ^ 2 ≤ φ k) (hφ : Tendsto φ atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg ‖u k‖) (fun k ↦ by
      calc ‖u k‖ ^ 2 = c⁻¹ * (c * ‖u k‖ ^ 2) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * φ k := mul_le_mul_of_nonneg_left (hle k) (inv_nonneg.mpr hc.le))
      (by simpa using hφ.const_mul c⁻¹)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (u k))

/-- Primal residual convergence of two-block ADMM on real inner product spaces:
$B_1 x_1(k) + B_2 x_2(k) - b \to 0$ as $k \to \infty$. -/
theorem tendsto_twoBlockADMM_residual (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂)
    (hδ : 0 < δ) (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Tendsto (fun k ↦ B₁ (x₁ k) + B₂ (x₂ k) - b) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := tendsto_twoBlockLyapunov hg₁ hg₂ hδ hSP hSeq
  have hdiff : Tendsto (fun k ↦
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 1)) (lam (k + 1)) -
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 2)) (lam (k + 2))) atTop (𝓝 0) := by
    simpa [sub_self] using
      ((tendsto_add_atTop_iff_nat 1).mpr hL).sub ((tendsto_add_atTop_iff_nat 2).mpr hL)
  refine (tendsto_add_atTop_iff_nat 2).mp
    (tendsto_zero_of_mul_norm_sq_le (fun k ↦ B₁ (x₁ (k + 2)) + B₂ (x₂ (k + 2)) - b) hδ
      (fun k ↦ ?_) hdiff)
  have hd := twoBlockLyapunov_descent hg₁ hg₂ hδ hSP hSeq k
  linarith [mul_nonneg hδ.le (sq_nonneg ‖B₂ (x₂ (k + 2) - x₂ (k + 1))‖)]

/-- Second-block image difference convergence of two-block ADMM on real inner product spaces:
$B_2(x_2(k + 1) - x_2(k)) \to 0$ as $k \to \infty$. -/
theorem tendsto_twoBlockADMM_dualResidual_B₂ (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂)
    (hδ : 0 < δ) (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Tendsto (fun k ↦ B₂ (x₂ (k + 1) - x₂ k)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := tendsto_twoBlockLyapunov hg₁ hg₂ hδ hSP hSeq
  have hdiff : Tendsto (fun k ↦
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 1)) (lam (k + 1)) -
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 2)) (lam (k + 2))) atTop (𝓝 0) := by
    simpa [sub_self] using
      ((tendsto_add_atTop_iff_nat 1).mpr hL).sub ((tendsto_add_atTop_iff_nat 2).mpr hL)
  refine (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_zero_of_mul_norm_sq_le (fun k ↦ B₂ (x₂ (k + 2) - x₂ (k + 1))) hδ
      (fun k ↦ ?_) hdiff)
  have hd := twoBlockLyapunov_descent hg₁ hg₂ hδ hSP hSeq k
  linarith [mul_nonneg hδ.le (sq_nonneg ‖B₁ (x₁ (k + 2)) + B₂ (x₂ (k + 2)) - b‖)]

/-- Dual residual convergence $B_1^\dagger B_2(x_2(k + 1) - x_2(k)) \to 0$ on complete real inner
product spaces. -/
theorem tendsto_twoBlockADMM_dualResidual_adjoint [CompleteSpace E₁] [CompleteSpace F]
    (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Tendsto (fun k ↦ B₁.adjoint (B₂ (x₂ (k + 1) - x₂ k))) atTop (𝓝 0) := by
  have h := (B₁.adjoint.continuous.tendsto 0).comp
    (tendsto_twoBlockADMM_dualResidual_B₂ hg₁ hg₂ hδ hSP hSeq)
  rwa [map_zero] at h

private lemma norm_dual_and_B₂_le (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) (k : ℕ) :
    ‖lam k - lamStar‖ ≤
        Real.sqrt (δ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0)) ∧
      ‖B₂ (x₂ k - x₂Star)‖ ≤
        Real.sqrt (δ⁻¹ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0)) := by
  have hle : twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ k) (lam k) ≤
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0) :=
    antitone_twoBlockLyapunov hg₁ hg₂ hδ hSP hSeq (Nat.zero_le k)
  rw [twoBlockLyapunov_apply] at hle
  have h1 : ‖lam k - lamStar‖ ^ 2 ≤
      δ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0) := by
    calc ‖lam k - lamStar‖ ^ 2 = δ * (δ⁻¹ * ‖lam k - lamStar‖ ^ 2) := by field_simp [hδ.ne']
      _ ≤ δ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hδ.le (sq_nonneg ‖B₂ (x₂ k - x₂Star)‖)])
          hδ.le
  have h2 : ‖B₂ (x₂ k - x₂Star)‖ ^ 2 ≤
      δ⁻¹ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0) := by
    calc ‖B₂ (x₂ k - x₂Star)‖ ^ 2 = δ⁻¹ * (δ * ‖B₂ (x₂ k - x₂Star)‖ ^ 2) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0) :=
        mul_le_mul_of_nonneg_left
          (by linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (sq_nonneg ‖lam k - lamStar‖)])
          (inv_nonneg.mpr hδ.le)
  exact ⟨by simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h1,
    by simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h2⟩

/-- Objective convergence of two-block ADMM on real inner product spaces:
$g_1(x_1(k)) + g_2(x_2(k)) \to g_1(x_1^\ast) + g_2(x_2^\ast)$ as $k \to \infty$. -/
theorem tendsto_twoBlockADMM_obj (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Tendsto (fun k ↦ g₁ (x₁ k) + g₂ (x₂ k)) atTop (𝓝 (g₁ x₁Star + g₂ x₂Star)) := by
  set V₀ := twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0)
  set M_lam := ‖lamStar‖ + Real.sqrt (δ * V₀)
  set M_B₂ := Real.sqrt (δ⁻¹ * V₀)
  have hr : Tendsto (fun k ↦ ‖B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_twoBlockADMM_residual hg₁ hg₂ hδ hSP hSeq))
  have hd : Tendsto (fun k ↦ ‖B₂ (x₂ (k + 1) - x₂ k)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_twoBlockADMM_dualResidual_B₂ hg₁ hg₂ hδ hSP hSeq)
  have hdiff : Tendsto (fun k ↦ (g₁ (x₁ (k + 1)) + g₂ (x₂ (k + 1))) - (g₁ x₁Star + g₂ x₂Star))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦
        (‖lamStar‖ + M_lam) * ‖B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b‖ +
        δ * (‖B₂ (x₂ (k + 1) - x₂ k)‖ * ‖B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b‖) +
        δ * (‖B₂ (x₂ (k + 1) - x₂ k)‖ * M_B₂))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · set rk := B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b
      set dk := B₂ (x₂ (k + 1) - x₂ k)
      set ek := B₂ (x₂ (k + 1) - x₂Star)
      obtain ⟨hlam_b, he_b⟩ := norm_dual_and_B₂_le hg₁ hg₂ hδ hSP hSeq (k + 1)
      have hlam_norm : ‖lam (k + 1)‖ ≤ M_lam := by
        calc ‖lam (k + 1)‖ = ‖lamStar + (lam (k + 1) - lamStar)‖ := by abel_nf
          _ ≤ ‖lamStar‖ + ‖lam (k + 1) - lamStar‖ := norm_add_le _ _
          _ ≤ M_lam := add_le_add_right hlam_b ‖lamStar‖
      have hlow : -⟪lamStar, rk⟫_ℝ ≤
          (g₁ (x₁ (k + 1)) + g₂ (x₂ (k + 1))) - (g₁ x₁Star + g₂ x₂Star) := by
        have hp := hSP.2.2.2 (x₁ (k + 1)) (hSeq k).1 (x₂ (k + 1)) (hSeq k).2.2.1
        simp only [twoBlockLagrangian_apply, hSP.feasible, sub_self, inner_zero_right, add_zero]
          at hp
        dsimp only [rk]; linarith
      have hhigh : (g₁ (x₁ (k + 1)) + g₂ (x₂ (k + 1))) - (g₁ x₁Star + g₂ x₂Star) ≤
          -⟪lam (k + 1), rk⟫_ℝ + δ * ⟪dk, rk⟫_ℝ - δ * ⟪dk, ek⟫_ℝ := by
        have hv₁ := twoBlockADMM_variational_x₁ hg₁ hSeq k hSP.1
        have hv₂ := twoBlockADMM_variational_x₂ hg₂ hSeq k hSP.2.1
        have hB₁_eq : B₁ (x₁ (k + 1) - x₁Star) = rk - ek := by
          dsimp only [rk, ek]; rw [← hSP.feasible, map_sub, map_sub]; abel
        have hcomb : ⟪lam (k + 1) - δ • dk, B₁ (x₁ (k + 1) - x₁Star)⟫_ℝ + ⟪lam (k + 1), ek⟫_ℝ =
            ⟪lam (k + 1), rk⟫_ℝ - δ * ⟪dk, rk⟫_ℝ + δ * ⟪dk, ek⟫_ℝ := by
          rw [hB₁_eq, inner_sub_left, real_inner_smul_left, inner_sub_right (lam (k + 1)) rk ek,
            inner_sub_right dk rk ek]; ring
        change g₁ (x₁ (k + 1)) - g₁ x₁Star + ⟪lam (k + 1) - δ • dk, B₁ (x₁ (k + 1) - x₁Star)⟫_ℝ ≤ 0
          at hv₁
        change g₂ (x₂ (k + 1)) - g₂ x₂Star + ⟪lam (k + 1), ek⟫_ℝ ≤ 0 at hv₂
        linarith [hv₁, hv₂, hcomb]
      have hcs1 := abs_le.mp (abs_real_inner_le_norm lamStar rk)
      have hcs2 := abs_le.mp ((abs_real_inner_le_norm (lam (k + 1)) rk).trans
        (mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg rk)))
      have hcs3 := abs_le.mp (abs_real_inner_le_norm dk rk)
      have hcs4 := abs_le.mp ((abs_real_inner_le_norm dk ek).trans
        (mul_le_mul_of_nonneg_left he_b (norm_nonneg dk)))
      have hM_nn : 0 ≤ M_lam := by dsimp only [M_lam]; positivity
      have hB_nn : 0 ≤ M_B₂ := by dsimp only [M_B₂]; positivity
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith [hlow, hcs1.2, hM_nn, hB_nn, hδ.le, norm_nonneg rk, norm_nonneg dk],
        by nlinarith [hhigh, hcs2.1, hcs3.2, hcs4.1, hδ.le, norm_nonneg rk, norm_nonneg lamStar]⟩
    · simpa using ((hr.const_mul (‖lamStar‖ + M_lam)).add ((hd.mul hr).const_mul δ)).add
        ((hd.mul_const M_B₂).const_mul δ)
  have hsucc : Tendsto (fun k ↦ g₁ (x₁ (k + 1)) + g₂ (x₂ (k + 1))) atTop
      (𝓝 (g₁ x₁Star + g₂ x₂Star)) := by
    simpa [sub_add_cancel] using hdiff.add_const (g₁ x₁Star + g₂ x₂Star)
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

private lemma isTwoBlockSaddlePoint_of_tendsto_dual_succ {lamOpt : F} {φ : ℕ → ℕ}
    (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam)
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun l ↦ lam (φ l + 1)) atTop (𝓝 lamOpt)) :
    IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamOpt := by
  refine ⟨hSP.1, hSP.2.1, fun _ ↦ by simp [hSP.feasible], fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  simp only [twoBlockLagrangian_apply, hSP.feasible, sub_self, inner_zero_right, add_zero]
  set w : F := B₁ y₁ + B₂ y₂ - b
  have hobj : Tendsto (fun l ↦ g₁ (x₁ (φ l + 1)) + g₂ (x₂ (φ l + 1)) - (g₁ y₁ + g₂ y₂))
      atTop (𝓝 (g₁ x₁Star + g₂ x₂Star - (g₁ y₁ + g₂ y₂))) :=
    (((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_twoBlockADMM_obj hg₁ hg₂ hδ hSP hSeq)).comp hφ).sub_const (g₁ y₁ + g₂ y₂)
  have hr_sub : Tendsto (fun l ↦ B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_twoBlockADMM_residual hg₁ hg₂ hδ hSP hSeq)).comp hφ
  have hd_sub : Tendsto (fun l ↦ B₂ (x₂ (φ l + 1) - x₂ (φ l))) atTop (𝓝 0) :=
    (tendsto_twoBlockADMM_dualResidual_B₂ hg₁ hg₂ hδ hSP hSeq).comp hφ
  have hcross : Tendsto (fun l ↦ ⟪B₂ (x₂ (φ l + 1) - x₂ (φ l)), B₁ (x₁ (φ l + 1) - y₁)⟫_ℝ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C₀ := ‖b - B₂ x₂Star - B₁ y₁‖ +
      Real.sqrt (δ⁻¹ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0))
    have hd_norm := tendsto_zero_iff_norm_tendsto_zero.mp hd_sub
    have hr_norm := tendsto_zero_iff_norm_tendsto_zero.mp hr_sub
    refine squeeze_zero (g := fun l ↦ ‖B₂ (x₂ (φ l + 1) - x₂ (φ l))‖ *
        (C₀ + ‖B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b‖))
      (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) (by simpa using hd_norm.mul (hr_norm.const_add C₀))
    rw [Real.norm_eq_abs]
    have hdecomp : B₁ (x₁ (φ l + 1) - y₁) =
        (b - B₂ x₂Star - B₁ y₁) + (B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b) -
          B₂ (x₂ (φ l + 1) - x₂Star) := by rw [map_sub, map_sub]; abel
    have he_b := (norm_dual_and_B₂_le hg₁ hg₂ hδ hSP hSeq (φ l + 1)).2
    have hB₁_norm : ‖B₁ (x₁ (φ l + 1) - y₁)‖ ≤
        C₀ + ‖B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b‖ := by
      rw [hdecomp]
      have ht1 := norm_sub_le ((b - B₂ x₂Star - B₁ y₁) +
        (B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b)) (B₂ (x₂ (φ l + 1) - x₂Star))
      have ht2 := norm_add_le (b - B₂ x₂Star - B₁ y₁)
        (B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b)
      dsimp only [C₀]; linarith [ht1, ht2, he_b]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hB₁_norm (norm_nonneg _))
  have hrhs : Tendsto (fun l ↦ ⟪lam (φ l + 1), w⟫_ℝ -
      ⟪lam (φ l + 1), B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b⟫_ℝ +
      δ * ⟪B₂ (x₂ (φ l + 1) - x₂ (φ l)), B₁ (x₁ (φ l + 1) - y₁)⟫_ℝ)
      atTop (𝓝 ⟪lamOpt, w⟫_ℝ) := by
    have h1 : Tendsto (fun l ↦ ⟪lam (φ l + 1), w⟫_ℝ) atTop (𝓝 ⟪lamOpt, w⟫_ℝ) :=
      hlim.inner tendsto_const_nhds
    have h2 : Tendsto (fun l ↦ ⟪lam (φ l + 1), B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b⟫_ℝ)
        atTop (𝓝 0) := by simpa using hlim.inner hr_sub
    simpa using (h1.sub h2).add (hcross.const_mul δ)
  have hle : g₁ x₁Star + g₂ x₂Star - (g₁ y₁ + g₂ y₂) ≤ ⟪lamOpt, w⟫_ℝ := by
    refine le_of_tendsto_of_tendsto hobj hrhs (Eventually.of_forall fun l ↦ ?_)
    have hv₁ := twoBlockADMM_variational_x₁ hg₁ hSeq (φ l) hy₁
    have hv₂ := twoBlockADMM_variational_x₂ hg₂ hSeq (φ l) hy₂
    have hsum_B : B₁ (x₁ (φ l + 1) - y₁) + B₂ (x₂ (φ l + 1) - y₂) =
        (B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b) - w := by
      dsimp only [w]; rw [map_sub, map_sub]; abel
    have hcomb : ⟪lam (φ l + 1) - δ • B₂ (x₂ (φ l + 1) - x₂ (φ l)), B₁ (x₁ (φ l + 1) - y₁)⟫_ℝ +
        ⟪lam (φ l + 1), B₂ (x₂ (φ l + 1) - y₂)⟫_ℝ =
        ⟪lam (φ l + 1), B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b⟫_ℝ - ⟪lam (φ l + 1), w⟫_ℝ -
        δ * ⟪B₂ (x₂ (φ l + 1) - x₂ (φ l)), B₁ (x₁ (φ l + 1) - y₁)⟫_ℝ := by
      have h1 : ⟪lam (φ l + 1), B₁ (x₁ (φ l + 1) - y₁)⟫_ℝ +
          ⟪lam (φ l + 1), B₂ (x₂ (φ l + 1) - y₂)⟫_ℝ =
          ⟪lam (φ l + 1), B₁ (x₁ (φ l + 1)) + B₂ (x₂ (φ l + 1)) - b⟫_ℝ - ⟪lam (φ l + 1), w⟫_ℝ := by
        rw [← inner_add_right, hsum_B, inner_sub_right (lam (φ l + 1)) _ w]
      rw [inner_sub_left, real_inner_smul_left]; linarith [h1]
    linarith [hv₁, hv₂, hcomb]
  dsimp only [w] at hle; linarith

/-- Dual convergence of two-block ADMM when the coupling space $F$ is finite-dimensional:
there exists a dual saddle point $\lambda_{\mathrm{opt}} \in F$ paired with $(x_1^\ast, x_2^\ast)$
such that $\lambda(k) \to \lambda_{\mathrm{opt}}$. -/
theorem exists_tendsto_twoBlockADMM_dual [FiniteDimensional ℝ F]
    (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    ∃ lamOpt : F, IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamOpt ∧
      Tendsto lam atTop (𝓝 lamOpt) := by
  set R : ℝ := Real.sqrt (δ * twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ 0) (lam 0))
  set K : Set F := Metric.closedBall lamStar R
  have hK_comp : IsCompact K := isCompact_closedBall lamStar R
  set lam' : ℕ → F := fun k ↦ lam (k + 1)
  have hmem : ∀ k, lam' k ∈ K := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_dual_and_B₂_le hg₁ hg₂ hδ hSP hSeq (k + 1)).1
  obtain ⟨lamOpt, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := hK_comp.tendsto_subseq hmem
  have hSP_opt : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamOpt :=
    isTwoBlockSaddlePoint_of_tendsto_dual_succ hg₁ hg₂ hδ hSP hSeq hφ₁_mono.tendsto_atTop hφ₁_lim
  refine ⟨lamOpt, hSP_opt, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  refine hK_comp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun z _ hz ↦ ?_
  obtain ⟨φ₂, hφ₂_mono, hφ₂_lim⟩ := hz.tendsto_subseq
  have hSP_z : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star z :=
    isTwoBlockSaddlePoint_of_tendsto_dual_succ hg₁ hg₂ hδ hSP hSeq hφ₂_mono.tendsto_atTop hφ₂_lim
  obtain ⟨L₁, hL₁⟩ := tendsto_twoBlockLyapunov hg₁ hg₂ hδ hSP_opt hSeq
  obtain ⟨L₂, hL₂⟩ := tendsto_twoBlockLyapunov hg₁ hg₂ hδ hSP_z hSeq
  have hdiff_lim : Tendsto (fun k ↦ δ⁻¹ * (‖lam' k - lamOpt‖ ^ 2 - ‖lam' k - z‖ ^ 2))
      atTop (𝓝 (L₁ - L₂)) :=
    (((tendsto_add_atTop_iff_nat 1).mpr hL₁).sub
      ((tendsto_add_atTop_iff_nat 1).mpr hL₂)).congr fun k ↦ by
      simp only [twoBlockLyapunov_apply, lam']; ring
  have hlim_1 : Tendsto (fun l ↦ δ⁻¹ * (‖lam' (φ₁ l) - lamOpt‖ ^ 2 - ‖lam' (φ₁ l) - z‖ ^ 2))
      atTop (𝓝 (δ⁻¹ * (0 ^ 2 - ‖lamOpt - z‖ ^ 2))) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using
      (((hφ₁_lim.sub_const lamOpt).norm.pow 2).sub
        ((hφ₁_lim.sub_const z).norm.pow 2)).const_mul δ⁻¹
  have hlim_2 : Tendsto (fun l ↦ δ⁻¹ * (‖lam' (φ₂ l) - lamOpt‖ ^ 2 - ‖lam' (φ₂ l) - z‖ ^ 2))
      atTop (𝓝 (δ⁻¹ * (‖z - lamOpt‖ ^ 2 - 0 ^ 2))) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using
      (((hφ₂_lim.sub_const lamOpt).norm.pow 2).sub
        ((hφ₂_lim.sub_const z).norm.pow 2)).const_mul δ⁻¹
  have heq₁ := tendsto_nhds_unique (hdiff_lim.comp hφ₁_mono.tendsto_atTop) hlim_1
  have heq₂ := tendsto_nhds_unique (hdiff_lim.comp hφ₂_mono.tendsto_atTop) hlim_2
  rw [norm_sub_rev lamOpt z] at heq₁
  have hsq_zero : ‖z - lamOpt‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (show δ⁻¹ * ‖z - lamOpt‖ ^ 2 = 0 by linarith [heq₁, heq₂])).resolve_left
      (inv_ne_zero hδ.ne')
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- Convergence theorem for two-block ADMM: if $g_1, g_2$ are convex on $\Omega_1, \Omega_2$,
$\delta > 0$, and $\mathcal{L}_0$ admits a saddle point $(x_1^\ast, x_2^\ast, \lambda^\ast)$, then
$B_1 x_1(k) + B_2 x_2(k) - b \to 0$, $B_2(x_2(k + 1) - x_2(k)) \to 0$,
$B_1^\dagger B_2(x_2(k + 1) - x_2(k)) \to 0$,
$g_1(x_1(k)) + g_2(x_2(k)) \to g_1(x_1^\ast) + g_2(x_2^\ast)$, and
$\lambda(k) \to \lambda_{\mathrm{opt}}$ for an optimal dual saddle multiplier
$\lambda_{\mathrm{opt}}$. -/
theorem twoBlockADMM_convergence [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ F]
    (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Tendsto (fun k ↦ B₁ (x₁ k) + B₂ (x₂ k) - b) atTop (𝓝 0) ∧
      (Tendsto (fun k ↦ B₂ (x₂ (k + 1) - x₂ k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ B₁.adjoint (B₂ (x₂ (k + 1) - x₂ k))) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ g₁ (x₁ k) + g₂ (x₂ k)) atTop (𝓝 (g₁ x₁Star + g₂ x₂Star)) ∧
      ∃ lamOpt : F, IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamOpt ∧
        Tendsto lam atTop (𝓝 lamOpt) :=
  ⟨tendsto_twoBlockADMM_residual hg₁ hg₂ hδ hSP hSeq,
    ⟨tendsto_twoBlockADMM_dualResidual_B₂ hg₁ hg₂ hδ hSP hSeq,
      tendsto_twoBlockADMM_dualResidual_adjoint hg₁ hg₂ hδ hSP hSeq⟩,
    tendsto_twoBlockADMM_obj hg₁ hg₂ hδ hSP hSeq,
    exists_tendsto_twoBlockADMM_dual hg₁ hg₂ hδ hSP hSeq⟩

/-! ### 3. Limit-Point Optimality and Strong-Convexity Primal Convergence -/

/-- Limit-point optimality of two-block ADMM: if $\Omega_1, \Omega_2$ are closed and $g_1, g_2$
are convex and lower semicontinuous on $\Omega_1, \Omega_2$, then every limit point
$(\bar x_1, \bar x_2)$ of $(x_1(u(l)), x_2(u(l)))$ along $u(l) \to \infty$ is a global primal
minimizer. -/
theorem isTwoBlockOptimal_of_tendsto_subseq {x₁Bar : E₁} {x₂Bar : E₂} {u : ℕ → ℕ}
    (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂)
    (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hlsc₁ : LowerSemicontinuousOn g₁ Ω₁) (hlsc₂ : LowerSemicontinuousOn g₂ Ω₂)
    (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam)
    (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun l ↦ (x₁ (u l), x₂ (u l))) atTop (𝓝 (x₁Bar, x₂Bar))) :
    IsTwoBlockOptimal Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Bar x₂Bar := by
  have h1 : ∀ᶠ l in atTop, 1 ≤ u l := hu.eventually_ge_atTop 1
  have hmem₁ : ∀ᶠ l in atTop, x₁ (u l) ∈ Ω₁ := h1.mono fun l hl ↦ by
    simpa [Nat.sub_add_cancel hl] using (hSeq (u l - 1)).1
  have hmem₂ : ∀ᶠ l in atTop, x₂ (u l) ∈ Ω₂ := h1.mono fun l hl ↦ by
    simpa [Nat.sub_add_cancel hl] using (hSeq (u l - 1)).2.2.1
  have hlim₁ : Tendsto (fun l ↦ x₁ (u l)) atTop (𝓝 x₁Bar) :=
    (continuous_fst.tendsto (x₁Bar, x₂Bar)).comp hlim
  have hlim₂ : Tendsto (fun l ↦ x₂ (u l)) atTop (𝓝 x₂Bar) :=
    (continuous_snd.tendsto (x₁Bar, x₂Bar)).comp hlim
  have hx₁Bar : x₁Bar ∈ Ω₁ := hΩ₁.mem_of_tendsto hlim₁ hmem₁
  have hx₂Bar : x₂Bar ∈ Ω₂ := hΩ₂.mem_of_tendsto hlim₂ hmem₂
  have hfeas : B₁ x₁Bar + B₂ x₂Bar = b := by
    have hcont : Tendsto (fun l ↦ B₁ (x₁ (u l)) + B₂ (x₂ (u l)) - b) atTop
        (𝓝 (B₁ x₁Bar + B₂ x₂Bar - b)) :=
      (((B₁.continuous.tendsto x₁Bar).comp hlim₁).add
        ((B₂.continuous.tendsto x₂Bar).comp hlim₂)).sub_const b
    exact sub_eq_zero.mp
      (tendsto_nhds_unique hcont ((tendsto_twoBlockADMM_residual hg₁ hg₂ hδ hSP hSeq).comp hu))
  have hval_le : g₁ x₁Bar + g₂ x₂Bar ≤ g₁ x₁Star + g₂ x₂Star := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (g₁ x₁Bar + g₂ x₂Bar - (g₁ x₁Star + g₂ x₂Star)) / 3
    have hw₁ : Tendsto (fun l ↦ x₁ (u l)) atTop (𝓝[Ω₁] x₁Bar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim₁, hmem₁⟩
    have hw₂ : Tendsto (fun l ↦ x₂ (u l)) atTop (𝓝[Ω₂] x₂Bar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim₂, hmem₂⟩
    have hev₁ := hw₁.eventually (hlsc₁ x₁Bar hx₁Bar (g₁ x₁Bar - ε) (by dsimp [ε]; linarith))
    have hev₂ := hw₂.eventually (hlsc₂ x₂Bar hx₂Bar (g₂ x₂Bar - ε) (by dsimp [ε]; linarith))
    have hev₃ : ∀ᶠ l in atTop, g₁ (x₁ (u l)) + g₂ (x₂ (u l)) < g₁ x₁Star + g₂ x₂Star + ε :=
      ((tendsto_twoBlockADMM_obj hg₁ hg₂ hδ hSP hSeq).comp hu).eventually
        (Iio_mem_nhds (by dsimp only [ε]; linarith))
    obtain ⟨l, ⟨hl₁, hl₂⟩, hl₃⟩ := ((hev₁.and hev₂).and hev₃).exists
    dsimp only [ε] at hl₁ hl₂ hl₃; linarith
  exact ⟨⟨hx₁Bar, hx₂Bar, hfeas⟩, fun y₁ y₂ hy ↦ hval_le.trans (hSP.isTwoBlockOptimal.2 y₁ y₂ hy)⟩

/-- Joint primal-dual limit saddle-point optimality: if
$(x_1(u(l)), x_2(u(l))) \to (\bar x_1, \bar x_2)$ along $u(l) \to \infty$ and
$\lambda(k) \to \lambda_{\mathrm{opt}}$, then $(\bar x_1, \bar x_2, \lambda_{\mathrm{opt}})$ is a
saddle point of the unaugmented Lagrangian. -/
theorem isTwoBlockSaddlePoint_of_tendsto_subseq {x₁Bar : E₁} {x₂Bar : E₂} {lamOpt : F}
    {u : ℕ → ℕ} (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂)
    (hΩ₁ : IsClosed Ω₁) (hΩ₂ : IsClosed Ω₂)
    (hlsc₁ : LowerSemicontinuousOn g₁ Ω₁) (hlsc₂ : LowerSemicontinuousOn g₂ Ω₂)
    (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam)
    (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun l ↦ (x₁ (u l), x₂ (u l))) atTop (𝓝 (x₁Bar, x₂Bar)))
    (hlam : Tendsto lam atTop (𝓝 lamOpt)) :
    IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Bar x₂Bar lamOpt :=
  (isTwoBlockSaddlePoint_of_tendsto_dual_succ hg₁ hg₂ hδ hSP hSeq tendsto_id
    ((tendsto_add_atTop_iff_nat 1).mpr hlam)).of_isTwoBlockOptimal
    (isTwoBlockOptimal_of_tendsto_subseq hg₁ hg₂ hΩ₁ hΩ₂ hlsc₁ hlsc₂ hδ hSP hSeq hu hlim)

/-- Unconditional first-block primal convergence under $\mu$-strong convexity of $g_1$ on
$\Omega_1$: without any compactness or rank assumption, $x_1(k) \to x_1^\ast$ as $k \to \infty$. -/
theorem tendsto_twoBlockADMM_x₁_of_strongConvex {μ : ℝ}
    (hΩ₁ : Convex ℝ Ω₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ) (hμ : 0 < μ)
    (hsc₁ : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g₁ ((1 - θ) • x + θ • y) ≤
        (1 - θ) * g₁ x + θ * g₁ y - (μ / 2) * θ * (1 - θ) * ‖x - y‖ ^ 2)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂ B₁ B₂ b x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂ B₁ B₂ b δ x₁ x₂ lam) :
    Tendsto x₁ atTop (𝓝 x₁Star) := by
  have hg₁ : ConvexOn ℝ Ω₁ g₁ := ⟨hΩ₁, fun x hx y hy a b' ha hb' hab' ↦ by
    have h := hsc₁ x hx y hy b' hb' (by linarith)
    have hnn : 0 ≤ (μ / 2) * b' * (1 - b') * ‖x - y‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hb') (by linarith)) (sq_nonneg _)
    rw [show a = 1 - b' by linarith]; simp only [smul_eq_mul]; linarith⟩
  obtain ⟨L, hL⟩ := tendsto_twoBlockLyapunov hg₁ hg₂ hδ hSP hSeq
  have hdiff : Tendsto (fun k ↦
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ k) (lam k) -
      twoBlockLyapunov B₂ δ x₂Star lamStar (x₂ (k + 1)) (lam (k + 1))) atTop (𝓝 0) := by
    simpa [sub_self] using hL.sub ((tendsto_add_atTop_iff_nat 1).mpr hL)
  have hshift : Tendsto (fun k ↦ x₁ (k + 1) - x₁Star) atTop (𝓝 0) := by
    refine tendsto_zero_of_mul_norm_sq_le (fun k ↦ x₁ (k + 1) - x₁Star) hμ (fun k ↦ ?_) hdiff
    have hstep := lyapunov_one_step_strong hΩ₁ hsc₁ hg₂ hδ hSP hSeq k
    set r : F := B₁ (x₁ (k + 1)) + B₂ (x₂ (k + 1)) - b
    set d : F := B₂ (x₂ (k + 1) - x₂ k)
    have hcomp : δ * ‖r‖ ^ 2 + δ * ‖d‖ ^ 2 - 2 * δ * ⟪d, r⟫_ℝ = δ * ‖r - d‖ ^ 2 := by
      rw [norm_sub_sq_real r d, real_inner_comm r d]; ring
    linarith [mul_nonneg hδ.le (sq_nonneg ‖r - d‖)]
  have hx₁_succ : Tendsto (fun k ↦ x₁ (k + 1)) atTop (𝓝 x₁Star) := by
    simpa [sub_add_cancel] using hshift.add_const x₁Star
  exact (tendsto_add_atTop_iff_nat 1).mp hx₁_succ

end ConvergenceAndLimits

section MatrixSpecialization

/-- Concrete Euclidean matrix specialization of two-block ADMM convergence for coupling matrices
$B_1 \in \mathbb{R}^{\kappa \times \iota_1}$ and $B_2 \in \mathbb{R}^{\kappa \times \iota_2}$,
yielding primal residual convergence, dual residual convergence
$(B_1^\top B_2)(x_2(k + 1) - x_2(k)) \to 0$, objective convergence, and dual convergence. -/
theorem twoBlockADMM_matrix_convergence
    {ι₁ ι₂ κ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ]
    {Ω₁ : Set (EuclideanSpace ℝ ι₁)} {Ω₂ : Set (EuclideanSpace ℝ ι₂)}
    {g₁ : EuclideanSpace ℝ ι₁ → ℝ} {g₂ : EuclideanSpace ℝ ι₂ → ℝ}
    (B₁ : Matrix κ ι₁ ℝ) (B₂ : Matrix κ ι₂ ℝ) (b : EuclideanSpace ℝ κ) {δ : ℝ}
    {x₁Star : EuclideanSpace ℝ ι₁} {x₂Star : EuclideanSpace ℝ ι₂} {lamStar : EuclideanSpace ℝ κ}
    {x₁ : ℕ → EuclideanSpace ℝ ι₁} {x₂ : ℕ → EuclideanSpace ℝ ι₂}
    {lam : ℕ → EuclideanSpace ℝ κ}
    (hg₁ : ConvexOn ℝ Ω₁ g₁) (hg₂ : ConvexOn ℝ Ω₂ g₂) (hδ : 0 < δ)
    (hSP : IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂
      B₁.toEuclideanLin.toContinuousLinearMap B₂.toEuclideanLin.toContinuousLinearMap b
      x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq Ω₁ Ω₂ g₁ g₂
      B₁.toEuclideanLin.toContinuousLinearMap B₂.toEuclideanLin.toContinuousLinearMap b δ
      x₁ x₂ lam) :
    Tendsto (fun k ↦ B₁.toEuclideanLin (x₁ k) + B₂.toEuclideanLin (x₂ k) - b) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (Matrix.toEuclideanLin (B₁ᵀ * B₂)) (x₂ (k + 1) - x₂ k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ g₁ (x₁ k) + g₂ (x₂ k)) atTop (𝓝 (g₁ x₁Star + g₂ x₂Star)) ∧
      ∃ lamOpt : EuclideanSpace ℝ κ,
        IsTwoBlockSaddlePoint Ω₁ Ω₂ g₁ g₂
          B₁.toEuclideanLin.toContinuousLinearMap B₂.toEuclideanLin.toContinuousLinearMap b
          x₁Star x₂Star lamOpt ∧
        Tendsto lam atTop (𝓝 lamOpt) := by
  obtain ⟨hres, ⟨_, hadj⟩, hobj, hdual⟩ := twoBlockADMM_convergence hg₁ hg₂ hδ hSP hSeq
  refine ⟨hres, hadj.congr fun k ↦ ?_, hobj, hdual⟩
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

end MatrixSpecialization

/-! ### 4. Extended-Real Indicator Representation and Polyhedral Saddle-Point Existence -/

section IndicatorRepresentation

/-- Extended-real characteristic indicator $\mathcal{I}_S : E \to \overline{\mathbb{R}}$ of a set
$S \subseteq E$, taking $0$ on $S$ and $+\infty$ outside $S$. -/
noncomputable def setIndicatorEReal {E : Type*} (S : Set E) (x : E) : EReal := by
  classical exact if x ∈ S then 0 else ⊤

/-- Definitional formula for `Optimization.setIndicatorEReal`. -/
theorem setIndicatorEReal_def {E : Type*} (S : Set E) (x : E) :
    setIndicatorEReal S x = (by classical exact if x ∈ S then 0 else ⊤) := rfl

@[simp, grind =]
theorem setIndicatorEReal_of_mem {E : Type*} {S : Set E} {x : E} (hx : x ∈ S) :
    setIndicatorEReal S x = 0 := by classical simp [setIndicatorEReal, hx]

@[simp, grind =]
theorem setIndicatorEReal_of_notMem {E : Type*} {S : Set E} {x : E} (hx : x ∉ S) :
    setIndicatorEReal S x = ⊤ := by classical simp [setIndicatorEReal, hx]

private lemma coe_add_setIndicatorEReal_eq_ite {E : Type*} (S : Set E) [DecidablePred (· ∈ S)]
    (g : E → ℝ) (x : E) :
    (g x : EReal) + setIndicatorEReal S x = if x ∈ S then (g x : EReal) else ⊤ := by
  by_cases hx : x ∈ S <;> simp [hx]

/-- For any nonempty set $S \subseteq E$ and real function $g : E \to \mathbb{R}$, the
indicator-augmented objective $x \mapsto g(x) + \mathcal{I}_S(x)$ is proper (`TauCeti.IsProper`). -/
theorem isProper_coe_add_setIndicatorEReal {E : Type*} {S : Set E} (hS : S.Nonempty)
    (g : E → ℝ) :
    TauCeti.IsProper (fun x ↦ (g x : EReal) + setIndicatorEReal S x) := by
  classical
  rw [funext (coe_add_setIndicatorEReal_eq_ite S g)]
  exact TauCeti.isProper_ite hS g

/-- For any closed set $S \subseteq E$ and $g : E \to \mathbb{R}$ continuous on $S$, the
indicator-augmented objective $x \mapsto g(x) + \mathcal{I}_S(x)$ is lower semicontinuous. -/
theorem lowerSemicontinuous_coe_add_setIndicatorEReal {E : Type*} [TopologicalSpace E]
    {S : Set E} (hS : IsClosed S) {g : E → ℝ} (hg : ContinuousOn g S) :
    LowerSemicontinuous (fun x ↦ (g x : EReal) + setIndicatorEReal S x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    change IsClosed {x : E | (g x : EReal) + setIndicatorEReal S x ≤ ⊥}
    have hempty : {x : E | (g x : EReal) + setIndicatorEReal S x ≤ ⊥} = ∅ := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hempty]; exact isClosed_empty
  | top =>
    change IsClosed {x : E | (g x : EReal) + setIndicatorEReal S x ≤ ⊤}
    have huniv : {x : E | (g x : EReal) + setIndicatorEReal S x ≤ ⊤} = Set.univ := by ext x; simp
    rw [huniv]; exact isClosed_univ
  | coe r =>
    change IsClosed {x : E | (g x : EReal) + setIndicatorEReal S x ≤ (r : EReal)}
    obtain ⟨v, hv_closed, hv_eq⟩ :=
      lowerSemicontinuousOn_iff_preimage_Iic.mp hg.lowerSemicontinuousOn r
    have hsub : {x : E | (g x : EReal) + setIndicatorEReal S x ≤ (r : EReal)} = S ∩ v := by
      rw [← hv_eq]; ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hsub]; exact hS.inter hv_closed

/-- For any convex function $g : E \to \mathbb{R}$ on $S \subseteq E$, the indicator-augmented
objective $x \mapsto g(x) + \mathcal{I}_S(x)$ has convex real epigraph. -/
theorem convex_epigraph_coe_add_setIndicatorEReal {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {S : Set E} {g : E → ℝ} (hg : ConvexOn ℝ S g) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) + setIndicatorEReal S p.1 ≤ p.2} := by
  classical
  have heq : {p : E × ℝ | (g p.1 : EReal) + setIndicatorEReal S p.1 ≤ p.2} =
      {p : E × ℝ | (if p.1 ∈ S then (g p.1 : EReal) else ⊤) ≤ p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, coe_add_setIndicatorEReal_eq_ite S g p.1]
  rw [heq]
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hg

end IndicatorRepresentation

section PolyhedralDuality

/-- Polyhedral partial Lagrangian saddle-point theorem without Slater condition: if
$F_{\mathrm{obj}} : (\iota \to \mathbb{R}) \to \mathbb{R}$ is convex on all of $\mathbb{R}^\iota$
and $x^\ast$ minimizes $F_{\mathrm{obj}}$ subject to $A_{\mathrm{eq}} x = b_{\mathrm{eq}}$ and
$A_{\mathrm{ineq}} x \le b_{\mathrm{ineq}}$, then there exists an equality multiplier
$\lambda \in \mathbb{R}^{\kappa_{\mathrm{eq}}}$ with
$F_{\mathrm{obj}}(x^\ast) \le F_{\mathrm{obj}}(x) +
\langle \lambda, A_{\mathrm{eq}} x - b_{\mathrm{eq}} \rangle$ whenever
$A_{\mathrm{ineq}} x \le b_{\mathrm{ineq}}$. -/
theorem exists_polyhedral_eq_lagrange_multiplier
    {ι κ_eq κ_ineq : Type*} [Fintype ι] [Fintype κ_eq] [Finite κ_ineq]
    {F_obj : (ι → ℝ) → ℝ} (hF : ConvexOn ℝ Set.univ F_obj)
    (A_eq : Matrix κ_eq ι ℝ) (b_eq : κ_eq → ℝ)
    (A_ineq : Matrix κ_ineq ι ℝ) (b_ineq : κ_ineq → ℝ)
    {xStar : ι → ℝ} (hx_eq : A_eq *ᵥ xStar = b_eq) (hx_ineq : A_ineq *ᵥ xStar ≤ b_ineq)
    (hmin : ∀ x : ι → ℝ, A_eq *ᵥ x = b_eq → A_ineq *ᵥ x ≤ b_ineq → F_obj xStar ≤ F_obj x) :
    ∃ lam : κ_eq → ℝ, ∀ x : ι → ℝ, A_ineq *ᵥ x ≤ b_ineq →
      F_obj xStar ≤ F_obj x + dotProduct lam (A_eq *ᵥ x - b_eq) := by
  classical
  cases nonempty_fintype κ_ineq
  set U : Set ((ι → ℝ) × ℝ) := {p | F_obj p.1 < p.2}
  set K : Set ((ι → ℝ) × ℝ) :=
    {p | A_eq *ᵥ p.1 = b_eq ∧ A_ineq *ᵥ p.1 ≤ b_ineq ∧ p.2 ≤ F_obj xStar}
  have hU_conv : Convex ℝ U := fun p₁ hp₁ p₂ hp₂ a b' ha hb' hab' ↦ by
    change F_obj p₁.1 < p₁.2 at hp₁
    change F_obj p₂.1 < p₂.2 at hp₂
    change F_obj (a • p₁.1 + b' • p₂.1) < a * p₁.2 + b' * p₂.2
    have hle := hF.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb' hab'
    simp only [smul_eq_mul] at hle
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab'; subst hab'; linarith
    · exact hle.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha_pos)
        (mul_le_mul_of_nonneg_left hp₂.le hb'))
  have hU_open : IsOpen U :=
    isOpen_lt (hF.locallyLipschitz.continuous.comp continuous_fst) continuous_snd
  have hK_conv : Convex ℝ K := by
    rintro p₁ ⟨heq₁, hineq₁, ht₁⟩ p₂ ⟨heq₂, hineq₂, ht₂⟩ a b' ha hb' hab'
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, heq₁, heq₂,
        ← add_smul, hab', one_smul]
    · simp only [Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hineq₁ j) ha, mul_le_mul_of_nonneg_left (hineq₂ j) hb',
        show a * b_ineq j + b' * b_ineq j = b_ineq j by rw [← add_mul, hab', one_mul]]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left ht₁ ha, mul_le_mul_of_nonneg_left ht₂ hb',
        show a * F_obj xStar + b' * F_obj xStar = F_obj xStar by rw [← add_mul, hab', one_mul]]
  have hdisj : Disjoint U K := Set.disjoint_left.mpr fun p hpU ⟨heq, hineq, ht⟩ ↦
    not_lt_of_ge (ht.trans (hmin p.1 heq hineq)) hpU
  obtain ⟨φ, u, hφU, hφK⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ)
  let c : ι → ℝ := fun i ↦ ℓ (Pi.single i 1)
  let γ : ℝ := φ (0, 1)
  have hφ_decomp : ∀ (x : ι → ℝ) (t : ℝ), φ (x, t) = dotProduct c x + t * γ := fun x t ↦ by
    have hxt : ((x, t) : (ι → ℝ) × ℝ) = (x, 0) + t • ((0 : ι → ℝ), (1 : ℝ)) := by simp
    have hx_sum : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hxt, map_add, map_smul, smul_eq_mul]
    have hℓx : φ (x, 0) = dotProduct c x := by
      change ℓ x = dotProduct c x
      conv_lhs => rw [hx_sum]
      simp [map_sum, map_smul, c, dotProduct, mul_comm]
    rw [hℓx]
  have hγ_neg : γ < 0 := by
    have h1 : φ (xStar, F_obj xStar + 1) < u := hφU (xStar, F_obj xStar + 1) (by simp [U])
    have h2 : u ≤ φ (xStar, F_obj xStar) := hφK (xStar, F_obj xStar) ⟨hx_eq, hx_ineq, le_rfl⟩
    rw [hφ_decomp] at h1
    rw [hφ_decomp] at h2
    linarith
  have hγ_ne : γ ≠ 0 := hγ_neg.ne
  set α : ℝ := -γ
  have hα_pos : 0 < α := neg_pos.mpr hγ_neg
  set d : ι → ℝ := α⁻¹ • c
  set β : ℝ := α⁻¹ * u
  have hminor : ∀ x : ι → ℝ, dotProduct d x - β ≤ F_obj x := fun x ↦ by
    by_contra hgt
    push Not at hgt
    set ε : ℝ := (dotProduct d x - β - F_obj x) / 2
    have hUx : φ (x, F_obj x + ε) < u := hφU (x, F_obj x + ε) (by dsimp [U, ε]; linarith)
    rw [hφ_decomp] at hUx
    have hmul := mul_lt_mul_of_pos_left hUx (inv_pos.mpr hα_pos)
    have hcd : α⁻¹ * dotProduct c x = dotProduct d x := by simp [d, smul_eq_mul]
    have hγα : α⁻¹ * ((F_obj x + ε) * γ) = -(F_obj x + ε) := by
      dsimp only [α]; field_simp [hγ_ne]
    rw [mul_add, hcd, hγα] at hmul; dsimp only [β, ε] at hmul; linarith
  let M : Matrix ((κ_eq ⊕ κ_eq) ⊕ κ_ineq) ι ℝ := Matrix.of fun r j ↦
    match r with
    | Sum.inl (Sum.inl i) => A_eq i j
    | Sum.inl (Sum.inr i) => -A_eq i j
    | Sum.inr i => A_ineq i j
  let rhs : (κ_eq ⊕ κ_eq) ⊕ κ_ineq → ℝ := fun r ↦
    match r with
    | Sum.inl (Sum.inl i) => b_eq i
    | Sum.inl (Sum.inr i) => -b_eq i
    | Sum.inr i => b_ineq i
  have hM_iff : ∀ x : ι → ℝ, M *ᵥ x ≤ rhs ↔ A_eq *ᵥ x = b_eq ∧ A_ineq *ᵥ x ≤ b_ineq := fun x ↦ by
    refine ⟨fun hM ↦ ⟨funext fun i ↦ le_antisymm ?_ ?_, fun i ↦ ?_⟩, ?_⟩
    · simpa [M, rhs, Matrix.mulVec, dotProduct] using hM (Sum.inl (Sum.inl i))
    · have hneg : -(A_eq *ᵥ x) i ≤ -b_eq i := by
        simpa [M, rhs, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using
          hM (Sum.inl (Sum.inr i))
      linarith
    · simpa [M, rhs, Matrix.mulVec, dotProduct] using hM (Sum.inr i)
    · rintro ⟨heq, hineq⟩ ((i | i) | i)
      · simp [M, rhs, ← heq, Matrix.mulVec, dotProduct]
      · simp [M, rhs, ← heq, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hineq i
  have hvalid : ∀ x : ι → ℝ, M *ᵥ x ≤ rhs → dotProduct (-d) x ≤ -(F_obj xStar + β) :=
    fun x hxM ↦ by
      obtain ⟨heq, hineq⟩ := (hM_iff x).mp hxM
      have hmul := mul_le_mul_of_nonneg_left
        (hφK (x, F_obj xStar) ⟨heq, hineq, le_rfl⟩) (inv_nonneg.mpr hα_pos.le)
      rw [hφ_decomp, mul_add] at hmul
      have hcd : α⁻¹ * dotProduct c x = dotProduct d x := by simp [d, smul_eq_mul]
      have hγα : α⁻¹ * (F_obj xStar * γ) = -F_obj xStar := by
        dsimp only [α]; field_simp [hγ_ne]
      rw [hcd, hγα] at hmul; rw [neg_dotProduct]; dsimp only [β]; linarith
  obtain ⟨w, hw_nn, hMw, hw_rhs⟩ :=
    (M.farkas_affine ⟨xStar, (hM_iff xStar).mpr ⟨hx_eq, hx_ineq⟩⟩ (-d) (-(F_obj xStar + β))).mp
      hvalid
  let lam : κ_eq → ℝ := fun i ↦ w (Sum.inl (Sum.inl i)) - w (Sum.inl (Sum.inr i))
  let μ_ineq : κ_ineq → ℝ := fun i ↦ w (Sum.inr i)
  have hd_eq : d = -(A_eqᵀ *ᵥ lam) - A_ineqᵀ *ᵥ μ_ineq := by
    ext j
    have hj := congrFun hMw j
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.of_apply, Pi.neg_apply, Pi.sub_apply, lam, μ_ineq] at hj ⊢
    have hlin : (∑ i : κ_eq, A_eq i j * (w (Sum.inl (Sum.inl i)) - w (Sum.inl (Sum.inr i)))) =
        (∑ i : κ_eq, A_eq i j * w (Sum.inl (Sum.inl i))) +
          ∑ i : κ_eq, -A_eq i j * w (Sum.inl (Sum.inr i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hj, hlin]
  have hrhs_bound : dotProduct lam b_eq + dotProduct μ_ineq b_ineq ≤ -(F_obj xStar + β) := by
    simp only [rhs, dotProduct, Fintype.sum_sum_type, lam, μ_ineq] at hw_rhs ⊢
    have hlin : (∑ i : κ_eq, (w (Sum.inl (Sum.inl i)) - w (Sum.inl (Sum.inr i))) * b_eq i) =
        (∑ i : κ_eq, w (Sum.inl (Sum.inl i)) * b_eq i) +
          ∑ i : κ_eq, w (Sum.inl (Sum.inr i)) * -b_eq i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hw_rhs, hlin]
  refine ⟨lam, fun x hx ↦ ?_⟩
  have hpair_eq : dotProduct (A_eqᵀ *ᵥ lam) x = dotProduct lam (A_eq *ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair_ineq : dotProduct (A_ineqᵀ *ᵥ μ_ineq) x ≤ dotProduct μ_ineq b_ineq := by
    have hid : dotProduct (A_ineqᵀ *ᵥ μ_ineq) x = dotProduct μ_ineq (A_ineq *ᵥ x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hid]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hw_nn (Sum.inr i))
  have hdx : dotProduct d x = -dotProduct lam (A_eq *ᵥ x) - dotProduct (A_ineqᵀ *ᵥ μ_ineq) x := by
    rw [hd_eq, sub_dotProduct, neg_dotProduct, hpair_eq]
  rw [dotProduct_sub]
  linarith [hminor x, hdx, hpair_ineq, hrhs_bound]

/-- Existence of a two-block unaugmented Lagrangian saddle point for general convex objectives
$g_1, g_2$ on polyhedral constraint sets $\Omega_1 = \{x_1 \mid A_1 x_1 \le c_1\}$ and
$\Omega_2 = \{x_2 \mid A_2 x_2 \le c_2\}$ without Slater condition. -/
theorem exists_isTwoBlockSaddlePoint_of_polyhedral
    {ι₁ ι₂ κ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ] [Finite κ₁] [Finite κ₂]
    {g₁ : EuclideanSpace ℝ ι₁ → ℝ} {g₂ : EuclideanSpace ℝ ι₂ → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hg₂ : ConvexOn ℝ Set.univ g₂)
    (A₁ : Matrix κ₁ ι₁ ℝ) (c₁ : κ₁ → ℝ) (A₂ : Matrix κ₂ ι₂ ℝ) (c₂ : κ₂ → ℝ)
    (B₁ : Matrix κ ι₁ ℝ) (B₂ : Matrix κ ι₂ ℝ) (b : EuclideanSpace ℝ κ)
    {x₁Star : EuclideanSpace ℝ ι₁} {x₂Star : EuclideanSpace ℝ ι₂}
    (hOpt : IsTwoBlockOptimal
      {x₁ | A₁ *ᵥ x₁.ofLp ≤ c₁} {x₂ | A₂ *ᵥ x₂.ofLp ≤ c₂} g₁ g₂
      B₁.toEuclideanLin.toContinuousLinearMap B₂.toEuclideanLin.toContinuousLinearMap b
      x₁Star x₂Star) :
    ∃ lamStar : EuclideanSpace ℝ κ,
      IsTwoBlockSaddlePoint
        {x₁ | A₁ *ᵥ x₁.ofLp ≤ c₁} {x₂ | A₂ *ᵥ x₂.ofLp ≤ c₂} g₁ g₂
        B₁.toEuclideanLin.toContinuousLinearMap B₂.toEuclideanLin.toContinuousLinearMap b
        x₁Star x₂Star lamStar := by
  cases nonempty_fintype κ₁
  cases nonempty_fintype κ₂
  let p₁ : ((ι₁ ⊕ ι₂) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι₁ :=
    (EuclideanSpace.equiv ι₁ ℝ).symm.toLinearMap.comp (LinearMap.funLeft ℝ ℝ Sum.inl)
  let p₂ : ((ι₁ ⊕ ι₂) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι₂ :=
    (EuclideanSpace.equiv ι₂ ℝ).symm.toLinearMap.comp (LinearMap.funLeft ℝ ℝ Sum.inr)
  let F_obj : ((ι₁ ⊕ ι₂) → ℝ) → ℝ := fun z ↦ g₁ (p₁ z) + g₂ (p₂ z)
  have hF : ConvexOn ℝ Set.univ F_obj := (hg₁.comp_linearMap p₁).add (hg₂.comp_linearMap p₂)
  let A_eq : Matrix κ (ι₁ ⊕ ι₂) ℝ := Matrix.of fun i c ↦ Sum.elim (B₁ i) (B₂ i) c
  let A_ineq : Matrix (κ₁ ⊕ κ₂) (ι₁ ⊕ ι₂) ℝ := Matrix.of fun r c ↦
    match r, c with
    | Sum.inl r₁, Sum.inl j₁ => A₁ r₁ j₁
    | Sum.inr r₂, Sum.inr j₂ => A₂ r₂ j₂
    | _, _ => 0
  let zStar : (ι₁ ⊕ ι₂) → ℝ := Sum.elim x₁Star.ofLp x₂Star.ofLp
  have hz_eq : A_eq *ᵥ zStar = b.ofLp := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hOpt.1.2.2) i
    simpa [A_eq, zStar, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      using hi
  have hz_ineq : A_ineq *ᵥ zStar ≤ Sum.elim c₁ c₂ := by
    rintro (r₁ | r₂)
    · simpa [A_ineq, zStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hOpt.1.1 r₁
    · simpa [A_ineq, zStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hOpt.1.2.1 r₂
  obtain ⟨lam, hlam⟩ := exists_polyhedral_eq_lagrange_multiplier hF A_eq b.ofLp A_ineq
    (Sum.elim c₁ c₂) hz_eq hz_ineq fun z hzeq hzineq ↦ by
      refine hOpt.2 (p₁ z) (p₂ z) ⟨fun r₁ ↦ ?_, fun r₂ ↦ ?_, ?_⟩
      · simpa [p₁, A_ineq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          hzineq (Sum.inl r₁)
      · simpa [p₂, A_ineq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          hzineq (Sum.inr r₂)
      · ext i
        simpa [p₁, p₂, A_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          using congrFun hzeq i
  have hfStar : B₁.toEuclideanLin.toContinuousLinearMap x₁Star +
      B₂.toEuclideanLin.toContinuousLinearMap x₂Star = b := hOpt.1.2.2
  refine ⟨WithLp.toLp 2 lam, hOpt.1.1, hOpt.1.2.1, fun _ ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · rw [twoBlockLagrangian_apply, twoBlockLagrangian_apply, hfStar, sub_self, inner_zero_right,
      inner_zero_right]
  · rw [twoBlockLagrangian_apply, twoBlockLagrangian_apply, hfStar, sub_self, inner_zero_right,
      add_zero]
    let z : (ι₁ ⊕ ι₂) → ℝ := Sum.elim x₁.ofLp x₂.ofLp
    have hz_in : A_ineq *ᵥ z ≤ Sum.elim c₁ c₂ := by
      rintro (r₁ | r₂)
      · simpa [A_ineq, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hx₁ r₁
      · simpa [A_ineq, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hx₂ r₂
    have hbound := hlam z hz_in
    have hdot : dotProduct lam (A_eq *ᵥ z - b.ofLp) =
        ⟪WithLp.toLp 2 lam,
          B₁.toEuclideanLin.toContinuousLinearMap x₁ +
            B₂.toEuclideanLin.toContinuousLinearMap x₂ - b⟫_ℝ := by
      simp [A_eq, z, PiLp.inner_apply, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.toLpLin_apply, mul_comm]
    change g₁ x₁Star + g₂ x₂Star ≤ _ at hbound
    change _ ≤ (g₁ x₁ + g₂ x₂) + _ at hbound
    linarith [hbound, hdot]

end PolyhedralDuality

/-! ### 5. Concrete `Fin 2` Positive and Negative Benchmarks -/

section Benchmarks

/-- Concrete non-stationary `Fin 2` positive witness: on $\mathbb{R}^2$, for minimizing
$\frac{1}{2}\|x_1\|^2$ subject to $x_1 - x_2 = b$ with $b = (1, 2) \ne 0$ and $\delta = 1$,
starting from $(x_1(0), x_2(0), \lambda(0)) = (b, 0, 0)$ generates a non-stationary ADMM sequence
($x_1(1) \ne x_1^\ast$) whose saddle-point, objective, residual, and strong-convexity primal
hypotheses all hold and satisfy $x_1(k) \to 0$. -/
theorem exists_fin2_twoBlockADMM_witness :
    ∃ (b x₁Star x₂Star lamStar : EuclideanSpace ℝ (Fin 2))
      (x₁ x₂ lam : ℕ → EuclideanSpace ℝ (Fin 2)),
      b ≠ 0 ∧ x₁ 1 ≠ x₁Star ∧
      IsTwoBlockSaddlePoint Set.univ Set.univ
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b x₁Star x₂Star lamStar ∧
      IsTwoBlockADMMSeq Set.univ Set.univ
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b 1 x₁ x₂ lam ∧
      Tendsto x₁ atTop (𝓝 x₁Star) := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let x₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • b
  let x₂ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (((1 / 2 : ℝ) ^ k) - 1) • b
  let lam : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h0 : b.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [b] at h0
  have hx₁_ne : x₁ 1 ≠ 0 := by
    simpa [x₁] using smul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) hb_ne
  have hSP : IsTwoBlockSaddlePoint Set.univ Set.univ
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
      (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b 0 (-b) 0 :=
    ⟨trivial, trivial, fun _ ↦ by simp, fun u _ _ _ ↦ by
      simp only [twoBlockLagrangian_apply, norm_zero, inner_zero_left, add_zero]
      have hu : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
      linarith [show (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 by norm_num, hu]⟩
  have hSeq : IsTwoBlockADMMSeq Set.univ Set.univ
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
      (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b 1 x₁ x₂ lam := fun k ↦ by
    refine ⟨trivial, fun u _ ↦ ?_, trivial, fun v _ ↦ ?_, ?_⟩
    · simp only [twoBlockAugLagrangian_apply, lam, add_zero, inner_zero_left,
        ContinuousLinearMap.coe_id', id_eq, neg_apply]
      have hc : x₂ k + b = ((1 / 2 : ℝ) ^ k) • b := by
        simp only [x₂, sub_smul, one_smul, sub_add_cancel]
      have hx₁_k1 : x₁ (k + 1) = (1 / 2 : ℝ) • (x₂ k + b) := by
        rw [hc, smul_smul]; simp [x₁, pow_succ, mul_comm]
      have hsub : x₁ (k + 1) + -x₂ k - b = -x₁ (k + 1) := by
        rw [show x₁ (k + 1) + -x₂ k - b = x₁ (k + 1) - (x₂ k + b) by abel, hx₁_k1]
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      have hu_sub : u + -x₂ k - b = (u - x₁ (k + 1)) - x₁ (k + 1) := by
        rw [show u + -x₂ k - b = u - (x₂ k + b) by abel, sub_sub,
          ← two_smul ℝ (x₁ (k + 1)), hx₁_k1, smul_smul]; norm_num
      have hid : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖u + -x₂ k - b‖ ^ 2 -
          ((1 / 2 : ℝ) * ‖x₁ (k + 1)‖ ^ 2 + (1 / 2 : ℝ) * ‖x₁ (k + 1) + -x₂ k - b‖ ^ 2) =
          ‖u - x₁ (k + 1)‖ ^ 2 := by
        rw [hsub, norm_neg, hu_sub, norm_sub_sq_real,
          show ‖u‖ ^ 2 = ‖(u - x₁ (k + 1)) + x₁ (k + 1)‖ ^ 2 by rw [sub_add_cancel],
          norm_add_sq_real]
        ring
      linarith [sq_nonneg ‖u - x₁ (k + 1)‖, hid]
    · simp only [twoBlockAugLagrangian_apply, lam, inner_zero_left, add_zero,
        ContinuousLinearMap.coe_id', id_eq, neg_apply]
      have hres : x₁ (k + 1) + -x₂ (k + 1) - b = 0 := by
        simp only [x₁, x₂, sub_smul, one_smul]; abel
      rw [hres, norm_zero]
      have hnn : 0 ≤ (1 : ℝ) / 2 * ‖x₁ (k + 1) + -v - b‖ ^ 2 := by positivity
      linarith [show (1 : ℝ) / 2 * (0 : ℝ) ^ 2 = 0 by norm_num, hnn]
    · simp only [lam, ContinuousLinearMap.coe_id', id_eq, neg_apply, one_smul, zero_add]
      simp only [x₁, x₂, sub_smul, one_smul]; abel
  have hsc₁ : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (1 / 2 : ℝ) * ‖(1 - θ) • x + θ • y‖ ^ 2 ≤
        (1 - θ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + θ * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
          ((1 : ℝ) / 2) * θ * (1 - θ) * ‖x - y‖ ^ 2 := fun x _ y _ θ hθ0 hθ1 ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hθ1), Real.norm_of_nonneg hθ0,
      real_inner_smul_left, real_inner_smul_right]
    exact le_of_eq (by ring)
  exact ⟨b, 0, -b, 0, x₁, x₂, lam, hb_ne, hx₁_ne, hSP, hSeq,
    tendsto_twoBlockADMM_x₁_of_strongConvex convex_univ (convexOn_const 0 convex_univ)
      zero_lt_one zero_lt_one hsc₁ hSP hSeq⟩

/-- Concrete `Fin 2` negative witness: a feasible pair $(b, 0)$ on $\mathbb{R}^2$ with $b = (1, 2)$
that is not a primal minimizer and admits no saddle-point multiplier $\lambda \in \mathbb{R}^2$. -/
theorem exists_fin2_feasible_not_isTwoBlockSaddlePoint :
    ∃ b x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      (x₁, x₂) ∈ twoBlockFeasibleSet Set.univ Set.univ
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b ∧
      ¬ IsTwoBlockOptimal Set.univ Set.univ
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b x₁ x₂ ∧
      ∀ lam : EuclideanSpace ℝ (Fin 2),
        ¬ IsTwoBlockSaddlePoint Set.univ Set.univ
          (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
          (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b x₁ x₂ lam := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
    have h0 : b.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [b] at h0)
  have hnot_opt : ¬ IsTwoBlockOptimal Set.univ Set.univ
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun _ ↦ 0)
      (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) b b 0 := fun hOpt ↦ by
    have hle := hOpt.2 0 (-b) ⟨trivial, trivial, by simp⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hle
    linarith
  exact ⟨b, b, 0, ⟨trivial, trivial, by simp⟩, hnot_opt, fun _ hSP ↦ hnot_opt hSP.isTwoBlockOptimal⟩

/-- Concrete `Fin 2` negative sharpness witness for `isProper_coe_add_setIndicatorEReal`: when the
constraint set is empty, $x \mapsto g(x) + \mathcal{I}_\emptyset(x)$ is identically $+\infty$ and
hence not proper. -/
theorem not_isProper_coe_add_setIndicatorEReal_empty_fin2 (g : (Fin 2 → ℝ) → ℝ) :
    ¬ TauCeti.IsProper (fun x : Fin 2 → ℝ ↦ (g x : EReal) + setIndicatorEReal ∅ x) := by
  rw [TauCeti.isProper_iff]
  rintro ⟨_, x₀, hx₀⟩
  exact hx₀ (by simp)

end Benchmarks

end Papers.arxiv_2410_05509
