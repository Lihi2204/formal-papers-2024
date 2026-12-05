module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Seyyed Shaho Alaviani,
   Olugbenga Moses Anubi, "Distributed Model-Predictive Energy Management Strategy for Shipboard
   Power Systems Considering Battery Degradation", arXiv:2407.14917,
   https://arxiv.org/abs/2407.14917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2407_14917.CentralizedMPC

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Distributed Dual Ascent, Polyhedral Strong Duality, and Convergence

Formalization under standard Lean axioms of the quadratic shipboard model-predictive control
(MPC) Lagrange dual function, exact gradient evaluation and global Lipschitz smoothness,
polyhedral Karush–Kuhn–Tucker (KKT) strong duality and saddle-point recovery, sequential
distributed dual ascent convergence, and a concrete five-step shipboard microgrid witness.

## Main declarations

- **Quadratic MPC dual function and smoothness**: `quadMPCDualFun`, `quadMPCDualFun_def`,
  `quadMPCDualFun_apply`, `quadDualGrad`, `quadDualGrad_def`, `quadDualGrad_apply`,
  `quadDualLipschitz`, `quadDualLipschitz_def`, `quadDualLipschitz_apply`,
  `quadDualLipschitz_nonneg`, `quadDualLipschitz_pos`, `lipschitz_quadDualGrad`,
  `quadMPCDualFun_eq_mpcLagrangian`, `isSupergradient_quadMPCDualFun`,
  `hasGradientAt_quadMPCDualFun`, `quadMPCDualFun_sub_ge_inner_sub_sq`.
- **Polyhedral strong duality and KKT saddle point**: `exists_dualOpt_strongDuality`.
- **Sequential distributed dual ascent and convergence**: `dualAscentStep`, `dualAscentStep_def`,
  `dualAscentStep_apply`, `dualAscentSeq`, `dualAscentSeq_def`, `dualAscentSeq_zero`,
  `dualAscentSeq_succ`, `norm_dualAscentStep_sub_sq_le`, `dualAscentSeq_fejer_monotone`,
  `tendsto_dualAscentSeq_primal_and_residual`, `monotone_quadMPCDualFun_dualAscentSeq`.
- **Five-step shipboard microgrid witness**: `spsExamplePGMSet`, `spsExamplePCMSet`,
  `spsExamplePRated`, `spsExampleBeta`, `spsExampleGamma`, `one_mem_spsExamplePCMSet`,
  `exists_spsExample_strongDuality_and_convergence`.

## Source correspondence

In `main.tex` (`arXiv:2407.14917v1`, Section 4.1–4.3,
`\label{Sec: Control_Development}`, lines 170–218):
- Dual problem and gradient ascent Eqs. (10)–(11) (`\label{eqn:dual_ascent1}`, lines 170–176):
  `quadMPCDualFun`, `quadDualGrad`, `quadDualLipschitz`, `lipschitz_quadDualGrad`,
  `hasGradientAt_quadMPCDualFun`, `quadMPCDualFun_sub_ge_inner_sub_sq`.
- Polyhedral strong duality and KKT saddle-point recovery for Eqs. (8)–(11):
  `exists_dualOpt_strongDuality`.
- Sequential distributed dual ascent Eqs. (12a)–(12c) (`\label{Iteration_Updates}`, lines 178–184)
  coupled with the nodal PGM and PCM subproblems Eqs. (13)–(14) (`\label{PGM_Node}`,
  `\label{PCM_Node}`, lines 187–218): `dualAscentStep`, `dualAscentSeq`,
  `norm_dualAscentStep_sub_sq_le`, `dualAscentSeq_fejer_monotone`,
  `tendsto_dualAscentSeq_primal_and_residual`, `monotone_quadMPCDualFun_dualAscentSeq`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2407_14917

/-! ### Quadratic MPC dual function, exact dual gradient, and Lipschitz smoothness -/

section QuadDualDefs

/-- Quadratic Lagrange dual function $d(\boldsymbol{\lambda})$ obtained by specializing
`mpcDualFun` to the quadratic generator and battery stage costs `pgmQuadCost` and `pcmQuadCost`. -/
noncomputable def quadMPCDualFun {nG nB h : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h)))
    (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (pF : ℝ)
    (lam : EuclideanSpace ℝ (Fin h)) : ℝ :=
  mpcDualFun (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j)) xG xB pF lam

theorem quadMPCDualFun_def {nG nB h : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h)))
    (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (pF : ℝ)
    (lam : EuclideanSpace ℝ (Fin h)) :
    quadMPCDualFun β γ pRated xG xB pF lam =
      mpcDualFun (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j))
        xG xB pF lam := rfl

@[simp, grind =] theorem quadMPCDualFun_apply {nG nB h : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h)))
    (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (pF : ℝ)
    (lam : EuclideanSpace ℝ (Fin h)) :
    quadMPCDualFun β γ pRated xG xB pF lam =
      mpcDualFun (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j))
        xG xB pF lam := rfl

/-- Lipschitz smoothness modulus $L_d = \sum_{i=1}^{n_g} \beta_i^{-1} +
\sum_{j=1}^{n_b} \gamma_j^{-1}$ of the quadratic MPC dual gradient. -/
noncomputable def quadDualLipschitz {nG nB : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ) : ℝ :=
  (∑ i, (β i)⁻¹) + (∑ j, (γ j)⁻¹)

theorem quadDualLipschitz_def {nG nB : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ) :
    quadDualLipschitz β γ = (∑ i, (β i)⁻¹) + (∑ j, (γ j)⁻¹) := rfl

@[simp, grind =] theorem quadDualLipschitz_apply {nG nB : ℕ} (β : Fin nG → ℝ) (γ : Fin nB → ℝ) :
    quadDualLipschitz β γ = (∑ i, (β i)⁻¹) + (∑ j, (γ j)⁻¹) := rfl

/-- Nonnegativity of `quadDualLipschitz` for nonnegative penalty weights. -/
theorem quadDualLipschitz_nonneg {nG nB : ℕ} {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hγ : ∀ j, 0 ≤ γ j) : 0 ≤ quadDualLipschitz β γ :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hβ i))
    (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hγ j))

/-- Strict positivity of `quadDualLipschitz` whenever `0 < nG + nB` and all weights are
strictly positive. -/
theorem quadDualLipschitz_pos {nG nB : ℕ} (hDim : 0 < nG + nB)
    {β : Fin nG → ℝ} {γ : Fin nB → ℝ} (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j) :
    0 < quadDualLipschitz β γ := by
  rw [quadDualLipschitz_apply]
  by_cases hnG : 0 < nG
  · let i₀ : Fin nG := ⟨0, hnG⟩
    have hi₀ : (β i₀)⁻¹ ≤ ∑ i, (β i)⁻¹ :=
      Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (hβ i).le) (Finset.mem_univ i₀)
    have hB0 : 0 ≤ ∑ j, (γ j)⁻¹ := Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hγ j).le
    linarith [inv_pos.mpr (hβ i₀)]
  · have hnB : 0 < nB := by omega
    let j₀ : Fin nB := ⟨0, hnB⟩
    have hj₀ : (γ j₀)⁻¹ ≤ ∑ j, (γ j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hγ j).le) (Finset.mem_univ j₀)
    have hG0 : 0 ≤ ∑ i, (β i)⁻¹ := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hβ i).le
    linarith [inv_pos.mpr (hγ j₀)]

end QuadDualDefs

section QuadDualCalculus

variable {nG nB h : ℕ}
  (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (hxGne : ∀ i, (xG i).Nonempty)
  (hxGcl : ∀ i, IsClosed (xG i)) (hxGcvx : ∀ i, Convex ℝ (xG i))
  (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (hxBne : ∀ j, (xB j).Nonempty)
  (hxBcl : ∀ j, IsClosed (xB j)) (hxBcvx : ∀ j, Convex ℝ (xB j))
  (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
  (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)

/-- Exact gradient $\nabla d(\boldsymbol{\lambda}) =
\sum_i \mathbf{p}_{g_i}^*(\boldsymbol{\lambda}) +
\sum_j \mathbf{p}_{b_j}^*(\boldsymbol{\lambda}) - p_f \mathbf{1}$ of the quadratic MPC dual
function, given by the DC-bus power-balance residual at the unique nodal minimizers. -/
noncomputable def quadDualGrad (lam : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  (∑ i, pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam) +
    (∑ j, pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam) - pF • oneVec h

theorem quadDualGrad_def (lam : EuclideanSpace ℝ (Fin h)) :
    quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam =
      (∑ i, pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam) +
        (∑ j, pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam) -
        pF • oneVec h := rfl

@[simp, grind =] theorem quadDualGrad_apply (lam : EuclideanSpace ℝ (Fin h)) :
    quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam =
      (∑ i, pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam) +
        (∑ j, pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam) -
        pF • oneVec h := rfl

/-- Global Lipschitz continuity of `quadDualGrad` with constant `quadDualLipschitz β γ`. -/
theorem lipschitz_quadDualGrad {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin h)) :
    ‖quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam₁ -
        quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam₂‖ ≤
      quadDualLipschitz β γ * ‖lam₁ - lam₂‖ := by
  have hsplit :
      quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam₁ -
        quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam₂ =
      (∑ i, (pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam₁ -
          pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam₂)) +
        (∑ j, (pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam₁ -
          pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam₂)) := by
    simp only [quadDualGrad_apply, Finset.sum_sub_distrib]; abel
  rw [hsplit]
  have hG : ‖∑ i, (pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam₁ -
      pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam₂)‖ ≤
      (∑ i, (β i)⁻¹) * ‖lam₁ - lam₂‖ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ norm_pgmNodeMinimizer_sub_le (xG i)
      (hxGne i) (hxGcl i) (hxGcvx i) (hβ i) (pRated i) lam₁ lam₂).trans
      (Finset.sum_mul _ _ _).symm.le
  have hB : ‖∑ j, (pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam₁ -
      pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam₂)‖ ≤
      (∑ j, (γ j)⁻¹) * ‖lam₁ - lam₂‖ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ norm_pcmNodeMinimizer_sub_le (xB j)
      (hxBne j) (hxBcl j) (hxBcvx j) (hγ j) lam₁ lam₂).trans (Finset.sum_mul _ _ _).symm.le
  calc _ ≤ ‖∑ i, (pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam₁ -
            pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam₂)‖ +
          ‖∑ j, (pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam₁ -
            pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam₂)‖ :=
        norm_add_le _ _
    _ ≤ (∑ i, (β i)⁻¹) * ‖lam₁ - lam₂‖ + (∑ j, (γ j)⁻¹) * ‖lam₁ - lam₂‖ := add_le_add hG hB
    _ = quadDualLipschitz β γ * ‖lam₁ - lam₂‖ := by rw [quadDualLipschitz_apply]; ring

/-- Exact evaluation of `quadMPCDualFun` at `lam` via the nodal Hilbert-projection minimizers. -/
theorem quadMPCDualFun_eq_mpcLagrangian {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (lam : EuclideanSpace ℝ (Fin h)) :
    quadMPCDualFun β γ pRated xG xB pF lam =
      mpcLagrangian (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j)) pF
        (fun i ↦ pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam)
        (fun j ↦ pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam) lam :=
  mpcDualFun_eq_of_forall_isMinOn pF
    (fun i ↦ pgmNodeMinimizer_mem (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam)
    (fun j ↦ pcmNodeMinimizer_mem (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam)
    (fun i ↦ isMinOn_pgmNodeMinimizer (hxGne i) (hxGcl i) (hxGcvx i) (hβ i) (pRated i) lam)
    (fun j ↦ isMinOn_pcmNodeMinimizer (hxBne j) (hxBcl j) (hxBcvx j) (hγ j) lam)

private theorem bddBelow_quadMPCLagrangian {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))}
    {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))}
    {β : Fin nG → ℝ} {γ : Fin nB → ℝ} (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (μ : EuclideanSpace ℝ (Fin h)) :
    BddBelow ((fun z : (Fin nG → EuclideanSpace ℝ (Fin h)) ×
        (Fin nB → EuclideanSpace ℝ (Fin h)) ↦
      mpcLagrangian (fun i ↦ pgmQuadCost (β i) (pRated i)) (fun j ↦ pcmQuadCost (γ j))
        pF z.1 z.2 μ) '' {z | (∀ i, z.1 i ∈ xG i) ∧ (∀ j, z.2 j ∈ xB j)}) := by
  refine ⟨(∑ i, (inner ℝ μ (pRated i) - (1 / (2 * β i)) * ‖μ‖ ^ 2)) +
    (∑ j, -(1 / (2 * γ j)) * ‖μ‖ ^ 2) - pF * inner ℝ μ (oneVec h), ?_⟩
  rintro _ ⟨⟨pG, pB⟩, _, rfl⟩
  dsimp only
  rw [mpcLagrangian_eq_separable]
  have hG : (∑ i, (inner ℝ μ (pRated i) - (1 / (2 * β i)) * ‖μ‖ ^ 2)) ≤
      ∑ i, (pgmQuadCost (β i) (pRated i) (pG i) + inner ℝ μ (pG i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pgmQuadCost_add_inner_eq (hβ i).ne']
    linarith [mul_nonneg (div_nonneg (hβ i).le zero_le_two)
      (sq_nonneg ‖pG i - (pRated i - (β i)⁻¹ • μ)‖)]
  have hB : (∑ j, -(1 / (2 * γ j)) * ‖μ‖ ^ 2) ≤
      ∑ j, (pcmQuadCost (γ j) (pB j) + inner ℝ μ (pB j)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [pcmQuadCost_add_inner_eq (hγ j).ne']
    linarith [mul_nonneg (div_nonneg (hγ j).le zero_le_two) (sq_nonneg ‖pB j - (-(γ j)⁻¹ • μ)‖)]
  linarith

/-- Supergradient inequality for `quadMPCDualFun` at every `lam`:
`quadMPCDualFun ... μ ≤ quadMPCDualFun ... lam + inner ℝ (quadDualGrad ... lam) (μ - lam)`. -/
theorem isSupergradient_quadMPCDualFun {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (lam μ : EuclideanSpace ℝ (Fin h)) :
    quadMPCDualFun β γ pRated xG xB pF μ ≤
      quadMPCDualFun β γ pRated xG xB pF lam +
        inner ℝ (quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam)
          (μ - lam) :=
  isSupergradient_mpcDualFun_of_isMinOn pF
    (fun i ↦ pgmNodeMinimizer_mem (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam)
    (fun j ↦ pcmNodeMinimizer_mem (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam)
    (fun i ↦ isMinOn_pgmNodeMinimizer (hxGne i) (hxGcl i) (hxGcvx i) (hβ i) (pRated i) lam)
    (fun j ↦ isMinOn_pcmNodeMinimizer (hxBne j) (hxBcl j) (hxBcvx j) (hγ j) lam)
    (bddBelow_quadMPCLagrangian hβ hγ pRated pF) μ

/-- Fréchet differentiability and exact gradient `quadDualGrad` of `quadMPCDualFun` at every
multiplier `lam`. -/
theorem hasGradientAt_quadMPCDualFun {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (lam : EuclideanSpace ℝ (Fin h)) :
    HasGradientAt (quadMPCDualFun β γ pRated xG xB pF)
      (quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam) lam := by
  let d := quadMPCDualFun β γ pRated xG xB pF
  let g := quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF
  let L := quadDualLipschitz β γ
  have hbound : ∀ μ : EuclideanSpace ℝ (Fin h),
      ‖d μ - d lam - inner ℝ (g lam) (μ - lam)‖ ≤ L * ‖μ - lam‖ ^ 2 := by
    intro μ
    have h1 : d μ - d lam - inner ℝ (g lam) (μ - lam) ≤ 0 := by
      linarith [isSupergradient_quadMPCDualFun xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
        hβ hγ pRated pF lam μ]
    have h2 : d lam ≤ d μ + inner ℝ (g μ) (lam - μ) :=
      isSupergradient_quadMPCDualFun xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
        hβ hγ pRated pF μ lam
    have hlam_sub : lam - μ = -(μ - lam) := by abel
    rw [hlam_sub, inner_neg_right] at h2
    have hlip := lipschitz_quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
      hβ hγ pRated pF μ lam
    have habs : |inner ℝ (g μ - g lam) (μ - lam)| ≤ L * ‖μ - lam‖ ^ 2 := by
      calc |inner ℝ (g μ - g lam) (μ - lam)| ≤ ‖g μ - g lam‖ * ‖μ - lam‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (L * ‖μ - lam‖) * ‖μ - lam‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * ‖μ - lam‖ ^ 2 := by ring
    have hdiff : inner ℝ (g μ - g lam) (μ - lam) =
        inner ℝ (g μ) (μ - lam) - inner ℝ (g lam) (μ - lam) := inner_sub_left _ _ _
    have hlow : -L * ‖μ - lam‖ ^ 2 ≤ d μ - d lam - inner ℝ (g lam) (μ - lam) := by
      linarith [(abs_le.mp habs).1]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : Continuous (fun μ : EuclideanSpace ℝ (Fin h) ↦ L * ‖μ - lam‖) := by fun_prop
  have htend : Filter.Tendsto (fun μ : EuclideanSpace ℝ (Fin h) ↦ L * ‖μ - lam‖) (𝓝 lam) (𝓝 0) := by
    simpa using hcont.tendsto lam
  filter_upwards [htend.eventually (gt_mem_nhds hc)] with μ hμ
  calc ‖d μ - d lam - inner ℝ (g lam) (μ - lam)‖ ≤ L * ‖μ - lam‖ ^ 2 := hbound μ
    _ = (L * ‖μ - lam‖) * ‖μ - lam‖ := by ring
    _ ≤ c * ‖μ - lam‖ := mul_le_mul_of_nonneg_right hμ.le (norm_nonneg _)

/-- Quadratic smoothness lower bound (descent inequality) for the concave dual function
`quadMPCDualFun` with Lipschitz gradient modulus `quadDualLipschitz β γ`. -/
theorem quadMPCDualFun_sub_ge_inner_sub_sq {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (lam μ : EuclideanSpace ℝ (Fin h)) :
    quadMPCDualFun β γ pRated xG xB pF lam +
        inner ℝ (quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam)
          (μ - lam) -
        (quadDualLipschitz β γ / 2) * ‖μ - lam‖ ^ 2 ≤
      quadMPCDualFun β γ pRated xG xB pF μ := by
  let d := quadMPCDualFun β γ pRated xG xB pF
  let g := quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF
  let L := quadDualLipschitz β γ
  let v := μ - lam
  let ψ : ℝ → ℝ := fun t ↦
    d (lam + t • v) - d lam - t * inner ℝ (g lam) v + (L / 2) * t ^ 2 * ‖v‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (g (lam + t • v) - g lam) v + L * t * ‖v‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ lam + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add lam
    have hd : HasDerivAt (fun s : ℝ ↦ d (lam + s • v)) (inner ℝ (g (lam + t • v)) v) t := by
      have hf := hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_quadMPCDualFun xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
          hβ hγ pRated pF (lam + t • v))
      simpa only [InnerProductSpace.toDual_apply_apply, Function.comp_def, d, g] using
        hf.comp_hasDerivAt t hline
    have hlin : HasDerivAt (fun s : ℝ ↦ d lam + s * inner ℝ (g lam) v)
        (inner ℝ (g lam) v) t := by
      simpa using ((hasDerivAt_id t).mul_const (inner ℝ (g lam) v)).const_add (d lam)
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
      convert hp using 1; ring
    have hcomb := (hd.sub hlin).add hquad
    convert hcomb using 1
    · ext s; simp only [ψ, Pi.add_apply, Pi.sub_apply]; ring
    · dsimp only [ψ']; rw [inner_sub_left]
  have hnonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ ψ' t := by
    intro t ht
    have hlip := lipschitz_quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
      hβ hγ pRated pF (lam + t • v) lam
    have hsub : (lam + t • v) - lam = t • v := add_sub_cancel_left lam (t • v)
    rw [hsub, norm_smul, Real.norm_of_nonneg ht] at hlip
    have habs : |inner ℝ (g (lam + t • v) - g lam) v| ≤ L * t * ‖v‖ ^ 2 := by
      calc |inner ℝ (g (lam + t • v) - g lam) v| ≤ ‖g (lam + t • v) - g lam‖ * ‖v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (L * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * t * ‖v‖ ^ 2 := by ring
    dsimp only [ψ']
    linarith [(abs_le.mp habs).1]
  have hmono : MonotoneOn ψ (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hderiv t).deriv]; exact hnonneg t (interior_subset ht))
  have h01 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = d μ - d lam - inner ℝ (g lam) v + (L / 2) * ‖v‖ ^ 2 := by simp [ψ, v]
  rw [hψ0, hψ1] at h01
  linarith

end QuadDualCalculus

/-! ### Polyhedral strong duality and KKT saddle-point theorem -/

private noncomputable def dualOptAuxVec {nG nB h : ℕ}
    (pG : Fin nG → EuclideanSpace ℝ (Fin h)) (pB : Fin nB → EuclideanSpace ℝ (Fin h)) :
    WithLp 2 (PiLp 2 (fun _ : Fin nG ↦ EuclideanSpace ℝ (Fin h)) ×
      PiLp 2 (fun _ : Fin nB ↦ EuclideanSpace ℝ (Fin h))) :=
  WithLp.toLp 2 (WithLp.toLp 2 pG, WithLp.toLp 2 pB)

private theorem eq_hilbertProjection_of_inner_smul_add_nonneg {h : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin h))} (hXne : X.Nonempty) (hXcl : IsClosed X)
    (hXcvx : Convex ℝ X) {w : ℝ} (hw : 0 < w) (center lam pOpt : EuclideanSpace ℝ (Fin h))
    (hpMem : pOpt ∈ X)
    (hvi : ∀ p ∈ X, 0 ≤ inner ℝ (w • (pOpt - center) + lam) (p - pOpt)) :
    pOpt = GameTheory.hilbertProjection X hXne hXcl.isComplete hXcvx (center - w⁻¹ • lam) := by
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨hpMem, fun p hp ↦ ?_⟩
  have hscaled : (center - w⁻¹ • lam) - pOpt = -(w⁻¹ • (w • (pOpt - center) + lam)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]; module
  rw [hscaled, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact mul_nonneg (inv_nonneg.mpr hw.le) (hvi p hp)

/-- **Polyhedral Strong Duality & KKT Saddle-Point Theorem**: on nonempty convex polyhedral local
constraint sets with a nonempty coupled feasible set and strictly positive quadratic weights, there
exists an optimal dual multiplier `lamStar` recovering the unique centralized primal optimizer
`(pGOpt, pBOpt)` via the decoupled nodal minimizers, annihilating the dual gradient, maximizing
`quadMPCDualFun`, and achieving zero duality gap. -/
theorem exists_dualOpt_strongDuality {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} (hxGne : ∀ i, (xG i).Nonempty)
    (hxGpoly : ∀ i, TauCeti.IsConvexPolyhedron (xG i))
    {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))} (hxBne : ∀ j, (xB j).Nonempty)
    (hxBpoly : ∀ j, TauCeti.IsConvexPolyhedron (xB j))
    (pF : ℝ) (hFeas : (mpcFeasibleSet xG xB pF).Nonempty)
    {β : Fin nG → ℝ} {γ : Fin nB → ℝ} (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h))
    {pGOpt : Fin nG → EuclideanSpace ℝ (Fin h)} {pBOpt : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hzOptMem : (pGOpt, pBOpt) ∈ mpcFeasibleSet xG xB pF)
    (hzOptMin : IsMinOn (fun w ↦ quadMPCObjective β γ pRated w.1 w.2)
      (mpcFeasibleSet xG xB pF) (pGOpt, pBOpt)) :
    ∃ lamStar : EuclideanSpace ℝ (Fin h),
      (∀ i, pGOpt i = pgmNodeMinimizer (xG i) (hxGne i) (hxGpoly i).isClosed
        (hxGpoly i).convex (β i) (pRated i) lamStar) ∧
      (∀ j, pBOpt j = pcmNodeMinimizer (xB j) (hxBne j) (hxBpoly j).isClosed
        (hxBpoly j).convex (γ j) lamStar) ∧
      quadDualGrad xG hxGne (fun i ↦ (hxGpoly i).isClosed) (fun i ↦ (hxGpoly i).convex)
        xB hxBne (fun j ↦ (hxBpoly j).isClosed) (fun j ↦ (hxBpoly j).convex)
        β γ pRated pF lamStar = 0 ∧
      (∀ lam : EuclideanSpace ℝ (Fin h),
        quadMPCDualFun β γ pRated xG xB pF lam ≤
          quadMPCDualFun β γ pRated xG xB pF lamStar) ∧
      quadMPCDualFun β γ pRated xG xB pF lamStar = quadMPCObjective β γ pRated pGOpt pBOpt := by
  let _ := hFeas
  let EG := PiLp 2 (fun _ : Fin nG ↦ EuclideanSpace ℝ (Fin h))
  let EB := PiLp 2 (fun _ : Fin nB ↦ EuclideanSpace ℝ (Fin h))
  let E := WithLp 2 (EG × EB)
  let getG : E → Fin nG → EuclideanSpace ℝ (Fin h) := fun z i ↦ (z.ofLp.1).ofLp i
  let getB : E → Fin nB → EuclideanSpace ℝ (Fin h) := fun z j ↦ (z.ofLp.2).ofLp j
  have hinnerE : ∀ z w : E,
      inner ℝ z w = (∑ i, inner ℝ (getG z i) (getG w i)) +
        (∑ j, inner ℝ (getB z j) (getB w j)) := by
    intro z w
    change inner ℝ z.ofLp.1 w.ofLp.1 + inner ℝ z.ofLp.2 w.ofLp.2 = _
    rw [PiLp.inner_apply, PiLp.inner_apply]
  let projG : Fin nG → E →L[ℝ] EuclideanSpace ℝ (Fin h) := fun i ↦
    (PiLp.proj (p := 2) (fun _ : Fin nG ↦ EuclideanSpace ℝ (Fin h)) i).comp
      ((ContinuousLinearMap.fst ℝ EG EB).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ EG EB).toContinuousLinearMap)
  let projB : Fin nB → E →L[ℝ] EuclideanSpace ℝ (Fin h) := fun j ↦
    (PiLp.proj (p := 2) (fun _ : Fin nB ↦ EuclideanSpace ℝ (Fin h)) j).comp
      ((ContinuousLinearMap.snd ℝ EG EB).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ EG EB).toContinuousLinearMap)
  choose mG aG haG using fun i ↦ TauCeti.isConvexPolyhedron_iff.mp (hxGpoly i)
  choose mB aB haB using fun j ↦ TauCeti.isConvexPolyhedron_iff.mp (hxBpoly j)
  let X_E : Set E := {z | (∀ i, getG z i ∈ xG i) ∧ (∀ j, getB z j ∈ xB j)}
  have hXE_poly : TauCeti.IsConvexPolyhedron X_E := by
    let aff : (Σ i : Fin nG, Fin (mG i)) ⊕ (Σ j : Fin nB, Fin (mB j)) → (E →ᴬ[ℝ] ℝ)
      | Sum.inl ⟨i, r⟩ => (aG i r).comp (projG i).toContinuousAffineMap
      | Sum.inr ⟨j, r⟩ => (aB j r).comp (projB j).toContinuousAffineMap
    have hEq : X_E = {z : E | ∀ idx, aff idx z ≤ 0} := by
      ext z
      simp only [X_E, Set.mem_ofPred_eq, Sum.forall, Sigma.forall, aff,
        ContinuousAffineMap.comp_apply, haG, haB]
      rfl
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_setOf_forall aff
  let ek : Fin h → EuclideanSpace ℝ (Fin h) := fun k ↦ WithLp.toLp 2 (Pi.single k 1)
  let cPos : Fin h → E := fun k ↦ dualOptAuxVec (fun _ ↦ ek k) (fun _ ↦ ek k)
  have hcPos_inner : ∀ (k : Fin h) (z : E),
      inner ℝ (cPos k) z = ((∑ i, getG z i) + (∑ j, getB z j)).ofLp k := by
    intro k z
    rw [hinnerE]
    simp [cPos, dualOptAuxVec, getG, getB, ek, PiLp.inner_apply, Finset.sum_ite_eq']
  let c : Fin h ⊕ Fin h → E := Sum.elim cPos (fun k ↦ -cPos k)
  let d : Fin h ⊕ Fin h → ℝ := Sum.elim (fun _ ↦ pF) (fun _ ↦ -pF)
  let S_E : Set E := X_E ∩ {z | ∀ idx : Fin h ⊕ Fin h, inner ℝ (c idx) z ≤ d idx}
  have hSE_iff : ∀ z : E, z ∈ S_E ↔ (getG z, getB z) ∈ mpcFeasibleSet xG xB pF := by
    intro z
    simp only [S_E, X_E, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.forall, c, d, Sum.elim_inl,
      Sum.elim_inr, inner_neg_left, neg_le_neg_iff, hcPos_inner, mem_mpcFeasibleSet_iff,
      isSPSPowerBalanced_iff_sum_eq]
    refine ⟨fun ⟨⟨hG, hB⟩, hle, hge⟩ ↦ ⟨hG, hB, ?_⟩,
      fun ⟨hG, hB, hbal⟩ ↦ ⟨⟨hG, hB⟩, fun k ↦ by simp [hbal], fun k ↦ by simp [hbal]⟩⟩
    ext k; simpa using le_antisymm (hle k) (hge k)
  let zOptE : E := dualOptAuxVec pGOpt pBOpt
  have hzOptE : zOptE ∈ S_E := (hSE_iff zOptE).mpr hzOptMem
  let F : E → ℝ := fun z ↦ quadMPCObjective β γ pRated (getG z) (getB z)
  have hminE : IsLocalMinOn F S_E zOptE := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    have hzG : getG zOptE = pGOpt := rfl
    have hzB : getB zOptE = pBOpt := rfl
    change quadMPCObjective β γ pRated (getG zOptE) (getB zOptE) ≤
      quadMPCObjective β γ pRated (getG z) (getB z)
    rw [hzG, hzB]
    have hmin := hzOptMin ((hSE_iff z).mp hz)
    dsimp only at hmin
    exact hmin
  let gE : E := dualOptAuxVec (fun i ↦ β i • (pGOpt i - pRated i)) (fun j ↦ γ j • pBOpt j)
  have hgradE : HasGradientAt F gE zOptE := by
    let C : ℝ := (∑ i, β i / 2) + (∑ j, γ j / 2)
    have hrem : ∀ z : E, F z - F zOptE - inner ℝ gE (z - zOptE) =
        (∑ i, (β i / 2) * ‖getG z i - pGOpt i‖ ^ 2) +
          (∑ j, (γ j / 2) * ‖getB z j - pBOpt j‖ ^ 2) := by
      intro z
      have hsubG : ∀ i, getG (z - zOptE) i = getG z i - pGOpt i := fun _ ↦ rfl
      have hsubB : ∀ j, getB (z - zOptE) j = getB z j - pBOpt j := fun _ ↦ rfl
      rw [hinnerE]
      simp only [F, gE, dualOptAuxVec, getG, getB, quadMPCObjective_apply, hsubG, hsubB,
        real_inner_smul_left]
      have hG : ∀ i, (β i / 2) * ‖(z.ofLp.1).ofLp i - pRated i‖ ^ 2 -
          (β i / 2) * ‖pGOpt i - pRated i‖ ^ 2 -
          β i * inner ℝ (pGOpt i - pRated i) ((z.ofLp.1).ofLp i - pGOpt i) =
          (β i / 2) * ‖(z.ofLp.1).ofLp i - pGOpt i‖ ^ 2 := by
        intro i
        have hs : (z.ofLp.1).ofLp i - pRated i =
            (pGOpt i - pRated i) + ((z.ofLp.1).ofLp i - pGOpt i) := by abel
        rw [hs, norm_add_sq_real]; ring
      have hB : ∀ j, (γ j / 2) * ‖(z.ofLp.2).ofLp j‖ ^ 2 - (γ j / 2) * ‖pBOpt j‖ ^ 2 -
          γ j * inner ℝ (pBOpt j) ((z.ofLp.2).ofLp j - pBOpt j) =
          (γ j / 2) * ‖(z.ofLp.2).ofLp j - pBOpt j‖ ^ 2 := by
        intro j
        calc (γ j / 2) * ‖(z.ofLp.2).ofLp j‖ ^ 2 - (γ j / 2) * ‖pBOpt j‖ ^ 2 -
              γ j * inner ℝ (pBOpt j) ((z.ofLp.2).ofLp j - pBOpt j)
            = (γ j / 2) * ‖pBOpt j + ((z.ofLp.2).ofLp j - pBOpt j)‖ ^ 2 -
                (γ j / 2) * ‖pBOpt j‖ ^ 2 -
                γ j * inner ℝ (pBOpt j) ((z.ofLp.2).ofLp j - pBOpt j) := by
              congr 3; abel_nf
          _ = (γ j / 2) * ‖(z.ofLp.2).ofLp j - pBOpt j‖ ^ 2 := by rw [norm_add_sq_real]; ring
      have h1 : (∑ i, (β i / 2) * ‖(z.ofLp.1).ofLp i - pRated i‖ ^ 2) -
          (∑ i, (β i / 2) * ‖pGOpt i - pRated i‖ ^ 2) -
          (∑ i, β i * inner ℝ (pGOpt i - pRated i) ((z.ofLp.1).ofLp i - pGOpt i)) =
          ∑ i, (β i / 2) * ‖(z.ofLp.1).ofLp i - pGOpt i‖ ^ 2 := by
        simp only [← Finset.sum_sub_distrib, hG]
      have h2 : (∑ j, (γ j / 2) * ‖(z.ofLp.2).ofLp j‖ ^ 2) -
          (∑ j, (γ j / 2) * ‖pBOpt j‖ ^ 2) -
          (∑ j, γ j * inner ℝ (pBOpt j) ((z.ofLp.2).ofLp j - pBOpt j)) =
          ∑ j, (γ j / 2) * ‖(z.ofLp.2).ofLp j - pBOpt j‖ ^ 2 := by
        simp only [← Finset.sum_sub_distrib, hB]
      have hGOpt : ∀ i, (zOptE.ofLp.1).ofLp i = pGOpt i := fun _ ↦ rfl
      have hBOpt : ∀ j, (zOptE.ofLp.2).ofLp j = pBOpt j := fun _ ↦ rfl
      simp only [hGOpt, hBOpt]
      linarith
    have hnorm_le : ∀ z : E, ‖F z - F zOptE - inner ℝ gE (z - zOptE)‖ ≤ C * ‖z - zOptE‖ ^ 2 := by
      intro z
      rw [hrem z, Real.norm_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hβ i).le zero_le_two) (sq_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (hγ j).le zero_le_two) (sq_nonneg _)))]
      have hsq : ‖z - zOptE‖ ^ 2 =
          ‖z.ofLp.1 - zOptE.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - zOptE.ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (z - zOptE)
      have hG_le : ∀ i, ‖getG z i - pGOpt i‖ ≤ ‖z - zOptE‖ := fun i ↦
        (PiLp.norm_apply_le (z.ofLp.1 - zOptE.ofLp.1) i).trans (by
          nlinarith [norm_nonneg (z - zOptE), norm_nonneg (z.ofLp.1 - zOptE.ofLp.1),
            sq_nonneg ‖z.ofLp.2 - zOptE.ofLp.2‖])
      have hB_le : ∀ j, ‖getB z j - pBOpt j‖ ≤ ‖z - zOptE‖ := fun j ↦
        (PiLp.norm_apply_le (z.ofLp.2 - zOptE.ofLp.2) j).trans (by
          nlinarith [norm_nonneg (z - zOptE), norm_nonneg (z.ofLp.2 - zOptE.ofLp.2),
            sq_nonneg ‖z.ofLp.1 - zOptE.ofLp.1‖])
      calc _ ≤ (∑ i, (β i / 2) * ‖z - zOptE‖ ^ 2) + (∑ j, (γ j / 2) * ‖z - zOptE‖ ^ 2) :=
            add_le_add
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hG_le i) 2) (div_nonneg (hβ i).le zero_le_two))
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hB_le j) 2) (div_nonneg (hγ j).le zero_le_two))
        _ = C * ‖z - zOptE‖ ^ 2 := by simp only [C, ← Finset.sum_mul]; ring
    rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont : Continuous (fun z : E ↦ C * ‖z - zOptE‖) := by fun_prop
    have htend : Filter.Tendsto (fun z : E ↦ C * ‖z - zOptE‖) (𝓝 zOptE) (𝓝 0) := by
      simpa using hcont.tendsto zOptE
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with z hz
    calc ‖F z - F zOptE - inner ℝ gE (z - zOptE)‖ ≤ C * ‖z - zOptE‖ ^ 2 := hnorm_le z
      _ = (C * ‖z - zOptE‖) * ‖z - zOptE‖ := by ring
      _ ≤ ε * ‖z - zOptE‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
  obtain ⟨μ, _, _, hvi, _⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron hXE_poly c d
      hzOptE hminE hgradE
  let lamStar : EuclideanSpace ℝ (Fin h) :=
    WithLp.toLp 2 (fun k ↦ μ (Sum.inl k) - μ (Sum.inr k))
  have hsum_pos : ∀ w : Fin h → ℝ,
      (∑ r : Fin h, w r • cPos r) =
        dualOptAuxVec (fun _ ↦ WithLp.toLp 2 w) (fun _ ↦ WithLp.toLp 2 w) := by
    intro w
    have hlin : ∀ s : Finset (Fin h),
        (∑ r ∈ s, w r • cPos r) =
          dualOptAuxVec (fun _ ↦ ∑ r ∈ s, w r • ek r) (fun _ ↦ ∑ r ∈ s, w r • ek r) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; rfl
      | insert r s hr ih =>
        rw [Finset.sum_insert hr, ih, Finset.sum_insert hr]; rfl
    rw [hlin]
    congr 1 <;> ext _ k <;>
      simp [ek, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  have hsum_c : (∑ idx : Fin h ⊕ Fin h, μ idx • c idx) =
      dualOptAuxVec (fun _ ↦ lamStar) (fun _ ↦ lamStar) := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, hsum_pos]
    rfl
  have hvi' : ∀ y ∈ X_E,
      0 ≤ (∑ i, inner ℝ (β i • (pGOpt i - pRated i) + lamStar) (getG y i - pGOpt i)) +
        (∑ j, inner ℝ (γ j • pBOpt j + lamStar) (getB y j - pBOpt j)) := by
    intro y hy
    have h0 := hvi y hy
    rwa [hsum_c, hinnerE] at h0
  have hpG_eq : ∀ i, pGOpt i = pgmNodeMinimizer (xG i) (hxGne i) (hxGpoly i).isClosed
      (hxGpoly i).convex (β i) (pRated i) lamStar := by
    intro i₀
    refine eq_hilbertProjection_of_inner_smul_add_nonneg (hxGne i₀) (hxGpoly i₀).isClosed
      (hxGpoly i₀).convex (hβ i₀) (pRated i₀) lamStar (pGOpt i₀)
      ((mem_mpcFeasibleSet_iff.mp hzOptMem).1 i₀) fun p hp ↦ ?_
    classical
    let y : E := dualOptAuxVec (Function.update pGOpt i₀ p) pBOpt
    have hy : y ∈ X_E := ⟨fun i ↦ by
      dsimp only [y, dualOptAuxVec, getG]
      by_cases hi : i = i₀
      · subst hi; simpa using hp
      · simpa [hi] using (mem_mpcFeasibleSet_iff.mp hzOptMem).1 i,
      fun j ↦ (mem_mpcFeasibleSet_iff.mp hzOptMem).2.1 j⟩
    have h0 := hvi' y hy
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun i hi ↦ by
        simp [y, dualOptAuxVec, getG, (Finset.mem_erase.mp hi).1],
      Finset.sum_eq_zero fun j _ ↦ by simp [y, dualOptAuxVec, getB]] at h0
    simpa [y, dualOptAuxVec, getG] using h0
  have hpB_eq : ∀ j, pBOpt j = pcmNodeMinimizer (xB j) (hxBne j) (hxBpoly j).isClosed
      (hxBpoly j).convex (γ j) lamStar := by
    intro j₀
    have hproj := eq_hilbertProjection_of_inner_smul_add_nonneg (hxBne j₀) (hxBpoly j₀).isClosed
      (hxBpoly j₀).convex (hγ j₀) 0 lamStar (pBOpt j₀)
      ((mem_mpcFeasibleSet_iff.mp hzOptMem).2.1 j₀) fun p hp ↦ ?_
    · simpa [pcmNodeMinimizer_def] using hproj
    · classical
      let y : E := dualOptAuxVec pGOpt (Function.update pBOpt j₀ p)
      have hy : y ∈ X_E := ⟨fun i ↦ (mem_mpcFeasibleSet_iff.mp hzOptMem).1 i, fun j ↦ by
        dsimp only [y, dualOptAuxVec, getB]
        by_cases hj : j = j₀
        · subst hj; simpa using hp
        · simpa [hj] using (mem_mpcFeasibleSet_iff.mp hzOptMem).2.1 j⟩
      have h0 := hvi' y hy
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [y, dualOptAuxVec, getG],
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        Finset.sum_eq_zero fun j hj ↦ by
          simp [y, dualOptAuxVec, getB, (Finset.mem_erase.mp hj).1]] at h0
      simpa [y, dualOptAuxVec, getB] using h0
  have hgrad0 : quadDualGrad xG hxGne (fun i ↦ (hxGpoly i).isClosed)
      (fun i ↦ (hxGpoly i).convex) xB hxBne (fun j ↦ (hxBpoly j).isClosed)
      (fun j ↦ (hxBpoly j).convex) β γ pRated pF lamStar = 0 := by
    rw [quadDualGrad_apply]
    simp only [← hpG_eq, ← hpB_eq]
    exact isSPSPowerBalanced_iff.mp (mem_mpcFeasibleSet_iff.mp hzOptMem).2.2
  refine ⟨lamStar, hpG_eq, hpB_eq, hgrad0, fun lam ↦ ?_, ?_⟩
  · have hsup := isSupergradient_quadMPCDualFun xG hxGne (fun i ↦ (hxGpoly i).isClosed)
      (fun i ↦ (hxGpoly i).convex) xB hxBne (fun j ↦ (hxBpoly j).isClosed)
      (fun j ↦ (hxBpoly j).convex) hβ hγ pRated pF lamStar lam
    rwa [hgrad0, inner_zero_left, add_zero] at hsup
  · rw [quadMPCDualFun_eq_mpcLagrangian xG hxGne (fun i ↦ (hxGpoly i).isClosed)
      (fun i ↦ (hxGpoly i).convex) xB hxBne (fun j ↦ (hxBpoly j).isClosed)
      (fun j ↦ (hxBpoly j).convex) hβ hγ pRated pF lamStar]
    have hGfun : (fun i ↦ pgmNodeMinimizer (xG i) (hxGne i) (hxGpoly i).isClosed
        (hxGpoly i).convex (β i) (pRated i) lamStar) = pGOpt := funext fun i ↦ (hpG_eq i).symm
    have hBfun : (fun j ↦ pcmNodeMinimizer (xB j) (hxBne j) (hxBpoly j).isClosed
        (hxBpoly j).convex (γ j) lamStar) = pBOpt := funext fun j ↦ (hpB_eq j).symm
    rw [hGfun, hBfun]
    exact mpcLagrangian_eq_mpcObjective_of_mem_mpcFeasibleSet _ _ hzOptMem lamStar

/-! ### Sequential distributed dual ascent and global convergence -/

section DualAscent

variable {nG nB h : ℕ}
  (xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))) (hxGne : ∀ i, (xG i).Nonempty)
  (hxGcl : ∀ i, IsClosed (xG i)) (hxGcvx : ∀ i, Convex ℝ (xG i))
  (xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))) (hxBne : ∀ j, (xB j).Nonempty)
  (hxBcl : ∀ j, IsClosed (xB j)) (hxBcvx : ∀ j, Convex ℝ (xB j))
  (β : Fin nG → ℝ) (γ : Fin nB → ℝ)
  (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF α : ℝ)

/-- One step of the sequential distributed dual ascent update
$\boldsymbol{\lambda}_{t+1} = \boldsymbol{\lambda}_t + \alpha \nabla d(\boldsymbol{\lambda}_t)$
using the decoupled PGM and PCM nodal subproblem minimizers. -/
noncomputable def dualAscentStep (lam : EuclideanSpace ℝ (Fin h)) : EuclideanSpace ℝ (Fin h) :=
  lam + α • quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam

theorem dualAscentStep_def (lam : EuclideanSpace ℝ (Fin h)) :
    dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam =
      lam + α • quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam := rfl

@[simp, grind =] theorem dualAscentStep_apply (lam : EuclideanSpace ℝ (Fin h)) :
    dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam =
      lam + α • quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam := rfl

/-- Sequence of dual multiplier iterates $(\boldsymbol{\lambda}_t)_{t \ge 0}$ generated by
sequential distributed dual ascent starting from `lam₀` with step size `α`. -/
noncomputable def dualAscentSeq (lam₀ : EuclideanSpace ℝ (Fin h)) (t : ℕ) :
    EuclideanSpace ℝ (Fin h) :=
  Nat.rec lam₀
    (fun _ lam ↦ dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam) t

theorem dualAscentSeq_def (lam₀ : EuclideanSpace ℝ (Fin h)) (t : ℕ) :
    dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t =
      Nat.rec lam₀
        (fun _ lam ↦ dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam)
        t := rfl

@[simp, grind =] theorem dualAscentSeq_zero (lam₀ : EuclideanSpace ℝ (Fin h)) :
    dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ 0 = lam₀ := rfl

@[simp, grind =] theorem dualAscentSeq_succ (lam₀ : EuclideanSpace ℝ (Fin h)) (t : ℕ) :
    dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ (t + 1) =
      dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α
        (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t) := rfl

/-- Fundamental one-step Fejér-type energy inequality for sequential distributed dual ascent at
any dual saddle point `lamStar` satisfying `quadDualGrad ... lamStar = 0`. -/
theorem norm_dualAscentStep_sub_sq_le {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    {lamStar : EuclideanSpace ℝ (Fin h)}
    (hstar : quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lamStar = 0)
    {α : ℝ} (hα : 0 ≤ α) (lam : EuclideanSpace ℝ (Fin h)) :
    ‖dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam - lamStar‖ ^ 2 +
        α * (2 - α * quadDualLipschitz β γ) *
          ((∑ i, β i * ‖pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i)
              lam - pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i)
              lamStar‖ ^ 2) +
            (∑ j, γ j * ‖pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam -
              pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lamStar‖ ^ 2)) ≤
      ‖lam - lamStar‖ ^ 2 := by
  let g := quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF
  let dG := fun i ↦ pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lam -
    pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lamStar
  let dB := fun j ↦ pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lam -
    pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lamStar
  let Q := (∑ i, β i * ‖dG i‖ ^ 2) + (∑ j, γ j * ‖dB j‖ ^ 2)
  have hg_eq : g lam = (∑ i, dG i) + (∑ j, dB j) := by
    have hdiff : g lam = g lam - g lamStar := by dsimp only [g]; rw [hstar, sub_zero]
    rw [hdiff]
    simp only [g, dG, dB, quadDualGrad_apply, Finset.sum_sub_distrib]; abel
  have hinner : inner ℝ (g lam) (lam - lamStar) ≤ -Q := by
    have hG : ∑ i, β i * ‖dG i‖ ^ 2 ≤ ∑ i, inner ℝ (dG i) (lamStar - lam) :=
      Finset.sum_le_sum fun i _ ↦ pgmNodeMinimizer_cocoercive (xG i) (hxGne i) (hxGcl i)
        (hxGcvx i) (hβ i) (pRated i) lam lamStar
    have hB : ∑ j, γ j * ‖dB j‖ ^ 2 ≤ ∑ j, inner ℝ (dB j) (lamStar - lam) :=
      Finset.sum_le_sum fun j _ ↦ pcmNodeMinimizer_cocoercive (xB j) (hxBne j) (hxBcl j)
        (hxBcvx j) (hγ j) lam lamStar
    have hsum : Q ≤ inner ℝ (g lam) (lamStar - lam) := by
      rw [hg_eq, inner_add_left, sum_inner, sum_inner]
      exact add_le_add hG hB
    have hneg : lamStar - lam = -(lam - lamStar) := by abel
    rw [hneg, inner_neg_right] at hsum
    linarith
  have hnorm_sq : ‖g lam‖ ^ 2 ≤ quadDualLipschitz β γ * Q := by
    let u : Fin nG ⊕ Fin nB → ℝ :=
      Sum.elim (fun i ↦ (Real.sqrt (β i))⁻¹) (fun j ↦ (Real.sqrt (γ j))⁻¹)
    let v : Fin nG ⊕ Fin nB → ℝ :=
      Sum.elim (fun i ↦ Real.sqrt (β i) * ‖dG i‖) (fun j ↦ Real.sqrt (γ j) * ‖dB j‖)
    have hnorm_le : ‖g lam‖ ≤ ∑ k : Fin nG ⊕ Fin nB, u k * v k := by
      rw [Fintype.sum_sum_type]
      have htermG : ∀ i, u (Sum.inl i) * v (Sum.inl i) = ‖dG i‖ := by
        intro i; dsimp only [u, v, Sum.elim_inl]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hβ i)), one_mul]
      have htermB : ∀ j, u (Sum.inr j) * v (Sum.inr j) = ‖dB j‖ := by
        intro j; dsimp only [u, v, Sum.elim_inr]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hγ j)), one_mul]
      simp only [htermG, htermB, hg_eq]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin nG ⊕ Fin nB)) u v
    have hu_sq : ∑ k : Fin nG ⊕ Fin nB, u k ^ 2 = quadDualLipschitz β γ := by
      rw [Fintype.sum_sum_type, quadDualLipschitz_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [u, Sum.elim_inl]; rw [inv_pow, Real.sq_sqrt (hβ i).le]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [u, Sum.elim_inr]; rw [inv_pow, Real.sq_sqrt (hγ j).le]
    have hv_sq : ∑ k : Fin nG ⊕ Fin nB, v k ^ 2 = Q := by
      rw [Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [v, Sum.elim_inl]; rw [mul_pow, Real.sq_sqrt (hβ i).le]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [v, Sum.elim_inr]; rw [mul_pow, Real.sq_sqrt (hγ j).le]
    rw [hu_sq, hv_sq] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hexp : ‖dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam -
      lamStar‖ ^ 2 = ‖lam - lamStar‖ ^ 2 + 2 * α * inner ℝ (g lam) (lam - lamStar) +
        α ^ 2 * ‖g lam‖ ^ 2 := by
    have hsplit : dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam -
        lamStar = (lam - lamStar) + α • g lam := by
      rw [dualAscentStep_apply]; abel
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, real_inner_comm (lam - lamStar) (g lam),
      norm_smul, Real.norm_of_nonneg hα, mul_pow]
    ring
  change ‖dualAscentStep xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam -
    lamStar‖ ^ 2 + α * (2 - α * quadDualLipschitz β γ) * Q ≤ ‖lam - lamStar‖ ^ 2
  rw [hexp]
  nlinarith [sq_nonneg α]

/-- Fejér monotonicity of `dualAscentSeq` around any dual saddle point `lamStar` when
`0 < α` and `α * quadDualLipschitz β γ ≤ 2`. -/
theorem dualAscentSeq_fejer_monotone {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    {lamStar : EuclideanSpace ℝ (Fin h)}
    (hstar : quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lamStar = 0)
    (lam₀ : EuclideanSpace ℝ (Fin h)) {α : ℝ} (hα0 : 0 < α)
    (hα : α * quadDualLipschitz β γ ≤ 2) (t : ℕ) :
    ‖dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t - lamStar‖ ≤
      ‖lam₀ - lamStar‖ := by
  have hsq : ‖dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t -
      lamStar‖ ^ 2 ≤ ‖lam₀ - lamStar‖ ^ 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [dualAscentSeq_succ]
      have hstep := norm_dualAscentStep_sub_sq_le xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
        hβ hγ pRated pF hstar hα0.le
        (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t)
      have hQ0 : 0 ≤
          (∑ i, β i * ‖pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i)
            (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t) -
            pgmNodeMinimizer (xG i) (hxGne i) (hxGcl i) (hxGcvx i) (β i) (pRated i) lamStar‖ ^ 2) +
          (∑ j, γ j * ‖pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j)
            (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t) -
            pcmNodeMinimizer (xB j) (hxBne j) (hxBcl j) (hxBcvx j) (γ j) lamStar‖ ^ 2) :=
        add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ i).le (sq_nonneg _))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ j).le (sq_nonneg _))
      have hrem0 : 0 ≤ α * (2 - α * quadDualLipschitz β γ) * _ :=
        mul_nonneg (mul_nonneg hα0.le (by linarith)) hQ0
      linarith
  nlinarith [norm_nonneg
    (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t - lamStar),
    norm_nonneg (lam₀ - lamStar)]

/-- Monotone dual ascent: for step size `0 < α` with `α * quadDualLipschitz β γ ≤ 1`, the
quadratic dual objective `quadMPCDualFun` is nondecreasing along `dualAscentSeq`. -/
theorem monotone_quadMPCDualFun_dualAscentSeq {β : Fin nG → ℝ} {γ : Fin nB → ℝ}
    (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h)) (pF : ℝ)
    (lam₀ : EuclideanSpace ℝ (Fin h)) {α : ℝ} (hα0 : 0 < α)
    (hα : α * quadDualLipschitz β γ ≤ 1) (t : ℕ) :
    quadMPCDualFun β γ pRated xG xB pF
        (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t) ≤
      quadMPCDualFun β γ pRated xG xB pF
        (dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀
          (t + 1)) := by
  let lam := dualAscentSeq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF α lam₀ t
  let g := quadDualGrad xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx β γ pRated pF lam
  have hdesc := quadMPCDualFun_sub_ge_inner_sub_sq xG hxGne hxGcl hxGcvx xB hxBne hxBcl hxBcvx
    hβ hγ pRated pF lam (lam + α • g)
  have hsub : (lam + α • g) - lam = α • g := add_sub_cancel_left lam (α • g)
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg hα0.le, mul_pow] at hdesc
  have hgain : 0 ≤ α * ‖g‖ ^ 2 - (quadDualLipschitz β γ / 2) * (α ^ 2 * ‖g‖ ^ 2) := by
    have hfac : α * ‖g‖ ^ 2 - (quadDualLipschitz β γ / 2) * (α ^ 2 * ‖g‖ ^ 2) =
        (α / 2) * (2 - α * quadDualLipschitz β γ) * ‖g‖ ^ 2 := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (div_nonneg hα0.le zero_le_two) (by linarith)) (sq_nonneg _)
  change quadMPCDualFun β γ pRated xG xB pF lam ≤
    quadMPCDualFun β γ pRated xG xB pF (lam + α • g)
  linarith

end DualAscent

private theorem tendsto_sum_zero_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Global Primal & Residual Convergence of Sequential Distributed Dual Ascent**: on nonempty
convex polyhedral constraint sets with a nonempty coupled feasible set, positive quadratic weights,
and step size `0 < α` satisfying `α * quadDualLipschitz β γ < 2`, the nodal iterates generated by
`dualAscentSeq` converge globally to the unique centralized MPC primal optimizer `(pGOpt, pBOpt)`
and the DC-bus power-balance residual converges to `0`. -/
theorem tendsto_dualAscentSeq_primal_and_residual {nG nB h : ℕ}
    {xG : Fin nG → Set (EuclideanSpace ℝ (Fin h))} (hxGne : ∀ i, (xG i).Nonempty)
    (hxGpoly : ∀ i, TauCeti.IsConvexPolyhedron (xG i))
    {xB : Fin nB → Set (EuclideanSpace ℝ (Fin h))} (hxBne : ∀ j, (xB j).Nonempty)
    (hxBpoly : ∀ j, TauCeti.IsConvexPolyhedron (xB j))
    (pF : ℝ) (hFeas : (mpcFeasibleSet xG xB pF).Nonempty)
    {β : Fin nG → ℝ} {γ : Fin nB → ℝ} (hβ : ∀ i, 0 < β i) (hγ : ∀ j, 0 < γ j)
    (pRated : Fin nG → EuclideanSpace ℝ (Fin h))
    {pGOpt : Fin nG → EuclideanSpace ℝ (Fin h)} {pBOpt : Fin nB → EuclideanSpace ℝ (Fin h)}
    (hzOptMem : (pGOpt, pBOpt) ∈ mpcFeasibleSet xG xB pF)
    (hzOptMin : IsMinOn (fun w ↦ quadMPCObjective β γ pRated w.1 w.2)
      (mpcFeasibleSet xG xB pF) (pGOpt, pBOpt))
    (lam₀ : EuclideanSpace ℝ (Fin h)) {α : ℝ} (hα0 : 0 < α)
    (hα : α * quadDualLipschitz β γ < 2) :
    (∀ i, Filter.Tendsto (fun t ↦ pgmNodeMinimizer (xG i) (hxGne i) (hxGpoly i).isClosed
        (hxGpoly i).convex (β i) (pRated i)
        (dualAscentSeq xG hxGne (fun i' ↦ (hxGpoly i').isClosed) (fun i' ↦ (hxGpoly i').convex)
          xB hxBne (fun j' ↦ (hxBpoly j').isClosed) (fun j' ↦ (hxBpoly j').convex)
          β γ pRated pF α lam₀ t))
      Filter.atTop (𝓝 (pGOpt i))) ∧
    (∀ j, Filter.Tendsto (fun t ↦ pcmNodeMinimizer (xB j) (hxBne j) (hxBpoly j).isClosed
        (hxBpoly j).convex (γ j)
        (dualAscentSeq xG hxGne (fun i' ↦ (hxGpoly i').isClosed) (fun i' ↦ (hxGpoly i').convex)
          xB hxBne (fun j' ↦ (hxBpoly j').isClosed) (fun j' ↦ (hxBpoly j').convex)
          β γ pRated pF α lam₀ t))
      Filter.atTop (𝓝 (pBOpt j))) ∧
    Filter.Tendsto (fun t ↦ quadDualGrad xG hxGne (fun i' ↦ (hxGpoly i').isClosed)
        (fun i' ↦ (hxGpoly i').convex) xB hxBne (fun j' ↦ (hxBpoly j').isClosed)
        (fun j' ↦ (hxBpoly j').convex) β γ pRated pF
        (dualAscentSeq xG hxGne (fun i' ↦ (hxGpoly i').isClosed) (fun i' ↦ (hxGpoly i').convex)
          xB hxBne (fun j' ↦ (hxBpoly j').isClosed) (fun j' ↦ (hxBpoly j').convex)
          β γ pRated pF α lam₀ t))
      Filter.atTop (𝓝 0) := by
  obtain ⟨lamStar, hpG_eq, hpB_eq, hgrad0, _, _⟩ :=
    exists_dualOpt_strongDuality hxGne hxGpoly hxBne hxBpoly pF hFeas hβ hγ pRated
      hzOptMem hzOptMin
  let seq := dualAscentSeq xG hxGne (fun i' ↦ (hxGpoly i').isClosed) (fun i' ↦ (hxGpoly i').convex)
    xB hxBne (fun j' ↦ (hxBpoly j').isClosed) (fun j' ↦ (hxBpoly j').convex) β γ pRated pF α lam₀
  let pGt := fun t i ↦ pgmNodeMinimizer (xG i) (hxGne i) (hxGpoly i).isClosed
    (hxGpoly i).convex (β i) (pRated i) (seq t)
  let pBt := fun t j ↦ pcmNodeMinimizer (xB j) (hxBne j) (hxBpoly j).isClosed
    (hxBpoly j).convex (γ j) (seq t)
  let Q : ℕ → ℝ := fun t ↦
    (∑ i, β i * ‖pGt t i - pGOpt i‖ ^ 2) + (∑ j, γ j * ‖pBt t j - pBOpt j‖ ^ 2)
  have hQ0 : ∀ t, 0 ≤ Q t := fun t ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ i).le (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ j).le (sq_nonneg _))
  let c : ℝ := α * (2 - α * quadDualLipschitz β γ)
  have hc0 : 0 < c := mul_pos hα0 (by linarith)
  have hstep : ∀ t, ‖seq (t + 1) - lamStar‖ ^ 2 + c * Q t ≤ ‖seq t - lamStar‖ ^ 2 := by
    intro t
    have h := norm_dualAscentStep_sub_sq_le xG hxGne (fun i' ↦ (hxGpoly i').isClosed)
      (fun i' ↦ (hxGpoly i').convex) xB hxBne (fun j' ↦ (hxBpoly j').isClosed)
      (fun j' ↦ (hxBpoly j').convex) hβ hγ pRated pF hgrad0 hα0.le (seq t)
    simpa only [seq, dualAscentSeq_succ, Q, pGt, pBt, c, ← hpG_eq, ← hpB_eq] using h
  have hsum_le : ∀ N : ℕ, ∑ t ∈ Finset.range N, Q t ≤ ‖lam₀ - lamStar‖ ^ 2 / c := by
    intro N
    have htele : ∀ n : ℕ,
        c * ∑ t ∈ Finset.range n, Q t ≤ ‖lam₀ - lamStar‖ ^ 2 - ‖seq n - lamStar‖ ^ 2 := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep n]
    rw [le_div_iff₀ hc0, mul_comm]
    linarith [htele N, sq_nonneg ‖seq N - lamStar‖]
  have hQtend : Filter.Tendsto Q Filter.atTop (𝓝 0) :=
    (summable_of_sum_range_le hQ0 hsum_le).tendsto_atTop_zero
  have hpGnorm : ∀ i, Filter.Tendsto (fun t ↦ ‖pGt t i - pGOpt i‖) Filter.atTop (𝓝 0) := by
    intro i
    have hsq_tend : Filter.Tendsto (fun t ↦ ‖pGt t i - pGOpt i‖ ^ 2) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hQtend.const_mul (β i)⁻¹ |>.trans (by simp)) (fun _ ↦ sq_nonneg _) fun t ↦ ?_
      have h1 : β i * ‖pGt t i - pGOpt i‖ ^ 2 ≤ ∑ i', β i' * ‖pGt t i' - pGOpt i'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' ↦ β i' * ‖pGt t i' - pGOpt i'‖ ^ 2)
          (fun i' _ ↦ mul_nonneg (hβ i').le (sq_nonneg _)) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j', γ j' * ‖pBt t j' - pBOpt j'‖ ^ 2 :=
        Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hγ j').le (sq_nonneg _)
      rw [le_inv_mul_iff₀ (hβ i)]
      dsimp only [Q]; linarith
    have hsqrt : Filter.Tendsto (fun t ↦ Real.sqrt (‖pGt t i - pGOpt i‖ ^ 2))
        Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hpBnorm : ∀ j, Filter.Tendsto (fun t ↦ ‖pBt t j - pBOpt j‖) Filter.atTop (𝓝 0) := by
    intro j
    have hsq_tend : Filter.Tendsto (fun t ↦ ‖pBt t j - pBOpt j‖ ^ 2) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hQtend.const_mul (γ j)⁻¹ |>.trans (by simp)) (fun _ ↦ sq_nonneg _) fun t ↦ ?_
      have h1 : γ j * ‖pBt t j - pBOpt j‖ ^ 2 ≤ ∑ j', γ j' * ‖pBt t j' - pBOpt j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' ↦ γ j' * ‖pBt t j' - pBOpt j'‖ ^ 2)
          (fun j' _ ↦ mul_nonneg (hγ j').le (sq_nonneg _)) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i', β i' * ‖pGt t i' - pGOpt i'‖ ^ 2 :=
        Finset.sum_nonneg fun i' _ ↦ mul_nonneg (hβ i').le (sq_nonneg _)
      rw [le_inv_mul_iff₀ (hγ j)]
      dsimp only [Q]; linarith
    have hsqrt : Filter.Tendsto (fun t ↦ Real.sqrt (‖pBt t j - pBOpt j‖ ^ 2))
        Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  refine ⟨fun i ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (hpGnorm i),
    fun j ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (hpBnorm j), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpf : pF • oneVec h = (∑ i, pGOpt i) + (∑ j, pBOpt j) :=
    (sub_eq_zero.mp (isSPSPowerBalanced_iff.mp (mem_mpcFeasibleSet_iff.mp hzOptMem).2.2)).symm
  have hnorm_le : ∀ t,
      ‖quadDualGrad xG hxGne (fun i' ↦ (hxGpoly i').isClosed) (fun i' ↦ (hxGpoly i').convex)
          xB hxBne (fun j' ↦ (hxBpoly j').isClosed) (fun j' ↦ (hxBpoly j').convex)
          β γ pRated pF (seq t) - 0‖ ≤
        (∑ i, ‖pGt t i - pGOpt i‖) + (∑ j, ‖pBt t j - pBOpt j‖) := by
    intro t
    rw [sub_zero]
    have hdiff : quadDualGrad xG hxGne (fun i' ↦ (hxGpoly i').isClosed)
        (fun i' ↦ (hxGpoly i').convex) xB hxBne (fun j' ↦ (hxBpoly j').isClosed)
        (fun j' ↦ (hxBpoly j').convex) β γ pRated pF (seq t) =
        (∑ i, (pGt t i - pGOpt i)) + (∑ j, (pBt t j - pBOpt j)) := by
      rw [quadDualGrad_apply, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      change (∑ i, pGt t i) + (∑ j, pBt t j) - pF • oneVec h =
        (∑ i, pGt t i) - (∑ i, pGOpt i) + ((∑ j, pBt t j) - (∑ j, pBOpt j))
      rw [hpf]; abel
    rw [hdiff]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  have hsum_tend : Filter.Tendsto
      (fun t ↦ (∑ i, ‖pGt t i - pGOpt i‖) + (∑ j, ‖pBt t j - pBOpt j‖)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_sum_zero_of_forall Finset.univ (fun i t ↦ ‖pGt t i - pGOpt i‖)
      (fun i _ ↦ hpGnorm i)).add
      (tendsto_sum_zero_of_forall Finset.univ (fun j t ↦ ‖pBt t j - pBOpt j‖)
        (fun j _ ↦ hpBnorm j))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ norm_nonneg _) hnorm_le

/-! ### Concrete five-step shipboard power system non-vacuity and convergence witness -/

/-- Polyhedral constraint set for the single PGM generator in the five-step shipboard witness. -/
def spsExamplePGMSet : Fin 1 → Set (EuclideanSpace ℝ (Fin 5)) :=
  fun _ ↦ pgmConstraintSet 5 0 10 2 5

theorem spsExamplePGMSet_def :
    spsExamplePGMSet = fun _ ↦ pgmConstraintSet 5 0 10 2 5 := rfl

@[simp, grind =] theorem spsExamplePGMSet_apply (i : Fin 1) :
    spsExamplePGMSet i = pgmConstraintSet 5 0 10 2 5 := rfl

/-- Polyhedral constraint set for the single PCM battery in the five-step shipboard witness. -/
noncomputable def spsExamplePCMSet : Fin 1 → Set (EuclideanSpace ℝ (Fin 5)) :=
  fun _ ↦ pcmUnitConstraintSet 5 (-5) 5 4 0 (1 / 2) (1 / 100)

theorem spsExamplePCMSet_def :
    spsExamplePCMSet = fun _ ↦ pcmUnitConstraintSet 5 (-5) 5 4 0 (1 / 2) (1 / 100) := rfl

@[simp, grind =] theorem spsExamplePCMSet_apply (j : Fin 1) :
    spsExamplePCMSet j = pcmUnitConstraintSet 5 (-5) 5 4 0 (1 / 2) (1 / 100) := rfl

/-- Rated generator power profile `5 • oneVec 5` for the five-step shipboard witness. -/
noncomputable def spsExamplePRated : Fin 1 → EuclideanSpace ℝ (Fin 5) :=
  fun _ ↦ (5 : ℝ) • oneVec 5

theorem spsExamplePRated_def :
    spsExamplePRated = fun _ ↦ (5 : ℝ) • oneVec 5 := rfl

@[simp, grind =] theorem spsExamplePRated_apply (i : Fin 1) :
    spsExamplePRated i = (5 : ℝ) • oneVec 5 := rfl

/-- Generator quadratic tracking weight `β = 1` for the five-step shipboard witness. -/
def spsExampleBeta : Fin 1 → ℝ := fun _ ↦ 1

theorem spsExampleBeta_def : spsExampleBeta = fun _ ↦ 1 := rfl

@[simp, grind =] theorem spsExampleBeta_apply (i : Fin 1) : spsExampleBeta i = 1 := rfl

/-- Battery quadratic penalty weight `γ = 2` for the five-step shipboard witness. -/
def spsExampleGamma : Fin 1 → ℝ := fun _ ↦ 2

theorem spsExampleGamma_def : spsExampleGamma = fun _ ↦ 2 := rfl

@[simp, grind =] theorem spsExampleGamma_apply (j : Fin 1) : spsExampleGamma j = 2 := rfl

/-- Feasibility witness `(1 : ℝ) • oneVec 5 ∈ spsExamplePCMSet 0` for the five-step battery. -/
theorem one_mem_spsExamplePCMSet : (1 : ℝ) • oneVec 5 ∈ spsExamplePCMSet 0 := by
  rw [spsExamplePCMSet_apply, mem_pcmUnitConstraintSet_iff]
  refine ⟨const_mem_pgmConstraintSet (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun m ↦ ?_⟩
  simp only [socRollout_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oneVec_ofLp,
    mul_one, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun s : Fin 5 ↦ (s : ℕ) < (m : ℕ))).card : ℝ) ≤ 5 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  constructor <;> linarith

/-- Concrete non-vacuity and convergence instantiation of `exists_dualOpt_strongDuality` and
`tendsto_dualAscentSeq_primal_and_residual` on a five-step (`h = 5`), single-PGM, single-PCM
shipboard power system under standard Lean axioms. -/
theorem exists_spsExample_strongDuality_and_convergence (lam₀ : EuclideanSpace ℝ (Fin 5)) :
    let hxGne : ∀ i, (spsExamplePGMSet i).Nonempty :=
      fun _ ↦ ⟨(5 : ℝ) • oneVec 5, const_mem_pgmConstraintSet (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
    let hxGpoly : ∀ i, TauCeti.IsConvexPolyhedron (spsExamplePGMSet i) :=
      fun _ ↦ isConvexPolyhedron_pgmConstraintSet 5 0 10 2 5
    let hxBne : ∀ j, (spsExamplePCMSet j).Nonempty := fun _ ↦ ⟨(1 : ℝ) • oneVec 5,
      one_mem_spsExamplePCMSet⟩
    let hxBpoly : ∀ j, TauCeti.IsConvexPolyhedron (spsExamplePCMSet j) :=
      fun _ ↦ isConvexPolyhedron_pcmUnitConstraintSet 5 (-5) 5 4 0 (1 / 2) (1 / 100)
    ∃ pGOpt pBOpt lamStar,
      (pGOpt, pBOpt) ∈ mpcFeasibleSet spsExamplePGMSet spsExamplePCMSet 6 ∧
      IsMinOn (fun w ↦ quadMPCObjective spsExampleBeta spsExampleGamma spsExamplePRated w.1 w.2)
        (mpcFeasibleSet spsExamplePGMSet spsExamplePCMSet 6) (pGOpt, pBOpt) ∧
      quadDualGrad spsExamplePGMSet hxGne (fun i ↦ (hxGpoly i).isClosed)
        (fun i ↦ (hxGpoly i).convex) spsExamplePCMSet hxBne (fun j ↦ (hxBpoly j).isClosed)
        (fun j ↦ (hxBpoly j).convex) spsExampleBeta spsExampleGamma spsExamplePRated 6
        lamStar = 0 ∧
      quadMPCDualFun spsExampleBeta spsExampleGamma spsExamplePRated
        spsExamplePGMSet spsExamplePCMSet 6 lamStar =
        quadMPCObjective spsExampleBeta spsExampleGamma spsExamplePRated pGOpt pBOpt ∧
      Filter.Tendsto (fun t ↦ pgmNodeMinimizer (spsExamplePGMSet 0) (hxGne 0)
          (hxGpoly 0).isClosed (hxGpoly 0).convex (spsExampleBeta 0) (spsExamplePRated 0)
          (dualAscentSeq spsExamplePGMSet hxGne (fun i ↦ (hxGpoly i).isClosed)
            (fun i ↦ (hxGpoly i).convex) spsExamplePCMSet hxBne (fun j ↦ (hxBpoly j).isClosed)
            (fun j ↦ (hxBpoly j).convex) spsExampleBeta spsExampleGamma spsExamplePRated 6
            (1 / 2) lam₀ t))
        Filter.atTop (𝓝 (pGOpt 0)) ∧
      Filter.Tendsto (fun t ↦ pcmNodeMinimizer (spsExamplePCMSet 0) (hxBne 0)
          (hxBpoly 0).isClosed (hxBpoly 0).convex (spsExampleGamma 0)
          (dualAscentSeq spsExamplePGMSet hxGne (fun i ↦ (hxGpoly i).isClosed)
            (fun i ↦ (hxGpoly i).convex) spsExamplePCMSet hxBne (fun j ↦ (hxBpoly j).isClosed)
            (fun j ↦ (hxBpoly j).convex) spsExampleBeta spsExampleGamma spsExamplePRated 6
            (1 / 2) lam₀ t))
        Filter.atTop (𝓝 (pBOpt 0)) ∧
      Filter.Tendsto (fun t ↦ quadDualGrad spsExamplePGMSet hxGne (fun i ↦ (hxGpoly i).isClosed)
          (fun i ↦ (hxGpoly i).convex) spsExamplePCMSet hxBne (fun j ↦ (hxBpoly j).isClosed)
          (fun j ↦ (hxBpoly j).convex) spsExampleBeta spsExampleGamma spsExamplePRated 6
          (dualAscentSeq spsExamplePGMSet hxGne (fun i ↦ (hxGpoly i).isClosed)
            (fun i ↦ (hxGpoly i).convex) spsExamplePCMSet hxBne (fun j ↦ (hxBpoly j).isClosed)
            (fun j ↦ (hxBpoly j).convex) spsExampleBeta spsExampleGamma spsExamplePRated 6
            (1 / 2) lam₀ t))
        Filter.atTop (𝓝 0) := by
  intro hxGne hxGpoly hxBne hxBpoly
  have hβ : ∀ i, 0 < spsExampleBeta i := fun _ ↦ zero_lt_one
  have hγ : ∀ j, 0 < spsExampleGamma j := fun _ ↦ zero_lt_two
  have hFeas : (mpcFeasibleSet spsExamplePGMSet spsExamplePCMSet 6).Nonempty := by
    refine ⟨(fun _ ↦ (5 : ℝ) • oneVec 5, fun _ ↦ (1 : ℝ) • oneVec 5), ?_⟩
    rw [mem_mpcFeasibleSet_iff, isSPSPowerBalanced_iff_sum_eq]
    refine ⟨fun _ ↦ const_mem_pgmConstraintSet (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), fun _ ↦ one_mem_spsExamplePCMSet, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [← add_smul]; norm_num
  obtain ⟨⟨pGOpt, pBOpt⟩, ⟨hzOptMem, hzOptMin⟩, _⟩ :=
    existsUnique_isMinOn_quadMPCObjective 6 hFeas (fun i ↦ (hxGpoly i).isClosed)
      (fun i ↦ (hxGpoly i).convex) (fun j ↦ (hxBpoly j).isClosed) (fun j ↦ (hxBpoly j).convex)
      hβ hγ spsExamplePRated
  obtain ⟨lamStar, _, _, hgrad0, _, hgap⟩ :=
    exists_dualOpt_strongDuality hxGne hxGpoly hxBne hxBpoly 6 hFeas hβ hγ spsExamplePRated
      hzOptMem hzOptMin
  have hα : (1 / 2 : ℝ) * quadDualLipschitz spsExampleBeta spsExampleGamma < 2 := by
    simp only [quadDualLipschitz_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, spsExampleBeta_apply, spsExampleGamma_apply]
    norm_num
  obtain ⟨hpGtend, hpBtend, hrestend⟩ :=
    tendsto_dualAscentSeq_primal_and_residual hxGne hxGpoly hxBne hxBpoly 6 hFeas hβ hγ
      spsExamplePRated hzOptMem hzOptMin lam₀ (by norm_num) hα
  exact ⟨pGOpt, pBOpt, lamStar, hzOptMem, hzOptMin, hgrad0, hgap, hpGtend 0, hpBtend 0, hrestend⟩

end Papers.arxiv_2407_14917
