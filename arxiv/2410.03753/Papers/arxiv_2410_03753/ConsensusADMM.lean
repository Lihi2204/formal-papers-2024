module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jushan Chen, "A Brief Tutorial on Consensus
   ADMM for Distributed Optimization with Applications in Robotics", arXiv:2410.03753,
   https://arxiv.org/abs/2410.03753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2410_03753.AugmentedLagrangian

import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Calculus.Gradient

/-!
# Consensus ADMM Derivation, KKT Optimality, and Ergodic Convergence

Formalization under standard Lean axioms of the Consensus ADMM primal-dual derivation,
fixed-point consensus KKT optimality, exact two-block edge-splitting equivalence, and ergodic
`O(1 / K)` convergence rate from Section III of Jushan Chen,
*A Brief Tutorial on Consensus ADMM for Distributed Optimization with Applications in Robotics*
(`arXiv:2410.03753v1`), covering:

1. **Primal subproblem structure and unsplit-gradient discrepancy**: convexity
   `convexOn_consensusPrimalObj`, first-order gradient `consensusPrimalGrad` and
   `hasGradientAt_consensusPrimalObj`, unconstrained KKT characterization
   `isConsensusPrimalUpdate_univ_iff_grad_eq_zero`, stationary-point coincidence
   `consensusPrimalGrad_self_eq_localAugLagrangianGrad`, exact closed-form quadratic update
   `existsUnique_isConsensusPrimalUpdate_sqDist`, and the three-node path-graph counterexample
   `erratum_direct_lagrangian_vs_consensus_primal_counterexample`.
2. **Graph skew-symmetry, dual conservation, and fixed-point optimality**: undirected edge
   cancellation `sum_neighbor_sub_eq_zero`, dual-sum invariance `sum_consensusDualUpdate_eq` and
   `sum_lamSeq_eq_initial` along `IsConsensusAdmmTrajectory`, discrete Dirichlet energy identity
   `sum_inner_neighbor_sub_eq_half_sum_norm_sq`, fixed-point consensus feasibility
   `mem_consensusFeasibleSet_of_isConsensusAdmmFixedPoint`, and derivative-free constrained global
   optimality `isMinOn_distributedObjective_of_isConsensusAdmmFixedPoint`.
3. **Edge-auxiliary two-block ADMM equivalence and ergodic convergence**: lifting consensus
   optimization to `NodeSpace`, `EdgeSpace`, and `CouplingSpace` via `edgeNodeOp`, `edgeAuxOp`, and
   `nodeDualAgg`; exact subproblem and dual-update equivalence (`isAdmmZMin_zero_iff_midpoint`,
   `admmDualUpdate_antisymm_of_midpoint`, `isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ`);
   and `O(1 / K)` ergodic bounds (`consensusAdmm_ergodic_telescoping_le`,
   `consensusAdmm_ergodic_rate_of_saddle`) derived from `ADMM.ergodic_telescoping_le` and
   `ADMM.exact_admm_ergodic_rate`, plus a concrete two-agent witness.

## Main declarations

- `Papers.arxiv_2410_03753.convexOn_consensusPrimalObj`,
  `Papers.arxiv_2410_03753.consensusPrimalGrad`,
  `Papers.arxiv_2410_03753.hasGradientAt_consensusPrimalObj`,
  `Papers.arxiv_2410_03753.isConsensusPrimalUpdate_univ_iff_grad_eq_zero`,
  `Papers.arxiv_2410_03753.consensusPrimalGrad_self_eq_localAugLagrangianGrad`,
  `Papers.arxiv_2410_03753.isConsensusPrimalUpdate_sqDist_iff`,
  `Papers.arxiv_2410_03753.existsUnique_isConsensusPrimalUpdate_sqDist`,
  `Papers.arxiv_2410_03753.erratum_direct_lagrangian_vs_consensus_primal_counterexample`.
- `Papers.arxiv_2410_03753.sum_neighbor_sub_eq_zero`,
  `Papers.arxiv_2410_03753.sum_consensusDualUpdate_eq`,
  `Papers.arxiv_2410_03753.IsConsensusAdmmTrajectory`,
  `Papers.arxiv_2410_03753.sum_lamSeq_eq_initial`,
  `Papers.arxiv_2410_03753.sum_inner_neighbor_sub_eq_half_sum_norm_sq`,
  `Papers.arxiv_2410_03753.IsConsensusAdmmFixedPoint`,
  `Papers.arxiv_2410_03753.mem_consensusFeasibleSet_of_isConsensusAdmmFixedPoint`,
  `Papers.arxiv_2410_03753.isMinOn_distributedObjective_of_isConsensusAdmmFixedPoint`.
- `Papers.arxiv_2410_03753.GraphEdge`, `Papers.arxiv_2410_03753.NodeSpace`,
  `Papers.arxiv_2410_03753.EdgeSpace`, `Papers.arxiv_2410_03753.CouplingSpace`,
  `Papers.arxiv_2410_03753.edgeNodeOp`, `Papers.arxiv_2410_03753.edgeAuxOp`,
  `Papers.arxiv_2410_03753.nodeDualAgg`,
  `Papers.arxiv_2410_03753.isAdmmZMin_zero_iff_midpoint`,
  `Papers.arxiv_2410_03753.admmDualUpdate_antisymm_of_midpoint`,
  `Papers.arxiv_2410_03753.isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ`,
  `Papers.arxiv_2410_03753.consensusErgodicAvg`,
  `Papers.arxiv_2410_03753.consensusAdmm_ergodic_telescoping_le`,
  `Papers.arxiv_2410_03753.consensusAdmm_ergodic_rate_of_saddle`,
  `Papers.arxiv_2410_03753.fin2_consensusAdmm_ergodic_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.03753v1`):

- Section III-A (`\label{sec:admm_Derivation}`, lines 96–106):
  `consensusPrimalGrad`, `hasGradientAt_consensusPrimalObj`,
  `isConsensusPrimalUpdate_univ_iff_grad_eq_zero`,
  `consensusPrimalGrad_self_eq_localAugLagrangianGrad`, and
  `erratum_direct_lagrangian_vs_consensus_primal_counterexample`.
- Section III-B:
  `IsConsensusAdmmTrajectory`, `sum_consensusDualUpdate_eq`, `sum_lamSeq_eq_initial`,
  `IsConsensusAdmmFixedPoint`, `mem_consensusFeasibleSet_of_isConsensusAdmmFixedPoint`,
  `isMinOn_distributedObjective_of_isConsensusAdmmFixedPoint`, and the rigorous two-block
  edge-auxiliary derivation `isAdmmZMin_zero_iff_midpoint`,
  `admmDualUpdate_antisymm_of_midpoint`, `isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ`, and
  `consensusAdmm_ergodic_telescoping_le`.

## Formalization Notes

- **Direct minimization of the unsplit local augmented Lagrangian versus the Consensus ADMM
  midpoint subproblem (lines 98–106 of `arXiv:2410.03753v1`)**: Setting the unsplit local
  augmented Lagrangian gradient `localAugLagrangianGrad` to zero (`\rho \sum_j (\theta_i -
  \theta_j)` on line 98) is claimed to solve for the Consensus ADMM primal update `\theta_i^{k+1}`
  minimizing `consensusPrimalObj` (lines 103–106), which carries
  gradient weight `2 \rho` on `\theta_i` (`consensusPrimalGrad`). While both gradients agree at
  stationary points `\theta_i = \theta_i^k` (`consensusPrimalGrad_self_eq_localAugLagrangianGrad`),
  they define distinct subproblems with strictly different minimizers whenever `\theta_i \ne
  \theta_i^k`, as demonstrated on `pathGraph3` in
  `erratum_direct_lagrangian_vs_consensus_primal_counterexample`. The rigorous derivation passes
  through edge-auxiliary two-block ADMM (`isAdmmZMin_zero_iff_midpoint`,
  `admmDualUpdate_antisymm_of_midpoint`, `isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ`).
  (Line 103 also writes `f_i(\theta_i)` for `g_i(\theta_i)`, restored in
  `\label{eqn:primal_update}`.)
-/

@[expose] public section

namespace Papers.arxiv_2410_03753

open scoped InnerProductSpace

/-! ### 1. Primal Subproblem Convexity, Gradient, and Erratum Counterexample -/

section PrimalSubproblem

open PaperLib.Optimization.FirstOrder

variable {ι H : Type*}

private lemma convexOn_sum_finset {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset α} {f : α → E → ℝ}
    (hf : ∀ j ∈ t, ConvexOn ℝ s (f j)) :
    ConvexOn ℝ s (fun x ↦ ∑ j ∈ t, f j x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦ (hf j hj).2 hx hy ha hb hab

private lemma convexOn_norm_sub_sq_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (c : E) :
    ConvexOn ℝ s (fun z : E ↦ ‖z - c‖ ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hvec : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by simp only [add_smul, smul_sub]; abel
  have hid : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
      a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right]
    have hxy : ‖x - y‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫_ℝ + ‖y - c‖ ^ 2 := by
      have hsub : x - y = (x - c) - (y - c) := by abel
      rw [hsub, norm_sub_sq_real]
    have h1 : a ^ 2 - a = -(a * b) := by nlinarith
    have h2 : b ^ 2 - b = -(a * b) := by nlinarith
    calc (a * ‖x - c‖) ^ 2 + 2 * (a * (b * ⟪x - c, y - c⟫_ℝ)) + (b * ‖y - c‖) ^ 2
        = a ^ 2 * ‖x - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫_ℝ + b ^ 2 * ‖y - c‖ ^ 2 := by ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 + (a ^ 2 - a) * ‖x - c‖ ^ 2 +
            (b ^ 2 - b) * ‖y - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫_ℝ := by ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 -
            a * b * (‖x - c‖ ^ 2 - 2 * ⟪x - c, y - c⟫_ℝ + ‖y - c‖ ^ 2) := by rw [h1, h2]; ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [← hxy]
  rw [hvec, hid]
  nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]

/-- Convexity of the Consensus ADMM local primal subproblem objective
`consensusPrimalObj G g ρ i θ_cur lam_i` on `s` whenever `0 ≤ ρ` and `g i` is convex on `s`. -/
theorem convexOn_consensusPrimalObj [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {i : ι} (θ_cur : ι → H) (lam_i : H) {s : Set H} (hconv : ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (consensusPrimalObj G g ρ i θ_cur lam_i) := by
  have hfun : consensusPrimalObj G g ρ i θ_cur lam_i =
      fun z ↦ g i z + ⟪lam_i, z⟫_ℝ +
        ρ * ∑ j ∈ G.neighborFinset i, ‖z - neighborMidpoint θ_cur i j‖ ^ 2 := by
    ext z; rw [consensusPrimalObj_apply]
  rw [hfun]
  have hlin : ConvexOn ℝ s (fun z ↦ ⟪lam_i, z⟫_ℝ) := by
    refine ⟨hconv.1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right, le_refl]
  have hquad : ConvexOn ℝ s
      (fun z ↦ ρ * ∑ j ∈ G.neighborFinset i, ‖z - neighborMidpoint θ_cur i j‖ ^ 2) := by
    have hsum := convexOn_sum_finset hconv.1 (t := G.neighborFinset i) fun j _ ↦
      convexOn_norm_sub_sq_aux hconv.1 (neighborMidpoint θ_cur i j)
    simpa only [smul_eq_mul] using hsum.smul hρ
  exact (hconv.add hlin).add hquad

/-- Gradient of the Consensus ADMM local primal subproblem objective `consensusPrimalObj` with
respect to `θ_i` given a gradient `grad_gi` of `g i` at `θ_i`. -/
noncomputable def consensusPrimalGrad [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι)
    [Fintype ι] [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ_cur : ι → H) (lam_i : H)
    (grad_gi : H) (θ_i : H) : H :=
  grad_gi + lam_i + (2 * ρ) • ∑ j ∈ G.neighborFinset i, (θ_i - neighborMidpoint θ_cur i j)

lemma consensusPrimalGrad_def [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ_cur : ι → H) (lam_i : H) (grad_gi : H)
    (θ_i : H) :
    consensusPrimalGrad G ρ i θ_cur lam_i grad_gi θ_i =
      grad_gi + lam_i +
        (2 * ρ) • ∑ j ∈ G.neighborFinset i, (θ_i - neighborMidpoint θ_cur i j) := rfl

@[simp, grind =]
lemma consensusPrimalGrad_apply [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ_cur : ι → H) (lam_i : H) (grad_gi : H)
    (θ_i : H) :
    consensusPrimalGrad G ρ i θ_cur lam_i grad_gi θ_i =
      grad_gi + lam_i +
        (2 * ρ) • ∑ j ∈ G.neighborFinset i, (θ_i - neighborMidpoint θ_cur i j) := rfl

/-- Gradient formula for `consensusPrimalObj G g ρ i θ_cur lam_i` at `θ_i` on a real Hilbert
space. -/
theorem hasGradientAt_consensusPrimalObj [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {g : ι → H → ℝ}
    (ρ : ℝ) {i : ι} (θ_cur : ι → H) (lam_i : H) {grad_gi θ_i : H}
    (hg : HasGradientAt (g i) grad_gi θ_i) :
    HasGradientAt (consensusPrimalObj G g ρ i θ_cur lam_i)
      (consensusPrimalGrad G ρ i θ_cur lam_i grad_gi θ_i) θ_i := by
  have hfun : consensusPrimalObj G g ρ i θ_cur lam_i =
      fun z ↦ g i z + ⟪lam_i, z⟫_ℝ +
        ρ * ∑ j ∈ G.neighborFinset i, ‖z - neighborMidpoint θ_cur i j‖ ^ 2 := by
    ext z; exact consensusPrimalObj_apply G g ρ i θ_cur lam_i z
  rw [hfun, hasGradientAt_iff_hasFDerivAt_innerSL]
  have hg' : HasFDerivAt (g i) (innerSL ℝ grad_gi) θ_i :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hlin : HasFDerivAt (fun z ↦ ⟪lam_i, z⟫_ℝ) (innerSL ℝ lam_i) θ_i :=
    (innerSL ℝ lam_i).hasFDerivAt
  have hsum : HasFDerivAt
      (fun z ↦ ∑ j ∈ G.neighborFinset i, ‖z - neighborMidpoint θ_cur i j‖ ^ 2)
      (∑ j ∈ G.neighborFinset i, innerSL ℝ ((2 : ℝ) • (θ_i - neighborMidpoint θ_cur i j))) θ_i :=
    HasFDerivAt.fun_sum fun j _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (TauCeti.hasGradientAt_norm_sq_sub (neighborMidpoint θ_cur i j) θ_i)
  refine ((hg'.fun_add hlin).fun_add (hsum.const_smul ρ)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left, inner_add_left, sum_inner, consensusPrimalGrad_apply]
  rw [← Finset.mul_sum]
  ring

/-- First-order gradient optimality characterization of an unconstrained Consensus ADMM primal
update `IsConsensusPrimalUpdate G (fun _ ↦ Set.univ)` when `0 ≤ ρ` and `g i` is convex and
differentiable. -/
theorem isConsensusPrimalUpdate_univ_iff_grad_eq_zero [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {i : ι} (θ_cur : ι → H)
    (lam_i : H) {grad_g : H → H} (hconv : ConvexOn ℝ Set.univ (g i))
    (hgrad : ∀ z, HasGradientAt (g i) (grad_g z) z) (θ_star : H) :
    IsConsensusPrimalUpdate G (fun _ ↦ Set.univ) g ρ i θ_cur lam_i θ_star ↔
      consensusPrimalGrad G ρ i θ_cur lam_i (grad_g θ_star) θ_star = 0 := by
  rw [isConsensusPrimalUpdate_iff, and_iff_right (Set.mem_univ θ_star)]
  exact isMinOn_iff_gradient_eq_zero_of_convexOn
    (convexOn_consensusPrimalObj G hρ θ_cur lam_i hconv)
    (fun z ↦ hasGradientAt_consensusPrimalObj G ρ θ_cur lam_i (hgrad z)) θ_star

/-- At any stationary primal point `θ_i = θ_cur i` with aggregated dual multiplier
`lam_i = ∑ j ∈ G.neighborFinset i, lamEdge j`, the Consensus ADMM subproblem gradient coincides
with the unsplit local augmented Lagrangian gradient. -/
theorem consensusPrimalGrad_self_eq_localAugLagrangianGrad [AddCommGroup H] [Module ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (ρ : ℝ) (i : ι) (θ_cur : ι → H)
    {lam_i : H} (lamEdge : ι → H) (hlam : lam_i = ∑ j ∈ G.neighborFinset i, lamEdge j)
    (grad_gi : H) :
    consensusPrimalGrad G ρ i θ_cur lam_i grad_gi (θ_cur i) =
      localAugLagrangianGrad G ρ i θ_cur lamEdge grad_gi (θ_cur i) := by
  rw [consensusPrimalGrad_apply, localAugLagrangianGrad_apply, hlam]
  have hmid : ∀ j : ι, θ_cur i - neighborMidpoint θ_cur i j = (2 : ℝ)⁻¹ • (θ_cur i - θ_cur j) :=
    fun j ↦ by rw [neighborMidpoint_apply]; module
  simp_rw [hmid, ← Finset.smul_sum, smul_smul, show (2 * ρ) * (2 : ℝ)⁻¹ = ρ by ring]

/-- Closed-form characterization of the unconstrained Consensus ADMM primal update for the
quadratic distance objective `g j z = (1 / 2) * ‖z - c j‖ ^ 2` when `0 ≤ ρ`. -/
theorem isConsensusPrimalUpdate_sqDist_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (c : ι → H) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : ι) (θ_cur : ι → H) (lam_i zStar : H) :
    IsConsensusPrimalUpdate G (fun _ ↦ Set.univ) (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i
        θ_cur lam_i zStar ↔
      zStar = (1 + 2 * ρ * ((G.neighborFinset i).card : ℝ))⁻¹ •
        (c i - lam_i + (2 * ρ) • ∑ j ∈ G.neighborFinset i, neighborMidpoint θ_cur i j) := by
  set d : ℝ := ((G.neighborFinset i).card : ℝ)
  set α : ℝ := 1 + 2 * ρ * d
  set rhs : H :=
    c i - lam_i + (2 * ρ) • ∑ j ∈ G.neighborFinset i, neighborMidpoint θ_cur i j
  set z0 : H := α⁻¹ • rhs
  have hα_pos : 0 < α := by dsimp only [α, d]; positivity
  have hdiff : ∀ w : H,
      consensusPrimalObj G (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i w -
        consensusPrimalObj G (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i z0 =
        (α / 2) * ‖w - z0‖ ^ 2 := by
    intro w
    simp only [consensusPrimalObj_apply]
    have hquad_shift : ∀ v : H, ‖w - v‖ ^ 2 - ‖z0 - v‖ ^ 2 =
        2 * ⟪z0 - v, w - z0⟫_ℝ + ‖w - z0‖ ^ 2 := fun v ↦ by
      rw [show w - v = (z0 - v) + (w - z0) by abel, norm_add_sq_real]; ring
    have hsum_mid : ∑ j ∈ G.neighborFinset i,
        (‖w - neighborMidpoint θ_cur i j‖ ^ 2 - ‖z0 - neighborMidpoint θ_cur i j‖ ^ 2) =
        2 * ⟪∑ j ∈ G.neighborFinset i, (z0 - neighborMidpoint θ_cur i j), w - z0⟫_ℝ +
          d * ‖w - z0‖ ^ 2 := by
      simp_rw [hquad_shift, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, sum_inner]
      rfl
    have hgrad_zero : (z0 - c i) + lam_i +
        (2 * ρ) • ∑ j ∈ G.neighborFinset i, (z0 - neighborMidpoint θ_cur i j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      have hα_z0 : α • z0 = rhs := by
        dsimp only [z0]; rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      have hcomb : (z0 - c i) + lam_i +
          ((2 * ρ * d) • z0 - (2 * ρ) • ∑ j ∈ G.neighborFinset i, neighborMidpoint θ_cur i j) =
          α • z0 - rhs := by dsimp only [α, d, rhs]; module
      rw [hcomb, hα_z0, sub_self]
    have hinner_zero : ⟪z0 - c i, w - z0⟫_ℝ + ⟪lam_i, w - z0⟫_ℝ +
        (2 * ρ) * ⟪∑ j ∈ G.neighborFinset i, (z0 - neighborMidpoint θ_cur i j), w - z0⟫_ℝ =
        0 := by
      rw [← real_inner_smul_left, ← inner_add_left, ← inner_add_left, hgrad_zero, inner_zero_left]
    have h_inner_lam : ⟪lam_i, w⟫_ℝ - ⟪lam_i, z0⟫_ℝ = ⟪lam_i, w - z0⟫_ℝ := by
      rw [inner_sub_right]
    have h_g : (1 / 2) * ‖w - c i‖ ^ 2 - (1 / 2) * ‖z0 - c i‖ ^ 2 =
        ⟪z0 - c i, w - z0⟫_ℝ + (1 / 2) * ‖w - z0‖ ^ 2 := by
      rw [← mul_sub, hquad_shift (c i)]; ring
    have h_mid : ρ * ∑ j ∈ G.neighborFinset i, ‖w - neighborMidpoint θ_cur i j‖ ^ 2 -
        ρ * ∑ j ∈ G.neighborFinset i, ‖z0 - neighborMidpoint θ_cur i j‖ ^ 2 =
        (2 * ρ) * ⟪∑ j ∈ G.neighborFinset i, (z0 - neighborMidpoint θ_cur i j), w - z0⟫_ℝ +
          (ρ * d) * ‖w - z0‖ ^ 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, hsum_mid]; ring
    dsimp only [α]
    linarith
  rw [isConsensusPrimalUpdate_iff, and_iff_right (Set.mem_univ zStar)]
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ z0)
    change consensusPrimalObj G (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i zStar ≤
      consensusPrimalObj G (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i z0 at hle
    have hsub : (α / 2) * ‖zStar - z0‖ ^ 2 ≤ 0 := by linarith [hdiff zStar]
    have hzero : (α / 2) * ‖zStar - z0‖ ^ 2 = 0 := le_antisymm hsub (by positivity)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hzero).resolve_left (by positivity))))
  · rintro rfl w _
    change consensusPrimalObj G (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i z0 ≤
      consensusPrimalObj G (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i w
    have hnonneg : 0 ≤ (α / 2) * ‖w - z0‖ ^ 2 := by positivity
    linarith [hdiff w]

/-- Existence, uniqueness, and explicit closed form of the unconstrained Consensus ADMM primal
update for `g j z = (1 / 2) * ‖z - c j‖ ^ 2` when `0 ≤ ρ`. -/
theorem existsUnique_isConsensusPrimalUpdate_sqDist [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (c : ι → H) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i : ι) (θ_cur : ι → H) (lam_i : H) :
    let zStar : H := (1 + 2 * ρ * ((G.neighborFinset i).card : ℝ))⁻¹ •
      (c i - lam_i + (2 * ρ) • ∑ j ∈ G.neighborFinset i, neighborMidpoint θ_cur i j)
    (∃! w : H, IsConsensusPrimalUpdate G (fun _ ↦ Set.univ)
      (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i w) ∧
    IsConsensusPrimalUpdate G (fun _ ↦ Set.univ)
      (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i zStar := by
  dsimp only
  set zStar : H := (1 + 2 * ρ * ((G.neighborFinset i).card : ℝ))⁻¹ •
    (c i - lam_i + (2 * ρ) • ∑ j ∈ G.neighborFinset i, neighborMidpoint θ_cur i j)
  have hmem : IsConsensusPrimalUpdate G (fun _ ↦ Set.univ)
      (fun j z ↦ (1 / 2) * ‖z - c j‖ ^ 2) ρ i θ_cur lam_i zStar :=
    (isConsensusPrimalUpdate_sqDist_iff G c hρ i θ_cur lam_i zStar).2 rfl
  refine ⟨⟨zStar, hmem, fun w hw ↦ ?_⟩, hmem⟩
  exact (isConsensusPrimalUpdate_sqDist_iff G c hρ i θ_cur lam_i w).1 hw

/-- Counterexample showing that minimizing the unsplit local augmented Lagrangian
`localAugLagrangian` over `θ_i` (`z_direct = EuclideanSpace.single 0 1`) differs from solving the
Consensus ADMM primal subproblem `IsConsensusPrimalUpdate` (`z_admm = EuclideanSpace.single 0
(3 / 5)`) on the connected three-agent path graph `pathGraph3`. -/
theorem erratum_direct_lagrangian_vs_consensus_primal_counterexample :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 1 then EuclideanSpace.single 0 3 else 0
    let g : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i z ↦ (1 / 2) * ‖z - c i‖ ^ 2
    let z_direct : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let z_admm : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 5)
    (IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0)
          Set.univ z_direct ∧
        ∀ w, IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ w →
          w = z_direct) ∧
      (IsConsensusPrimalUpdate pathGraph3 (fun _ ↦ Set.univ) g 1 1 0 0 z_admm ∧
        ∀ w, IsConsensusPrimalUpdate pathGraph3 (fun _ ↦ Set.univ) g 1 1 0 0 w →
          w = z_admm) ∧
      z_direct ≠ z_admm := by
  intro c g z_direct z_admm
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ^ 2 = (w 0) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hc1_coord : (c 1) 0 = 3 := by simp [c]
  have hdir_coord : z_direct 0 = 1 := by simp [z_direct]
  have hadmm_coord : z_admm 0 = 3 / 5 := by simp [z_admm]
  have hloc_eval : ∀ w : EuclideanSpace ℝ (Fin 1),
      localAugLagrangian pathGraph3 g 1 1 w 0 0 = (3 / 2) * (w 0 - 1) ^ 2 + 3 := fun w ↦ by
    simp only [localAugLagrangian_apply, g, Pi.zero_apply, sub_zero, inner_zero_left, add_zero,
      pathGraph3_neighborFinset_one, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    rw [hnorm_sq (w - c 1), hnorm_sq w, show (w - c 1) 0 = w 0 - 3 by simp [hc1_coord]]
    ring
  have hdir_min :
      IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ z_direct := by
    intro w _
    change localAugLagrangian pathGraph3 g 1 1 z_direct 0 0 ≤
      localAugLagrangian pathGraph3 g 1 1 w 0 0
    rw [hloc_eval z_direct, hloc_eval w, hdir_coord]
    nlinarith [sq_nonneg (w 0 - 1)]
  have hdir_uniq : ∀ w, IsMinOn (fun z ↦ localAugLagrangian pathGraph3 g 1 1 z 0 0) Set.univ w →
      w = z_direct := by
    intro w hw
    have hle : localAugLagrangian pathGraph3 g 1 1 w 0 0 ≤
        localAugLagrangian pathGraph3 g 1 1 z_direct 0 0 := hw (Set.mem_univ z_direct)
    rw [hloc_eval w, hloc_eval z_direct, hdir_coord] at hle
    have hw0 : w 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 - 1)]))
    ext i; fin_cases i; simp [hw0, hdir_coord]
  have hadmm_eq :
      (1 + 2 * (1 : ℝ) * ((pathGraph3.neighborFinset 1).card : ℝ))⁻¹ •
        (c 1 - (0 : EuclideanSpace ℝ (Fin 1)) +
          (2 * (1 : ℝ)) • ∑ j ∈ pathGraph3.neighborFinset 1,
            neighborMidpoint (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) 1 j) = z_admm := by
    have hmid0 : ∀ j : Fin 3,
        neighborMidpoint (0 : Fin 3 → EuclideanSpace ℝ (Fin 1)) 1 j = 0 := fun j ↦ by
      simp [neighborMidpoint_apply]
    simp_rw [hmid0, Finset.sum_const_zero, smul_zero, sub_zero, add_zero,
      pathGraph3_card_neighborFinset_one]
    ext i; fin_cases i; simp [c, z_admm]; norm_num
  have hadmm_spec :=
    existsUnique_isConsensusPrimalUpdate_sqDist pathGraph3 c zero_le_one 1 0 0
  dsimp only at hadmm_spec
  rw [hadmm_eq] at hadmm_spec
  have hne : z_direct ≠ z_admm := fun hEq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
    rw [hdir_coord, hadmm_coord] at h0
    norm_num at h0
  exact ⟨⟨hdir_min, hdir_uniq⟩, ⟨hadmm_spec.2, fun w hw ↦ hadmm_spec.1.unique hw hadmm_spec.2⟩,
    hne⟩

end PrimalSubproblem

/-! ### 2. Graph Skew-Symmetry, Dual Conservation, and Fixed-Point KKT Optimality -/

section DualConservationAndFixedPoints

variable {ι H : Type*}

/-- Skew-symmetry of undirected graph edge differences:
`∑ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j) = 0`. -/
theorem sum_neighbor_sub_eq_zero [AddCommGroup H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (θ : ι → H) :
    ∑ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j) = 0 := by
  have hfilter : ∀ i : ι, G.neighborFinset i = Finset.univ.filter (G.Adj i) := fun i ↦ by
    ext j; simp [SimpleGraph.mem_neighborFinset]
  have hsplit : ∑ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j) =
      (∑ i, ∑ j ∈ G.neighborFinset i, θ i) - ∑ i, ∑ j ∈ G.neighborFinset i, θ j := by
    simp_rw [Finset.sum_sub_distrib]
  have hswap : ∑ i, ∑ j ∈ G.neighborFinset i, θ j =
      ∑ i, ∑ j ∈ G.neighborFinset i, θ i := by
    simp_rw [hfilter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : G.Adj j i
    · have hji : G.Adj i j := hij.symm
      simp [hij, hji]
    · have hji : ¬G.Adj i j := fun h ↦ hij h.symm
      simp [hij, hji]
  rw [hsplit, hswap, sub_self]

/-- Conservation of total dual multiplier sum under `consensusDualUpdate`:
`∑ i, consensusDualUpdate G ρ θ_next lam i = ∑ i, lam i`. -/
theorem sum_consensusDualUpdate_eq [AddCommGroup H] [Module ℝ H] (G : SimpleGraph ι) [Fintype ι]
    [DecidableRel G.Adj] (ρ : ℝ) (θ_next lam : ι → H) :
    ∑ i, consensusDualUpdate G ρ θ_next lam i = ∑ i, lam i := by
  simp_rw [consensusDualUpdate_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_neighbor_sub_eq_zero, smul_zero, add_zero]

/-- Trajectory predicate for Consensus ADMM iterations: at every step `k`, each agent `i` solves
its constrained local primal subproblem `IsConsensusPrimalUpdate` and `lamSeq` updates via
`consensusDualUpdate`. -/
def IsConsensusAdmmTrajectory [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (S : ι → Set H) (g : ι → H → ℝ)
    (ρ : ℝ) (θSeq : ℕ → ι → H) (lamSeq : ℕ → ι → H) : Prop :=
  ∀ k : ℕ,
    (∀ i, IsConsensusPrimalUpdate G S g ρ i (θSeq k) (lamSeq k i) (θSeq (k + 1) i)) ∧
      lamSeq (k + 1) = consensusDualUpdate G ρ (θSeq (k + 1)) (lamSeq k)

lemma isConsensusAdmmTrajectory_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (S : ι → Set H) (g : ι → H → ℝ)
    (ρ : ℝ) (θSeq : ℕ → ι → H) (lamSeq : ℕ → ι → H) :
    IsConsensusAdmmTrajectory G S g ρ θSeq lamSeq =
      ∀ k : ℕ,
        (∀ i, IsConsensusPrimalUpdate G S g ρ i (θSeq k) (lamSeq k i) (θSeq (k + 1) i)) ∧
          lamSeq (k + 1) = consensusDualUpdate G ρ (θSeq (k + 1)) (lamSeq k) := rfl

@[simp, grind =]
lemma isConsensusAdmmTrajectory_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {S : ι → Set H} {g : ι → H → ℝ}
    {ρ : ℝ} {θSeq lamSeq : ℕ → ι → H} :
    IsConsensusAdmmTrajectory G S g ρ θSeq lamSeq ↔
      ∀ k : ℕ,
        (∀ i, IsConsensusPrimalUpdate G S g ρ i (θSeq k) (lamSeq k i) (θSeq (k + 1) i)) ∧
          lamSeq (k + 1) = consensusDualUpdate G ρ (θSeq (k + 1)) (lamSeq k) := Iff.rfl

/-- Along any `IsConsensusAdmmTrajectory`, the total dual multiplier sum is conserved across all
iterations: `∑ i, lamSeq k i = ∑ i, lamSeq 0 i`. -/
theorem sum_lamSeq_eq_initial [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj] {S : ι → Set H} {g : ι → H → ℝ}
    {ρ : ℝ} {θSeq lamSeq : ℕ → ι → H}
    (htraj : IsConsensusAdmmTrajectory G S g ρ θSeq lamSeq) (k : ℕ) :
    ∑ i, lamSeq k i = ∑ i, lamSeq 0 i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [(htraj k).2, sum_consensusDualUpdate_eq, ih]

/-- Along any `IsConsensusAdmmTrajectory` initialized at `lamSeq 0 = 0`, the total dual multiplier
sum vanishes at every iteration. -/
theorem sum_lamSeq_eq_zero_of_init_zero [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj] {S : ι → Set H} {g : ι → H → ℝ}
    {ρ : ℝ} {θSeq lamSeq : ℕ → ι → H}
    (htraj : IsConsensusAdmmTrajectory G S g ρ θSeq lamSeq) (h0 : lamSeq 0 = 0) (k : ℕ) :
    ∑ i, lamSeq k i = 0 := by
  rw [sum_lamSeq_eq_initial htraj k, h0]
  simp

/-- Discrete Dirichlet energy identity on an undirected graph `G`:
`∑ i, ⟪θ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j)⟫_ℝ =
  (1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θ i - θ j‖ ^ 2`. -/
theorem sum_inner_neighbor_sub_eq_half_sum_norm_sq [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (θ : ι → H) :
    ∑ i, ⟪θ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j)⟫_ℝ =
      (1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θ i - θ j‖ ^ 2 := by
  have hfilter : ∀ i : ι, G.neighborFinset i = Finset.univ.filter (G.Adj i) := fun i ↦ by
    ext j; simp [SimpleGraph.mem_neighborFinset]
  have hlhs : ∑ i, ⟪θ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j)⟫_ℝ =
      ∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ i, θ i - θ j⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hswap : ∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ i, θ i - θ j⟫_ℝ =
      -∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ j, θ i - θ j⟫_ℝ := by
    simp_rw [hfilter, Finset.sum_filter, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : G.Adj j i
    · have hji : G.Adj i j := hij.symm
      simp [hij, hji, ← inner_neg_right, neg_sub]
    · have hji : ¬G.Adj i j := fun h ↦ hij h.symm
      simp [hij, hji]
  have htwice : 2 * ∑ i, ⟪θ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j)⟫_ℝ =
      ∑ i, ∑ j ∈ G.neighborFinset i, ‖θ i - θ j‖ ^ 2 := by
    calc 2 * ∑ i, ⟪θ i, ∑ j ∈ G.neighborFinset i, (θ i - θ j)⟫_ℝ
        = ∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ i, θ i - θ j⟫_ℝ +
            ∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ i, θ i - θ j⟫_ℝ := by rw [hlhs, two_mul]
      _ = ∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ i, θ i - θ j⟫_ℝ -
            ∑ i, ∑ j ∈ G.neighborFinset i, ⟪θ j, θ i - θ j⟫_ℝ := by
          rw [hswap, sub_eq_add_neg]
      _ = ∑ i, ∑ j ∈ G.neighborFinset i, ‖θ i - θ j‖ ^ 2 := by
          simp_rw [← Finset.sum_sub_distrib, ← inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Fixed-point predicate `(θStar, lamStar)` for Consensus ADMM: each `θStar i` solves the local
primal subproblem at `(θStar, lamStar i)` and `consensusDualUpdate G ρ θStar lamStar = lamStar`. -/
def IsConsensusAdmmFixedPoint [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (S : ι → Set H) (g : ι → H → ℝ)
    (ρ : ℝ) (θStar lamStar : ι → H) : Prop :=
  (∀ i, IsConsensusPrimalUpdate G S g ρ i θStar (lamStar i) (θStar i)) ∧
    consensusDualUpdate G ρ θStar lamStar = lamStar

lemma isConsensusAdmmFixedPoint_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] (S : ι → Set H) (g : ι → H → ℝ)
    (ρ : ℝ) (θStar lamStar : ι → H) :
    IsConsensusAdmmFixedPoint G S g ρ θStar lamStar =
      ((∀ i, IsConsensusPrimalUpdate G S g ρ i θStar (lamStar i) (θStar i)) ∧
        consensusDualUpdate G ρ θStar lamStar = lamStar) := rfl

@[simp, grind =]
lemma isConsensusAdmmFixedPoint_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] {S : ι → Set H} {g : ι → H → ℝ}
    {ρ : ℝ} {θStar lamStar : ι → H} :
    IsConsensusAdmmFixedPoint G S g ρ θStar lamStar ↔
      (∀ i, IsConsensusPrimalUpdate G S g ρ i θStar (lamStar i) (θStar i)) ∧
        consensusDualUpdate G ρ θStar lamStar = lamStar := Iff.rfl

/-- Every Consensus ADMM fixed point with `0 < ρ` satisfies all edgewise consensus constraints
`θStar ∈ consensusFeasibleSet G`. -/
theorem mem_consensusFeasibleSet_of_isConsensusAdmmFixedPoint [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {S : ι → Set H} {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {θStar lamStar : ι → H}
    (hfp : IsConsensusAdmmFixedPoint G S g ρ θStar lamStar) :
    θStar ∈ consensusFeasibleSet G := by
  have hsum_zero : ∀ i, ∑ j ∈ G.neighborFinset i, (θStar i - θStar j) = 0 := fun i ↦ by
    have hi := congrFun hfp.2 i
    rw [consensusDualUpdate_apply] at hi
    have hsmul : ρ • ∑ j ∈ G.neighborFinset i, (θStar i - θStar j) = 0 := by
      have h := sub_eq_zero.mpr hi
      rwa [add_sub_cancel_left] at h
    exact (smul_eq_zero.mp hsmul).resolve_left hρ.ne'
  have hdir : ∑ i, ∑ j ∈ G.neighborFinset i, ‖θStar i - θStar j‖ ^ 2 = 0 := by
    have hzero_inner : ∑ i, ⟪θStar i, ∑ j ∈ G.neighborFinset i, (θStar i - θStar j)⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hsum_zero i, inner_zero_right]
    rw [sum_inner_neighbor_sub_eq_half_sum_norm_sq] at hzero_inner
    linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hdir
  rw [mem_consensusFeasibleSet_iff]
  intro i j hj
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
    (hterm i (Finset.mem_univ i)) j hj
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))

/-- On a connected graph `G`, every Consensus ADMM fixed point with `0 < ρ` is globally constant
across all agents. -/
theorem eq_of_isConsensusAdmmFixedPoint_of_connected [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    (hG : G.Connected) {S : ι → Set H} {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {θStar lamStar : ι → H} (hfp : IsConsensusAdmmFixedPoint G S g ρ θStar lamStar) :
    ∀ i j, θStar i = θStar j :=
  (mem_consensusFeasibleSet_iff_const_of_connected hG).mp
    (mem_consensusFeasibleSet_of_isConsensusAdmmFixedPoint hρ hfp)

/-- Derivative-free variational optimality of Consensus ADMM fixed points: if `0 < ρ`, `G` is
connected, `∑ i, lamStar i = 0`, and each `g i` is convex on `S i`, then any fixed point `θStar`
minimizes `distributedObjective g` over all consensus-feasible points in `⋂ i, {θ | θ i ∈ S i}`.
-/
theorem isMinOn_distributedObjective_of_isConsensusAdmmFixedPoint [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    (hG : G.Connected) {S : ι → Set H} {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {θStar lamStar : ι → H} (hsum_lam : ∑ i, lamStar i = 0)
    (hconv : ∀ i, ConvexOn ℝ (S i) (g i))
    (hfp : IsConsensusAdmmFixedPoint G S g ρ θStar lamStar) :
    IsMinOn (distributedObjective g) {θ ∈ consensusFeasibleSet G | ∀ i, θ i ∈ S i} θStar := by
  have hStar_const : ∀ i j, θStar i = θStar j :=
    eq_of_isConsensusAdmmFixedPoint_of_connected hG hρ hfp
  intro θ hθ
  have hθ_const : ∀ i j, θ i = θ j :=
    (mem_consensusFeasibleSet_iff_const_of_connected hG).mp hθ.1
  obtain ⟨i₀⟩ := hG.nonempty
  set Δ : H := θ i₀ - θStar i₀
  have hΔ : ∀ i : ι, θ i - θStar i = Δ := fun i ↦ by rw [hθ_const i i₀, hStar_const i i₀]
  have hvar : ∀ i : ι, 0 ≤ g i (θ i) - g i (θStar i) + ⟪lamStar i, θ i - θStar i⟫_ℝ := by
    intro i
    set A : ℝ := g i (θ i) - g i (θStar i) + ⟪lamStar i, θ i - θStar i⟫_ℝ
    set B : ℝ := ρ * ((G.neighborFinset i).card : ℝ) * ‖θ i - θStar i‖ ^ 2
    have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
    by_contra hlt
    push Not at hlt
    set t : ℝ := min 1 ((-A) / (2 * (B + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    set u : H := (1 - t) • θStar i + t • θ i
    have hu_mem : u ∈ S i := (hconv i).1 (hfp.1 i).1 (hθ.2 i) (sub_nonneg.mpr ht_le_one)
      ht_pos.le (sub_add_cancel 1 t)
    have hmin_u := (hfp.1 i).2 hu_mem
    change consensusPrimalObj G g ρ i θStar (lamStar i) (θStar i) ≤
      consensusPrimalObj G g ρ i θStar (lamStar i) u at hmin_u
    have hmid_eq : ∀ j ∈ G.neighborFinset i, neighborMidpoint θStar i j = θStar i := fun j _ ↦ by
      rw [neighborMidpoint_apply, hStar_const j i, ← neighborMidpoint_apply, neighborMidpoint_self]
    have hquad_star : ∑ j ∈ G.neighborFinset i, ‖θStar i - neighborMidpoint θStar i j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hmid_eq j hj, sub_self, norm_zero, sq, mul_zero]
    have hu_diff : u - θStar i = t • (θ i - θStar i) := by
      dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel
    have hquad_u : ∑ j ∈ G.neighborFinset i, ‖u - neighborMidpoint θStar i j‖ ^ 2 =
        ((G.neighborFinset i).card : ℝ) * t ^ 2 * ‖θ i - θStar i‖ ^ 2 := by
      have hterm : ∀ j ∈ G.neighborFinset i,
          ‖u - neighborMidpoint θStar i j‖ ^ 2 = t ^ 2 * ‖θ i - θStar i‖ ^ 2 := fun j hj ↦ by
        rw [hmid_eq j hj, hu_diff, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hg_u : g i u ≤ (1 - t) * g i (θStar i) + t * g i (θ i) := by
      simpa [smul_eq_mul, u] using (hconv i).2 (hfp.1 i).1 (hθ.2 i)
        (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hu_eq : u = θStar i + t • (θ i - θStar i) := by rw [← hu_diff]; abel
    have hinner_u : ⟪lamStar i, u⟫_ℝ =
        ⟪lamStar i, θStar i⟫_ℝ + t * ⟪lamStar i, θ i - θStar i⟫_ℝ := by
      rw [hu_eq, inner_add_right, real_inner_smul_right]
    rw [consensusPrimalObj_apply, consensusPrimalObj_apply, hquad_star, hquad_u, mul_zero,
      add_zero] at hmin_u
    have hstep : 0 ≤ t * A + t ^ 2 * B := by dsimp only [A, B]; linarith
    have hdiv : 0 ≤ A + t * B :=
      nonneg_of_mul_nonneg_right (by linarith [show t * A + t ^ 2 * B = t * (A + t * B) by ring])
        ht_pos
    have htc : t * (2 * (B + 1)) ≤ -A := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  have hsum_var : 0 ≤ ∑ i, (g i (θ i) - g i (θStar i) + ⟪lamStar i, θ i - θStar i⟫_ℝ) :=
    Finset.sum_nonneg fun i _ ↦ hvar i
  have hsum_lam_inner : ∑ i, ⟪lamStar i, θ i - θStar i⟫_ℝ = 0 := by
    calc ∑ i, ⟪lamStar i, θ i - θStar i⟫_ℝ
        = ∑ i, ⟪lamStar i, Δ⟫_ℝ := Finset.sum_congr rfl fun i _ ↦ by rw [hΔ i]
      _ = ⟪∑ i, lamStar i, Δ⟫_ℝ := by rw [sum_inner]
      _ = 0 := by rw [hsum_lam, inner_zero_left]
  change distributedObjective g θStar ≤ distributedObjective g θ
  rw [distributedObjective_apply, distributedObjective_apply]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_lam_inner, add_zero] at hsum_var
  linarith

end DualConservationAndFixedPoints

/-! ### 3. Exact Edge-Auxiliary Two-Block ADMM Derivation and Ergodic Rate -/

section EdgeAuxiliaryADMM

/-- Directed edge subtype of a simple graph `G`. -/
abbrev GraphEdge {ι : Type*} (G : SimpleGraph ι) := {e : ι × ι // G.Adj e.1 e.2}

/-- Node-indexed `L²` Hilbert product space `PiLp 2 (fun _ : ι ↦ H)`. -/
abbrev NodeSpace (ι H : Type*) := PiLp 2 (fun _ : ι ↦ H)

/-- Directed-edge-indexed `L²` Hilbert product space `PiLp 2 (fun _ : GraphEdge G ↦ H)`. -/
abbrev EdgeSpace {ι : Type*} (G : SimpleGraph ι) (H : Type*) :=
  PiLp 2 (fun _ : GraphEdge G ↦ H)

/-- Coupling `L²` product space `WithLp 2 (EdgeSpace G H × EdgeSpace G H)` carrying endpoint
consensus residuals `(θ_{e.1} - z_e, θ_{e.2} - z_e)`. -/
abbrev CouplingSpace {ι : Type*} (G : SimpleGraph ι) (H : Type*) :=
  WithLp 2 (EdgeSpace G H × EdgeSpace G H)

/-- Bounded linear endpoint-evaluation operator `θ ↦ (e ↦ θ e.1.1, e ↦ θ e.1.2)` from
`NodeSpace ι H` to `CouplingSpace G H`. -/
noncomputable def edgeNodeOp {ι : Type*} (G : SimpleGraph ι)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    NodeSpace ι H →L[ℝ] CouplingSpace G H :=
  let toEdge : (GraphEdge G → H) →L[ℝ] EdgeSpace G H :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : GraphEdge G ↦ H).symm
  let fstEdge : NodeSpace ι H →L[ℝ] EdgeSpace G H :=
    toEdge.comp (ContinuousLinearMap.pi fun e : GraphEdge G ↦
      PiLp.proj 2 (fun _ : ι ↦ H) e.1.1)
  let sndEdge : NodeSpace ι H →L[ℝ] EdgeSpace G H :=
    toEdge.comp (ContinuousLinearMap.pi fun e : GraphEdge G ↦
      PiLp.proj 2 (fun _ : ι ↦ H) e.1.2)
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeSpace G H) (EdgeSpace G H)).symm :
    EdgeSpace G H × EdgeSpace G H →L[ℝ] CouplingSpace G H).comp (fstEdge.prod sndEdge)

lemma edgeNodeOp_def {ι : Type*} (G : SimpleGraph ι)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (θ : NodeSpace ι H) :
    edgeNodeOp G H θ =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun e : GraphEdge G ↦ θ.ofLp e.1.1),
         WithLp.toLp 2 (fun e : GraphEdge G ↦ θ.ofLp e.1.2)) := rfl

@[simp, grind =]
lemma edgeNodeOp_apply {ι : Type*} (G : SimpleGraph ι)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (θ : NodeSpace ι H) :
    edgeNodeOp G H θ =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun e : GraphEdge G ↦ θ.ofLp e.1.1),
         WithLp.toLp 2 (fun e : GraphEdge G ↦ θ.ofLp e.1.2)) := rfl

/-- Bounded linear edge-auxiliary operator `z ↦ (-z, -z)` from `EdgeSpace G H` to
`CouplingSpace G H`. -/
noncomputable def edgeAuxOp {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    EdgeSpace G H →L[ℝ] CouplingSpace G H :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeSpace G H) (EdgeSpace G H)).symm :
    EdgeSpace G H × EdgeSpace G H →L[ℝ] CouplingSpace G H).comp
      ((-ContinuousLinearMap.id ℝ (EdgeSpace G H)).prod
        (-ContinuousLinearMap.id ℝ (EdgeSpace G H)))

lemma edgeAuxOp_def {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (z : EdgeSpace G H) :
    edgeAuxOp G H z = WithLp.toLp 2 (-z, -z) := rfl

@[simp, grind =]
lemma edgeAuxOp_apply {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (z : EdgeSpace G H) :
    edgeAuxOp G H z = WithLp.toLp 2 (-z, -z) := rfl

/-- Node-wise aggregation of coupling multipliers `μ : CouplingSpace G H`, summing
`μ.ofLp.1 ⟨(i, j), h⟩ + μ.ofLp.2 ⟨(j, i), h.symm⟩` over `j ∈ (G.neighborFinset i).attach`. -/
def nodeDualAgg {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    {H : Type*} [AddCommMonoid H] (μ : CouplingSpace G H) (i : ι) : H :=
  ∑ j ∈ (G.neighborFinset i).attach,
    (μ.ofLp.1 ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ +
      μ.ofLp.2 ⟨(j.1, i), ((SimpleGraph.mem_neighborFinset G i j.1).mp j.2).symm⟩)

lemma nodeDualAgg_def {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    {H : Type*} [AddCommMonoid H] (μ : CouplingSpace G H) (i : ι) :
    nodeDualAgg G μ i = ∑ j ∈ (G.neighborFinset i).attach,
      (μ.ofLp.1 ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ +
        μ.ofLp.2 ⟨(j.1, i), ((SimpleGraph.mem_neighborFinset G i j.1).mp j.2).symm⟩) := rfl

@[simp, grind =]
lemma nodeDualAgg_apply {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj]
    {H : Type*} [AddCommMonoid H] (μ : CouplingSpace G H) (i : ι) :
    nodeDualAgg G μ i = ∑ j ∈ (G.neighborFinset i).attach,
      (μ.ofLp.1 ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ +
        μ.ofLp.2 ⟨(j.1, i), ((SimpleGraph.mem_neighborFinset G i j.1).mp j.2).symm⟩) := rfl

private def graphEdgeSwapEquiv {ι : Type*} (G : SimpleGraph ι) : GraphEdge G ≃ GraphEdge G where
  toFun e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  invFun e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def graphEdgeSigmaEquiv {ι : Type*} (G : SimpleGraph ι) [Fintype ι] [DecidableRel G.Adj] :
    GraphEdge G ≃ Σ i : ι, {j : ι // j ∈ G.neighborFinset i} where
  toFun e := ⟨e.1.1, ⟨e.1.2, (SimpleGraph.mem_neighborFinset G e.1.1 e.1.2).mpr e.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), (SimpleGraph.mem_neighborFinset G p.1 p.2.1).mp p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_graphEdge_swap {ι M : Type*} [Fintype ι] {G : SimpleGraph ι}
    [DecidableRel G.Adj] [AddCommMonoid M] (f : GraphEdge G → M) :
    ∑ e : GraphEdge G, f e = ∑ e : GraphEdge G, f ⟨(e.1.2, e.1.1), e.2.symm⟩ :=
  Fintype.sum_equiv (graphEdgeSwapEquiv G) _ _ fun _ ↦ rfl

private lemma sum_graphEdge_eq_sum_attach {ι M : Type*} [Fintype ι] {G : SimpleGraph ι}
    [DecidableRel G.Adj] [AddCommMonoid M] (f : GraphEdge G → M) :
    ∑ e : GraphEdge G, f e =
      ∑ i : ι, ∑ j ∈ (G.neighborFinset i).attach,
        f ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ := by
  rw [Fintype.sum_equiv (graphEdgeSigmaEquiv G) f
    (fun p ↦ f ⟨(p.1, p.2.1), (SimpleGraph.mem_neighborFinset G p.1 p.2.1).mp p.2.2⟩)
    (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.univ_eq_attach (s := G.neighborFinset i) ▸ rfl

private lemma sum_graphEdge_eq_sum_neighborFinset {ι M : Type*} [Fintype ι] {G : SimpleGraph ι}
    [DecidableRel G.Adj] [AddCommMonoid M] (φ : ι → ι → M) :
    ∑ e : GraphEdge G, φ e.1.1 e.1.2 = ∑ i : ι, ∑ j ∈ G.neighborFinset i, φ i j := by
  rw [sum_graphEdge_eq_sum_attach]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_attach (G.neighborFinset i) fun j ↦ φ i j

private lemma inner_edgeNodeOp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj] (μ : CouplingSpace G H)
    (x : NodeSpace ι H) :
    ⟪μ, edgeNodeOp G H x⟫_ℝ = ∑ i : ι, ⟪nodeDualAgg G μ i, x.ofLp i⟫_ℝ := by
  rw [WithLp.prod_inner_apply, edgeNodeOp_apply]
  change ⟪μ.ofLp.1, WithLp.toLp 2 (fun e : GraphEdge G ↦ x.ofLp e.1.1)⟫_ℝ +
      ⟪μ.ofLp.2, WithLp.toLp 2 (fun e : GraphEdge G ↦ x.ofLp e.1.2)⟫_ℝ =
    ∑ i : ι, ⟪nodeDualAgg G μ i, x.ofLp i⟫_ℝ
  simp_rw [PiLp.inner_apply]
  have h2 : ∑ e : GraphEdge G, ⟪μ.ofLp.2 e, x.ofLp e.1.2⟫_ℝ =
      ∑ e : GraphEdge G, ⟪μ.ofLp.2 ⟨(e.1.2, e.1.1), e.2.symm⟩, x.ofLp e.1.1⟫_ℝ :=
    sum_graphEdge_swap fun e ↦ ⟪μ.ofLp.2 e, x.ofLp e.1.2⟫_ℝ
  rw [h2, ← Finset.sum_add_distrib]
  simp_rw [← inner_add_left]
  rw [sum_graphEdge_eq_sum_attach]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodeDualAgg_apply, sum_inner]

private lemma inner_edgeAuxOp_of_antisymm {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {μ : CouplingSpace G H} (hμ : μ.ofLp.1 + μ.ofLp.2 = 0) (w : EdgeSpace G H) :
    ⟪μ, edgeAuxOp G H w⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply, edgeAuxOp_apply]
  have h2 : μ.ofLp.2 = -μ.ofLp.1 := eq_neg_of_add_eq_zero_right hμ
  change ⟪μ.ofLp.1, -w⟫_ℝ + ⟪μ.ofLp.2, -w⟫_ℝ = 0
  rw [h2, inner_neg_left, add_neg_cancel]

/-- Whenever `μ.ofLp.1 + μ.ofLp.2 = 0`, the node-aggregated dual multipliers sum to zero:
`∑ i, nodeDualAgg G μ i = 0`. -/
theorem sum_nodeDualAgg_eq_zero_of_antisymm {ι H : Type*} [NormedAddCommGroup H]
    {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {μ : CouplingSpace G H} (hμ : μ.ofLp.1 + μ.ofLp.2 = 0) :
    ∑ i, nodeDualAgg G μ i = 0 := by
  simp_rw [nodeDualAgg_apply, Finset.sum_add_distrib]
  have h1 : ∑ i : ι, ∑ j ∈ (G.neighborFinset i).attach,
      μ.ofLp.1 ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ =
      ∑ e : GraphEdge G, μ.ofLp.1 e :=
    (sum_graphEdge_eq_sum_attach (fun e ↦ μ.ofLp.1 e)).symm
  have h2 : ∑ i : ι, ∑ j ∈ (G.neighborFinset i).attach,
      μ.ofLp.2 ⟨(j.1, i), ((SimpleGraph.mem_neighborFinset G i j.1).mp j.2).symm⟩ =
      ∑ e : GraphEdge G, μ.ofLp.2 e := by
    rw [← sum_graphEdge_eq_sum_attach (fun e ↦ μ.ofLp.2 ⟨(e.1.2, e.1.1), e.2.symm⟩)]
    exact (sum_graphEdge_swap (fun e ↦ μ.ofLp.2 e)).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  simpa using congrArg (fun u : EdgeSpace G H ↦ u.ofLp e) hμ

/-- **Two-block ADMM `z`-subproblem equivalence**: for `0 < ρ` and antisymmetric coupling
multipliers `μ.ofLp.1 + μ.ofLp.2 = 0`, the edge-auxiliary `z`-update `ADMM.IsAdmmZMin` with zero
objective holds if and only if every directed edge auxiliary variable equals the endpoint midpoint
`neighborMidpoint x.ofLp e.1.1 e.1.2`. -/
theorem isAdmmZMin_zero_iff_midpoint {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {ρ : ℝ} (hρ : 0 < ρ) (x : NodeSpace ι H) {μ : CouplingSpace G H}
    (hμ : μ.ofLp.1 + μ.ofLp.2 = 0) (z : EdgeSpace G H) :
    ADMM.IsAdmmZMin (fun _ ↦ (0 : EReal)) (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ x μ z ↔
      ∀ e : GraphEdge G, z.ofLp e = neighborMidpoint x.ofLp e.1.1 e.1.2 := by
  let m : GraphEdge G → H := fun e ↦ neighborMidpoint x.ofLp e.1.1 e.1.2
  have hmid_orth : ∀ e : GraphEdge G, (x.ofLp e.1.1 - m e) + (x.ofLp e.1.2 - m e) = 0 :=
    fun e ↦ by dsimp only [m]; rw [neighborMidpoint_apply]; module
  have hnorm_split : ∀ w : EdgeSpace G H,
      ‖edgeNodeOp G H x + edgeAuxOp G H w - 0‖ ^ 2 =
        ∑ e : GraphEdge G, (‖x.ofLp e.1.1 - m e‖ ^ 2 + ‖x.ofLp e.1.2 - m e‖ ^ 2) +
          2 * ∑ e : GraphEdge G, ‖w.ofLp e - m e‖ ^ 2 := fun w ↦ by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(edgeNodeOp G H x + edgeAuxOp G H w).ofLp.1‖ ^ 2 +
        ‖(edgeNodeOp G H x + edgeAuxOp G H w).ofLp.2‖ ^ 2 = _
    simp only [edgeNodeOp_apply, edgeAuxOp_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
      PiLp.norm_sq_eq_of_L2, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply]
    have hedge : ∀ e : GraphEdge G,
        ‖x.ofLp e.1.1 + -w.ofLp e‖ ^ 2 + ‖x.ofLp e.1.2 + -w.ofLp e‖ ^ 2 =
          (‖x.ofLp e.1.1 - m e‖ ^ 2 + ‖x.ofLp e.1.2 - m e‖ ^ 2) + 2 * ‖w.ofLp e - m e‖ ^ 2 :=
      fun e ↦ by
        rw [show x.ofLp e.1.1 + -w.ofLp e = (x.ofLp e.1.1 - m e) + (m e - w.ofLp e) by abel,
          show x.ofLp e.1.2 + -w.ofLp e = (x.ofLp e.1.2 - m e) + (m e - w.ofLp e) by abel,
          norm_add_sq_real, norm_add_sq_real, norm_sub_rev (m e) (w.ofLp e)]
        have hdot : ⟪x.ofLp e.1.1 - m e, m e - w.ofLp e⟫_ℝ +
            ⟪x.ofLp e.1.2 - m e, m e - w.ofLp e⟫_ℝ = 0 := by
          rw [← inner_add_left, hmid_orth e, inner_zero_left]
        linarith
    rw [← Finset.sum_add_distrib]
    simp only [hedge, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ADMM.isAdmmZMin_iff]
  simp_rw [zero_add, EReal.coe_le_coe_iff, inner_edgeAuxOp_of_antisymm hμ, zero_add, hnorm_split]
  constructor
  · intro hmin e
    have hle := hmin (WithLp.toLp 2 m)
    have hrhs : ∑ e' : GraphEdge G, ‖(WithLp.toLp 2 m).ofLp e' - m e'‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [hrhs, mul_zero, add_zero] at hle
    have hsum_eq : ∑ e' : GraphEdge G, ‖z.ofLp e' - m e'‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum_eq e (Finset.mem_univ e)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm))
  · intro hz w
    have hlhs : ∑ e : GraphEdge G, ‖z.ofLp e - m e‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [hz e, sub_self, norm_zero, sq, mul_zero]
    have hrhs : 0 ≤ ∑ e : GraphEdge G, ‖w.ofLp e - m e‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hlhs]; nlinarith

/-- **Two-block ADMM dual-ascent preservation**: starting from antisymmetric multipliers
`μ.ofLp.1 + μ.ofLp.2 = 0` and midpoint edge variables `z.ofLp e = neighborMidpoint x.ofLp e.1.1
e.1.2`, `ADMM.admmDualUpdate` preserves antisymmetry `μ'.ofLp.1 + μ'.ofLp.2 = 0` and aggregates via
`nodeDualAgg` to `consensusDualUpdate G ρ x.ofLp (nodeDualAgg G μ)`. -/
theorem admmDualUpdate_antisymm_of_midpoint {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj] (ρ : ℝ)
    (x : NodeSpace ι H) {z : EdgeSpace G H} {μ : CouplingSpace G H}
    (hμ : μ.ofLp.1 + μ.ofLp.2 = 0)
    (hz : ∀ e : GraphEdge G, z.ofLp e = neighborMidpoint x.ofLp e.1.1 e.1.2) :
    let μ' := ADMM.admmDualUpdate (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ x z μ
    μ'.ofLp.1 + μ'.ofLp.2 = 0 ∧
      nodeDualAgg G μ' = consensusDualUpdate G ρ x.ofLp (nodeDualAgg G μ) := by
  dsimp only
  set μ' := ADMM.admmDualUpdate (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ x z μ
  have hμ'_1 : ∀ e : GraphEdge G,
      μ'.ofLp.1.ofLp e = μ.ofLp.1.ofLp e + (ρ * (2 : ℝ)⁻¹) • (x.ofLp e.1.1 - x.ofLp e.1.2) :=
    fun e ↦ by
      dsimp only [μ']
      rw [ADMM.admmDualUpdate_def, sub_zero, edgeNodeOp_apply, edgeAuxOp_apply]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, PiLp.add_apply,
        PiLp.smul_apply, WithLp.ofLp_neg, Pi.neg_apply]
      rw [hz e, neighborMidpoint_apply]; module
  have hμ'_2 : ∀ e : GraphEdge G,
      μ'.ofLp.2.ofLp e = μ.ofLp.2.ofLp e - (ρ * (2 : ℝ)⁻¹) • (x.ofLp e.1.1 - x.ofLp e.1.2) :=
    fun e ↦ by
      dsimp only [μ']
      rw [ADMM.admmDualUpdate_def, sub_zero, edgeNodeOp_apply, edgeAuxOp_apply]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
        PiLp.smul_apply, WithLp.ofLp_neg, Pi.neg_apply]
      rw [hz e, neighborMidpoint_apply]; module
  refine ⟨?_, ?_⟩
  · ext e
    have hμe := congrArg (fun u : EdgeSpace G H ↦ u.ofLp e) hμ
    simp only [PiLp.add_apply, PiLp.zero_apply] at hμe ⊢
    rw [hμ'_1 e, hμ'_2 e, show μ.ofLp.1.ofLp e + (ρ * 2⁻¹) • (x.ofLp e.1.1 - x.ofLp e.1.2) +
        (μ.ofLp.2.ofLp e - (ρ * 2⁻¹) • (x.ofLp e.1.1 - x.ofLp e.1.2)) =
      (μ.ofLp.1.ofLp e + μ.ofLp.2.ofLp e) by abel, hμe]
  · ext i
    rw [nodeDualAgg_apply, consensusDualUpdate_apply, nodeDualAgg_apply]
    have hterm : ∀ j ∈ (G.neighborFinset i).attach,
        (μ'.ofLp.1 ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ +
          μ'.ofLp.2 ⟨(j.1, i), ((SimpleGraph.mem_neighborFinset G i j.1).mp j.2).symm⟩) =
        (μ.ofLp.1 ⟨(i, j.1), (SimpleGraph.mem_neighborFinset G i j.1).mp j.2⟩ +
          μ.ofLp.2 ⟨(j.1, i), ((SimpleGraph.mem_neighborFinset G i j.1).mp j.2).symm⟩) +
          ρ • (x.ofLp i - x.ofLp j.1) := fun j hj ↦ by
      rw [hμ'_1, hμ'_2]
      module
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_attach
      (G.neighborFinset i) fun j ↦ ρ • (x.ofLp i - x.ofLp j), ← Finset.smul_sum]

/-- **Two-block ADMM `x`-subproblem equivalence**: when `z.ofLp e = neighborMidpoint θ_cur e.1.1
e.1.2`, minimizing the global two-block ADMM `x`-subproblem `ADMM.IsAdmmXMin` decouples across
agents into the exact Consensus ADMM primal updates `IsConsensusPrimalUpdate G (fun _ ↦ Set.univ)`
with multiplier `nodeDualAgg G μ i` and penalty coefficient `ρ`. -/
theorem isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    (g : ι → H → ℝ) (ρ : ℝ) (θ_cur : ι → H) {z : EdgeSpace G H}
    (hz : ∀ e : GraphEdge G, z.ofLp e = neighborMidpoint θ_cur e.1.1 e.1.2)
    (μ : CouplingSpace G H) (xNext : NodeSpace ι H) :
    ADMM.IsAdmmXMin (fun x ↦ distributedObjective g x.ofLp)
        (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ z μ xNext ↔
      ∀ i, IsConsensusPrimalUpdate G (fun _ ↦ Set.univ) g ρ i θ_cur (nodeDualAgg G μ i)
        (xNext.ofLp i) := by
  classical
  have hobj_eq : ∀ y : NodeSpace ι H,
      distributedObjective g y.ofLp + ⟪μ, edgeNodeOp G H y⟫_ℝ +
          (ρ / 2) * ‖edgeNodeOp G H y + edgeAuxOp G H z - 0‖ ^ 2 =
        ∑ i : ι, consensusPrimalObj G g ρ i θ_cur (nodeDualAgg G μ i) (y.ofLp i) := by
    intro y
    have hnorm : ‖edgeNodeOp G H y + edgeAuxOp G H z - 0‖ ^ 2 =
        2 * ∑ i : ι, ∑ j ∈ G.neighborFinset i, ‖y.ofLp i - neighborMidpoint θ_cur i j‖ ^ 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(edgeNodeOp G H y + edgeAuxOp G H z).ofLp.1‖ ^ 2 +
          ‖(edgeNodeOp G H y + edgeAuxOp G H z).ofLp.2‖ ^ 2 = _
      have hc1 : ∀ e : GraphEdge G,
          (edgeNodeOp G H y + edgeAuxOp G H z).ofLp.1.ofLp e = y.ofLp e.1.1 - z.ofLp e :=
        fun e ↦ by simp [sub_eq_add_neg]
      have hc2 : ∀ e : GraphEdge G,
          (edgeNodeOp G H y + edgeAuxOp G H z).ofLp.2.ofLp e = y.ofLp e.1.2 - z.ofLp e :=
        fun e ↦ by simp [sub_eq_add_neg]
      simp_rw [PiLp.norm_sq_eq_of_L2, hc1, hc2]
      have h1 : ∑ e : GraphEdge G, ‖y.ofLp e.1.1 - z.ofLp e‖ ^ 2 =
          ∑ e : GraphEdge G, ‖y.ofLp e.1.1 - neighborMidpoint θ_cur e.1.1 e.1.2‖ ^ 2 :=
        Finset.sum_congr rfl fun e _ ↦ by rw [hz e]
      have h2 : ∑ e : GraphEdge G, ‖y.ofLp e.1.2 - z.ofLp e‖ ^ 2 =
          ∑ e : GraphEdge G, ‖y.ofLp e.1.1 - neighborMidpoint θ_cur e.1.1 e.1.2‖ ^ 2 := by
        rw [sum_graphEdge_swap (fun e ↦ ‖y.ofLp e.1.2 - z.ofLp e‖ ^ 2)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hz ⟨(e.1.2, e.1.1), e.2.symm⟩, neighborMidpoint_comm]
      rw [h1, h2, ← two_mul,
        sum_graphEdge_eq_sum_neighborFinset (fun a b ↦ ‖y.ofLp a - neighborMidpoint θ_cur a b‖ ^ 2)]
    rw [distributedObjective_apply, inner_edgeNodeOp, hnorm]
    simp_rw [consensusPrimalObj_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [ADMM.isAdmmXMin_iff]
  simp_rw [hobj_eq, isConsensusPrimalUpdate_iff, and_iff_right (Set.mem_univ _)]
  constructor
  · intro hmin i w _
    let y : NodeSpace ι H := WithLp.toLp 2 (Function.update xNext.ofLp i w)
    have hle := hmin y
    have hsplit : ∀ f : NodeSpace ι H,
        ∑ j : ι, consensusPrimalObj G g ρ j θ_cur (nodeDualAgg G μ j) (f.ofLp j) =
          consensusPrimalObj G g ρ i θ_cur (nodeDualAgg G μ i) (f.ofLp i) +
            ∑ j ∈ Finset.univ.erase i,
              consensusPrimalObj G g ρ j θ_cur (nodeDualAgg G μ j) (f.ofLp j) := fun f ↦
      (Finset.add_sum_erase Finset.univ
        (fun j ↦ consensusPrimalObj G g ρ j θ_cur (nodeDualAgg G μ j) (f.ofLp j))
        (Finset.mem_univ i)).symm
    have herase : ∑ j ∈ Finset.univ.erase i,
        consensusPrimalObj G g ρ j θ_cur (nodeDualAgg G μ j) (y.ofLp j) =
        ∑ j ∈ Finset.univ.erase i,
          consensusPrimalObj G g ρ j θ_cur (nodeDualAgg G μ j) (xNext.ofLp j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [y, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsplit xNext, hsplit y, herase, show y.ofLp i = w by simp [y]] at hle
    exact le_of_add_le_add_right hle
  · intro hmin y
    exact Finset.sum_le_sum fun i _ ↦ hmin i (Set.mem_univ (y.ofLp i))

/-- `1`-shifted `K`-step ergodic average of a Consensus ADMM primal sequence `θSeq : ℕ → ι → H`.
-/
noncomputable def consensusErgodicAvg {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
    (θSeq : ℕ → ι → H) (K : ℕ) (i : ι) : H :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, θSeq (k + 1) i

lemma consensusErgodicAvg_def {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
    (θSeq : ℕ → ι → H) (K : ℕ) (i : ι) :
    consensusErgodicAvg θSeq K i = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, θSeq (k + 1) i := rfl

@[simp, grind =]
lemma consensusErgodicAvg_apply {ι H : Type*} [AddCommMonoid H] [Module ℝ H]
    (θSeq : ℕ → ι → H) (K : ℕ) (i : ι) :
    consensusErgodicAvg θSeq K i = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, θSeq (k + 1) i := rfl

private lemma toLp_consensusErgodicAvg_eq_ergodicAvg {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (θSeq : ℕ → ι → H) (K : ℕ) :
    (WithLp.toLp 2 (consensusErgodicAvg θSeq K) : NodeSpace ι H) =
      ADMM.ergodicAvg (fun k ↦ (WithLp.toLp 2 (θSeq k) : NodeSpace ι H)) K := by
  ext i
  rw [ADMM.ergodicAvg_def]
  simp only [consensusErgodicAvg_apply, PiLp.smul_apply]
  change (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, θSeq (k + 1) i =
    (K : ℝ)⁻¹ • (∑ k ∈ Finset.range K, (WithLp.toLp 2 (θSeq (k + 1)) : NodeSpace ι H)).ofLp i
  have hsum : (∑ k ∈ Finset.range K, (WithLp.toLp 2 (θSeq (k + 1)) : NodeSpace ι H)).ofLp i =
      ∑ k ∈ Finset.range K, θSeq (k + 1) i := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, WithLp.ofLp_add, Pi.add_apply, ih,
          WithLp.ofLp_toLp]
  rw [hsum]

private lemma toLp_midpoint_ergodicAvg_eq_ergodicAvg {ι H : Type*} {G : SimpleGraph ι}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (θSeq : ℕ → ι → H) (K : ℕ) :
    (WithLp.toLp 2 (fun e : GraphEdge G ↦
        neighborMidpoint (consensusErgodicAvg θSeq K) e.1.1 e.1.2) : EdgeSpace G H) =
      ADMM.ergodicAvg (fun k ↦ (WithLp.toLp 2 (fun e : GraphEdge G ↦
        neighborMidpoint (θSeq k) e.1.1 e.1.2) : EdgeSpace G H)) K := by
  ext e
  rw [ADMM.ergodicAvg_def]
  simp only [PiLp.smul_apply]
  have hsum_mid : (∑ k ∈ Finset.range K, (WithLp.toLp 2 (fun e' : GraphEdge G ↦
      neighborMidpoint (θSeq (k + 1)) e'.1.1 e'.1.2) : EdgeSpace G H)).ofLp e =
      ∑ k ∈ Finset.range K, neighborMidpoint (θSeq (k + 1)) e.1.1 e.1.2 := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, WithLp.ofLp_add, Pi.add_apply, ih,
          WithLp.ofLp_toLp]
  change neighborMidpoint (consensusErgodicAvg θSeq K) e.1.1 e.1.2 =
    (K : ℝ)⁻¹ • (∑ k ∈ Finset.range K, (WithLp.toLp 2 (fun e' : GraphEdge G ↦
      neighborMidpoint (θSeq (k + 1)) e'.1.1 e'.1.2) : EdgeSpace G H)).ofLp e
  rw [hsum_mid, neighborMidpoint_apply, consensusErgodicAvg_apply, consensusErgodicAvg_apply,
    ← smul_add, smul_smul, mul_comm (2 : ℝ)⁻¹ (K : ℝ)⁻¹, ← smul_smul, ← Finset.sum_add_distrib]
  simp_rw [neighborMidpoint_apply, ← Finset.smul_sum]

/-- Exact norm-squared identity for the edge-coupling consensus residual of an arbitrary
assignment `θ : ι → H`: `‖edgeNodeOp G H θ + edgeAuxOp G H (mid θ)‖ ^ 2 =
(1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θ i - θ j‖ ^ 2`. -/
theorem norm_sq_consensusEdgeResidual {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj] (θ : ι → H) :
    ‖edgeNodeOp G H (WithLp.toLp 2 θ) +
        edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦
          neighborMidpoint θ e.1.1 e.1.2)‖ ^ 2 =
      (1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θ i - θ j‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(edgeNodeOp G H (WithLp.toLp 2 θ) + edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦
      neighborMidpoint θ e.1.1 e.1.2)).ofLp.1‖ ^ 2 +
    ‖(edgeNodeOp G H (WithLp.toLp 2 θ) + edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦
      neighborMidpoint θ e.1.1 e.1.2)).ofLp.2‖ ^ 2 = _
  have hc1 : ∀ e : GraphEdge G,
      (edgeNodeOp G H (WithLp.toLp 2 θ) + edgeAuxOp G H (WithLp.toLp 2 fun e' : GraphEdge G ↦
        neighborMidpoint θ e'.1.1 e'.1.2)).ofLp.1.ofLp e =
        (2 : ℝ)⁻¹ • (θ e.1.1 - θ e.1.2) := fun e ↦ by
    simp only [edgeNodeOp_apply, edgeAuxOp_apply, WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply,
      WithLp.ofLp_neg, Pi.neg_apply, neighborMidpoint_apply]
    module
  have hc2 : ∀ e : GraphEdge G,
      (edgeNodeOp G H (WithLp.toLp 2 θ) + edgeAuxOp G H (WithLp.toLp 2 fun e' : GraphEdge G ↦
        neighborMidpoint θ e'.1.1 e'.1.2)).ofLp.2.ofLp e =
        (-(2 : ℝ)⁻¹) • (θ e.1.1 - θ e.1.2) := fun e ↦ by
    simp only [edgeNodeOp_apply, edgeAuxOp_apply, WithLp.ofLp_add, Prod.snd_add, PiLp.add_apply,
      WithLp.ofLp_neg, Pi.neg_apply, neighborMidpoint_apply]
    module
  simp_rw [PiLp.norm_sq_eq_of_L2, hc1, hc2, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), mul_pow, ← Finset.mul_sum,
    sum_graphEdge_eq_sum_neighborFinset (fun a b ↦ ‖θ a - θ b‖ ^ 2)]
  ring

private lemma convexOn_nodeSpace_distributedObjective {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ι → H → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x : NodeSpace ι H ↦ distributedObjective g x.ofLp) := by
  have hfun : (fun x : NodeSpace ι H ↦ distributedObjective g x.ofLp) =
      fun x ↦ ∑ i, (g i ∘ (PiLp.proj 2 (fun _ : ι ↦ H) i : NodeSpace ι H →L[ℝ] H).toLinearMap)
        x := by
    ext x; rw [distributedObjective_apply]; rfl
  rw [hfun]
  exact convexOn_sum_finset convex_univ fun i _ ↦ (hconv i).comp_linearMap _

private lemma exists_lifted_admm_traj {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {g : ι → H → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {θSeq lamSeq : ℕ → ι → H}
    (htraj : IsConsensusAdmmTrajectory G (fun _ ↦ Set.univ) g ρ θSeq lamSeq)
    (hlam0 : lamSeq 0 = 0) :
    let x : ℕ → NodeSpace ι H := fun k ↦ WithLp.toLp 2 (θSeq k)
    let z : ℕ → EdgeSpace G H := fun k ↦
      WithLp.toLp 2 fun e : GraphEdge G ↦ neighborMidpoint (θSeq k) e.1.1 e.1.2
    ∃ μ : ℕ → CouplingSpace G H,
      μ 0 = 0 ∧
      (∀ k, (μ k).ofLp.1 + (μ k).ofLp.2 = 0 ∧ nodeDualAgg G (μ k) = lamSeq k) ∧
      ADMM.IsInexactAdmmTraj (fun u : NodeSpace ι H ↦ distributedObjective g u.ofLp)
        (fun _ ↦ (0 : EReal)) (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ x z z (fun _ ↦ 0) μ := by
  dsimp only
  set x : ℕ → NodeSpace ι H := fun k ↦ WithLp.toLp 2 (θSeq k)
  set z : ℕ → EdgeSpace G H := fun k ↦
    WithLp.toLp 2 fun e : GraphEdge G ↦ neighborMidpoint (θSeq k) e.1.1 e.1.2
  let μ : ℕ → CouplingSpace G H := Nat.rec 0 fun k μk ↦
    ADMM.admmDualUpdate (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ (x (k + 1)) (z (k + 1)) μk
  have hinv : ∀ k, (μ k).ofLp.1 + (μ k).ofLp.2 = 0 ∧ nodeDualAgg G (μ k) = lamSeq k := by
    intro k
    induction k with
    | zero =>
        refine ⟨by simp [μ], ?_⟩
        ext i; simp [μ, nodeDualAgg_apply, hlam0]
    | succ k ih =>
        have hz_succ : ∀ e : GraphEdge G,
            (z (k + 1)).ofLp e = neighborMidpoint (x (k + 1)).ofLp e.1.1 e.1.2 := fun _ ↦ rfl
        have hstep := admmDualUpdate_antisymm_of_midpoint ρ (x (k + 1)) ih.1 hz_succ
        refine ⟨hstep.1, ?_⟩
        change nodeDualAgg G (ADMM.admmDualUpdate (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ
          (x (k + 1)) (z (k + 1)) (μ k)) = lamSeq (k + 1)
        rw [hstep.2, ih.2, (htraj k).2]
  refine ⟨μ, rfl, hinv, fun k ↦ ?_⟩
  have hx_min : ADMM.IsAdmmXMin (fun u : NodeSpace ι H ↦ distributedObjective g u.ofLp)
      (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ (z k) (μ k) (x (k + 1)) := by
    rw [isAdmmXMin_iff_forall_isConsensusPrimalUpdate_univ g ρ (θSeq k) (fun _ ↦ rfl)]
    intro i; rw [(hinv k).2]; exact (htraj k).1 i
  have hz_min : ADMM.IsInexactZUpdate (fun _ : EdgeSpace G H ↦ (0 : EReal))
      (edgeNodeOp G H) (edgeAuxOp G H) 0 ρ (x (k + 1)) (μ k) 0 (z (k + 1)) (z (k + 1)) := by
    rw [ADMM.isInexactZUpdate_zero_err]
    refine ⟨?_, rfl⟩
    rw [isAdmmZMin_zero_iff_midpoint hρ (x (k + 1)) (hinv k).1 (z (k + 1))]
    intro _; rfl
  exact ⟨hx_min, hz_min, rfl⟩

private lemma convex_zero_ereal_epigraph {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    Convex ℝ {p : E × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
  rw [show {p : E × ℝ | (0 : EReal) ≤ (p.2 : EReal)} = Set.univ ×ˢ Set.Ici (0 : ℝ)
    by ext p; simp [Set.mem_ofPred_eq, Set.mem_prod, EReal.coe_nonneg]]
  exact convex_univ.prod (convex_Ici 0)

private lemma norm_sq_edgeAuxOp_midpoint_sub {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    (θ₀ : ι → H) (zStar : H) :
    ‖edgeAuxOp G H ((WithLp.toLp 2 fun e : GraphEdge G ↦
        neighborMidpoint θ₀ e.1.1 e.1.2) - WithLp.toLp 2 (fun _ : GraphEdge G ↦ zStar))‖ ^ 2 =
      2 * ∑ i, ∑ j ∈ G.neighborFinset i, ‖neighborMidpoint θ₀ i j - zStar‖ ^ 2 := by
  rw [edgeAuxOp_apply, WithLp.prod_norm_sq_eq_of_L2]
  change ‖-((WithLp.toLp 2 fun e : GraphEdge G ↦
        neighborMidpoint θ₀ e.1.1 e.1.2) - WithLp.toLp 2 (fun _ ↦ zStar))‖ ^ 2 +
      ‖-((WithLp.toLp 2 fun e : GraphEdge G ↦
        neighborMidpoint θ₀ e.1.1 e.1.2) - WithLp.toLp 2 (fun _ ↦ zStar))‖ ^ 2 = _
  simp only [norm_neg, ← two_mul, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
  rw [sum_graphEdge_eq_sum_neighborFinset (fun a b ↦ ‖neighborMidpoint θ₀ a b - zStar‖ ^ 2)]

private lemma ergodic_residual_eq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj] (θSeq : ℕ → ι → H) (K : ℕ) :
    edgeNodeOp G H (ADMM.ergodicAvg (fun k ↦ (WithLp.toLp 2 (θSeq k) : NodeSpace ι H)) K) +
        edgeAuxOp G H (ADMM.ergodicAvg (fun k ↦ (WithLp.toLp 2 fun e : GraphEdge G ↦
          neighborMidpoint (θSeq k) e.1.1 e.1.2 : EdgeSpace G H)) K) - 0 =
      edgeNodeOp G H (WithLp.toLp 2 (consensusErgodicAvg θSeq K)) +
        edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦
          neighborMidpoint (consensusErgodicAvg θSeq K) e.1.1 e.1.2) := by
  rw [sub_zero, ← toLp_consensusErgodicAvg_eq_ergodicAvg, ← toLp_midpoint_ergodicAvg_eq_ergodicAvg]

/-- **Ergodic `O(1 / K)` telescoping bound for Consensus ADMM** derived directly from
`ADMM.ergodic_telescoping_le` via the edge-auxiliary two-block ADMM equivalence: for `0 < ρ`,
convex `g i` on `Set.univ`, `lamSeq 0 = 0`, any reference consensus point `zStar : H`, and `0 < K`,
the ergodic average `θBar := consensusErgodicAvg θSeq K` satisfies both the direct objective gap
bound `(ρ / (2 * K)) * initDist` and the test-multiplier variational bound for every
`μ : CouplingSpace G H`. -/
theorem consensusAdmm_ergodic_telescoping_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {g : ι → H → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (g i)) {ρ : ℝ} (hρ : 0 < ρ)
    {θSeq lamSeq : ℕ → ι → H}
    (htraj : IsConsensusAdmmTrajectory G (fun _ ↦ Set.univ) g ρ θSeq lamSeq)
    (hlam0 : lamSeq 0 = 0) (zStar : H) {K : ℕ} (hK : 0 < K) :
    let θBar : ι → H := consensusErgodicAvg θSeq K
    let res : CouplingSpace G H :=
      edgeNodeOp G H (WithLp.toLp 2 θBar) +
        edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦ neighborMidpoint θBar e.1.1 e.1.2)
    let initDist : ℝ :=
      2 * ∑ i, ∑ j ∈ G.neighborFinset i, ‖neighborMidpoint (θSeq 0) i j - zStar‖ ^ 2
    (distributedObjective g θBar - ∑ i, g i zStar ≤
        (ρ / (2 * (K : ℝ))) * initDist) ∧
      (∀ μ : CouplingSpace G H,
        distributedObjective g θBar - ∑ i, g i zStar + ⟪μ, res⟫_ℝ ≤
          ((1 / (2 * ρ)) * ‖μ‖ ^ 2 + (ρ / 2) * initDist) / (K : ℝ)) := by
  dsimp only
  set θBar : ι → H := consensusErgodicAvg θSeq K
  set res : CouplingSpace G H :=
    edgeNodeOp G H (WithLp.toLp 2 θBar) +
      edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦ neighborMidpoint θBar e.1.1 e.1.2)
  set initDist : ℝ :=
    2 * ∑ i, ∑ j ∈ G.neighborFinset i, ‖neighborMidpoint (θSeq 0) i j - zStar‖ ^ 2
  set z : ℕ → EdgeSpace G H := fun k ↦
    WithLp.toLp 2 fun e : GraphEdge G ↦ neighborMidpoint (θSeq k) e.1.1 e.1.2
  obtain ⟨μSeq, hμ0, _, hadmm_traj⟩ := exists_lifted_admm_traj hρ htraj hlam0
  set xStar : NodeSpace ι H := WithLp.toLp 2 (fun _ ↦ zStar)
  set zStarEdge : EdgeSpace G H := WithLp.toLp 2 (fun _ ↦ zStar)
  have hfeas : edgeNodeOp G H xStar + edgeAuxOp G H zStarEdge = 0 :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by ext e; simp [xStar, zStarEdge]) (by ext e; simp [xStar, zStarEdge])
  have htele : ∀ μ : CouplingSpace G H,
      distributedObjective g θBar - ∑ i, g i zStar + ⟪μ, res⟫_ℝ ≤
        ((1 / (2 * ρ)) * ‖μ‖ ^ 2 + (ρ / 2) * initDist) / (K : ℝ) := fun μ ↦ by
    have hbound := ADMM.ergodic_telescoping_le hρ (convexOn_nodeSpace_distributedObjective hconv)
      convex_zero_ereal_epigraph (fun _ ↦ EReal.zero_ne_bot) hadmm_traj hfeas EReal.zero_ne_top μ
      hK
    have hfxBar : distributedObjective g
        (ADMM.ergodicAvg (fun k ↦ (WithLp.toLp 2 (θSeq k) : NodeSpace ι H)) K).ofLp =
        distributedObjective g θBar := by rw [← toLp_consensusErgodicAvg_eq_ergodicAvg]
    have hfxStar : distributedObjective g xStar.ofLp = ∑ i, g i zStar := by
      rw [distributedObjective_apply]
    have herr_zero : ∑ k ∈ Finset.range K,
        ⟪μSeq (k + 1) - μ + ρ • edgeAuxOp G H (z (k + 1) - zStarEdge),
          edgeAuxOp G H 0⟫_ℝ = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
    rw [ergodic_residual_eq, hfxBar, hfxStar, EReal.toReal_zero, sub_zero, add_zero, hμ0, zero_sub,
      norm_neg, norm_sq_edgeAuxOp_midpoint_sub, herr_zero, add_zero] at hbound
    exact hbound
  refine ⟨?_, htele⟩
  have h0 := htele 0
  rw [inner_zero_left, norm_zero, sq, mul_zero, mul_zero, zero_add, add_zero] at h0
  exact h0.trans_eq (by ring)

/-- Lifting criterion for an `ADMM.IsAdmmSaddlePoint` in the edge-auxiliary formulation from
antisymmetric edge multipliers `μStar.ofLp.1 + μStar.ofLp.2 = 0` and local KKT subgradient
inequalities `g i zStar ≤ g i w + ⟪nodeDualAgg G μStar i, w - zStar⟫_ℝ`. -/
theorem isAdmmSaddlePoint_of_antisymm_subgrad {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {g : ι → H → ℝ} (zStar : H) {μStar : CouplingSpace G H}
    (hμ : μStar.ofLp.1 + μStar.ofLp.2 = 0)
    (hkkt : ∀ i (w : H), g i zStar ≤ g i w + ⟪nodeDualAgg G μStar i, w - zStar⟫_ℝ) :
    ADMM.IsAdmmSaddlePoint (fun u : NodeSpace ι H ↦ (distributedObjective g u.ofLp : EReal))
      (fun _ : EdgeSpace G H ↦ (0 : EReal)) (edgeNodeOp G H) (edgeAuxOp G H) 0
      (WithLp.toLp 2 fun _ ↦ zStar) (WithLp.toLp 2 fun _ ↦ zStar) μStar := by
  set xStar : NodeSpace ι H := WithLp.toLp 2 fun _ ↦ zStar
  set zStarEdge : EdgeSpace G H := WithLp.toLp 2 fun _ ↦ zStar
  have hfeas : edgeNodeOp G H xStar + edgeAuxOp G H zStarEdge = 0 :=
    WithLp.ofLp_injective 2 <| Prod.ext
      (by ext e; simp [xStar, zStarEdge]) (by ext e; simp [xStar, zStarEdge])
  rw [ADMM.isAdmmSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun x z ↦ ?_⟩
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
  · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def, add_zero, sub_zero,
      inner_add_right, inner_edgeAuxOp_of_antisymm hμ, add_zero, inner_edgeNodeOp,
      ← EReal.coe_add, EReal.coe_le_coe_iff, distributedObjective_apply, distributedObjective_apply]
    simp only [xStar]
    have hsum_lam_z : ∑ i : ι, ⟪nodeDualAgg G μStar i, zStar⟫_ℝ = 0 := by
      rw [← sum_inner, sum_nodeDualAgg_eq_zero_of_antisymm hμ, inner_zero_left]
    have hsum_kkt : ∑ i : ι, g i zStar ≤
        ∑ i : ι, (g i (x.ofLp i) + ⟪nodeDualAgg G μStar i, x.ofLp i - zStar⟫_ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hkkt i (x.ofLp i)
    simp_rw [Finset.sum_add_distrib, inner_sub_right, Finset.sum_sub_distrib, hsum_lam_z]
      at hsum_kkt
    linarith

/-- **Full `O(1 / K)` ergodic convergence rate of Consensus ADMM** given a KKT saddle-point
edge multiplier `μStar : CouplingSpace G H` at consensus optimum `zStar`: bounds the Lagrangian
optimality gap, the edgewise consensus residual `√((1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i,
‖θBar i - θBar j‖ ^ 2)`, and the absolute objective gap `|distributedObjective g θBar - ∑ i, g i
zStar|` by explicit `O(1 / K)` constants via `ADMM.exact_admm_ergodic_rate`. -/
theorem consensusAdmm_ergodic_rate_of_saddle {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SimpleGraph ι} [Fintype ι] [DecidableRel G.Adj]
    {g : ι → H → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (g i)) {ρ : ℝ} (hρ : 0 < ρ)
    {θSeq lamSeq : ℕ → ι → H}
    (htraj : IsConsensusAdmmTrajectory G (fun _ ↦ Set.univ) g ρ θSeq lamSeq)
    (hlam0 : lamSeq 0 = 0) (zStar : H) {μStar : CouplingSpace G H}
    (hμStar : μStar.ofLp.1 + μStar.ofLp.2 = 0)
    (hkkt : ∀ i (w : H), g i zStar ≤ g i w + ⟪nodeDualAgg G μStar i, w - zStar⟫_ℝ)
    {K : ℕ} (hK : 0 < K) :
    let θBar : ι → H := consensusErgodicAvg θSeq K
    let initDist : ℝ :=
      2 * ∑ i, ∑ j ∈ G.neighborFinset i, ‖neighborMidpoint (θSeq 0) i j - zStar‖ ^ 2
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖μStar‖ ^ 2 + (ρ / 2) * initDist
    let D₀Plus : ℝ := (1 / (2 * ρ)) * (‖μStar‖ + 1) ^ 2 + (ρ / 2) * initDist
    let resNorm : ℝ := √((1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θBar i - θBar j‖ ^ 2)
    let gap : ℝ :=
      distributedObjective g θBar - ∑ i, g i zStar +
        ⟪μStar, edgeNodeOp G H (WithLp.toLp 2 θBar) +
          edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦
            neighborMidpoint θBar e.1.1 e.1.2)⟫_ℝ
    (0 ≤ gap ∧ gap ≤ D₀ / (K : ℝ)) ∧
      resNorm ≤ D₀Plus / (K : ℝ) ∧
      |distributedObjective g θBar - ∑ i, g i zStar| ≤ (D₀ + ‖μStar‖ * D₀Plus) / (K : ℝ) := by
  dsimp only
  set θBar : ι → H := consensusErgodicAvg θSeq K
  set res : CouplingSpace G H :=
    edgeNodeOp G H (WithLp.toLp 2 θBar) +
      edgeAuxOp G H (WithLp.toLp 2 fun e : GraphEdge G ↦ neighborMidpoint θBar e.1.1 e.1.2)
  obtain ⟨μSeq, hμ0, _, hadmm_traj⟩ := exists_lifted_admm_traj hρ htraj hlam0
  have hrate := ADMM.exact_admm_ergodic_rate hρ (convexOn_nodeSpace_distributedObjective hconv)
    convex_zero_ereal_epigraph (fun _ ↦ EReal.zero_ne_bot) ⟨0, EReal.zero_ne_top⟩ hadmm_traj
    (fun _ ↦ rfl) (isAdmmSaddlePoint_of_antisymm_subgrad zStar hμStar hkkt) hK
  have hres_norm : ‖res‖ =
      √((1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θBar i - θBar j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg res), norm_sq_consensusEdgeResidual]
  have hfxBar : distributedObjective g
      (ADMM.ergodicAvg (fun k ↦ (WithLp.toLp 2 (θSeq k) : NodeSpace ι H)) K).ofLp =
      distributedObjective g θBar := by rw [← toLp_consensusErgodicAvg_eq_ergodicAvg]
  have hfxStar : distributedObjective g (WithLp.toLp 2 fun _ : ι ↦ zStar).ofLp =
      ∑ i, g i zStar := by rw [distributedObjective_apply]
  rw [ergodic_residual_eq, hres_norm, hfxBar, hfxStar, EReal.toReal_zero, add_zero, sub_zero, hμ0,
    zero_sub, norm_neg, norm_sq_edgeAuxOp_midpoint_sub] at hrate
  obtain ⟨_, ⟨hgap_nonneg, hgap_le⟩, hres_le, hobj_le⟩ := hrate
  refine ⟨⟨?_, ?_⟩, hres_le, hobj_le.trans_eq (by ring)⟩
  · linarith
  · linarith

/-- Concrete non-vacuity witness on the complete two-agent graph `⊤ : SimpleGraph (Fin 2)` over
`EuclideanSpace ℝ (Fin 1)` with `g i z = (1 / 2) * ‖z - c i‖ ^ 2` (`c 0 = 0`, `c 1 = 2`),
penalty `ρ = 1`, and zero initialization `(θSeq 0, lamSeq 0) = (0, 0)`: constructs an explicit
infinite-horizon `IsConsensusAdmmTrajectory`, verifies the optimal KKT fixed point at
`zStar = 1`, and certifies the `O(1 / K)` ergodic objective and consensus residual rates. -/
theorem fin2_consensusAdmm_ergodic_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i z ↦ (1 / 2) * ‖z - c i‖ ^ 2
    let zStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let lamStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1
    IsConsensusAdmmFixedPoint G (fun _ ↦ Set.univ) g 1 (fun _ ↦ zStar) lamStar ∧
      ∃ θSeq lamSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1),
        θSeq 0 = 0 ∧ lamSeq 0 = 0 ∧
        IsConsensusAdmmTrajectory G (fun _ ↦ Set.univ) g 1 θSeq lamSeq ∧
        ∀ {K : ℕ}, 0 < K →
          let θBar := consensusErgodicAvg θSeq K
          √((1 / 2) * ∑ i, ∑ j ∈ G.neighborFinset i, ‖θBar i - θBar j‖ ^ 2) ≤
            (4 : ℝ) / (K : ℝ) ∧
          |distributedObjective g θBar - ∑ i, g i zStar| ≤ (13 / 2 : ℝ) / (K : ℝ) := by
  intro G c g zStar lamStar
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ^ 2 = (w 0) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hnb0 : G.neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp [G]
  have hnb1 : G.neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp [G]
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hfp : IsConsensusAdmmFixedPoint G (fun _ ↦ Set.univ) g 1 (fun _ ↦ zStar) lamStar := by
    rw [isConsensusAdmmFixedPoint_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [isConsensusPrimalUpdate_sqDist_iff G c zero_le_one i (fun _ ↦ zStar) (lamStar i)]
      rcases hfin2 i with rfl | rfl
      · rw [hnb0]; simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton]
        ext k; rcases Fin.eq_zero k with rfl; simp [c, lamStar, zStar]; norm_num
      · rw [hnb1]; simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton]
        ext k; rcases Fin.eq_zero k with rfl; simp [c, lamStar, zStar]; norm_num
    · ext i k
      rcases Fin.eq_zero k with rfl
      rcases hfin2 i with rfl | rfl <;> simp [consensusDualUpdate_apply]
  let stepTheta : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
      Fin 2 → EuclideanSpace ℝ (Fin 1) := fun p i ↦
    (1 + 2 * (1 : ℝ) * ((G.neighborFinset i).card : ℝ))⁻¹ •
      (c i - p.2 i + (2 * (1 : ℝ)) • ∑ j ∈ G.neighborFinset i, neighborMidpoint p.1 i j)
  let step : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
      (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) := fun p ↦
    (stepTheta p, consensusDualUpdate G 1 (stepTheta p) p.2)
  let state : ℕ → (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ step^[k] (0, 0)
  let θSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ (state k).1
  let lamSeq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ (state k).2
  have htraj : IsConsensusAdmmTrajectory G (fun _ ↦ Set.univ) g 1 θSeq lamSeq := fun k ↦ by
    have hsucc : state (k + 1) = step (state k) := Function.iterate_succ_apply' step k (0, 0)
    have hθ : θSeq (k + 1) = stepTheta (state k) := congrArg Prod.fst hsucc
    have hlam : lamSeq (k + 1) = consensusDualUpdate G 1 (θSeq (k + 1)) (lamSeq k) := by
      have hs := congrArg Prod.snd hsucc
      change lamSeq (k + 1) = consensusDualUpdate G 1 (stepTheta (state k)) (lamSeq k) at hs
      rwa [← hθ] at hs
    refine ⟨fun i ↦ ?_, hlam⟩
    rw [isConsensusPrimalUpdate_sqDist_iff G c zero_le_one i (θSeq k) (lamSeq k i)]
    exact congrFun hθ i
  refine ⟨hfp, θSeq, lamSeq, rfl, rfl, htraj, fun {K} hK ↦ ?_⟩
  have hconv : ∀ i, ConvexOn ℝ Set.univ (g i) := fun i ↦ by
    have hq := convexOn_norm_sub_sq_aux (s := Set.univ) convex_univ (c i)
    simpa only [smul_eq_mul] using hq.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let μStar : CouplingSpace G (EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun e : GraphEdge G ↦
        if e.1.1 = 0 then -EuclideanSpace.single 0 (1 / 2) else EuclideanSpace.single 0 (1 / 2)),
       WithLp.toLp 2 (fun e : GraphEdge G ↦
        if e.1.1 = 0 then EuclideanSpace.single 0 (1 / 2) else -EuclideanSpace.single 0 (1 / 2)))
  have hμ_anti : μStar.ofLp.1 + μStar.ofLp.2 = 0 := by
    ext e k; simp only [μStar, PiLp.add_apply, PiLp.zero_apply]
    by_cases he : e.1.1 = 0 <;> simp [he]
  have hagg : nodeDualAgg G μStar = lamStar := by
    ext i k
    rcases Fin.eq_zero k with rfl
    rcases hfin2 i with rfl | rfl
    · have hc0 : ∀ j ∈ (G.neighborFinset 0).attach,
          μStar.ofLp.1 ⟨(0, j.1), (SimpleGraph.mem_neighborFinset G 0 j.1).mp j.2⟩ +
            μStar.ofLp.2 ⟨(j.1, 0), ((SimpleGraph.mem_neighborFinset G 0 j.1).mp j.2).symm⟩ =
          -EuclideanSpace.single 0 1 := fun j _ ↦ by
        have hj0 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G 0 j.1).mp j.2)).symm
        ext m; rcases Fin.eq_zero m with rfl; simp [μStar, hj0]; norm_num
      rw [nodeDualAgg_apply, Finset.sum_congr rfl hc0, Finset.sum_const, Finset.card_attach, hnb0,
        Finset.card_singleton, one_smul]; simp [lamStar]
    · have hc1 : ∀ j ∈ (G.neighborFinset 1).attach,
          μStar.ofLp.1 ⟨(1, j.1), (SimpleGraph.mem_neighborFinset G 1 j.1).mp j.2⟩ +
            μStar.ofLp.2 ⟨(j.1, 1), ((SimpleGraph.mem_neighborFinset G 1 j.1).mp j.2).symm⟩ =
          EuclideanSpace.single 0 1 := fun j _ ↦ by
        have hj1 := (hfin2 j.1).resolve_right
          (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G 1 j.1).mp j.2)).symm
        ext m; rcases Fin.eq_zero m with rfl; simp [μStar, hj1]; norm_num
      rw [nodeDualAgg_apply, Finset.sum_congr rfl hc1, Finset.sum_const, Finset.card_attach, hnb1,
        Finset.card_singleton, one_smul]; simp [lamStar]
  have hkkt : ∀ i (w : EuclideanSpace ℝ (Fin 1)),
      g i zStar ≤ g i w + ⟪nodeDualAgg G μStar i, w - zStar⟫_ℝ := fun i w ↦ by
    rw [hagg]
    have hinner : ⟪lamStar i, w - zStar⟫_ℝ = (lamStar i 0) * (w 0 - zStar 0) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [RCLike.inner_apply, mul_comm]
    simp only [g, hnorm_sq, hinner]
    change (1 / 2) * ((zStar - c i).ofLp 0) ^ 2 ≤
      (1 / 2) * ((w - c i).ofLp 0) ^ 2 + (lamStar i).ofLp 0 * (w.ofLp 0 - zStar.ofLp 0)
    have hwc : (w - c i).ofLp 0 = w.ofLp 0 - (c i).ofLp 0 := rfl
    have hzc : (zStar - c i).ofLp 0 = zStar.ofLp 0 - (c i).ofLp 0 := rfl
    rw [hwc, hzc]
    rcases hfin2 i with rfl | rfl
    · simp [c, lamStar, zStar]; nlinarith [sq_nonneg (w.ofLp 0 - 1)]
    · simp [c, lamStar, zStar]; nlinarith [sq_nonneg (w.ofLp 0 - 1)]
  have hrate := consensusAdmm_ergodic_rate_of_saddle hconv one_pos htraj rfl zStar hμ_anti hkkt hK
  have hμStar_norm : ‖μStar‖ = 1 := by
    have hsq : ‖μStar‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖μStar.ofLp.1‖ ^ 2 + ‖μStar.ofLp.2‖ ^ 2 = 1
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hedge : ∀ f : GraphEdge G → EuclideanSpace ℝ (Fin 1),
          (∀ e, ‖f e‖ ^ 2 = 1 / 4) → ∑ e : GraphEdge G, ‖f e‖ ^ 2 = 1 / 2 := fun f hf ↦ by
        have hsum : (∑ _e : GraphEdge G, (1 : ℕ)) = 2 := by
          rw [sum_graphEdge_eq_sum_neighborFinset (fun _ _ ↦ (1 : ℕ)), Fin.sum_univ_two, hnb0,
            hnb1]; decide
        rw [Finset.sum_congr rfl (fun e _ ↦ hf e), Finset.sum_const, nsmul_eq_mul,
          show (Finset.univ : Finset (GraphEdge G)).card = 2 by simpa using hsum]; norm_num
      have h1 := hedge (fun e ↦ μStar.ofLp.1.ofLp e)
        (fun e ↦ by by_cases he : e.1.1 = 0 <;> simp [μStar, he] <;> norm_num)
      have h2 := hedge (fun e ↦ μStar.ofLp.2.ofLp e)
        (fun e ↦ by by_cases he : e.1.1 = 0 <;> simp [μStar, he] <;> norm_num)
      linarith
    nlinarith [norm_nonneg μStar]
  have hinit : 2 * ∑ i : Fin 2, ∑ j ∈ G.neighborFinset i,
      ‖neighborMidpoint (θSeq 0) i j - zStar‖ ^ 2 = 4 := by
    have hmid0 : ∀ i j : Fin 2, neighborMidpoint (θSeq 0) i j = 0 := fun i j ↦ by
      simp [θSeq, state, neighborMidpoint_apply]
    simp_rw [hmid0, zero_sub, norm_neg, hnorm_sq, show zStar.ofLp 0 = 1 by simp [zStar],
      Fin.sum_univ_two, hnb0, hnb1, Finset.sum_singleton]; norm_num
  rw [hμStar_norm, hinit] at hrate
  exact ⟨hrate.2.1.trans_eq (by norm_num), hrate.2.2.trans_eq (by norm_num)⟩

end EdgeAuxiliaryADMM

end Papers.arxiv_2410_03753
