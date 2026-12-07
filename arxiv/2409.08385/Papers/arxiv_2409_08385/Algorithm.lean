module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.PartitionTree
public import Papers.arxiv_2409_08385.StructuralProperties

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Successive Refinement Algorithm, Tree Epigraphs, and Reformulations (`arXiv:2409.08385`)

Formalization of Sections 5 and 6 and Appendix A of Samuel Affar and Hugh Medal,
*A Successive Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
Decision-Dependent Probability Distributions* (`arXiv:2409.08385v1`), building on
`Optimization.PartTree` from `PaperLib.Optimization.StochasticProgramming.PartitionTree`:

- **Restricted defender master, dualized attacker subproblem, and cell errors (Section 5)**:
  restricted defender epigraph master feasibility (`defenderMasterFeasible`,
  `defenderMasterFeasible.partitionLowerBound_le`), cellwise and partition-level dualized attacker
  feasibility and weak duality (`attackerCellDualFeasible`, `attackerCellDual_weak_duality`,
  `attackerPartitionDualFeasible`, `attackerPartitionDualFeasible.le_partitionLowerBound`),
  compiling counterexamples (`exists_literal_attacker_dual_discrepancy` refuting the literal `(14)`
  dual expression that drops `β` and uses `A^T α + ξ̄ ≥ q` with `+ d^T ξ̄`, and
  `exists_benders_cut_plus_sign_counterexample` showing that reversing `- β ⬝ᵥ D.rhsUB ξ` to
  `+ β ⬝ᵥ D.rhsUB ξ` invalidates dual lower bounding and leaf Benders cuts), expected recourse
  upper/lower brackets (`expectedRecourse_bracket_of_cellUB`), probability-weighted cell error
  (`dadCellError`, `dadCellError_nonneg`, `expectedRecourse_sub_partitionLowerBound_le`), and
  rectangular coordinate splits (`refineCoord`, `refineCoord_def`, `refineCoord_parts`,
  `refineCoord_le`, `isStrictRefinement_refineCoord`, `card_parts_refineCoord`).
- **Tree-epigraph reformulations and deterministic equivalent formulations (Section 6)**:
  attacker tree-epigraph dual formulation (`treeAttackerDualFeasible`,
  `treeAttackerDualFeasible.le_partitionUpperBound`) using dual multipliers of
  `lpBinaryPenaltyRecourse` (`attackerPenaltyDualFeasible`, `attackerPenaltyDual_weak_duality`, plus
  `exists_attacker_penalty_dual_sign_counterexample` refuting the reversed dual inequality in
  equation `(19d)`, and `exists_attacker_penalty_dual_needs_box_multipliers` showing box domains
  require explicit `β ≥ 0` multipliers), defender tree-epigraph Benders master (`bendersLeafCut`,
  `bendersLeafCut_valid`, `treeDefenderBendersFeasible`,
  `treeDefenderBendersFeasible.treeEpiEval_le_partitionLowerBound`), and scenario-enumerated
  deterministic equivalent formulations for both defender (`defMasterFeasible`,
  `defMasterFeasible.expectedRecourse_le`, `defProductMasterFeasible`,
  `defProductMasterFeasible.to_defMasterFeasible`) and attacker (`defAttackerFeasible`,
  `defAttackerFeasible.expectedRecourse_le_obj`).
- **SRA optimality certificates and finite-support convergence (Appendix A)**:
  monotonicity of the restricted partition lower bound
  (`dadPartitionLowerBound_le_dadMinimaxValue`), additive and relative epsilon-optimality gap
  certificates (`sra_eps_gap_certificate`, `sra_relative_eps_gap_certificate`,
  `sra_attacker_eps_certificate`), exact termination on the discrete partition `⊥`
  (`sra_finite_support_exact_termination`), and finite refinement step bound
  (`card_parts_le_card_support`).

## Main declarations

- `Papers.arxiv_2409_08385.defenderMasterFeasible`,
  `Papers.arxiv_2409_08385.defenderMasterFeasible.partitionLowerBound_le`,
  `Papers.arxiv_2409_08385.attackerCellDualFeasible`,
  `Papers.arxiv_2409_08385.attackerCellDual_weak_duality`,
  `Papers.arxiv_2409_08385.attackerPartitionDualFeasible`,
  `Papers.arxiv_2409_08385.attackerPartitionDualFeasible.le_partitionLowerBound`,
  `Papers.arxiv_2409_08385.exists_benders_cut_plus_sign_counterexample`,
  `Papers.arxiv_2409_08385.exists_literal_attacker_dual_discrepancy`.
- `Papers.arxiv_2409_08385.expectedRecourse_bracket_of_cellUB`,
  `Papers.arxiv_2409_08385.dadCellError`, `Papers.arxiv_2409_08385.dadCellError_nonneg`,
  `Papers.arxiv_2409_08385.expectedRecourse_sub_partitionLowerBound_le`,
  `Papers.arxiv_2409_08385.refineCoord`, `Papers.arxiv_2409_08385.refineCoord_def`,
  `Papers.arxiv_2409_08385.refineCoord_parts`, `Papers.arxiv_2409_08385.refineCoord_le`,
  `Papers.arxiv_2409_08385.isStrictRefinement_refineCoord`,
  `Papers.arxiv_2409_08385.card_parts_refineCoord`.
- `Papers.arxiv_2409_08385.attackerPenaltyDualFeasible`,
  `Papers.arxiv_2409_08385.attackerPenaltyDual_weak_duality`,
  `Papers.arxiv_2409_08385.exists_attacker_penalty_dual_sign_counterexample`,
  `Papers.arxiv_2409_08385.exists_attacker_penalty_dual_needs_box_multipliers`,
  `Papers.arxiv_2409_08385.treeAttackerDualFeasible`,
  `Papers.arxiv_2409_08385.treeAttackerDualFeasible.le_partitionUpperBound`,
  `Papers.arxiv_2409_08385.bendersLeafCut`, `Papers.arxiv_2409_08385.bendersLeafCut_valid`,
  `Papers.arxiv_2409_08385.treeDefenderBendersFeasible`,
  `Papers.arxiv_2409_08385.treeDefenderBendersFeasible.treeEpiEval_le_partitionLowerBound`,
  `Papers.arxiv_2409_08385.defMasterFeasible`,
  `Papers.arxiv_2409_08385.defMasterFeasible.expectedRecourse_le`,
  `Papers.arxiv_2409_08385.defProductMasterFeasible`,
  `Papers.arxiv_2409_08385.defProductMasterFeasible.to_defMasterFeasible`,
  `Papers.arxiv_2409_08385.defAttackerFeasible`,
  `Papers.arxiv_2409_08385.defAttackerFeasible.expectedRecourse_le_obj`.
- `Papers.arxiv_2409_08385.dadPartitionLowerBound_le_dadMinimaxValue`,
  `Papers.arxiv_2409_08385.sra_eps_gap_certificate`,
  `Papers.arxiv_2409_08385.sra_relative_eps_gap_certificate`,
  `Papers.arxiv_2409_08385.sra_attacker_eps_certificate`,
  `Papers.arxiv_2409_08385.sra_finite_support_exact_termination`,
  `Papers.arxiv_2409_08385.card_parts_le_card_support`.

## Source correspondence

- `main.tex` (`arXiv:2409.08385v1`):
  - Section 5 (`main.tex:380–458`):
    - `(13)` (`main.tex:384–389`): `defenderMasterFeasible`,
      `defenderMasterFeasible.partitionLowerBound_le`.
    - `(14)` (`main.tex:393–396`): `attackerCellDualFeasible`, `attackerCellDual_weak_duality`,
      `attackerPartitionDualFeasible`, `attackerPartitionDualFeasible.le_partitionLowerBound`,
      `exists_benders_cut_plus_sign_counterexample`, `exists_literal_attacker_dual_discrepancy`.
    - `(15)` (`main.tex:401–404`), `(16)` (`main.tex:410–413`):
      `expectedRecourse_bracket_of_cellUB`, `dadCellError`, `dadCellError_nonneg`,
      `expectedRecourse_sub_partitionLowerBound_le`.
    - Section 5.2 (`main.tex:451–458`): `refineCoord`, `refineCoord_def`,
      `refineCoord_parts`, `refineCoord_le`, `isStrictRefinement_refineCoord`,
      `card_parts_refineCoord`.
  - Section 6 (`main.tex:460–562`):
    - `(19)` (`main.tex:476–481`): `attackerPenaltyDualFeasible`,
      `attackerPenaltyDual_weak_duality`, `exists_attacker_penalty_dual_sign_counterexample`,
      `exists_attacker_penalty_dual_needs_box_multipliers`,
      `treeAttackerDualFeasible`, `treeAttackerDualFeasible.le_partitionUpperBound`.
    - `(20)` (`main.tex:502–507`): `bendersLeafCut`, `bendersLeafCut_valid`,
      `treeDefenderBendersFeasible`,
      `treeDefenderBendersFeasible.treeEpiEval_le_partitionLowerBound`.
    - `(21)` (`main.tex:546–551`), `(22)` (`main.tex:555–559`):
      `defMasterFeasible`, `defMasterFeasible.expectedRecourse_le`, `defProductMasterFeasible`,
      `defProductMasterFeasible.to_defMasterFeasible`, `defAttackerFeasible`,
      `defAttackerFeasible.expectedRecourse_le_obj`.
  - Algorithms 1–4 and Appendix A (`main.tex:487–526, 957–995`):
    `dadPartitionLowerBound_le_dadMinimaxValue`, `sra_eps_gap_certificate`,
    `sra_relative_eps_gap_certificate`, `sra_attacker_eps_certificate`,
    `sra_finite_support_exact_termination`, `card_parts_le_card_support`.

## Formalization Notes

See `README.md#formalization-notes` for:
1. Equation `(14)` (`main.tex:393–396`): dropped `β` dual variable, constraint
   `A^T α + ξ̄ ≥ q`, and `+ d^T ξ̄` objective term, verified by
   `exists_literal_attacker_dual_discrepancy`.
2. Equation `(14)` (`main.tex:393–396`) and equation `(20d)` (`main.tex:506`): dual
   objective/cut sign `- β ⬝ᵥ rhsUB ξ` vs. `+`, verified by
   `exists_benders_cut_plus_sign_counterexample`.
3. Equation `(19d)` (`main.tex:480`): dual constraint `A^T α - β ≤ q + M ⊙ (1 - \bar{ξ})` vs.
   `A^T α ≥ q + M \bar{ξ}` (and box multipliers `β ≥ 0` over `[0, cap]`), verified by
   `exists_attacker_penalty_dual_sign_counterexample` and
   `exists_attacker_penalty_dual_needs_box_multipliers`.
-/

public section

namespace Papers.arxiv_2409_08385

open scoped BigOperators Matrix
open Optimization

/-! ### 1. Restricted defender master, dualized attacker problem, and cell errors -/

section MasterAndAttackerDual

variable {Def Att ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Restricted defender epigraph master feasibility for finite attacker plan set `Vfin : Finset Att`
and support partition `Φ : Finpartition G.support`. -/
@[expose] def defenderMasterFeasible [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (Φ : Finpartition G.support) (Vfin : Finset Att)
    (x : Def) (θ : ℝ) (y : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ) : Prop :=
  x ∈ G.defenderSet ∧ 0 ≤ θ ∧
  (∀ v ∈ Vfin, ∀ Δ ∈ Φ.parts, lpPrimalFeasible D (cellMean (G.prob x v) Δ) (y Δ v)) ∧
  ∀ v ∈ Vfin, ∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ * (D.cost ⬝ᵥ y Δ v) ≤ θ

lemma defenderMasterFeasible_def [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (Φ : Finpartition G.support) (Vfin : Finset Att)
    (x : Def) (θ : ℝ) (y : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ) :
    defenderMasterFeasible D G Φ Vfin x θ y =
      (x ∈ G.defenderSet ∧ 0 ≤ θ ∧
      (∀ v ∈ Vfin, ∀ Δ ∈ Φ.parts, lpPrimalFeasible D (cellMean (G.prob x v) Δ) (y Δ v)) ∧
      ∀ v ∈ Vfin, ∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ * (D.cost ⬝ᵥ y Δ v) ≤ θ) := rfl

@[simp, grind =] lemma defenderMasterFeasible_iff [DecidableEq (ι₃ → ℝ)]
    {D : RecourseLP ι₁ ι₂ ι₃} {G : TriLevelGame Def Att (ι₃ → ℝ)}
    {Φ : Finpartition G.support} {Vfin : Finset Att}
    {x : Def} {θ : ℝ} {y : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ} :
    defenderMasterFeasible D G Φ Vfin x θ y ↔
      x ∈ G.defenderSet ∧ 0 ≤ θ ∧
      (∀ v ∈ Vfin, ∀ Δ ∈ Φ.parts, lpPrimalFeasible D (cellMean (G.prob x v) Δ) (y Δ v)) ∧
      ∀ v ∈ Vfin, ∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ * (D.cost ⬝ᵥ y Δ v) ≤ θ := .rfl

/-- Every feasible point `(x, θ, y)` of the restricted defender epigraph master satisfies
`partitionLowerBound G Φ x v ≤ θ` for all `v ∈ Vfin ⊆ G.attackerSet`. -/
theorem defenderMasterFeasible.partitionLowerBound_le [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (hQ : G.recourse = lpRecourse D)
    {Φ : Finpartition G.support} {Vfin : Finset Att}
    (hVsub : ↑Vfin ⊆ G.attackerSet)
    {x : Def} {θ : ℝ} {y : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ}
    (hFeas : defenderMasterFeasible D G Φ Vfin x θ y)
    (hBdd : ∀ v ∈ Vfin, ∀ Δ ∈ Φ.parts,
      BddBelow ((D.cost ⬝ᵥ ·) ''
        {z : ι₂ → ℝ | lpPrimalFeasible D (cellMean (G.prob x v) Δ) z})) :
    ∀ v ∈ Vfin, partitionLowerBound G Φ x v ≤ θ := by
  intro v hv
  have hmem : ∀ Δ ∈ Φ.parts,
      lpRecourse D (cellMean (G.prob x v) Δ) ≤ D.cost ⬝ᵥ y Δ v := fun Δ hΔ ↦ by
    rw [lpRecourse_apply]
    exact csInf_le (hBdd v hv Δ hΔ) ⟨y Δ v, hFeas.2.2.1 v hv Δ hΔ, rfl⟩
  have hvA : v ∈ G.attackerSet := hVsub hv
  have hsum : partitionLowerBound G Φ x v ≤
      ∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ * (D.cost ⬝ᵥ y Δ v) := by
    rw [partitionLowerBound_apply, partitionBound_apply, hQ]
    refine Finset.sum_le_sum fun Δ hΔ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hmem Δ hΔ)
      (cellProb_nonneg (G.isFiniteProbDist x hFeas.1 v hvA) (Φ.le hΔ))
  exact hsum.trans (hFeas.2.2.2 v hv)

/-- Dual feasibility for `lpRecourse D ξ` when `D.domain ⊆ Set.Ici 0`: multipliers `(α, β)` with
`β ≥ 0` and `(D.matᵀ *ᵥ α - β) j ≤ D.cost j` for all `j`. -/
@[expose] def attackerCellDualFeasible (D : RecourseLP ι₁ ι₂ ι₃) (α : ι₁ → ℝ) (β : ι₂ → ℝ) : Prop :=
  (∀ j, 0 ≤ β j) ∧ ∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j

lemma attackerCellDualFeasible_def (D : RecourseLP ι₁ ι₂ ι₃) (α : ι₁ → ℝ) (β : ι₂ → ℝ) :
    attackerCellDualFeasible D α β =
      ((∀ j, 0 ≤ β j) ∧ ∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j) := rfl

@[simp, grind =] lemma attackerCellDualFeasible_iff {D : RecourseLP ι₁ ι₂ ι₃} {α : ι₁ → ℝ}
    {β : ι₂ → ℝ} :
    attackerCellDualFeasible D α β ↔
      (∀ j, 0 ≤ β j) ∧ ∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j := .rfl

/-- **Weak LP duality for cellwise recourse**: for any dual feasible `(α, β)` and primal feasible
`D.domain ⊆ Set.Ici 0`, `α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ ≤ lpRecourse D ξ`. -/
theorem attackerCellDual_weak_duality (D : RecourseLP ι₁ ι₂ ι₃)
    (hNonneg : D.domain ⊆ Set.Ici 0) {ξ : ι₃ → ℝ} {α : ι₁ → ℝ} {β : ι₂ → ℝ}
    (hDual : attackerCellDualFeasible D α β)
    (hFeas : ∃ y, lpPrimalFeasible D ξ y) :
    α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ ≤ lpRecourse D ξ := by
  have hNe : ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y}).Nonempty := by
    obtain ⟨y, hy⟩ := hFeas
    exact ⟨D.cost ⬝ᵥ y, y, hy, rfl⟩
  refine le_csInf hNe ?_
  rintro _ ⟨y, ⟨hy_dom, hy_eq, hy_ub⟩, rfl⟩
  have hy0 : ∀ j, 0 ≤ y j := hNonneg hy_dom
  have h1 : α ⬝ᵥ D.rhs = (D.matᵀ *ᵥ α) ⬝ᵥ y := by
    rw [← hy_eq, dotProduct_comm α (D.mat *ᵥ y), dotProduct_comm (D.matᵀ *ᵥ α) y,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : β ⬝ᵥ y ≤ β ⬝ᵥ D.rhsUB ξ :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_ub j) (hDual.1 j)
  have h3 : (D.matᵀ *ᵥ α - β) ⬝ᵥ y ≤ D.cost ⬝ᵥ y :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hDual.2 j) (hy0 j)
  rw [sub_dotProduct] at h3
  linarith

/-- Partition-level dualized attacker feasibility for fixed defender decision `x`:
`v ∈ G.attackerSet` together with dual multipliers `(α Δ, β Δ)` feasible in every cell
`Δ ∈ Φ.parts`. -/
@[expose] def attackerPartitionDualFeasible [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (Φ : Finpartition G.support) (v : Att)
    (α : Finset (ι₃ → ℝ) → ι₁ → ℝ) (β : Finset (ι₃ → ℝ) → ι₂ → ℝ) : Prop :=
  v ∈ G.attackerSet ∧ ∀ Δ ∈ Φ.parts, attackerCellDualFeasible D (α Δ) (β Δ)

lemma attackerPartitionDualFeasible_def [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (Φ : Finpartition G.support) (v : Att)
    (α : Finset (ι₃ → ℝ) → ι₁ → ℝ) (β : Finset (ι₃ → ℝ) → ι₂ → ℝ) :
    attackerPartitionDualFeasible D G Φ v α β =
      (v ∈ G.attackerSet ∧ ∀ Δ ∈ Φ.parts, attackerCellDualFeasible D (α Δ) (β Δ)) := rfl

@[simp, grind =] lemma attackerPartitionDualFeasible_iff [DecidableEq (ι₃ → ℝ)]
    {D : RecourseLP ι₁ ι₂ ι₃} {G : TriLevelGame Def Att (ι₃ → ℝ)}
    {Φ : Finpartition G.support} {v : Att}
    {α : Finset (ι₃ → ℝ) → ι₁ → ℝ} {β : Finset (ι₃ → ℝ) → ι₂ → ℝ} :
    attackerPartitionDualFeasible D G Φ v α β ↔
      v ∈ G.attackerSet ∧ ∀ Δ ∈ Φ.parts, attackerCellDualFeasible D (α Δ) (β Δ) := .rfl

/-- Every feasible solution `(v, α, β)` of the partition-level dualized attacker subproblem
underestimates `partitionLowerBound G Φ x v` (and hence `expectedRecourse G x v`). -/
theorem attackerPartitionDualFeasible.le_partitionLowerBound [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (hNonneg : D.domain ⊆ Set.Ici 0) (hQ : G.recourse = lpRecourse D)
    {Φ : Finpartition G.support} {x : Def} (hx : x ∈ G.defenderSet)
    {v : Att} {α : Finset (ι₃ → ℝ) → ι₁ → ℝ} {β : Finset (ι₃ → ℝ) → ι₂ → ℝ}
    (hFeas : attackerPartitionDualFeasible D G Φ v α β)
    (hCellFeas : ∀ Δ ∈ Φ.parts, ∃ y, lpPrimalFeasible D (cellMean (G.prob x v) Δ) y) :
    (∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ *
        (α Δ ⬝ᵥ D.rhs - β Δ ⬝ᵥ D.rhsUB (cellMean (G.prob x v) Δ))) ≤
      partitionLowerBound G Φ x v := by
  have hp := G.isFiniteProbDist x hx v hFeas.1
  rw [partitionLowerBound_apply, partitionBound_apply, hQ]
  refine Finset.sum_le_sum fun Δ hΔ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (attackerCellDual_weak_duality D hNonneg (hFeas.2 Δ hΔ) (hCellFeas Δ hΔ))
    (cellProb_nonneg hp (Φ.le hΔ))

/-- Counterexample showing that writing `+ β ⬝ᵥ D.rhsUB ξ` instead of `- β ⬝ᵥ D.rhsUB ξ` in the
dual objective / Benders cut violates weak duality: on `min { -y₀ : y₀ ≥ 0, y₀ ≤ ξ₀ }` at `ξ₀ = 1`,
`α = 0` and `β₀ = 1` are optimal dual multipliers (`lpRecourse = -1 = α ⬝ᵥ b - β ⬝ᵥ ξ`), whereas
`α ⬝ᵥ b + β ⬝ᵥ ξ = +1 > -1 = lpRecourse`. -/
theorem exists_benders_cut_plus_sign_counterexample :
    ∃ (D : RecourseLP Empty Unit Unit) (α : Empty → ℝ) (β ξ : Unit → ℝ),
      D.domain ⊆ Set.Ici 0 ∧
      attackerCellDualFeasible D α β ∧
      (∃ y, lpPrimalFeasible D ξ y) ∧
      α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ = lpRecourse D ξ ∧
      ¬ (α ⬝ᵥ D.rhs + β ⬝ᵥ D.rhsUB ξ ≤ lpRecourse D ξ) := by
  let D : RecourseLP Empty Unit Unit :=
    { cost := fun _ ↦ -1
      mat := Matrix.of fun i _ ↦ Empty.elim i
      rhs := fun i ↦ Empty.elim i
      rhsUB := fun ξ j ↦ ξ j
      domain := Set.Ici 0
      convex_domain := fun y₁ hy₁ y₂ hy₂ a b ha hb _ j ↦
        add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j)) }
  let α : Empty → ℝ := fun i ↦ Empty.elim i
  let β : Unit → ℝ := fun _ ↦ 1
  let ξ : Unit → ℝ := fun _ ↦ 1
  have hNonneg : D.domain ⊆ Set.Ici 0 := le_rfl
  have hDual : attackerCellDualFeasible D α β :=
    ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp [D, α, β, Matrix.mulVec, dotProduct]⟩
  have hEqMat : ∀ y : Unit → ℝ, D.mat *ᵥ y = D.rhs := fun _ ↦ funext fun i ↦ Empty.elim i
  have hFeas : ∃ y, lpPrimalFeasible D ξ y :=
    ⟨fun _ ↦ 1, show (0 : Unit → ℝ) ≤ _ from fun _ ↦ zero_le_one, hEqMat _, fun _ ↦ le_rfl⟩
  have hRec : lpRecourse D ξ = -1 := by
    rw [lpRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨fun _ ↦ 1,
        ⟨show (0 : Unit → ℝ) ≤ _ from fun _ ↦ zero_le_one, hEqMat _, fun _ ↦ le_rfl⟩, ?_⟩
      · rintro _ ⟨y, ⟨_, _, hy1⟩, rfl⟩
        have h1 := hy1 ()
        simp only [D, ξ, dotProduct, Fintype.univ_punit, Finset.sum_singleton] at h1 ⊢
        linarith
      · simp [D, dotProduct]
    · have hw := attackerCellDual_weak_duality D hNonneg hDual hFeas
      simpa [D, α, β, ξ, dotProduct] using hw
  refine ⟨D, α, β, ξ, hNonneg, hDual, hFeas, ?_, ?_⟩
  · rw [hRec]
    simp [D, α, β, ξ, dotProduct]
  · rw [hRec]
    simp [D, α, β, ξ, dotProduct]

/-- Counterexample showing that dropping box multipliers `β` from the dual constraint
(`D.matᵀ *ᵥ α + ξ ≥ D.cost`) and replacing `- β ⬝ᵥ D.rhsUB ξ` with `+ d ⬝ᵥ ξ` violates weak
duality: on `min { -y₀ : y₀ ≥ 0, y₀ ≤ ξ₀ }` at `ξ₀ = 1` with `d = 1`, `α = () ↦ 0` satisfies the
dropped dual constraint `0 + 1 ≥ -1`, yet `α ⬝ᵥ D.rhs + d ⬝ᵥ ξ = 1` exceeds
`lpRecourse D ξ = -1`. -/
theorem exists_literal_attacker_dual_discrepancy :
    ∃ (D : RecourseLP Empty Unit Unit) (d ξ : Unit → ℝ) (α : Empty → ℝ),
      D.domain ⊆ Set.Ici 0 ∧
      D.rhsUB = (fun η j ↦ d j * η j) ∧
      (∀ j, 0 ≤ d j) ∧
      (∃ y, lpPrimalFeasible D ξ y) ∧
      (∀ j, D.cost j ≤ (D.matᵀ *ᵥ α) j + ξ j) ∧
      lpRecourse D ξ = -1 ∧
      ¬ (α ⬝ᵥ D.rhs + d ⬝ᵥ ξ ≤ lpRecourse D ξ) := by
  let D : RecourseLP Empty Unit Unit :=
    { cost := fun _ ↦ -1
      mat := Matrix.of fun i _ ↦ Empty.elim i
      rhs := fun i ↦ Empty.elim i
      rhsUB := fun η j ↦ (1 : ℝ) * η j
      domain := Set.Ici 0
      convex_domain := fun y₁ hy₁ y₂ hy₂ a b ha hb _ j ↦
        add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j)) }
  let d : Unit → ℝ := fun _ ↦ 1
  let ξ : Unit → ℝ := fun _ ↦ 1
  let α : Empty → ℝ := fun i ↦ Empty.elim i
  have hEqMat : ∀ y : Unit → ℝ, D.mat *ᵥ y = D.rhs := fun _ ↦ funext fun i ↦ Empty.elim i
  have hFeas : ∃ y, lpPrimalFeasible D ξ y :=
    ⟨fun _ ↦ 1, show (0 : Unit → ℝ) ≤ _ from fun _ ↦ zero_le_one, hEqMat _,
      fun _ ↦ by norm_num [D, ξ]⟩
  have hRec : lpRecourse D ξ = -1 := by
    rw [lpRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨fun _ ↦ 1,
        ⟨show (0 : Unit → ℝ) ≤ _ from fun _ ↦ zero_le_one, hEqMat _,
          fun _ ↦ by norm_num [D, ξ]⟩, ?_⟩
      · rintro _ ⟨y, ⟨_, _, hy1⟩, rfl⟩
        have h1 := hy1 ()
        simp only [D, ξ, dotProduct, Fintype.univ_punit, Finset.sum_singleton] at h1 ⊢
        linarith
      · simp [D, dotProduct]
    · refine le_csInf ⟨-1, fun _ ↦ 1,
        ⟨show (0 : Unit → ℝ) ≤ _ from fun _ ↦ zero_le_one, hEqMat _,
          fun _ ↦ by norm_num [D, ξ]⟩, by simp [D, dotProduct]⟩ ?_
      rintro _ ⟨y, ⟨_, _, hy1⟩, rfl⟩
      have h1 := hy1 ()
      simp only [D, ξ, dotProduct, Fintype.univ_punit, Finset.sum_singleton] at h1 ⊢
      linarith
  refine ⟨D, d, ξ, α, le_rfl, rfl, fun _ ↦ zero_le_one, hFeas, fun _ ↦ ?_, hRec, ?_⟩
  · simp [D, ξ, Matrix.mulVec, dotProduct]
  · rw [hRec]
    simp [D, d, ξ, dotProduct]

end MasterAndAttackerDual

section CellErrors

variable {Def Att E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-sided expected recourse brackets from cell upper-bound estimates `cellUB`. -/
theorem expectedRecourse_bracket_of_cellUB [DecidableEq E]
    (G : TriLevelGame Def Att E) (Φ : Finpartition G.support)
    {x : Def} {v : Att} (hx : x ∈ G.defenderSet) (hv : v ∈ G.attackerSet)
    (cellUB : Finset E → ℝ)
    (hub : ∀ Δ ∈ Φ.parts, 0 < cellProb (G.prob x v) Δ →
      cellExpect (G.prob x v) G.recourse Δ ≤ cellUB Δ) :
    partitionLowerBound G Φ x v ≤ expectedRecourse G x v ∧
      expectedRecourse G x v ≤ ∑ Δ ∈ Φ.parts, cellProb (G.prob x v) Δ * cellUB Δ := by
  have hp := G.isFiniteProbDist x hx v hv
  refine ⟨partitionBound_le_finiteExpect G.convexOn_recourse G.support_subset hp Φ, ?_⟩
  rw [expectedRecourse_apply, finiteExpect_eq_sum_cellProb_mul_cellExpect hp G.recourse Φ]
  refine Finset.sum_le_sum fun Δ hΔ ↦ ?_
  rcases (cellProb_nonneg hp (Φ.le hΔ)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hub Δ hΔ hpos) hpos.le

/-- Probability-weighted cell approximation error
`cellProb (G.prob x v) Δ * (cellUB Δ - G.recourse (cellMean (G.prob x v) Δ))`. -/
@[expose] noncomputable def dadCellError (G : TriLevelGame Def Att E)
    (cellUB : Finset E → ℝ) (Δ : Finset E) (x : Def) (v : Att) : ℝ :=
  cellApproxError (G.prob x v) G.recourse cellUB Δ

lemma dadCellError_def (G : TriLevelGame Def Att E)
    (cellUB : Finset E → ℝ) (Δ : Finset E) (x : Def) (v : Att) :
    dadCellError G cellUB Δ x v = cellApproxError (G.prob x v) G.recourse cellUB Δ := rfl

@[simp, grind =] lemma dadCellError_apply (G : TriLevelGame Def Att E)
    (cellUB : Finset E → ℝ) (Δ : Finset E) (x : Def) (v : Att) :
    dadCellError G cellUB Δ x v =
      cellProb (G.prob x v) Δ * (cellUB Δ - G.recourse (cellMean (G.prob x v) Δ)) := rfl

/-- Nonnegativity of `dadCellError` whenever `cellUB` upper-bounds `cellExpect` on positive-mass
cells. -/
theorem dadCellError_nonneg (G : TriLevelGame Def Att E)
    (cellUB : Finset E → ℝ) {Δ : Finset E} (hΔ : Δ ⊆ G.support)
    {x : Def} {v : Att} (hx : x ∈ G.defenderSet) (hv : v ∈ G.attackerSet)
    (hub : 0 < cellProb (G.prob x v) Δ → cellExpect (G.prob x v) G.recourse Δ ≤ cellUB Δ) :
    0 ≤ dadCellError G cellUB Δ x v :=
  cellApproxError_nonneg G.convexOn_recourse G.support_subset (G.isFiniteProbDist x hx v hv)
    hΔ hub

/-- Global approximation gap bound: summing `dadCellError` over `Φ.parts` upper-bounds
`expectedRecourse G x v - partitionLowerBound G Φ x v`. -/
theorem expectedRecourse_sub_partitionLowerBound_le [DecidableEq E]
    (G : TriLevelGame Def Att E) (Φ : Finpartition G.support)
    (cellUB : Finset E → ℝ) {x : Def} {v : Att}
    (hx : x ∈ G.defenderSet) (hv : v ∈ G.attackerSet)
    (hub : ∀ Δ ∈ Φ.parts, 0 < cellProb (G.prob x v) Δ →
      cellExpect (G.prob x v) G.recourse Δ ≤ cellUB Δ) :
    expectedRecourse G x v - partitionLowerBound G Φ x v ≤
      ∑ Δ ∈ Φ.parts, dadCellError G cellUB Δ x v :=
  finiteExpect_sub_partitionBound_le_sum_cellApproxError (G.isFiniteProbDist x hx v hv) Φ hub

end CellErrors

section CoordRefinement

variable {ι₃ : Type*}

/-- Rectangular coordinate refinement splitting a cell `Δ₀ ∈ Φ.parts` along coordinate `k` at
threshold `c`. -/
@[expose] noncomputable def refineCoord [DecidableEq (ι₃ → ℝ)] {Ξ : Finset (ι₃ → ℝ)}
    (Φ : Finpartition Ξ)
    (Δ₀ : Finset (ι₃ → ℝ)) (hΔ₀ : Δ₀ ∈ Φ.parts) (k : ι₃) (c : ℝ)
    (h0 : (Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k)).Nonempty)
    (h1 : (Δ₀.filter fun ξ ↦ c ≤ ξ k).Nonempty) :
    Finpartition Ξ :=
  refineBinary Φ Δ₀ hΔ₀ (fun ξ ↦ c ≤ ξ k) h0 h1

lemma refineCoord_def [DecidableEq (ι₃ → ℝ)] {Ξ : Finset (ι₃ → ℝ)} (Φ : Finpartition Ξ)
    (Δ₀ : Finset (ι₃ → ℝ)) (hΔ₀ : Δ₀ ∈ Φ.parts) (k : ι₃) (c : ℝ)
    (h0 : (Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k)).Nonempty)
    (h1 : (Δ₀.filter fun ξ ↦ c ≤ ξ k).Nonempty) :
    refineCoord Φ Δ₀ hΔ₀ k c h0 h1 = refineBinary Φ Δ₀ hΔ₀ (fun ξ ↦ c ≤ ξ k) h0 h1 :=
  rfl

@[simp, grind =] lemma refineCoord_parts [DecidableEq (ι₃ → ℝ)] {Ξ : Finset (ι₃ → ℝ)}
    (Φ : Finpartition Ξ) (Δ₀ : Finset (ι₃ → ℝ)) (hΔ₀ : Δ₀ ∈ Φ.parts) (k : ι₃) (c : ℝ)
    (h0 : (Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k)).Nonempty)
    (h1 : (Δ₀.filter fun ξ ↦ c ≤ ξ k).Nonempty) :
    (refineCoord Φ Δ₀ hΔ₀ k c h0 h1).parts =
      (Φ.parts.erase Δ₀) ∪ {Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k), Δ₀.filter fun ξ ↦ c ≤ ξ k} :=
  rfl

/-- `refineCoord` produces a refinement (`≤`) of `Φ`. -/
theorem refineCoord_le [DecidableEq (ι₃ → ℝ)] {Ξ : Finset (ι₃ → ℝ)} (Φ : Finpartition Ξ)
    (Δ₀ : Finset (ι₃ → ℝ)) (hΔ₀ : Δ₀ ∈ Φ.parts) (k : ι₃) (c : ℝ)
    (h0 : (Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k)).Nonempty)
    (h1 : (Δ₀.filter fun ξ ↦ c ≤ ξ k).Nonempty) :
    refineCoord Φ Δ₀ hΔ₀ k c h0 h1 ≤ Φ :=
  refineBinary_le Φ Δ₀ hΔ₀ (fun ξ ↦ c ≤ ξ k) h0 h1

/-- `refineCoord` produces a strict refinement of `Φ`. -/
theorem isStrictRefinement_refineCoord [DecidableEq (ι₃ → ℝ)] {Ξ : Finset (ι₃ → ℝ)}
    (Φ : Finpartition Ξ) (Δ₀ : Finset (ι₃ → ℝ)) (hΔ₀ : Δ₀ ∈ Φ.parts) (k : ι₃) (c : ℝ)
    (h0 : (Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k)).Nonempty)
    (h1 : (Δ₀.filter fun ξ ↦ c ≤ ξ k).Nonempty) :
    IsStrictRefinement (refineCoord Φ Δ₀ hΔ₀ k c h0 h1) Φ :=
  isStrictRefinement_refineBinary Φ Δ₀ hΔ₀ (fun ξ ↦ c ≤ ξ k) h0 h1

/-- Splitting along coordinate `k` increments the number of partition cells by `1`. -/
theorem card_parts_refineCoord [DecidableEq (ι₃ → ℝ)] {Ξ : Finset (ι₃ → ℝ)}
    (Φ : Finpartition Ξ) (Δ₀ : Finset (ι₃ → ℝ)) (hΔ₀ : Δ₀ ∈ Φ.parts) (k : ι₃) (c : ℝ)
    (h0 : (Δ₀.filter fun ξ ↦ ¬ (c ≤ ξ k)).Nonempty)
    (h1 : (Δ₀.filter fun ξ ↦ c ≤ ξ k).Nonempty) :
    (refineCoord Φ Δ₀ hΔ₀ k c h0 h1).parts.card = Φ.parts.card + 1 :=
  card_parts_refineBinary Φ Δ₀ hΔ₀ (fun ξ ↦ c ≤ ξ k) h0 h1

end CoordRefinement

/-! ### 2. Tree-epigraph formulations and deterministic equivalent formulations -/

section TreeAndDEF

variable {Def Att ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Dual feasibility for `lpBinaryPenaltyRecourse D M ξ` when
`D.domain ⊆ {y | ∀ j, 0 ≤ y j ∧ y j ≤ cap j}`: multipliers `(α, β)` with `β ≥ 0` and
`(D.matᵀ *ᵥ α - β) j ≤ D.cost j + M j * (1 - ξ j)` for all `j`. -/
@[expose] def attackerPenaltyDualFeasible (D : RecourseLP ι₁ ι₂ ι₂) (M ξ : ι₂ → ℝ)
    (α : ι₁ → ℝ) (β : ι₂ → ℝ) : Prop :=
  (∀ j, 0 ≤ β j) ∧ ∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j + M j * (1 - ξ j)

lemma attackerPenaltyDualFeasible_def (D : RecourseLP ι₁ ι₂ ι₂) (M ξ : ι₂ → ℝ)
    (α : ι₁ → ℝ) (β : ι₂ → ℝ) :
    attackerPenaltyDualFeasible D M ξ α β =
      ((∀ j, 0 ≤ β j) ∧ ∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j + M j * (1 - ξ j)) := rfl

@[simp, grind =] lemma attackerPenaltyDualFeasible_iff {D : RecourseLP ι₁ ι₂ ι₂}
    {M ξ : ι₂ → ℝ} {α : ι₁ → ℝ} {β : ι₂ → ℝ} :
    attackerPenaltyDualFeasible D M ξ α β ↔
      (∀ j, 0 ≤ β j) ∧ ∀ j, (D.matᵀ *ᵥ α - β) j ≤ D.cost j + M j * (1 - ξ j) := .rfl

/-- Weak LP duality for `lpBinaryPenaltyRecourse` over box-bounded domains
`D.domain ⊆ {y | ∀ j, 0 ≤ y j ∧ y j ≤ cap j}`: whenever `(α, β)` satisfies
`attackerPenaltyDualFeasible D M ξ α β`,
`α ⬝ᵥ D.rhs - β ⬝ᵥ cap ≤ lpBinaryPenaltyRecourse D M ξ`. -/
theorem attackerPenaltyDual_weak_duality (D : RecourseLP ι₁ ι₂ ι₂) (cap M ξ : ι₂ → ℝ)
    (hDom : ∀ y ∈ D.domain, ∀ j, 0 ≤ y j ∧ y j ≤ cap j)
    {α : ι₁ → ℝ} {β : ι₂ → ℝ} (hDual : attackerPenaltyDualFeasible D M ξ α β)
    (hFixNe : {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}.Nonempty) :
    α ⬝ᵥ D.rhs - β ⬝ᵥ cap ≤ lpBinaryPenaltyRecourse D M ξ := by
  refine le_csInf (hFixNe.image _) ?_
  rintro _ ⟨y, ⟨hy_dom, hy_eq⟩, rfl⟩
  have hy0 : ∀ j, 0 ≤ y j := fun j ↦ (hDom y hy_dom j).1
  have hyCap : ∀ j, y j ≤ cap j := fun j ↦ (hDom y hy_dom j).2
  have h1 : α ⬝ᵥ D.rhs = (D.matᵀ *ᵥ α) ⬝ᵥ y := by
    rw [← hy_eq, dotProduct_comm α (D.mat *ᵥ y), dotProduct_comm (D.matᵀ *ᵥ α) y,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : β ⬝ᵥ y ≤ β ⬝ᵥ cap :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyCap j) (hDual.1 j)
  have h3 : (D.matᵀ *ᵥ α - β) ⬝ᵥ y ≤
      (fun j ↦ D.cost j + M j * (1 - ξ j)) ⬝ᵥ y :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hDual.2 j) (hy0 j)
  rw [sub_dotProduct] at h3
  have h4 : (fun j ↦ D.cost j + M j * (1 - ξ j)) ⬝ᵥ y =
      D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib]
  linarith

/-- Counterexample showing that reversing the dual inequality to `D.matᵀ *ᵥ α ≥ D.cost + M ⊙ ξ`
makes `max α ⬝ᵥ D.rhs` unbounded above instead of bounded by `lpBinaryPenaltyRecourse`: on the
1-constraint LP `min { y₀ : y₀ ∈ [0, 2], y₀ = 1 }`, `lpBinaryPenaltyRecourse = 1`, whereas `α₀ = 3`
satisfies `α₀ ≥ 1 + 1 * 1 = 2` and gives `α ⬝ᵥ b = 3 > 1`. -/
theorem exists_attacker_penalty_dual_sign_counterexample :
    ∃ (D : RecourseLP Unit Unit Unit) (cap M ξ α : Unit → ℝ),
      (∀ y ∈ D.domain, ∀ j, 0 ≤ y j ∧ y j ≤ cap j) ∧
      {y : Unit → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}.Nonempty ∧
      (∀ j, D.cost j + M j * ξ j ≤ (D.matᵀ *ᵥ α) j) ∧
      ¬ (α ⬝ᵥ D.rhs ≤ lpBinaryPenaltyRecourse D M ξ) := by
  let cap : Unit → ℝ := fun _ ↦ 2
  let D : RecourseLP Unit Unit Unit :=
    { cost := fun _ ↦ 1
      mat := 1
      rhs := fun _ ↦ 1
      rhsUB := fun ξ j ↦ cap j * ξ j
      domain := {y | ∀ j, 0 ≤ y j ∧ y j ≤ cap j}
      convex_domain := by
        rintro y₁ hy₁ y₂ hy₂ a b ha hb hab j
        have h1 := hy₁ j; have h2 := hy₂ j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
        calc
          a * y₁ j + b * y₂ j ≤ a * cap j + b * cap j :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
          _ = (a + b) * cap j := by ring
          _ = cap j := by rw [hab, one_mul] }
  let M : Unit → ℝ := fun _ ↦ 1
  let ξ : Unit → ℝ := fun _ ↦ 1
  let α : Unit → ℝ := fun _ ↦ 3
  have hNe : {y : Unit → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}.Nonempty :=
    ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, by norm_num [cap]⟩, by simp [D]⟩
  have hPen : lpBinaryPenaltyRecourse D M ξ = 1 := by
    rw [lpBinaryPenaltyRecourse_apply]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1, ?_⟩ ⟨fun _ ↦ 1,
        ⟨fun _ ↦ ⟨zero_le_one, by norm_num [cap]⟩, by simp [D]⟩, ?_⟩
      · rintro _ ⟨y, ⟨_, hy_eq⟩, rfl⟩
        have hy1 : y () = 1 := by simpa [D] using congrFun hy_eq ()
        simp [D, M, ξ, dotProduct, hy1]
      · simp [D, M, ξ, dotProduct]
    · refine le_csInf ⟨1, fun _ ↦ 1,
        ⟨fun _ ↦ ⟨zero_le_one, by norm_num [cap]⟩, by simp [D]⟩,
        by simp [D, M, ξ, dotProduct]⟩ ?_
      rintro _ ⟨y, ⟨_, hy_eq⟩, rfl⟩
      have hy1 : y () = 1 := by simpa [D] using congrFun hy_eq ()
      simp [D, M, ξ, dotProduct, hy1]
  refine ⟨D, cap, M, ξ, α, fun _ hy ↦ hy, hNe, ?_, ?_⟩
  · intro _
    simp only [D, M, ξ, α, Matrix.transpose_one, Matrix.one_mulVec]
    norm_num
  · rw [hPen]
    simp only [D, α, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
    norm_num

/-- Witness showing that omitting the box dual multipliers `β ≥ 0` (and `- β ⬝ᵥ cap`) from
`attackerPenaltyDualFeasible` when `D.domain = {y | ∀ j, 0 ≤ y j ∧ y j ≤ cap j}` renders the
unmultiplied inequality `∀ j, (D.matᵀ *ᵥ α) j ≤ D.cost j + M j * (1 - ξ j)` infeasible: for the
2-arc series flow LP `min { -y₀ : y ∈ [0, 2]^2, y₀ - y₁ = 0 }` at `ξ = (1, 1)`, this inequality
requires `α () ≤ -1` and `-α () ≤ 0` (`False`), whereas including `β = (1, 0)` restores
`attackerPenaltyDualFeasible` with optimal dual value `-2 = lpBinaryPenaltyRecourse`. -/
theorem exists_attacker_penalty_dual_needs_box_multipliers :
    let cap : Fin 2 → ℝ := fun _ ↦ 2
    let D : RecourseLP Unit (Fin 2) (Fin 2) :=
      { cost := fun j ↦ if j = 0 then -1 else 0
        mat := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
        rhs := fun _ ↦ 0
        rhsUB := fun ξ j ↦ cap j * ξ j
        domain := {y | ∀ j, 0 ≤ y j ∧ y j ≤ cap j}
        convex_domain := by
          rintro y₁ hy₁ y₂ hy₂ a b ha hb hab j
          have h1 := hy₁ j
          have h2 := hy₂ j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
          calc
            a * y₁ j + b * y₂ j ≤ a * cap j + b * cap j :=
              add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
            _ = (a + b) * cap j := by ring
            _ = cap j := by rw [hab, one_mul] }
    let M : Fin 2 → ℝ := fun _ ↦ 1
    let ξ : Fin 2 → ℝ := fun _ ↦ 1
    (¬ ∃ α : Unit → ℝ, ∀ j, (D.matᵀ *ᵥ α) j ≤ D.cost j + M j * (1 - ξ j)) ∧
    (∃ (α : Unit → ℝ) (β : Fin 2 → ℝ),
      attackerPenaltyDualFeasible D M ξ α β ∧
      α ⬝ᵥ D.rhs - β ⬝ᵥ cap = -2 ∧
      -2 ≤ lpBinaryPenaltyRecourse D M ξ) := by
  intro cap D M ξ
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα⟩
    have h0 := hα 0
    have h1 := hα 1
    simp only [D, M, ξ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton] at h0 h1
    norm_num at h0 h1
    linarith
  · let α : Unit → ℝ := fun _ ↦ 0
    let β : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    have hDual : attackerPenaltyDualFeasible D M ξ α β := by
      refine ⟨fun j ↦ by dsimp [β]; split_ifs <;> norm_num, fun j ↦ ?_⟩
      fin_cases j <;>
        simp [D, M, ξ, α, β, Matrix.mulVec, dotProduct]
    have hWeak := attackerPenaltyDual_weak_duality D cap M ξ (fun _ hy ↦ hy) hDual
      ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, by norm_num [cap]⟩,
        by ext ⟨⟩; simp [D, Matrix.mulVec, dotProduct]⟩
    have hval : α ⬝ᵥ D.rhs - β ⬝ᵥ cap = -2 := by
      simp [D, cap, α, β, dotProduct]
    exact ⟨α, β, hDual, hval, hval ▸ hWeak⟩

/-- Attacker tree-epigraph dual feasibility for fixed defender decision `x` on a partition tree `T`:
`v ∈ G.attackerSet`, every leaf `Δ ∈ T.leavesList` has dual-feasible multipliers `(α Δ, β Δ)` for
`lpBinaryPenaltyRecourse D M (cellMean (G.prob x v) Δ)` over `D.domain ⊆ [0, cap]` with leaf
bound `leafVal Δ ≤ α Δ ⬝ᵥ D.rhs - β Δ ⬝ᵥ cap`, and the root objective satisfies
`θ₀ ≤ PartTree.treeEpiEval (G.prob x v) leafVal T`. -/
@[expose] def treeAttackerDualFeasible
    (D : RecourseLP ι₁ ι₂ ι₂) (cap M : ι₂ → ℝ) (G : TriLevelGame Def Att (ι₂ → ℝ))
    (T : PartTree (ι₂ → ℝ)) (x : Def)
    (v : Att) (θ₀ : ℝ) (leafVal : Finset (ι₂ → ℝ) → ℝ)
    (α : Finset (ι₂ → ℝ) → ι₁ → ℝ) (β : Finset (ι₂ → ℝ) → ι₂ → ℝ) : Prop :=
  v ∈ G.attackerSet ∧
  (∀ Δ ∈ T.leavesList,
    attackerPenaltyDualFeasible D M (cellMean (G.prob x v) Δ) (α Δ) (β Δ) ∧
      leafVal Δ ≤ α Δ ⬝ᵥ D.rhs - β Δ ⬝ᵥ cap) ∧
  θ₀ ≤ PartTree.treeEpiEval (G.prob x v) leafVal T

lemma treeAttackerDualFeasible_def
    (D : RecourseLP ι₁ ι₂ ι₂) (cap M : ι₂ → ℝ) (G : TriLevelGame Def Att (ι₂ → ℝ))
    (T : PartTree (ι₂ → ℝ)) (x : Def)
    (v : Att) (θ₀ : ℝ) (leafVal : Finset (ι₂ → ℝ) → ℝ)
    (α : Finset (ι₂ → ℝ) → ι₁ → ℝ) (β : Finset (ι₂ → ℝ) → ι₂ → ℝ) :
    treeAttackerDualFeasible D cap M G T x v θ₀ leafVal α β =
      (v ∈ G.attackerSet ∧
      (∀ Δ ∈ T.leavesList,
        attackerPenaltyDualFeasible D M (cellMean (G.prob x v) Δ) (α Δ) (β Δ) ∧
          leafVal Δ ≤ α Δ ⬝ᵥ D.rhs - β Δ ⬝ᵥ cap) ∧
      θ₀ ≤ PartTree.treeEpiEval (G.prob x v) leafVal T) := rfl

@[simp, grind =] lemma treeAttackerDualFeasible_iff
    {D : RecourseLP ι₁ ι₂ ι₂} {cap M : ι₂ → ℝ} {G : TriLevelGame Def Att (ι₂ → ℝ)}
    {T : PartTree (ι₂ → ℝ)} {x : Def}
    {v : Att} {θ₀ : ℝ} {leafVal : Finset (ι₂ → ℝ) → ℝ}
    {α : Finset (ι₂ → ℝ) → ι₁ → ℝ} {β : Finset (ι₂ → ℝ) → ι₂ → ℝ} :
    treeAttackerDualFeasible D cap M G T x v θ₀ leafVal α β ↔
      v ∈ G.attackerSet ∧
      (∀ Δ ∈ T.leavesList,
        attackerPenaltyDualFeasible D M (cellMean (G.prob x v) Δ) (α Δ) (β Δ) ∧
          leafVal Δ ≤ α Δ ⬝ᵥ D.rhs - β Δ ⬝ᵥ cap) ∧
      θ₀ ≤ PartTree.treeEpiEval (G.prob x v) leafVal T := .rfl

/-- Every feasible solution `(v, θ₀, leafVal, α, β)` of the attacker tree-epigraph dual problem
satisfies
`θ₀ ≤ partitionUpperBound G (lpBinaryPenaltyRecourse D M) ((T.toPartition hT).copy hRoot) x v`. -/
theorem treeAttackerDualFeasible.le_partitionUpperBound [DecidableEq (ι₂ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₂) (cap M : ι₂ → ℝ) (G : TriLevelGame Def Att (ι₂ → ℝ))
    (hDom : ∀ y ∈ D.domain, ∀ j, 0 ≤ y j ∧ y j ≤ cap j)
    (hFixNe : {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}.Nonempty)
    {T : PartTree (ι₂ → ℝ)} (hT : T.IsPartitionTree) (hRoot : T.rootCell = G.support)
    {x : Def} (hx : x ∈ G.defenderSet)
    {v : Att} {θ₀ : ℝ} {leafVal : Finset (ι₂ → ℝ) → ℝ}
    {α : Finset (ι₂ → ℝ) → ι₁ → ℝ} {β : Finset (ι₂ → ℝ) → ι₂ → ℝ}
    (hFeas : treeAttackerDualFeasible D cap M G T x v θ₀ leafVal α β) :
    θ₀ ≤ partitionUpperBound G (lpBinaryPenaltyRecourse D M)
      ((T.toPartition hT).copy hRoot) x v := by
  have hp := G.isFiniteProbDist x hx v hFeas.1
  have hleaf : ∀ Δ ∈ T.leavesList,
      leafVal Δ ≤ lpBinaryPenaltyRecourse D M (cellMean (G.prob x v) Δ) := fun Δ hΔ ↦
    (hFeas.2.1 Δ hΔ).2.trans
      (attackerPenaltyDual_weak_duality D cap M _ hDom (hFeas.2.1 Δ hΔ).1 hFixNe)
  have hmono := PartTree.treeEpiEval_mono hp hT (hRoot ▸ le_rfl) hleaf
  rw [PartTree.treeEpiEval_eq_sum_leaves hp
    (fun Δ ↦ lpBinaryPenaltyRecourse D M (cellMean (G.prob x v) Δ)) T hT hRoot] at hmono
  rw [partitionUpperBound_apply, partitionBound_apply, Finpartition.copy_parts]
  exact hFeas.2.2.trans hmono

/-- Affine Benders dual-multiplier leaf cut `ξ ↦ α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ` for `lpRecourse D`. -/
@[expose] def bendersLeafCut (D : RecourseLP ι₁ ι₂ ι₃) (α : ι₁ → ℝ) (β : ι₂ → ℝ)
    (ξ : ι₃ → ℝ) : ℝ :=
  α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ

lemma bendersLeafCut_def (D : RecourseLP ι₁ ι₂ ι₃) (α : ι₁ → ℝ) (β : ι₂ → ℝ) (ξ : ι₃ → ℝ) :
    bendersLeafCut D α β ξ = α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ := rfl

@[simp, grind =] lemma bendersLeafCut_apply (D : RecourseLP ι₁ ι₂ ι₃) (α : ι₁ → ℝ) (β : ι₂ → ℝ)
    (ξ : ι₃ → ℝ) : bendersLeafCut D α β ξ = α ⬝ᵥ D.rhs - β ⬝ᵥ D.rhsUB ξ := rfl

/-- **Validity of leaf Benders optimality cuts**: for any dual feasible `(α, β)` and primal-feasible
realization `ξ`, `bendersLeafCut D α β ξ ≤ lpRecourse D ξ`. -/
theorem bendersLeafCut_valid (D : RecourseLP ι₁ ι₂ ι₃) (hNonneg : D.domain ⊆ Set.Ici 0)
    {α : ι₁ → ℝ} {β : ι₂ → ℝ} (hDual : attackerCellDualFeasible D α β) {ξ : ι₃ → ℝ}
    (hFeas : ∃ y, lpPrimalFeasible D ξ y) :
    bendersLeafCut D α β ξ ≤ lpRecourse D ξ :=
  attackerCellDual_weak_duality D hNonneg hDual hFeas

/-- Defender tree-epigraph Benders master feasibility for partition tree `T`, finite attacker plan
set `Vfin`, and dual leaf cuts `(α Δ v, β Δ v)`. -/
@[expose] def treeDefenderBendersFeasible
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (T : PartTree (ι₃ → ℝ)) (Vfin : Finset Att)
    (α : Finset (ι₃ → ℝ) → Att → ι₁ → ℝ) (β : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ)
    (x : Def) (θ₀ : ℝ) : Prop :=
  x ∈ G.defenderSet ∧
  (∀ v ∈ Vfin, ∀ Δ ∈ T.leavesList, attackerCellDualFeasible D (α Δ v) (β Δ v)) ∧
  ∀ v ∈ Vfin,
    PartTree.treeEpiEval (G.prob x v)
      (fun Δ ↦ bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ)) T ≤ θ₀

lemma treeDefenderBendersFeasible_def
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (T : PartTree (ι₃ → ℝ)) (Vfin : Finset Att)
    (α : Finset (ι₃ → ℝ) → Att → ι₁ → ℝ) (β : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ)
    (x : Def) (θ₀ : ℝ) :
    treeDefenderBendersFeasible D G T Vfin α β x θ₀ =
      (x ∈ G.defenderSet ∧
      (∀ v ∈ Vfin, ∀ Δ ∈ T.leavesList, attackerCellDualFeasible D (α Δ v) (β Δ v)) ∧
      ∀ v ∈ Vfin,
        PartTree.treeEpiEval (G.prob x v)
          (fun Δ ↦ bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ)) T ≤ θ₀) := rfl

@[simp, grind =] lemma treeDefenderBendersFeasible_iff
    {D : RecourseLP ι₁ ι₂ ι₃} {G : TriLevelGame Def Att (ι₃ → ℝ)}
    {T : PartTree (ι₃ → ℝ)} {Vfin : Finset Att}
    {α : Finset (ι₃ → ℝ) → Att → ι₁ → ℝ} {β : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ}
    {x : Def} {θ₀ : ℝ} :
    treeDefenderBendersFeasible D G T Vfin α β x θ₀ ↔
      x ∈ G.defenderSet ∧
      (∀ v ∈ Vfin, ∀ Δ ∈ T.leavesList, attackerCellDualFeasible D (α Δ v) (β Δ v)) ∧
      ∀ v ∈ Vfin,
        PartTree.treeEpiEval (G.prob x v)
          (fun Δ ↦ bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ)) T ≤ θ₀ := .rfl

/-- Tree-Benders leaf-cut evaluation underestimates `partitionLowerBound` for every `v ∈ Vfin`, and
when every leaf cut is tight at `cellMean (G.prob x v) Δ`, `partitionLowerBound ≤ θ₀`. -/
theorem treeDefenderBendersFeasible.treeEpiEval_le_partitionLowerBound [DecidableEq (ι₃ → ℝ)]
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (hNonneg : D.domain ⊆ Set.Ici 0) (hQ : G.recourse = lpRecourse D)
    {T : PartTree (ι₃ → ℝ)} (hT : PartTree.IsPartitionTree T) (hRoot : T.rootCell = G.support)
    {Vfin : Finset Att} (hVsub : ↑Vfin ⊆ G.attackerSet)
    {α : Finset (ι₃ → ℝ) → Att → ι₁ → ℝ} {β : Finset (ι₃ → ℝ) → Att → ι₂ → ℝ}
    {x : Def} {θ₀ : ℝ} (hFeas : treeDefenderBendersFeasible D G T Vfin α β x θ₀)
    (hCellFeas : ∀ v ∈ Vfin, ∀ Δ ∈ T.leavesList,
      ∃ y, lpPrimalFeasible D (cellMean (G.prob x v) Δ) y) :
    (∀ v ∈ Vfin,
      PartTree.treeEpiEval (G.prob x v)
        (fun Δ ↦ bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ)) T ≤
          partitionLowerBound G ((T.toPartition hT).copy hRoot) x v) ∧
    (∀ v ∈ Vfin,
      (∀ Δ ∈ T.leavesList,
        bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ) =
          lpRecourse D (cellMean (G.prob x v) Δ)) →
      partitionLowerBound G ((T.toPartition hT).copy hRoot) x v ≤ θ₀) := by
  refine ⟨fun v hv ↦ ?_, fun v hv hTight ↦ ?_⟩
  · have hp := G.isFiniteProbDist x hFeas.1 v (hVsub hv)
    rw [PartTree.treeEpiEval_eq_sum_leaves hp _ T hT hRoot, partitionLowerBound_apply,
      partitionBound_apply, Finpartition.copy_parts, hQ]
    refine Finset.sum_le_sum fun Δ hΔ ↦ ?_
    have hΔmem : Δ ∈ T.leavesList := List.mem_toFinset.mp hΔ
    have hle : bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ) ≤
        lpRecourse D (cellMean (G.prob x v) Δ) :=
      bendersLeafCut_valid D hNonneg (hFeas.2.1 v hv Δ hΔmem) (hCellFeas v hv Δ hΔmem)
    exact mul_le_mul_of_nonneg_left hle
      (cellProb_nonneg hp ((T.toPartition hT).copy hRoot |>.le hΔ))
  · have hp := G.isFiniteProbDist x hFeas.1 v (hVsub hv)
    have heq : partitionLowerBound G ((T.toPartition hT).copy hRoot) x v =
        PartTree.treeEpiEval (G.prob x v)
          (fun Δ ↦ bendersLeafCut D (α Δ v) (β Δ v) (cellMean (G.prob x v) Δ)) T := by
      rw [PartTree.treeEpiEval_eq_sum_leaves hp _ T hT hRoot, partitionLowerBound_apply,
        partitionBound_apply, Finpartition.copy_parts, hQ]
      refine Finset.sum_congr rfl fun Δ hΔ ↦ ?_
      rw [hTight Δ (List.mem_toFinset.mp hΔ)]
    exact heq.trans_le (hFeas.2.2 v hv)

/-- Deterministic Equivalent Formulation (DEF) epigraph feasibility for the defender over scenario
support `G.support` and finite attacker plan set `Vfin`. -/
@[expose] def defMasterFeasible (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (Vfin : Finset Att) (x : Def) (θ : ℝ) (y : (ι₃ → ℝ) → Att → ι₂ → ℝ) : Prop :=
  x ∈ G.defenderSet ∧
  (∀ v ∈ Vfin, ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ v)) ∧
  ∀ v ∈ Vfin, ∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ v) ≤ θ

lemma defMasterFeasible_def (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (Vfin : Finset Att) (x : Def) (θ : ℝ) (y : (ι₃ → ℝ) → Att → ι₂ → ℝ) :
    defMasterFeasible D G Vfin x θ y =
      (x ∈ G.defenderSet ∧
      (∀ v ∈ Vfin, ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ v)) ∧
      ∀ v ∈ Vfin, ∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ v) ≤ θ) := rfl

@[simp, grind =] lemma defMasterFeasible_iff {D : RecourseLP ι₁ ι₂ ι₃}
    {G : TriLevelGame Def Att (ι₃ → ℝ)} {Vfin : Finset Att}
    {x : Def} {θ : ℝ} {y : (ι₃ → ℝ) → Att → ι₂ → ℝ} :
    defMasterFeasible D G Vfin x θ y ↔
      x ∈ G.defenderSet ∧
      (∀ v ∈ Vfin, ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ v)) ∧
      ∀ v ∈ Vfin, ∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ v) ≤ θ := .rfl

/-- Every DEF-feasible defender solution `(x, θ, y)` satisfies `expectedRecourse G x v ≤ θ` for all
`v ∈ Vfin ⊆ G.attackerSet`. -/
theorem defMasterFeasible.expectedRecourse_le (D : RecourseLP ι₁ ι₂ ι₃)
    (G : TriLevelGame Def Att (ι₃ → ℝ)) (hQ : G.recourse = lpRecourse D)
    {Vfin : Finset Att} (hVsub : ↑Vfin ⊆ G.attackerSet)
    {x : Def} {θ : ℝ} {y : (ι₃ → ℝ) → Att → ι₂ → ℝ}
    (hFeas : defMasterFeasible D G Vfin x θ y)
    (hBdd : ∀ ξ ∈ G.support, BddBelow ((D.cost ⬝ᵥ ·) '' {z : ι₂ → ℝ | lpPrimalFeasible D ξ z})) :
    ∀ v ∈ Vfin, expectedRecourse G x v ≤ θ := by
  intro v hv
  have hp := G.isFiniteProbDist x hFeas.1 v (hVsub hv)
  have hsum : expectedRecourse G x v ≤ ∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ v) := by
    rw [expectedRecourse_apply, finiteExpect_apply, hQ]
    refine Finset.sum_le_sum fun ξ hξ ↦ ?_
    have hrec : lpRecourse D ξ ≤ D.cost ⬝ᵥ y ξ v := by
      rw [lpRecourse_apply]
      exact csInf_le (hBdd ξ hξ) ⟨y ξ v, hFeas.2.1 v hv ξ hξ, rfl⟩
    exact mul_le_mul_of_nonneg_left hrec (hp.nonneg hξ)
  exact hsum.trans (hFeas.2.2 v hv)

/-- Binary-allocation multilinear DEF defender feasibility with product probabilities
`∏ k, binaryLevelProb L L' f x v k (ξ k)`. -/
@[expose] def defProductMasterFeasible [Fintype ι₃] (L L' : ℕ) (B : ℝ)
    (f : ι₃ → ℝ → Fin (L + 1) → Fin (L' + 1) → ℝ)
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame (ι₃ → Fin (L + 1) → ℝ)
      (ι₃ → Fin (L' + 1) → ℝ) (ι₃ → ℝ))
    (Vfin : Finset (ι₃ → Fin (L' + 1) → ℝ))
    (x : ι₃ → Fin (L + 1) → ℝ) (θ : ℝ)
    (y : (ι₃ → ℝ) → (ι₃ → Fin (L' + 1) → ℝ) → ι₂ → ℝ) : Prop :=
  IsBinarySelectionFeasible L B x ∧ x ∈ G.defenderSet ∧
  (∀ v ∈ Vfin, ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ v)) ∧
  ∀ v ∈ Vfin,
    ∑ ξ ∈ G.support, (∏ k : ι₃, binaryLevelProb L L' f x v k (ξ k)) * (D.cost ⬝ᵥ y ξ v) ≤ θ

lemma defProductMasterFeasible_def [Fintype ι₃] (L L' : ℕ) (B : ℝ)
    (f : ι₃ → ℝ → Fin (L + 1) → Fin (L' + 1) → ℝ)
    (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame (ι₃ → Fin (L + 1) → ℝ)
      (ι₃ → Fin (L' + 1) → ℝ) (ι₃ → ℝ))
    (Vfin : Finset (ι₃ → Fin (L' + 1) → ℝ))
    (x : ι₃ → Fin (L + 1) → ℝ) (θ : ℝ)
    (y : (ι₃ → ℝ) → (ι₃ → Fin (L' + 1) → ℝ) → ι₂ → ℝ) :
    defProductMasterFeasible L L' B f D G Vfin x θ y =
      (IsBinarySelectionFeasible L B x ∧ x ∈ G.defenderSet ∧
      (∀ v ∈ Vfin, ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ v)) ∧
      ∀ v ∈ Vfin,
        ∑ ξ ∈ G.support, (∏ k : ι₃, binaryLevelProb L L' f x v k (ξ k)) * (D.cost ⬝ᵥ y ξ v) ≤
          θ) := rfl

@[simp, grind =] lemma defProductMasterFeasible_iff [Fintype ι₃] {L L' : ℕ} {B : ℝ}
    {f : ι₃ → ℝ → Fin (L + 1) → Fin (L' + 1) → ℝ}
    {D : RecourseLP ι₁ ι₂ ι₃} {G : TriLevelGame (ι₃ → Fin (L + 1) → ℝ)
      (ι₃ → Fin (L' + 1) → ℝ) (ι₃ → ℝ)}
    {Vfin : Finset (ι₃ → Fin (L' + 1) → ℝ)}
    {x : ι₃ → Fin (L + 1) → ℝ} {θ : ℝ}
    {y : (ι₃ → ℝ) → (ι₃ → Fin (L' + 1) → ℝ) → ι₂ → ℝ} :
    defProductMasterFeasible L L' B f D G Vfin x θ y ↔
      IsBinarySelectionFeasible L B x ∧ x ∈ G.defenderSet ∧
      (∀ v ∈ Vfin, ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ v)) ∧
      ∀ v ∈ Vfin,
        ∑ ξ ∈ G.support, (∏ k : ι₃, binaryLevelProb L L' f x v k (ξ k)) * (D.cost ⬝ᵥ y ξ v) ≤
          θ := .rfl

/-- When `G.prob` has the independent bilinear product form `IsProductDist (fun k x v ω ↦
binaryLevelProb L L' f x v k ω) G.prob`, `defProductMasterFeasible` transfers directly to
`defMasterFeasible`. -/
theorem defProductMasterFeasible.to_defMasterFeasible [Fintype ι₃] {L L' : ℕ} {B : ℝ}
    {f : ι₃ → ℝ → Fin (L + 1) → Fin (L' + 1) → ℝ}
    {D : RecourseLP ι₁ ι₂ ι₃}
    {G : TriLevelGame (ι₃ → Fin (L + 1) → ℝ) (ι₃ → Fin (L' + 1) → ℝ) (ι₃ → ℝ)}
    (hProd : IsProductDist (fun k x v ω ↦ binaryLevelProb L L' f x v k ω) G.prob)
    {Vfin : Finset (ι₃ → Fin (L' + 1) → ℝ)}
    {x : ι₃ → Fin (L + 1) → ℝ} {θ : ℝ}
    {y : (ι₃ → ℝ) → (ι₃ → Fin (L' + 1) → ℝ) → ι₂ → ℝ}
    (hFeas : defProductMasterFeasible L L' B f D G Vfin x θ y) :
    defMasterFeasible D G Vfin x θ y := by
  refine ⟨hFeas.2.1, hFeas.2.2.1, fun v hv ↦ ?_⟩
  have hcongr : ∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ v) =
      ∑ ξ ∈ G.support, (∏ k : ι₃, binaryLevelProb L L' f x v k (ξ k)) * (D.cost ⬝ᵥ y ξ v) :=
    Finset.sum_congr rfl fun ξ _ ↦ by rw [hProd x v ξ]
  rw [hcongr]
  exact hFeas.2.2.2 v hv

/-- Deterministic Equivalent Formulation (DEF) feasibility for the attacker's subproblem at fixed
defender decision `x`: `v ∈ G.attackerSet` and scenario recourse decisions `y ξ` are primal
feasible for every `ξ ∈ G.support`. -/
@[expose] def defAttackerFeasible (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (v : Att) (y : (ι₃ → ℝ) → ι₂ → ℝ) : Prop :=
  v ∈ G.attackerSet ∧ ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ)

lemma defAttackerFeasible_def (D : RecourseLP ι₁ ι₂ ι₃) (G : TriLevelGame Def Att (ι₃ → ℝ))
    (v : Att) (y : (ι₃ → ℝ) → ι₂ → ℝ) :
    defAttackerFeasible D G v y =
      (v ∈ G.attackerSet ∧ ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ)) := rfl

@[simp, grind =] lemma defAttackerFeasible_iff {D : RecourseLP ι₁ ι₂ ι₃}
    {G : TriLevelGame Def Att (ι₃ → ℝ)} {v : Att} {y : (ι₃ → ℝ) → ι₂ → ℝ} :
    defAttackerFeasible D G v y ↔
      v ∈ G.attackerSet ∧ ∀ ξ ∈ G.support, lpPrimalFeasible D ξ (y ξ) := .rfl

/-- For any DEF-feasible attacker pair `(v, y)`, `expectedRecourse G x v` is bounded above by the
scenario-weighted objective `∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ)` (with equality when
each `y ξ` attains `lpRecourse D ξ`). -/
theorem defAttackerFeasible.expectedRecourse_le_obj (D : RecourseLP ι₁ ι₂ ι₃)
    (G : TriLevelGame Def Att (ι₃ → ℝ)) (hQ : G.recourse = lpRecourse D)
    {x : Def} (hx : x ∈ G.defenderSet) {v : Att} {y : (ι₃ → ℝ) → ι₂ → ℝ}
    (hFeas : defAttackerFeasible D G v y)
    (hBdd : ∀ ξ ∈ G.support, BddBelow ((D.cost ⬝ᵥ ·) '' {z : ι₂ → ℝ | lpPrimalFeasible D ξ z})) :
    expectedRecourse G x v ≤ ∑ ξ ∈ G.support, G.prob x v ξ * (D.cost ⬝ᵥ y ξ) := by
  have hp := G.isFiniteProbDist x hx v hFeas.1
  rw [expectedRecourse_apply, finiteExpect_apply, hQ]
  refine Finset.sum_le_sum fun ξ hξ ↦ ?_
  have hrec : lpRecourse D ξ ≤ D.cost ⬝ᵥ y ξ := by
    rw [lpRecourse_apply]
    exact csInf_le (hBdd ξ hξ) ⟨y ξ, hFeas.2 ξ hξ, rfl⟩
  exact mul_le_mul_of_nonneg_left hrec (hp.nonneg hξ)

end TreeAndDEF

/-! ### 3. Algorithm gap certificates and finite-support exact termination -/

section AlgorithmConvergence

variable {Def Att E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Monotonicity of the restricted defender-attacker partition lower bound relative to the full
minimax optimal value: `dadPartitionLowerBound G Vbar Φ ≤ dadMinimaxValue G`. -/
theorem dadPartitionLowerBound_le_dadMinimaxValue (G : TriLevelGame Def Att E) {Vbar : Set Att}
    (hVsub : Vbar ⊆ G.attackerSet) (hXne : G.defenderSet.Nonempty) (hVne : Vbar.Nonempty)
    (Φ : Finpartition G.support)
    (hBddTrue : ∀ x ∈ G.defenderSet, BddAbove ((expectedRecourse G x) '' G.attackerSet))
    (hBddPhi : ∀ x ∈ G.defenderSet, BddAbove ((partitionLowerBound G Φ x) '' Vbar))
    (hBddInfPhi :
      BddBelow ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet)) :
    dadPartitionLowerBound G Vbar Φ ≤ dadMinimaxValue G := by
  have hBddTrueVbar : ∀ x ∈ G.defenderSet, BddAbove ((expectedRecourse G x) '' Vbar) :=
    fun x hx ↦ (hBddTrue x hx).mono (Set.image_mono hVsub)
  have hLB_le_res : dadPartitionLowerBound G Vbar Φ ≤ dadRestrictedValue G Vbar :=
    (proposition2_defender_monotone_bound G hVsub hXne hVne le_rfl hBddTrueVbar hBddPhi
      hBddInfPhi hBddInfPhi).2
  have hBddInfVbar :
      BddBelow ((fun x ↦ sSup ((expectedRecourse G x) '' Vbar)) '' G.defenderSet) :=
    ⟨dadPartitionLowerBound G Vbar Φ, by
      rintro _ ⟨x, hx, rfl⟩
      have hsub1 : dadPartitionLowerBound G Vbar Φ ≤
          sSup ((partitionLowerBound G Φ x) '' Vbar) :=
        csInf_le hBddInfPhi ⟨x, hx, rfl⟩
      have hsup : sSup ((partitionLowerBound G Φ x) '' Vbar) ≤
          sSup ((expectedRecourse G x) '' Vbar) :=
        sSup_le_sSup_of_forall_le hVne (hBddTrueVbar x hx) fun v hv ↦
          (lemma1_lower_bounds G hx (hVsub hv) le_rfl).2.1
      exact hsub1.trans hsup⟩
  exact hLB_le_res.trans (dadRestrictedValue_mono G hXne hVne hVsub hBddTrue hBddInfVbar)

/-- **SRA epsilon-optimality certificate (additive gap)**: if `xhat ∈ G.defenderSet` satisfies
`attackerOptimalValue G xhat - dadPartitionLowerBound G Vbar Φ ≤ δ`, then `xhat` is
`δ`-minimax-optimal: `dadMinimaxValue G ≤ attackerOptimalValue G xhat` and
`attackerOptimalValue G xhat - dadMinimaxValue G ≤ δ`. -/
theorem sra_eps_gap_certificate (G : TriLevelGame Def Att E) {Vbar : Set Att}
    (hVsub : Vbar ⊆ G.attackerSet) (hXne : G.defenderSet.Nonempty) (hVne : Vbar.Nonempty)
    (Φ : Finpartition G.support)
    {xhat : Def} (hxhat : xhat ∈ G.defenderSet) {δ : ℝ}
    (hGap : attackerOptimalValue G xhat - dadPartitionLowerBound G Vbar Φ ≤ δ)
    (hBddTrue : ∀ x ∈ G.defenderSet, BddAbove ((expectedRecourse G x) '' G.attackerSet))
    (hBddPhi : ∀ x ∈ G.defenderSet, BddAbove ((partitionLowerBound G Φ x) '' Vbar))
    (hBddInfPhi :
      BddBelow ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet))
    (hBddInfV :
      BddBelow ((fun x ↦ sSup ((expectedRecourse G x) '' G.attackerSet)) '' G.defenderSet)) :
    dadMinimaxValue G ≤ attackerOptimalValue G xhat ∧
      attackerOptimalValue G xhat - dadMinimaxValue G ≤ δ := by
  have h1 : dadMinimaxValue G ≤ attackerOptimalValue G xhat := by
    rw [dadMinimaxValue_apply, dadRestrictedValue_apply, attackerOptimalValue_apply]
    exact csInf_le hBddInfV ⟨xhat, hxhat, rfl⟩
  have hLB := dadPartitionLowerBound_le_dadMinimaxValue G hVsub hXne hVne Φ hBddTrue hBddPhi
    hBddInfPhi
  exact ⟨h1, by linarith⟩

/-- **SRA relative epsilon-optimality certificate**: if `0 ≤ ε` and
`attackerOptimalValue G xhat - dadPartitionLowerBound G Vbar Φ ≤`
`ε * dadPartitionLowerBound G Vbar Φ`, then `dadMinimaxValue G ≤ attackerOptimalValue G xhat` and
`attackerOptimalValue G xhat - dadMinimaxValue G ≤ ε * dadMinimaxValue G`. -/
theorem sra_relative_eps_gap_certificate (G : TriLevelGame Def Att E) {Vbar : Set Att}
    (hVsub : Vbar ⊆ G.attackerSet) (hXne : G.defenderSet.Nonempty) (hVne : Vbar.Nonempty)
    (Φ : Finpartition G.support)
    {xhat : Def} (hxhat : xhat ∈ G.defenderSet) {ε : ℝ} (hε : 0 ≤ ε)
    (hGap : attackerOptimalValue G xhat - dadPartitionLowerBound G Vbar Φ ≤
      ε * dadPartitionLowerBound G Vbar Φ)
    (hBddTrue : ∀ x ∈ G.defenderSet, BddAbove ((expectedRecourse G x) '' G.attackerSet))
    (hBddPhi : ∀ x ∈ G.defenderSet, BddAbove ((partitionLowerBound G Φ x) '' Vbar))
    (hBddInfPhi :
      BddBelow ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet))
    (hBddInfV :
      BddBelow ((fun x ↦ sSup ((expectedRecourse G x) '' G.attackerSet)) '' G.defenderSet)) :
    dadMinimaxValue G ≤ attackerOptimalValue G xhat ∧
      attackerOptimalValue G xhat - dadMinimaxValue G ≤ ε * dadMinimaxValue G := by
  have hLB := dadPartitionLowerBound_le_dadMinimaxValue G hVsub hXne hVne Φ hBddTrue hBddPhi
    hBddInfPhi
  have hδ : attackerOptimalValue G xhat - dadPartitionLowerBound G Vbar Φ ≤
      ε * dadMinimaxValue G :=
    hGap.trans (mul_le_mul_of_nonneg_left hLB hε)
  exact sra_eps_gap_certificate G hVsub hXne hVne Φ hxhat hδ hBddTrue hBddPhi hBddInfPhi hBddInfV

/-- **Attacker SRA epsilon-optimality certificate**: if for fixed `xhat ∈ G.defenderSet`,
`vhat ∈ G.attackerSet` maximizes `partitionLowerBound G Φ xhat` over `G.attackerSet` and for every
`v ∈ G.attackerSet` the cell upper bounds `cellUB v` satisfy
`dadCellError G (cellUB v) Δ xhat v ≤ ε` for all `Δ ∈ Φ.parts`, then
`expectedRecourse G xhat vhat ≤ attackerOptimalValue G xhat` and
`attackerOptimalValue G xhat - expectedRecourse G xhat vhat ≤ (Φ.parts.card : ℝ) * ε`. -/
theorem sra_attacker_eps_certificate (G : TriLevelGame Def Att E) (Φ : Finpartition G.support)
    {xhat : Def} (hxhat : xhat ∈ G.defenderSet) {vhat : Att} (hvhat : vhat ∈ G.attackerSet)
    (cellUB : Att → Finset E → ℝ) {ε : ℝ}
    (hUB : ∀ v ∈ G.attackerSet, ∀ Δ ∈ Φ.parts, 0 < cellProb (G.prob xhat v) Δ →
      cellExpect (G.prob xhat v) G.recourse Δ ≤ cellUB v Δ)
    (hErr : ∀ v ∈ G.attackerSet, ∀ Δ ∈ Φ.parts, dadCellError G (cellUB v) Δ xhat v ≤ ε)
    (hMax : ∀ v ∈ G.attackerSet,
      partitionLowerBound G Φ xhat v ≤ partitionLowerBound G Φ xhat vhat)
    (hBdd : BddAbove ((expectedRecourse G xhat) '' G.attackerSet)) :
    expectedRecourse G xhat vhat ≤ attackerOptimalValue G xhat ∧
      attackerOptimalValue G xhat - expectedRecourse G xhat vhat ≤ (Φ.parts.card : ℝ) * ε := by
  have hlow : expectedRecourse G xhat vhat ≤ attackerOptimalValue G xhat := by
    rw [attackerOptimalValue_apply]
    exact le_csSup hBdd ⟨vhat, hvhat, rfl⟩
  have hlb_vhat : partitionLowerBound G Φ xhat vhat ≤ expectedRecourse G xhat vhat :=
    (lemma1_lower_bounds G hxhat hvhat le_rfl).2.1
  have hsup_le : attackerOptimalValue G xhat ≤
      expectedRecourse G xhat vhat + (Φ.parts.card : ℝ) * ε := by
    rw [attackerOptimalValue_apply]
    refine csSup_le ⟨expectedRecourse G xhat vhat, vhat, hvhat, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hgap_v : expectedRecourse G xhat v - partitionLowerBound G Φ xhat v ≤
        ∑ Δ ∈ Φ.parts, dadCellError G (cellUB v) Δ xhat v :=
      expectedRecourse_sub_partitionLowerBound_le G Φ (cellUB v) hxhat hv (hUB v hv)
    have hsum_v : ∑ Δ ∈ Φ.parts, dadCellError G (cellUB v) Δ xhat v ≤
        (Φ.parts.card : ℝ) * ε :=
      sum_cellApproxError_le_card_mul_max Φ (hErr v hv)
    have hv_max := hMax v hv
    linarith
  exact ⟨hlow, by linarith⟩

/-- **Exact termination on finite discrete supports**: when the partition reaches the discrete
singleton partition `Φ = ⊥` and `xhat ∈ G.defenderSet` minimizes
`sSup ((partitionLowerBound G ⊥ x) '' G.attackerSet)` over `G.defenderSet`, `xhat` attains the
exact tri-level minimax optimal value `dadMinimaxValue G`. -/
theorem sra_finite_support_exact_termination (G : TriLevelGame Def Att E)
    {xhat : Def} (hxhat : xhat ∈ G.defenderSet)
    (hMin : ∀ x ∈ G.defenderSet,
      sSup ((partitionLowerBound G ⊥ xhat) '' G.attackerSet) ≤
        sSup ((partitionLowerBound G ⊥ x) '' G.attackerSet)) :
    dadMinimaxValue G = attackerOptimalValue G xhat := by
  have hfun : ∀ x, partitionLowerBound G ⊥ x = expectedRecourse G x := fun x ↦
    funext fun v ↦ partitionBound_bot_eq_finiteExpect (G.prob x v) G.recourse
  simp only [hfun] at hMin
  rw [dadMinimaxValue_apply, dadRestrictedValue_apply, attackerOptimalValue_apply]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨sSup ((expectedRecourse G xhat) '' G.attackerSet), by
      rintro _ ⟨x, hx, rfl⟩; exact hMin x hx⟩ ⟨xhat, hxhat, rfl⟩
  · exact le_csInf ⟨_, xhat, hxhat, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hMin x hx)

/-- On finite `G.support`, repeated strict refinements from any partition `Φ` can take at most
`G.support.card - Φ.parts.card` steps because `Φ.parts.card ≤ G.support.card`. -/
theorem card_parts_le_card_support (G : TriLevelGame Def Att E) (Φ : Finpartition G.support) :
    Φ.parts.card ≤ G.support.card := by
  calc
    Φ.parts.card = ∑ _Δ ∈ Φ.parts, 1 := by simp
    _ ≤ ∑ Δ ∈ Φ.parts, Δ.card := Finset.sum_le_sum fun Δ hΔ ↦
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Φ.ne_bot hΔ))
    _ = G.support.card := by
        have hbi : Φ.parts.biUnion id = G.support := Φ.biUnion_parts
        have hcard := Finset.card_biUnion (s := Φ.parts) (t := id) Φ.supIndep.pairwiseDisjoint
        simpa [hbi] using hcard.symm

end AlgorithmConvergence

end Papers.arxiv_2409_08385
