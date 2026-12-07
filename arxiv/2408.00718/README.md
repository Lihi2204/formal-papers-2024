# A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP (`arXiv:2408.00718`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, neighborhood comparison theorems, Lagromory cutting-plane reference generation framework, and variable-fixing execution criteria from *A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP* (`arXiv:2408.00718`).

## Formalization Notes

Two statement discrepancies arise in `paper.tex` (`arXiv:2408.00718`, dated `2024-08-01`) when applied to general integer variables $x_j \in \mathbb{Z}$ with domain span $u_j - l_j > 1$. Both statements hold unconditionally in the binary and unit-span integer regime ($u_j - l_j \le 1$), where the spread-based interval contraction cannot eliminate outer rounded bounds.

### 1. Unqualified Relaxation Claim for Eq. (4) vs. Eq. (3)

- **Source location**: `paper.tex`, Section 2.1, line 151 (`arXiv:2408.00718`, 2024-08-01).
- **Note**: Line 151 states without qualification that when multiple reference solutions $\left\{\bar{x}^{(0)}, \bar{x}^{(1)}, \dots, \bar{x}^{(k)}\right\}$ are considered, the MRENS sub-MILP (4) is a relaxation of the RENS sub-MILP (3).
- **Mathematical explanation**: When an integer coordinate $j \in \mathcal{I}$ has reference spread ${x_j}_{\max} - {x_j}_{\min} \ge 1.0$, Eq. (4) imposes the bounds $\lceil {x_j}_{\min} \rceil \le x_j \le \lfloor {x_j}_{\max} \rfloor$. If $\bar{x}^{(0)}_j$ lies at or near an extreme endpoint (for example $\bar{x}^{(0)}_j = 0.2$ and $\bar{x}^{(1)}_j = 1.2$, so ${x_j}_{\min} = 0.2$, ${x_j}_{\max} = 1.2$), RENS allows $x_j \in \{\lfloor 0.2 \rfloor, \lceil 0.2 \rceil\} = \{0, 1\}$, whereas MRENS contracts the interval to $[\lceil 0.2 \rceil, \lfloor 1.2 \rfloor] = \{1\}$, excluding $x_j = 0$.
- **Machine-checked counterexamples** (`Papers/arxiv_2408_00718/MRENSCounterexamples.lean`, `Papers/arxiv_2408_00718/LagromoryWitnesses.lean`):
  - `Papers.arxiv_2408_00718.mrensNotRelaxationExample_counterexample` (`MRENSCounterexamples.lean`) and `Papers.arxiv_2408_00718.mrensNotRelaxationExample_lagromory_witness` (`LagromoryWitnesses.lean`): on a feasible `Fin 3 × Fin 2` mixed-integer linear program (`intVars = {0}`, `0 ≤ x ≤ (2, 3)`), `x₀ = ![1/5, 9/5]` is the unique LP relaxation optimum, `x₁ = ![6/5, 4/5]` is LP-feasible and is the unique minimizer of the Lagrangian-perturbed LP objective `-3 x₀ - x₁ + 6` for the valid mixed-integer cut `3 x₀ + x₁ ≥ 3` with `λ = 2`, yet the RENS-optimal solution `![0, 3]` (objective `3`) is excluded from `Papers.arxiv_2408_00718.MILPInstance.mrensFeasibleSet`, causing MRENS to attain a strictly worse optimum `![1, 1]` of objective `4 > 3`.
  - `Papers.arxiv_2408_00718.gmiNotRelaxationExample_witness` (`LagromoryWitnesses.lean`): on a feasible `Fin 3 × Fin 2` pure-integer linear program (`0 ≤ x ≤ (2, 3)`), `x₀ = ![1/5, 23/10]` is the unique LP relaxation optimum, `x₁ = ![6/5, 13/10]` is the unique minimizer along a valid 1-step Lagromory run dualizing the exact simplex-tableau Gomory mixed-integer (GMI) cut `gmiNotRelaxationCut` (`s₀ + (1/4) s₁ ≥ 1`, i.e., `(15/4) x₀ + (5/2) x₁ ≥ 15/2`, with `λ = 11/5`), yet the RENS-optimal solution `![0, 3]` (objective `15`) is excluded from `mrensFeasibleSet`, causing MRENS to attain a strictly worse optimum `![1, 2]` of objective `16 > 15`.
  - `Papers.arxiv_2408_00718.mrensEmptyWhileRENSNonemptyExample_counterexample` (`MRENSCounterexamples.lean`): on a feasible `Fin 3 × Fin 2` pure-integer linear program (`0 ≤ x ≤ (2, 3)`), RENS around the unique LP optimum `![1/5, 23/10]` is nonempty (containing `![0, 3]`), whereas MRENS around `![![1/5, 23/10], ![6/5, 13/10]]` is completely empty (`= ∅`).
- **Sharp amended theorems** (`Papers/arxiv_2408_00718/MRENSComparison.lean`):
  - Exact coordinatewise interval containment: `Papers.arxiv_2408_00718.mrensInterval_contains_rensInterval_iff` and `Papers.arxiv_2408_00718.MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_bounds` (with objective bound `Papers.arxiv_2408_00718.MILPInstance.mrens_obj_le_rens_obj_of_bounds`).
  - Small-spread regime (`refMax refs j - refMin refs j < 1`): `Papers.arxiv_2408_00718.MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_spread_lt_one`.
  - Unconditional binary and unit-span integer regime (`u_j - l_j ≤ 1` for all `j ∈ intVars` and bounded references): `Papers.arxiv_2408_00718.MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds` and `Papers.arxiv_2408_00718.MILPInstance.rensFeasibleSet_subset_mrensFeasibleSet_of_isPureBinary`.

### 2. Unqualified Integer-Variable Fixing Monotonicity Claim

- **Source location**: `paper.tex`, Section 3, lines 192–193 (`arXiv:2408.00718`, 2024-08-01).
- **Note**: The text states without domain restriction that MRENS fixes fewer integer variables while constructing sub-MILP (4) compared to RENS (and hence satisfies the 50% integer variable fixing threshold less often).
- **Mathematical explanation**: Under the same spread-$\ge 1.0$ contraction mechanism above, if $\bar{x}^{(0)}_j = 0.5$ and $\bar{x}^{(1)}_j = 1.5$ for a general integer variable $0 \le x_j \le 2$, RENS leaves $x_j \in \{0, 1\}$ unfixed while MRENS narrows $[\lceil 0.5 \rceil, \lfloor 1.5 \rfloor] = [1, 1]$ and fixes $x_j = 1$.
- **Machine-checked counterexample** (`Papers/arxiv_2408_00718/FixingThresholds.lean`):
  - `Papers.arxiv_2408_00718.exists_mrensIntFixingRate_gt_rensIntFixingRate`: constructs a feasible `Fin 4 × Fin 2` pure-integer MILP (`0 ≤ x ≤ 2`) and a valid 1-step exact GMI-cut Lagromory run (`run.iterates 0 = ![1/2, 1/2]` unique LP optimum, `run.iterates 1 = ![3/2, 3/2]` obtained by dualizing both tableau GMI cuts `(10/3) x₀ + (8/3) x₁ ≥ 4` and `(8/3) x₀ + (10/3) x₁ ≥ 4` with `λ = 1/2`) such that RENS fixes `0%` of integer variables (failing SCIP's `50%` threshold) while MRENS fixes `100%` (satisfying the `50%` threshold).
- **Sharp amended theorems** (`Papers/arxiv_2408_00718/FixingThresholds.lean`):
  - `Papers.arxiv_2408_00718.MILPInstance.mrensFixedIntVars_subset_rensFixedIntVars_of_hasUnitSpanIntBounds`, `Papers.arxiv_2408_00718.MILPInstance.mrensIntFixingRate_le_rensIntFixingRate_of_hasUnitSpanIntBounds`, and `Papers.arxiv_2408_00718.MILPInstance.satisfiesMinIntFixing_rens_of_mrens_of_hasUnitSpanIntBounds` prove that for binary and unit-span integer variables ($u_j - l_j \le 1$) with bounded references, MRENS always fixes a subset of the integer variables fixed by RENS.

## Source & Attribution

- **Title**: *A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP*
- **Author(s)**: Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner
- **Copyright**: Copyright © 2024 Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner (retained under CC BY 4.0; no separate copyright notice is embedded in the source `.tex`).
- **Source**: https://arxiv.org/abs/2408.00718 (`arXiv:2408.00718v1`, dated `2024-08-01`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs (and recording sharp repairs and counterexamples where needed). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

- **Axioms and soundness**: All declarations in `Papers.arxiv_2408_00718` are proved with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero open-conjecture assumptions, and zero external megatheorem axioms.
- **Formalization boundary**: Every mathematical definition, optimization formulation, and theoretical or algorithmic claim in Sections 1–2 and the working-limit / variable-fixing rules of Section 3 (`paper.tex`, lines 181–195) are formalized. Section 3's empirical SCIP 9.0.0 benchmark solver outputs on MIPLIB 2017 (Tables 1–2) and Section 4's concluding discussion are experimental benchmark logs and informal remarks not formalized as mathematical theorems.
- **Umbrella module**: [`Papers/arxiv_2408_00718.lean`](Papers/arxiv_2408_00718/) (all paper-specific declarations reside inside `namespace Papers.arxiv_2408_00718`).

| Module | Source section (`paper.tex`) | Key Lean declarations (`Papers.arxiv_2408_00718.*`) |
|:--- |:--- |:--- |
| [`MILP.lean`](Papers/arxiv_2408_00718/MILP.lean) | Section 1 (Eqs. (1)–(2)) | `MILPInstance`, `IsPureBinary`, `HasUnitSpanIntBounds`, `restrictBounds`, `lpFeasibleSet`, `feasibleSet`, `IsLPOptimal`, `IsOptimal`, `lp_obj_le_milp_obj`, `exists_isLPOptimal_of_lpFeasibleSet_nonempty` |
| [`MILPExamples.lean`](Papers/arxiv_2408_00718/MILPExamples.lean) | Section 1 (Eqs. (1)–(2)) | `mixedIntExample`, `mixedIntExample_nondegenerate`, `pureBinaryExample`, `pureBinaryExample_nondegenerate` |
| [`RENS.lean`](Papers/arxiv_2408_00718/RENS.lean) | Section 2.1 (Eq. (3)) | `rensSubMILP`, `IsRENSFeasible`, `rens_eq_of_isIntegralAt`, `rens_mem_pair_of_not_isIntegralAt`, `rensFeasibleSet_eq_feasibleSet_of_isPureBinary`, `rensInfeasibleExample`, `rensInfeasibleExample_witness` |
| [`MRENS.lean`](Papers/arxiv_2408_00718/MRENS.lean) | Section 2.1 (Eq. (4)) | `refMin`, `refMax`, `mrensIntLower`, `mrensIntUpper`, `mrensIntLower_le_mrensIntUpper`, `mrensSubMILP`, `IsMRENSFeasible`, `IsMRENSOptimal`, `mem_mrensFeasibleSet_of_ref_isFeasible`, `rensInfeasibleExample_mrens_nonempty` |
| [`MRENSComparison.lean`](Papers/arxiv_2408_00718/MRENSComparison.lean) | Section 2.1 (line 151, Eq. (4) vs. Eq. (3)) | `mrensSubMILP_eq_rensSubMILP_of_subsingleton`, `mrensFeasibleSet_eq_rensFeasibleSet_of_const`, `mrensInterval_contains_rensInterval_iff`, `rensFeasibleSet_subset_mrensFeasibleSet_of_spread_lt_one`, `rensFeasibleSet_subset_mrensFeasibleSet_of_hasUnitSpanIntBounds`, `rensFeasibleSet_subset_mrensFeasibleSet_of_isPureBinary` |
| [`MRENSCounterexamples.lean`](Papers/arxiv_2408_00718/MRENSCounterexamples.lean) | Section 2.1 (line 151, Eq. (4) vs. Eq. (3)) | `mrensNotRelaxationExample`, `mrensNotRelaxationExample_counterexample`, `mrensEmptyWhileRENSNonemptyExample`, `mrensEmptyWhileRENSNonemptyExample_counterexample` |
| [`Lagromory.lean`](Papers/arxiv_2408_00718/Lagromory.lean) | Section 2.2 (lines 154–173) | `LinearCut`, `gmiRowCut`, `lagrangianObj`, `lagrangianObj_opt_le_milp_obj`, `LagromoryStep`, `LagromoryRun`, `selectThreeRefs`, `card_selectThreeRefs_le_three`, `rensFeasibleSet_subset_selectThreeRefs_of_hasUnitSpanIntBounds` |
| [`LagromoryWitnesses.lean`](Papers/arxiv_2408_00718/LagromoryWitnesses.lean) | Section 2.2 & Section 2.1 (line 151) | `pureBinaryLagromoryRun_witness`, `mrensNotRelaxationExample_lagromory_witness`, `gmiNotRelaxationExample`, `gmiNotRelaxationCut`, `gmiNotRelaxationRun`, `gmiNotRelaxationExample_witness` |
| [`FixingThresholds.lean`](Papers/arxiv_2408_00718/FixingThresholds.lean) | Section 3 (lines 181–195) | `SCIPWorkingLimits`, `scipDefaultWorkingLimits`, `rensFixedIntVars`, `mrensFixedIntVars`, `subMILPFixedVars`, `intFixingRate`, `totalFixingRate`, `mrensFixedIntVars_subset_rensFixedIntVars_of_hasUnitSpanIntBounds`, `exists_mrensIntFixingRate_gt_rensIntFixingRate` |
