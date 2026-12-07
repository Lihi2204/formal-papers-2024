# A Monadic Calculus with Episodic Flows (`arXiv:2412.07939`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sotirios Henning, *A Monadic Calculus with Episodic Flows*
(`arXiv:2412.07939v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside namespace `Papers.arxiv_2412_07939`.

## Source & Attribution

- **Title**: *A Monadic Calculus with Episodic Flows*
- **Author(s)**: Sotirios Henning
- **Copyright**: Copyright © 2024 Sotirios Henning (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.07939 (`arXiv:2412.07939v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

Every compiled definition, proposition, corollary, and computational encoding in
`main.tex` is formalized on Mathlib's category-theory and matrix
carriers (`CategoryTheory.Cat`, `CategoryTheory.Paths`, `CategoryTheory.Groupoid`,
`CategoryTheory.Limits.Cone`, `Matrix`, `Submonoid`, `ℚˣ`):

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2412_07939/Defs.lean` | §1 & §2 (`L51–312`) | `Episodic`, `EpHom`, `instGroupoidEpisodic`, `Episode`, `reduction`, `ReducibleCategory`, `IsInspectible`, `isInspectible_iff_cone`, `CollectibleStructure`, `EpisodicStructure`, `ActionCategory`, `EpisodicFlowCategory`, `FlowCat`, `Action`, `ProcessLattice`, `inspectWalk`, `Action.inspect`, `ProcessLattice.failureCount`, `ProcessLattice.successCount`, `Action.epInverse`, `ProcessLattice.epInverse`, `ProcessLattice.compose` |
| `Papers/arxiv_2412_07939/EpisodicFlows.lean` | §1–§2 (`L163–287`) | `epFlowCat_of_closed_grid_subcategory`, `phiEpisodicFlowCategory`, `phi_exists_episodicFlow_witness`, `prop_2_1_inspection_flow_eq_succeed_omega_iff`, `remark_inspection_eq_succeed_omega_iff`, `prop_2_2_repaired`, `cor_2_2_1_repaired`, `prop_2_2_repaired_nonvacuity` |
| `Papers/arxiv_2412_07939/EncodingLogic.lean` | §2.1–§2.3 (`L295–419`) | `LiftColift`, `intLiftColift`, `reduction_inspect_intLiftLattice`, `intColiftLattice_intLiftLattice`, `intColiftLattice_addNumeral`, `intColiftLattice_subNumeralGe`, `intColiftLattice_subNumeralLt`, `intColiftLattice_negNumeral`, `ratLiftColift`, `ratColift_surjective`, `epOr_toBool`, `epAnd_toBool`, `epNot_toBool`, `epImp_toBool`, `epImpAlt_eq_epImp`, `epIff_toBool`, `eqpl_eq_omegaStar_iff`, `eqpl_eq_omega_iff` |
| `Papers/arxiv_2412_07939/TypingInvariance.lean` | §2.4–§2.5 (`L420–500`) | `TypedFlow`, `TypedFlow.morphismStructure`, `TypedFlow.partialMorphismStructure`, `TypedFlow.sameType_equivalence`, `same_lattice_not_sameType_witness`, `TypedFlow.SameType.precedes`, `InvariantGroup`, `primeInvariantGroup_divides_iff_dvd`, `StructuralInvariant`, `inspection_intersectionLattice`, `inspection_unionLattice` |
| `Papers/arxiv_2412_07939/EpisodicEntropy.lean` | §3 (`L501–575`) | `TypedAction`, `EntropicLoss`, `HasEntropicLoss`, `existsUnique_hasEntropicLoss`, `IsState`, `ElementFreedThrough`, `StateFreedThrough`, `stateFreedThrough_iff_forall_elementFreedThrough`, `Reference`, `prop_3_1_eval_all_omegaStar`, `prop_3_1_references_suffer_three_degrees_loss`, `prop_3_1_canonical`, `prop_3_1_nonvacuity` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2412.07939v2`), several
statements required small hypothesis or indexing clarifications to hold unconditionally. In each
case, we formalize both a compiling counterexample/witness under standard Lean axioms and the
repaired statement:

1. **Proposition 1.1 (`prop:EpFlowCat`, `main.tex:163–165`) — Episode closure and fullness.**
   The statement asks for a reducible subcategory $\mathcal{E}$ of $\mathbf{Cat}$ whose flows have
   the grid structure to be an episodic flow category. Without assuming that $\mathcal{E}$ is
   closed under the episode embedding $E(\mathcal{E}) \hookrightarrow \mathrm{ob}(\mathcal{E})$
   (and contains inspection functors to $\mathbf{Ep}$), a finite reducible subcategory such as
   $\mathbf{Ep}$ itself (having zero flows) cannot be episodic because
   $|E(\mathbf{Ep})| = 3 > 2 = |\mathrm{ob}(\mathbf{Ep})|$.
   - Witness: `Papers.arxiv_2412_07939.prop_1_1_finite_counterexample`.
   - Repair & instance: `Papers.arxiv_2412_07939.epFlowCat_of_closed_grid_subcategory` and
     `Papers.arxiv_2412_07939.phiEpisodicFlowCategory`.

2. **Proposition 2.2 (`main.tex:273–283`) and Corollary 2.2.1 (`main.tex:285–287`) — Nested empty
   subflows.**
   The statements assert $(\delta\langle\Lambda\rangle)^* = \delta\langle\Lambda^*\rangle$ and
   $S(\Lambda) = F(\Lambda^*)$ for every $m \times n$ process lattice $\Lambda$ with $m, n > 0$.
   Because an empty flow $\emptyset$ satisfies $\delta\langle\emptyset\rangle = \omega^*$ and
   $\emptyset^* = \emptyset$, the non-empty $1 \times 1$ lattice $\Lambda = (\emptyset)$ satisfies
   $(\delta\langle\Lambda\rangle)^* = \omega \neq \omega^* = \delta\langle\Lambda^*\rangle$ and
   $S(\Lambda) = 1 \neq 0 = F(\Lambda^*)$.
   - Witnesses: `Papers.arxiv_2412_07939.prop_2_2_counterexample` and
     `Papers.arxiv_2412_07939.cor_2_2_1_counterexample`.
   - Sharp repairs: `Papers.arxiv_2412_07939.reduction_inspect_epInverse_of_entryDuality`,
     `Papers.arxiv_2412_07939.counts_epInverse_of_entryDuality`,
     `Papers.arxiv_2412_07939.prop_2_2_repaired`, and
     `Papers.arxiv_2412_07939.cor_2_2_1_repaired` (holding for all hereditarily non-empty
     process lattices, including all flat lattices over $\mathrm{ob}(\mathbf{Ep})$).

3. **Numeral negation (`main.tex:355–357`).**
   For $a \ge 0$, the literal display stacks uninverted entries $\mathbf{a}_i = \omega^*$ above
   $\omega^*$. Inspection immediately succeeds at row $1$, yielding
   $\Delta_{\mathbb{Z}}^* = 1$ for every $a \ge 0$ rather than $-a$. Inverting the top $a$ entries
   to $\mathbf{a}_i^* = \omega$ (and taking the empty lattice at $a = 0$) recovers
   $\Delta_{\mathbb{Z}}(-a)$.
   - Witness: `Papers.arxiv_2412_07939.negNumeralLiteral_counterexample`.
   - Repair: `Papers.arxiv_2412_07939.negNumeral_eq_intLiftLattice` and
     `Papers.arxiv_2412_07939.intColiftLattice_negNumeral`.

4. **Linear indexing in `eqpl` (`main.tex:412`) and $\Theta_j$ row placement in $\mu\Lambda$
   (Definition 2.13, `def:MorphismStructure`, `main.tex:429`).**
   - In `eqpl`, flattening an $m \times n$ matrix via $i m + j$ collides on distinct entries when
     $m < n$ (e.g., $(0, 2)$ and $(1, 0)$ for $2 \times 3$, witnessed by
     `Papers.arxiv_2412_07939.eqpl_index_collision_counterexample`); row-major indexing
     $i n + j$ makes `eqpl` sound and complete (`eqpl_eq_omegaStar_iff`, `eqpl_eq_omega_iff`).
   - In Definition 2.13 (`def:MorphismStructure`), placing $\Theta_j$ on row $m$ collides with
     row $2i - 1$ at $m = 1, i = 1$ (witnessed by
     `Papers.arxiv_2412_07939.morphismStructure_row_m_collision_at_one`); placing $\Theta_j$ on
     row $2m$ fills all $2m \times n$ entries disjointly and matches the $(2m - 1) \times (n - 1)$
     partial morphism structure $\pi\Lambda$.

5. **Mutual exclusivity of $\dddot{\gamma}$ and $\gamma$ (Definition 3.1, `def:DegreesOfLoss`,
   `main.tex:507, 522–523`).**
   The prose at `main.tex:507` specifies that the fifth case ($\gamma$) requires that neither
   action precedes the other ($\neg(\alpha \vdash \alpha' \vee \alpha' \vdash \alpha)$), whereas
   the display formula at `main.tex:523` writes only $\alpha \nsim \alpha'$, allowing an overlap
   with `main.tex:522` ($\dddot{\gamma}$). Retaining the non-precedence clause from `main.tex:507`
   yields a unique partition of all action pairs (`existsUnique_hasEntropicLoss`), while still
   implying $\alpha \nsim \alpha'$ (`HasEntropicLoss.not_sameType_of_three`).
   - Overlap witness: `Papers.arxiv_2412_07939.literal_degreesOfLoss_overlap_witness`.
