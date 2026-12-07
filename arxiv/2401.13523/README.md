# Uniquely Compatible Transfer Systems for Cyclic Groups of Order $p^r q^s$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2401.13523v2` by Kristen Mazur, Angélica M. Osorno,
Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, and Valentina Zapata Castro.

## Formalization Notes

All definitions, lemmas, propositions, theorems, corollaries, and Remark 4.18 enumeration formulas
in Kristen Mazur, Angélica M. Osorno, Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, and
Valentina Zapata Castro, *"Uniquely compatible transfer systems for cyclic groups of order
$p^r q^s$"* (`arXiv:2401.13523v2`) hold as stated without modification. Below we record two minor
coordinate/diagram discrepancies in illustrative examples:

1. **Section 3, Example 3.2 (, `main.tex`,
   lines 884–947, `arXiv:2401.13523v2`)**:
   - **Source text (lines 884–885)**: *"The second criterion of `\Cref{def:CompatTSs}` (i.e.,
     `\Cref{fig:CompatDiag}`) states that since these two are compatible and the transfer system on
     the right contains the edge $(0,0)\to (2,0)$, then it must contain the edge $(1,0)\to (2,1)$
     as well."*
   - **Formalization note**: In the accompanying TikZ diagram (lines 920–942), the right-hand
     $C_{p^2 q}$-transfer system (`compatTSRight`) does not contain the edge $(1, 0) \to (2, 1)$
     (indeed, adjoining $(1, 0) \to (2, 1)$ would force $(1, 0) \to (2, 0)$ by restriction along
     $(2, 0)$ and make the right-hand system complete, whereas Example 3.10  uses
     this compatible pair as a proper non-complete witness). Applying Criterion 2 of Definition 3.1
     with $A = (2, 1)$, $B = (2, 0)$, and $C = (0, 1)$ (so $B \cap C = (0, 0)$) instead forces the
     edge $(0, 1) \to (2, 1)$, which matches the bent edge `(01b) to (21b)` drawn on line 933.
   - **Lean counterexample and repair (`Papers/arxiv_2401_13523/SmallestCompatible.lean`)**:
     `not_compatTSRight_rel_one_zero_two_one` and the group-level theorem
     `not_compatTSRightZMod12_rel` (on `TransferSystem (Multiplicative (ZMod 12))`) verify that
     `(compatTSLeft, compatTSRight)` is a compatible pair containing $(0, 0) \to (2, 0)$ without
     containing $(1, 0) \to (2, 1)$, while `compatTSRight_rel_zero_one_two_one` verifies the
     repaired forced edge $(0, 1) \to (2, 1)$.

2. **Section 4, Example 4.13 and Figure 11
   (, `main.tex`, lines 1824–1923,
   `arXiv:2401.13523v2`)**:
   - **Source text and diagram**: Line 1824 refers to Figure 11 as a "$C_{p^3 q^3}$-transfer
     system", whereas Figure 11 displays the $3 \times 3$ vertex grid $\{0, 1, 2\} \times
     \{0, 1, 2\}$ corresponding to $C_{p^2 q^2}$ ($r = 2, s = 2$). In addition, the ten
     non-reflexive black arrows drawn for $T$ in lines 1875–1886 include $(0, 2) \to (2, 2)$ (line
     1886) while omitting the bent arrow $(0, 1) \to (2, 1)$; restricting $(0, 2) \to (2, 2)$ along
     $(2, 1)$ yields $(\min(0, 2), \min(2, 1)) \to (\min(2, 2), \min(2, 1)) = (0, 1) \to (2, 1)$,
     so the literal ten-arrow relation is not closed under restriction (note also that
     $(0, 1) \to (2, 1)$ is absent from the green arrows of $T' \setminus T$ in lines 1901–1908).
   - **Lean counterexample and repair (`Papers/arxiv_2401_13523/LesserSimplyPaired.lean`)**:
     `not_isLatticeTransferSystem_thickRectExRawRel` and the group-level theorem
     `not_isTransferSystem_thickRectExRawZMod36` (on `Subgroup (Multiplicative (ZMod 36))`) show
     that the literal ten-arrow relation fails the restriction axiom; adjoining $(0, 1) \to (2, 1)$
     produces the $C_{p^2 q^2}$-transfer system `thickRectEx` satisfying
     `natCard_component_thickRectEx` ($2$ components), `gridZeroComponent_thickRectEx`
     ($[(0, 0)]_T = H_1$), and `not_isLesserSimplyPaired_thickRectEx`.

## Source & Attribution

- **Title**: *Uniquely compatible transfer systems for cyclic groups of order $p^rq^s$*
- **Author(s)**: Kristen Mazur, Angélica M. Osorno, Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro
- **Copyright**: Copyright © 2024 Kristen Mazur, Angélica M. Osorno, Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13523 (`arXiv:2401.13523v2`, submitted 2024-01-24); arXiv math.AT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, notation, lemma, proposition, theorem, corollary, concrete example, and
prime-power enumeration result in `arXiv:2401.13523v2` is formalized and proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
unproved conjecture hypotheses.

Reusable upstream definitions and subgroup-lattice isomorphisms live in:
- `PaperLib/AlgebraicTopology/Equivariant/TransferSystem.lean`: equivariant $G$-transfer systems
  `AlgebraicTopology.TransferSystem`, saturation and Rubin's saturated hull `saturatedHull`,
  compatible pairs `IsCompatiblePair`, meet-semilattice transfer systems `LatticeTransferSystem`,
  and the Balchin–Barnes–Roitzheim Catalan enumeration `LatticeTransferSystem.natCard_fin` on
  finite chains `Fin (n + 1)`.
- `PaperLib/GroupTheory/SpecificGroups/CyclicSubgroupLattice.lean`: divisor classification of
  subgroups of finite cyclic groups and canonical subgroup-lattice order isomorphisms
  `IsCyclic.subgroupOrderIsoFin` ($|G| = p^n$) and `IsCyclic.subgroupOrderIsoFinProd`
  ($|G| = p^r q^s$, $p \neq q$ primes).

Note on Remark 3.8: this remark summarizes external background from
Hill–Meng–Li (2023) on counting compatible pairs on $C_{p^n}$ via Fuss–Catalan numbers and core
sub-transfer systems as motivation for studying lesser simply paired systems on $C_{p^r q^s}$; the
preceding $C_{p^n}$ compatibility converse (`isCompatiblePair_prime_pow_iff_saturatedHull_le`) and
Example 3.7 ($C_{pq}$ non-converse) are formalized in `SmallestCompatible.lean`.

## Module Map (`namespace Papers.arxiv_2401_13523`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_13523/Basic.lean` | Connected components of $G$-transfer systems, Lemma 2.13 (`zigzag_span`, `zigzag`), Proposition 2.14 (`sameComponent_iff_saturatedHull`, `saturatedHull_rel_of_le_of_sameComponent`), Corollary 2.15 (`saturatedHull_eq_top_iff_isConnected`), Proposition 3.3 (`isCompatiblePair_of_isSaturated`), Corollary 3.4 (`isCompatiblePair_saturatedHull`, `isCompatiblePair_top`), Proposition 3.5 (`saturatedHull_le_of_isCompatiblePair`), Definition 3.9 (`IsLesserSimplyPaired`), Theorem 3.11 (`isLesserSimplyPaired_of_isConnected`), and the first main theorem of the Introduction (`saturatedHull_eq_top_iff_and_unique_compatible`). |
| `Papers/arxiv_2401_13523/GridBridge.lean` | Connected components and lesser simply paired invariance on `LatticeTransferSystem`, Definition 2.17 (`GridTransferSystem`, `grid_res_coord`), Notation 2.18 (`gridComponent`, `gridZeroComponent`, `gridTopComponent`), and canonical cyclic bridges `transferSystemOrderIsoGrid` ($C_{p^r q^s}$) and `transferSystemOrderIsoChain` ($C_{p^n}$). |
| `Papers/arxiv_2401_13523/SmallestCompatible.lean` | Lemma 3.6 (`smallestCompatible_rel_iff_step4CompatClosure` four-step construction on arbitrary groups), lattice bottom-edge specialization and Remark 4.1 (`latticeSmallestCompatibleBotEdge_rel_iff`, `not_latticeIsLesserSimplyPaired_of_bot_edge`), Remark 3.12 (`grid_isCompatiblePair_iff_incomparable`), $C_{p^n}$ compatibility converse (`isCompatiblePair_prime_pow_iff_saturatedHull_le`), and all diagrammatic examples from Sections 2 and 3. |
| `Papers/arxiv_2401_13523/ComponentShapes.lean` | Definition 4.2 (`GridLexLt`), Proposition 4.3 (`le_of_isGridLexMin_component`), Definition 4.4 (`smallestVertex`), Corollary 4.5 (`gridTopComponent_eq_Ici`), Lemma 4.6 (`rel_smallestVertex`), Definition 4.9 (`vertRect`, `horizRect`, `lShape`), Proposition 4.10 (`gridZeroComponent_two_components_shapes`), Remark 4.11 (`gridSwapOrderIso`), and subgroup families `pPowerSubgroups` / `qPowerSubgroups`. |
| `Papers/arxiv_2401_13523/LesserSimplyPaired.lean` | Theorem 4.7 (`not_isLesserSimplyPaired_of_three_le_components`), Lemma 4.12 (`not_isLesserSimplyPaired_of_thick_rect`), Lemma 4.14 (`not_isLesserSimplyPaired_of_lShape`), Theorem 4.16 (`two_components_isLesserSimplyPaired_iff`), Introduction second main theorem (`distinct_trivial_pairs_and_only_compatible_iff`), full classification (`isLesserSimplyPaired_iff_classification`), Section 4 diagrammatic examples, and witnesses on `Multiplicative (ZMod 36)`. |
| `Papers/arxiv_2401_13523/PrimePowerCount.lean` | Remark 4.18 specialization to $C_{p^n}$ (`prime_pow_isLesserSimplyPaired_iff`), Catalan enumerations (`natCard_transferSystem_prime_pow`, `natCard_connected_transferSystem_prime_pow`, `natCard_two_comp_bot_singleton_prime_pow`, `natCard_lesserSimplyPaired_prime_pow`), rational/factorial Catalan identities, exact proportion $(5n^2 + 9n - 2)/(16n^2 - 4)$ (`lesserSimplyPaired_proportion_prime_pow`), table values for $2 \le n \le 8$, and asymptotic limit $5/16 = 0.3125$ (`tendsto_lspProportion_atTop`). |
