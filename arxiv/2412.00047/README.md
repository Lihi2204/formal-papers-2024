# A Python Framework Enhancement for Neutrosophic Topologies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giorgio Nordo, Saeid Jafari, and Maikel Yelandi Leyva Vazquez,
*A Python Framework Enhancement for Neutrosophic Topologies* (`arXiv:2412.00047v1`).

## Formalization Notes

1. **Omission of the absolute neutrosophic set `⊤` in `NSfamily.getNSBase`** (`main.tex`, Section 3, lines 1479–1539 and 1574–1577, `arXiv:2412.00047v1`):
   - **Source statement**: Referring to Proposition 2.16 and Definition 2.17, Section 3 states that `getNSBase` returns a neutrosophic topological basis (Definition 2.13) from the current neutrosophic family regarded as a subbasis, and the interactive session at lines 1574–1577 labels `B = L.getNSBase()` as a basis.
   - **Note**: In Notation 2.14, the basis $\mathcal{B}(\mathcal{S})$ associated with a subbasis $\mathcal{S}$ explicitly adjoins the neutrosophic absolute set $\widetilde{\mathbb{U}}$ (corresponding to the empty intersection). By contrast, the `getNSBase` algorithm and Python implementation (`for i in range(1, len(subbase) + 1)`) form intersections only over nonempty subfamilies of `subbase` (`nsBaseFinset S`). Whenever $\widetilde{\mathbb{U}}$ cannot be expressed as a neutrosophic union of nonempty intersections of $\mathcal{S}$, `nsBaseFinset S` does not satisfy `IsNeutrosophicBase (generatedTopology ↑S) ↑(nsBaseFinset S)`.
   - **Counterexample and formalization**: In `Papers/arxiv_2412_00047/NeutrosophicFamily.lean`, `not_isNeutrosophicBase_nsBaseFinset_exampleSubbase` proves on the paper's three-element universe subbasis `exampleSubbase = {B₁, B₂}` (`main.tex`, lines 1744–1749) that `¬ IsNeutrosophicBase (generatedTopology ↑exampleSubbase) ↑(nsBaseFinset exampleSubbase)`, since every member of `nsBaseFinset exampleSubbase` has membership degree at element `0` bounded above by `0.3 < 1`. Adjoining `⊤` yields the exact family `finiteIntersections ↑S` (`coe_insert_top_nsBaseFinset`), which is a genuine neutrosophic basis (`isNeutrosophicBase_finiteIntersections`). Note also that `NSfamily.getNSTopologyByBase` (`nsTopologyByBaseFinset`) adjoins `⊤` (`NSset.ABSOLUTE(universe)`) unconditionally at `main.tex` lines 1649–1653 in addition to `⊥` and nonempty unions of `B`: for any actual neutrosophic basis `B` of a neutrosophic topology `Tau`, `⊤ ∈ Tau` already holds so `nsTopologyByBaseFinset B` equals `Tau` and `generatedTopology ↑B` (`coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase`, `coe_nsTopologyByBaseFinset_eq_generatedTopology_of_isNeutrosophicBase`), and for an arbitrary finite family `B` (such as `nsBaseFinset S`), `nsTopologyByBaseFinset B` equals `generatedTopology ↑B` if and only if pairwise intersections of elements of `B` belong to `nsTopologyByBaseFinset B` (`coe_nsTopologyByBaseFinset_eq_generatedTopology_iff`). Consequently, the composite method `getNSTopologyBySubBase` (`nsTopologyBySubBaseFinset`) produces `generatedTopology ↑S` without loss (`coe_nsTopologyBySubBaseFinset_eq_generatedTopology`).

## Source & Attribution

- **Title**: *A Python Framework Enhancement for Neutrosophic Topologies*
- **Author(s)**: Giorgio Nordo, Saeid Jafari, Maikel Yelandi Leyva Vazquez
- **Copyright**: Copyright © 2024 Giorgio Nordo, Saeid Jafari, Maikel Yelandi Leyva Vazquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00047 (`arXiv:2412.00047v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, finite basis/subbasis topology generation algorithms,
closure characterizations, and the worked three-element universe topology example in
`main.tex` (`arXiv:2412.00047v1`) are formalized in
`namespace Papers.arxiv_2412_00047` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Object-oriented Python UI, string-formatting, reflection
plumbing (`__str__`, `__format__`, `storeName`), and elementary interactive set-printing snippets in
Section 3 are software presentation details rather than mathematical statements; finite set-algebra
operations on deduplicated families (`NSfamily`) correspond directly to `Finset (SVNSet U)`
operations together with `nsFamilyComplement`. See `## Formalization Notes` for a formalization note
regarding the omission of `⊤` in `NSfamily.getNSBase` (`nsBaseFinset`) and how `getNSTopologyByBase`
compensates for it.

## Module Map

- [`Papers/arxiv_2412_00047.lean`](Papers/arxiv_2412_00047/): root module re-exporting all
  formalized components.
- [`Papers/arxiv_2412_00047/NeutrosophicSet.lean`](Papers/arxiv_2412_00047/NeutrosophicSet.lean): single-valued
  neutrosophic sets (`SVNSet`), constant unit-interval mappings (`constUnit`), neutrosophic
  inclusion and equality (`IsNeutrosophicSubset`, `IsNeutrosophicSuperset`,
  `IsNeutrosophicallyEqual`), empty and absolute sets (`nsEmpty`, `nsAbsolute`), complete lattice
  and frame distributivity structure (`SVNSet.instCompleteLattice`, `SVNSet.inf_sSup_eq`,
  `SVNSet.sSup_inf_eq`), and neutrosophic complement (`nsCompl`).
- [`Papers/arxiv_2412_00047/NeutrosophicTopology.lean`](Papers/arxiv_2412_00047/NeutrosophicTopology.lean): neutrosophic
  topologies (`IsNeutrosophicTopology`, `NeutrosophicTopology`), coarser/finer comparison
  (`IsCoarser`, `IsFiner`), closure under arbitrary intersections
  (`isNeutrosophicTopology_iInter`, `isNeutrosophicTopology_sInter`), minimal generated
  neutrosophic topologies (`generatedTopology`, `NeutrosophicTopology.generated`,
  `existsUnique_minimal_neutrosophicTopology`), monotonicity (`generatedTopology_mono`),
  neutrosophic bases (`IsNeutrosophicBase`), finite neutrosophic intersections
  (`finiteIntersections`, `finiteIntersections_mono`), and subbase generation
  (`generatedTopology_finiteIntersections_eq`, `isNeutrosophicBase_finiteIntersections`,
  `IsNeutrosophicSubbase`).
- [`Papers/arxiv_2412_00047/NeutrosophicFamily.lean`](Papers/arxiv_2412_00047/NeutrosophicFamily.lean): finite `NSfamily`
  family complement (`nsFamilyComplement`), basis and subbasis topology generation
  (`nsBaseFinset`, `nsTopologyByBaseFinset`, `nsTopologyBySubBaseFinset`), soundness on finite
  neutrosophic bases (`coe_nsTopologyByBaseFinset_eq_of_isNeutrosophicBase`,
  `coe_nsTopologyByBaseFinset_eq_generatedTopology_of_isNeutrosophicBase`,
  `coe_nsTopologyByBaseFinset_eq_generatedTopology_iff`) and finite subbases
  (`coe_nsTopologyBySubBaseFinset_eq_generatedTopology`), finite topology closure characterization
  (`isFiniteNeutrosophicTopology_iff`), and the worked three-element universe topology example
  (`exampleSubbase_isNeutrosophicTopology`, `exampleSubbase_topology_eq`,
  `exampleSubbase_topology_card`, `not_isNeutrosophicBase_nsBaseFinset_exampleSubbase`).
