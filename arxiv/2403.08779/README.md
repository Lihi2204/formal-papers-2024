# Modules over Linear Spaces Admitting a Multiplicative Basis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Modules over linear spaces admitting a multiplicative basis*
- **Author(s)**: Antonio J. Calderón, Francisco J. Navarro Izquierdo, José M. Sánchez
- **Copyright**: Copyright © 2024 Antonio J. Calderón, Francisco J. Navarro Izquierdo, José M. Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08779 (`arXiv:2403.08779v1`); DOI: https://doi.org/10.1080/03081087.2016.1176985; Linear Multilinear Algebra 65 (2017), no. 1, 156-165
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of the preprint `arXiv:2403.08779v1` over an arbitrary base field $F$ and vector spaces $V$ and $W$ of arbitrary dimension, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axioms or `sorry`s are used.

## Module Structure

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions, Construction Example) | `Papers.arxiv_2403_08779.Basic` | `IsMultiplicativeBasis`, `existsUnique_index_of_ne_zero`, `actionOfMaps`, `isMultiplicativeBasis_actionOfMaps` |
| Section 2 (Submodules, Inherited Bases) | `Papers.arxiv_2403_08779.Basic` | `IsActionSubmodule`, `restrictAction`, `IsSimpleActionModule`, `spanBasis`, `AdmitsInheritedMultiplicativeBasis` |
| Section 2 (Connections & Direct-Sum Decomposition) | `Papers.arxiv_2403_08779.Connections` | `barStep`, `starOp`, `phiOp`, `mem_starOp_iff_mem_starOp_barStep`, `mem_phiOp_iff_nonempty_inter`, `IsConnectionList`, `IsConnected`, `isConnectionList_reverse_map`, `connectionSetoid`, `componentSubmodule`, `isActionSubmodule_component`, `directSum_isInternal_components`, `all_isConnected_of_isSimpleActionModule` |
| Section 3 (Minimal Components) | `Papers.arxiv_2403_08779.Minimal` | `IsMinimalActionModule`, `IsStarMultiplicativeBasis`, `isMinimalActionModule_iff_forall_isConnected`, `isMinimalActionModule_component`, `isStarMultiplicativeBasis_component`, `directSum_isInternal_minimal_components`, `isMinimalInheritedSubmodule_iff_exists_component`, `directSum_isInternal_minimalSubmodules`, `two_cycle_connected_witness`, `two_component_split_witness`, `multiplicative_not_minimal_witness`, `inf_dim_parity_witness` |
| Umbrella Re-export | `Papers.arxiv_2403_08779` | Re-exports `Basic`, `Connections`, and `Minimal` |
