# A Note on Edge Colorings Distinguishing All Triangles in a Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Monika Pilśniak and Mariusz Woźniak, *A note on edge colorings distinguishing all triangles in a graph* (`arXiv:2407.19050`).

## Source & Attribution

- **Title**: *A note on edge colorings distinguishing all triangles in a graph*
- **Author(s)**: Monika Pilsniak, Mariusz Wozniak
- **Copyright**: Copyright © 2024 Monika Pilsniak, Mariusz Wozniak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19050 (`arXiv:2407.19050v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, corollaries, posed open conjectures, and Figure 1 constructions in `main.tex` (`arXiv:2407.19050`) are formalized inside `namespace Papers.arxiv_2407_19050` on `SimpleGraph`, `SimpleGraph.EdgeLabeling`, and `SimpleGraph.IsProperEdgeColoring`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

- The upper bound in Section 2 (`τ'(G) ≤ n` for odd order, `τ'(G) ≤ n + 1` for even order) is proved for all finite simple graphs `G`, strictly generalizing the paper's corollary stated for connected graphs of order `n ≥ 4`.
- The two open conjectures in Section 3 (`MultisetTriangleConjecture` and `SetTriangleConjecture`) are formalized as `Prop` predicates, together with the proof that the set-palette conjecture implies the multiset-palette conjecture.

## Section-to-Module Map

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: palettes & rainbow property | `Papers.arxiv_2407_19050.Palettes` | `cliqueEdgeFinset`, `triangleMultisetPalette`, `triangleSetPalette`, `nodup_triangleMultisetPalette_of_isProper`, `ncard_triangleSetPalette_of_isProper` |
| Section 1 & Section 3: distinguishing colorings, invariants `τ_m`, `τ_s`, `τ'`, subgraph monotonicity, `τ_m ≤ τ_s ≤ τ'` | `Papers.arxiv_2407_19050.Invariants` | `IsMultisetTriangleDistinguishing`, `IsSetTriangleDistinguishing`, `IsProperTriangleDistinguishing`, `tauMultiset`, `tauSet`, `tauPrime`, `tauMultisetComplete`, `tauSetComplete`, `tauPrimeComplete`, `tauPrime_mono`, `tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete` |
| Section 2: proper coloring theorem (`τ'(n) = n` for odd `n ≥ 3`, `n + 1` for even `n ≥ 4`), finite-graph corollary, and `τ_m(G) ≤ n + 1` | `Papers.arxiv_2407_19050.ProperColoring` | `oddSumColoring`, `oddSumSystem_solution`, `oddSumSystem_unique`, `isProperTriangleDistinguishing_oddSumColoring`, `not_properTriangleColorable_even_self`, `tauPrimeComplete_eq`, `tauPrime_le_card_of_odd`, `tauPrime_le_card_add_one_of_even`, `tauMultiset_le_card_add_one` |
| Section 3: multiset count identity, `τ_m(3) = τ_s(3) = 1`, `τ_m(n) ≥ n - 1` (`n ≥ 4`), and open conjectures | `Papers.arxiv_2407_19050.GeneralColoring` | `choose_three_add_two_mul_choose_two_add_self`, `card_sym_three`, `tauMultisetComplete_three`, `tauSetComplete_three`, `eq_of_mem_triangles_with_abb_palettes`, `not_multisetTriangleColorable_sub_two`, `sub_one_le_tauMultisetComplete`, `MultisetTriangleConjecture`, `SetTriangleConjecture`, `setTriangleConjecture_implies_multisetTriangleConjecture` |
| Section 3, Figure 1: explicit `K_4` and `K_6` colorings | `Papers.arxiv_2407_19050.SmallCases` | `figOneK4Coloring`, `tauMultisetComplete_four`, `tauSetComplete_four`, `figOneK6Coloring`, `tauMultisetComplete_six`, `tauSetComplete_six` |
| Paper root export | `Papers.arxiv_2407_19050` | Re-exports all modules above |
