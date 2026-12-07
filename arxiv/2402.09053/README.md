# Cartesian Products of Two $CR$ Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sayan Goswami's paper *"Cartesian products of two $CR$ sets"* (`arXiv:2402.09053v2`).

## Source & Attribution

- **Title**: *Cartesian products of two $CR$ sets*
- **Author(s)**: Sayan Goswami
- **Copyright**: Copyright © 2024 Sayan Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09053 (`arXiv:2402.09053v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, and theorems of `arXiv:2402.09053v2` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Nonempty finite subsets and combinatorially rich ($CR$) sets**: Formalized directly on canonical shared carriers `Semigroup.NonemptyFinset` and `Semigroup.IncreasingTuple` (`PaperLib.Combinatorics.CentralSet.OrderedProduct`) together with the canonical semigroup $CR$-set predicate `Set.IsCRSet` (`PaperLib.Combinatorics.Ramsey.CombinatoriallyRich`) and the witness radius `crRadius` / `crRadius_spec`.
- **Piecewise syndetic sets, ordered finite unions, and $\mathrm{IP}_r^*$ intersection**: Formalized on `Semigroup.NonemptyFinset ℕ+` via `IsPiecewiseSyndetic` (with equivalence `isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet` to `Set.IsAddPiecewiseSyndeticSet` from `PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic`), `IsIPSet`, `IsIPrSet`, `IsIPStar`, and `IsIPrStar`, bridged to `PaperLib.Combinatorics.IPSet.FinsetUnion`. The Bergelson--Robertson quantitative $\mathrm{IP}_r^*$ intersection lemma (`exists_iprStar_inter`) is proved under standard Lean axioms via `PaperLib.Combinatorics.IPSet.BergelsonRobertson`.
- **Word-set $\mathrm{IP}_r^*$ lemma (`thetaSet_isIPrStar`, `thetaSet_isIPrStar_crRadius`)**: Proves that for any semigroup $S$, $CR$-set $A \subseteq S$, and $F \in \mathcal{P}_f(\mathbb{N}_+ \to S)$ with $|F| \le k$, $\Theta(A, F)$ is an $\mathrm{IP}_{r(A, k)}^*$-set in $\mathcal{P}_f(\mathbb{N}_+)$.
- **Main theorem (`isCRSet_prod`)**: For any semigroups $S$ and $T$, any $CR$-set $A \subseteq S$, and any $CR$-set $B \subseteq T$, the Cartesian product $A \times B$ is a $CR$-set in $S \times T$.
- **Non-vacuity witness (`exists_nontrivial_semigroup_prod_isCRSet`)**: Instantiates the main theorem on infinite non-commutative (`FreeSemigroup Bool`) and commutative (`Multiplicative ℕ+`) semigroups with proper nonempty $CR$-sets.

## Module & Source Mapping

All paper-specific declarations are placed inside `namespace Papers.arxiv_2402_09053`.

| Source Item (`arXiv:2402.09053v2`) | Lean Declaration / Module |
| :--- | :--- |
| Section 1, Nonempty finite subsets $\mathcal{P}_f(X)$ | `Semigroup.NonemptyFinset` (`PaperLib.Combinatorics.CentralSet.OrderedProduct`) |
| Section 1, Definition (Piecewise syndetic) | [`Papers.arxiv_2402_09053.IsPiecewiseSyndetic`](Papers/arxiv_2402_09053/Defs.lean), [`isPiecewiseSyndetic_iff_isAddPiecewiseSyndeticSet`](Papers/arxiv_2402_09053/Intersection.lean) |
| Section 1, Definition ($CR$ set) | `Set.IsCRSet`, [`Papers.arxiv_2402_09053.crRadius`](Papers/arxiv_2402_09053/Defs.lean), [`crRadius_spec`](Papers/arxiv_2402_09053/Defs.lean) |
| Section 1, Main Theorem | [`Papers.arxiv_2402_09053.isCRSet_prod`](Papers/arxiv_2402_09053/Main.lean) |
| Section 2, Definitions ($\mathrm{IP}$, $\mathrm{IP}_r$, $\mathrm{IP}^*$, $\mathrm{IP}_r^*$ over $\mathcal{P}_f(\mathbb{N})$) | [`finiteUnionsSeq`](Papers/arxiv_2402_09053/Defs.lean), [`IsIPSet`](Papers/arxiv_2402_09053/Defs.lean), [`finiteUnionsFin`](Papers/arxiv_2402_09053/Defs.lean), [`IsIPrSet`](Papers/arxiv_2402_09053/Defs.lean), [`IsIPStar`](Papers/arxiv_2402_09053/Defs.lean), [`IsIPrStar`](Papers/arxiv_2402_09053/Defs.lean) |
| Section 2, $\mathrm{IP}_r^*$ Intersection Lemma | [`Papers.arxiv_2402_09053.exists_iprStar_inter`](Papers/arxiv_2402_09053/Intersection.lean) |
| Section 2, Word-Set $\mathrm{IP}_r^*$ Lemma | [`thetaSet`](Papers/arxiv_2402_09053/Defs.lean), [`thetaSet_isIPrStar`](Papers/arxiv_2402_09053/WordSet.lean), [`thetaSet_isIPrStar_crRadius`](Papers/arxiv_2402_09053/WordSet.lean) |
| Non-degenerate infinite-semigroup witness | [`Papers.arxiv_2402_09053.exists_nontrivial_semigroup_prod_isCRSet`](Papers/arxiv_2402_09053/Main.lean) |
| Umbrella module | [`Papers.arxiv_2402_09053`](Papers/arxiv_2402_09053/) |

## Formalization Notes

None.
