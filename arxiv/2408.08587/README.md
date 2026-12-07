# Products of two sober dcpo's need not be sober (`arXiv:2408.08587`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Products of two sober dcpo's need not be sober*
- **Author(s)**: Hualin Miao, Xiaoyong Xi, Xiaodong Jia, Qingguo Li, Dongsheng Zhao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.08587 (`arXiv:2408.08587v4`); arXiv math.GN (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and remarks in the compiled LaTeX source `products_of_sober_dcpos.tex` (`arXiv:2408.08587`, submitted 2025-12-22; source metadata carries no separate version tag).

All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2408_08587`, built atop `Mathlib`, `TauCeti`, `PaperLib.Topology.Order.ScottLawson`, and `PaperLib.Topology.DomainTopology.DirectedDetermined`.

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 remark (`dcpo` via non-trivial directed subsets) | `BasePosets.lean` | `isDirectedComplete_of_no_max`, `isDirectedComplete_iff_no_max` |
| Section 3 (`Lemma \ref{product}`, `Theorem \ref{sober}`, unlabelled product theorem, directed-determined remark) | `CountableOpens.lean` | `scottOpensProductEq`, `scottOpensProdHomeomorph`, `quasiSober_withScott_opens_of_countable`, `soberSpace_withScott_opens_of_countable`, `quasiSober_withScott_opens_prod_of_countable`, `soberSpace_withScott_opens_prod_of_countable`, `*_of_isDirectedDetermined` |
| Section 4 (`Example \ref{nandnn}`, `Remark \ref{i}`, `Example \ref{asdfdf}`, `Remark \ref{directed}`, Figures 1–7) | `BasePosets.lean` | `PosetWord`, `PosetM`, `OrderedNatPair`, `PosetL`, `encodeWord`, `fWord`, `iPair`, `PosetB`, `PosetB.Rel1`–`Rel4`, `PosetB.instPartialOrder`, `PosetB.directed_no_max_classification`, `PosetB.instIsDirectedComplete` |
| Section 4 (`P₁`, `P₂`, `Proposition \ref{dcpo}`, Scott-closed `max A` remark, Figures 8–9) | `DcpoConstructions.lean` | `isClosed_withScott_iff_no_max`, `eq_bUnion_Iic_maximal_of_isClosed_withScott`, `maximal_infinite_and_sup_below_of_irreducible`, `DcpoP1`, `orderedNatPairEquiv`, `eSet`, `SpaceX`, `DcpoP2`, `DcpoP1.directed_no_max_classification`, `DcpoP2.directed_no_max_classification`, `DcpoP1.instIsDirectedComplete`, `DcpoP2.instIsDirectedComplete` |
| Section 4 (`Lemma \ref{P1}`, `Lemma \ref{P2}`) | `SoberDcpos.lean` | `quasiSober_withScott_dcpoP1`, `soberSpace_withScott_dcpoP1`, `quasiSober_withScott_dcpoP2`, `soberSpace_withScott_dcpoP2` |
| Section 4 (`Proposition \ref{closed}`, `Theorem \ref{productisnotsober}`, final `Remark`) | `NonSoberProduct.lean` | `isClosed_withScott_prod_iff_slices`, `nonSoberWitness`, `isIrreducible_nonSoberWitness`, `isClosed_nonSoberWitness`, `isLUB_nonSoberWitness`, `top_pair_not_mem_nonSoberWitness`, `not_quasiSober_withScott_dcpoP1_prod_dcpoP2`, `not_soberSpace_withScott_dcpoP1_prod_dcpoP2`, `not_soberDcpoProperty_prod_dcpoP1_dcpoP2`, `not_soberDcpoProperty_categorical_prod`, `isEmpty_reflective_soberDcpo`, `not_isRightAdjoint_soberDcpo`, `not_adjunction_soberDcpo` |
