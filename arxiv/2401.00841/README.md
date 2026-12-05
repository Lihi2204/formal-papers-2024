# Tarski's Least Fixed Point Theorem: A Predicative Type-Theoretic Formulation (`arXiv:2401.00841`)

Formalization in Lean 4 of Ian Ray, *Tarski's least fixed point theorem: A predicative type theoretic formulation* (`arXiv:2401.00841`).

## Source & Attribution

- **Title**: *Tarski's least fixed point theorem: A predicative type theoretic formulation*
- **Author(s)**: Ian Ray
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.00841 (`arXiv:2401.00841`); arXiv math.LO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formal definition, proposition, theorem, corollary, and worked example in Sections 4–10 of `arXiv:2401.00841`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1–3 and Section 11 are introductory motivation, type-theoretic framework setup, and concluding remarks.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 4 (Sup Lattices and Small Bases) | `Papers/arxiv_2401_00841/SupLattice.lean` | `HasSmallSup`, `SmallBasis`, `downSet`, `singletonBasis`, `listBasis`, `smallSup_mono_of_subset`, `smallInf`, `isGLB_smallInf`, `isLUB_comp_of_surjective`, `isLUB_comp_equiv` |
| Section 5 (Inductive Generators) | `Papers/arxiv_2401_00841/InductiveGenerator.lean` | `IsCClosed`, `IsPhiClosed`, `LeastClosedSet`, `leastClosedSet`, `isCClosed_leastClosedSet`, `isPhiClosed_leastClosedSet`, `leastClosedSet_subset` |
| Section 6 (Local Inductive Generators) | `Papers/arxiv_2401_00841/InductiveGenerator.lean` | `generatorSlice`, `generatorSlice_mono`, `IsLocalGenerator`, `gammaOp`, `gammaOp_monotone`, `canonicalGenerator`, `exists_localGenerator_gammaOp_eq`, `exists_localGenerator_id_set` |
| Section 7 (Least Fixed Point of Monotone Operators) | `Papers/arxiv_2401_00841/InductiveGenerator.lean` | `IsCPhiClosed`, `IsDeflationary`, `cPhiClosedEquivDeflationary`, `leastFixedPointOfGenerator`, `exists_leastFixedPoint_of_small_leastClosedSet`, `PropResizing`, `impredicative_leastFixedPoint` |
| Section 8 (Bounded Inductive Generators) | `Papers/arxiv_2401_00841/BoundedPresentation.lean` | `IsSmallCovering`, `GeneratorBound`, `IsBoundedGenerator`, `IsSmallGenerator`, `IsSmallGenerator.isBoundedGenerator`, `IsBoundedGenerator.isLocalGenerator`, `constGenerator`, `constGenerator_isBoundedGenerator`, `IsBoundedEndomap` |
| Section 9 (Small-Presentation of a Lattice) | `Papers/arxiv_2401_00841/BoundedPresentation.lean` | `SmallPresentation`, `IsSmallPresented`, `smallPresentationSet`, `isSmallPresented_set` |
| Section 10 (Predicative Least Fixed Point Theorem) | `Papers/arxiv_2401_00841/BoundedPresentation.lean`, `Papers/arxiv_2401_00841/DenseFixedPoint.lean` | `SmallLeastClosedSet`, `leastClosedSet_eq_smallLeastClosedSet`, `small_leastClosedSet`, `tarski_leastFixedPoint_of_bounded`, `IsDenseWith`, `IsDenseEndomap`, `dense_listBasis_iff_scottContinuous`, `dense_countableSubsetFamily_iff_preservesCountablyDirectedSup`, `IsDenseEndomap.isBoundedEndomap`, `tarski_leastFixedPoint_of_dense`, `isLeast_evenSet_fixedPoint_evenStep` |
