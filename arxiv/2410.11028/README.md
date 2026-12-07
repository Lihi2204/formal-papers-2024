# Abelian Groups Without 3-Chromatic Cayley Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. Every compiled mathematical definition, lemma, proposition, theorem, corollary, and remark in `revision-to-main.tex` (`arXiv:2410.11028`) holds as stated and is formalized without statement modifications.

## Source & Attribution

- **Title**: Abelian groups without 3-chromatic Cayley graphs
- **Author(s)**: Mike Krebs, Maya Sankar
- **Copyright**: Copyright (c) 2024 Mike Krebs, Maya Sankar (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2410.11028 (`arXiv:2410.11028v2`)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md` are an AI-generated formalization adapted from the source e-print; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2410.11028` in Lean 4 inside `namespace Papers.arxiv_2410_11028`, built on Mathlib's `SimpleGraph`, `SimpleGraph.addCayley` / `SimpleGraph.mulCayley`, `SimpleGraph.Colorable` / `SimpleGraph.chromaticNumber`, `FundamentalGroup`, and `AlgebraicTopology.singularHomologyFunctor`.

- **Complete coverage**: Every original definition, lemma, proposition, theorem, corollary, figure, and mathematical remark of Krebs and Sankar—including Lemma 2.1 (`lem:3-chromatic`), Proposition 3.2 (`prop:pi1even`), Proposition 3.3 (`prop:pi1-for-abelian-Cayley-graph`), Proposition 3.6 (`prop:winding-homotopy`), Remark 3.7 (`remark:pushforward`), Theorem 4.1 (`thm:torsion-implies-chi4`), Theorem 1.1 (`thm:Payan`), Theorem 1.2 (`thm:chi3iff`), Theorem 1.4 (`thm:homology`), Corollary 1.5 (`cor:pi1-torsion`), Theorem 5.1 (`thm:connected-Cayley`), and the results of Sections 5.2, 5.4, and 5.5—is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.
- **Open problems**: Questions 5.2–5.3 and Problem 5.4 (`problem:homology`) in Section 5 are open research questions posed by the authors rather than proved claims.

## Module Structure

- `Papers/arxiv_2410_11028/ExponentThreeChromatic.lean`: Explicit symmetric loopless `3`-chromatic Cayley graph constructions for arbitrary groups whose exponent is not in `{1, 2, 4}` (`lem:3-chromatic`), in both multiplicative (`Group`) and additive (`AddGroup`) conventions, together with the Section 2 remark on elements `y` of finite even order `m ≥ 6` (`Cay(G, {y, y⁻¹, y⁴, y⁻⁴})`).
- `Papers/arxiv_2410_11028/DiscreteFundamentalGroup.lean`: Elementary walk homotopy steps (`WalkHomotopyStep`), walk homotopy equivalence (`WalkHomotopic`, `IsNullHomotopic`), the discrete fundamental group `DiscreteFundamentalGroup X v₀` and even-length subgroup `evenDiscreteFundamentalGroup X v₀`, basepoint/isomorphism transport, bipartiteness via even closed walks, and the group isomorphism `evenDiscreteFundamentalGroup X v₀ ≃* FundamentalGroup X.NeighborhoodRealization x₀` (`prop:pi1even`).
- `Papers/arxiv_2410_11028/CayleyFundamentalGroup.lean`: Step-count relation lattice `relationLattice S`, homotopy-relation subgroup `homotopyRelationSubgroup S hsymm`, the group isomorphism `DiscreteFundamentalGroup (addCayley S) v₀ ≃* Multiplicative (relationLattice S ⧸ homotopyRelationSubgroup S hsymm)` (`prop:pi1-for-abelian-Cayley-graph`), commutativity of `π₁` for abelian Cayley graphs, and the even-walk lattice isomorphism for `evenDiscreteFundamentalGroup` and `FundamentalGroup (addCayley S).NeighborhoodRealization`.
- `Papers/arxiv_2410_11028/WindingNumber.lean`: Proper `ZMod 3`-colorings and homomorphisms to `K₃ = addCayley ({1, -1} : Set (ZMod 3))`, the discrete winding number `walkWinding` (`def:wind`), walk-homotopy invariance (`prop:winding-homotopy`), the induced homomorphism `windingHom : DiscreteFundamentalGroup X v₀ →* Multiplicative ℤ`, the isomorphism `π₁(Cay(ℤ/3ℤ, {±1}), v₀) ≃* Multiplicative ℤ` and pushforward compatibility (`remark:pushforward`), and oddness of `walkWinding` on odd-length closed walks.
- `Papers/arxiv_2410_11028/ChromaticObstructions.lean`: Discrete `π₁` torsion obstruction (`thm:torsion-implies-chi4`), complete classification of abelian groups admitting a `3`-chromatic Cayley graph (`thm:chi3iff`), Payan's theorem on `(Fin m → ZMod 2)` (`thm:Payan`), neighborhood-complex `π₁` and singular `H₁` torsion obstructions (`cor:pi1-torsion`, `thm:homology`), and Lovász's `k`-connectivity bound (`thm:lovasz`).
- `Papers/arxiv_2410_11028/ConnectedCayleyGraphs.lean`: Cartesian box-product chromatic number `χ(X □ Y) = max χ(X) χ(Y)`, the `3`-chromatic Cayley graph `Cay(ℤ/2^kℤ, {±1, 2^(k-1)})` for `k ≥ 3` (`fig:Z16`), the connected `3`-chromatic classification for finitely generated abelian groups (`thm:connected-Cayley`), and the `2`-chromatic classification and exponent-`{1, 2}` commutativity (§5.2).
- `Papers/arxiv_2410_11028/CirculantCounterexamples.lean`: The circulant family `X_n = Cay(ℤ/nℤ, {±1, ±2})` (`n ≥ 9`) with `π₁(X_n) ≅ ℤ × ℤ` and `χ(X_n) ∈ {3, 4}` (§5.4), and combinatorial consequences for surface quadrangulations (§5.5).

Supporting reusable simplicial-topology and neighborhood-complex modules added to `PaperLib/`:

- `PaperLib/AlgebraicTopology/SimplicialComplex/EdgePathGroup/Basic.lean`: Simplicial edge-path groupoid and edge-path group `AbstractSimplicialComplex.EdgePathGroup`.
- `PaperLib/AlgebraicTopology/SimplicialComplex/EdgePathGroup/Realization.lean`: Simplicial approximation on `[0, 1]` and `[0, 1]²` and the isomorphism `EdgePathGroup K v₀ ≃* FundamentalGroup K.Realization (K.realizationVertex v₀)`.
- `PaperLib/AlgebraicTopology/SimplicialComplex/EdgePathGroup/Hurewicz.lean`: One-dimensional Hurewicz isomorphism `Additive (Group.Abelianization (FundamentalGroup X x₀)) ≃+ H₁(X; ULift ℤ)` for path-connected spaces.
- `PaperLib/Combinatorics/SimpleGraph/NeighborhoodComplex/Basic.lean`: Lovász's neighborhood complex `SimpleGraph.NeighborhoodRealization`, `SimpleGraph.neighborhoodComplex`, and path-connectivity characterizations.
- `PaperLib/Combinatorics/SimpleGraph/NeighborhoodComplex/Lovasz.lean`: Lovász's neighborhood-connectivity theorem (`SimpleGraph.chromaticNumber_ge_of_neighborhoodRealization_isNConnected`) with base-case and sharpness proofs under standard Lean axioms.

## Source-to-Lean Correspondence

| Source item (`revision-to-main.tex`) | Lean declaration(s) in `Papers.arxiv_2410_11028` | Notes |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm:Payan`, line 152) | `chromaticNumber_binaryAddCayley_ne_three`, `chromaticNumber_binaryAddCayley_ne_three_unconditional` | Proved under standard Lean axioms |
| Theorem 1.2 (`thm:chi3iff`, line 163) | `exists_three_chromatic_addCayley_iff_exponent_not_mem`, `exists_loopless_three_chromatic_addCayley_iff_exponent_not_mem`, `exists_three_chromatic_mulCayley_iff_exponent_not_mem`, `exists_loopless_three_chromatic_mulCayley_iff_exponent_not_mem` | Additive & multiplicative, general & loopless forms |
| Theorem 1.3 (`thm:lovasz`, line 170) | `chromaticNumber_ge_of_isNConnected_neighborhoodRealization` | Cited background theorem via allowlisted Lovász (1978) megatheorem |
| Theorem 1.4 (`thm:homology`, line 177) | `chromaticNumber_ge_four_of_isAddTorsion_neighborhoodHomologyOne` | Proved under standard Lean axioms |
| Corollary 1.5 (`cor:pi1-torsion`, line 183) | `chromaticNumber_ge_four_of_isMulTorsion_neighborhoodFundamentalGroup` | Proved under standard Lean axioms |
| Lemma 2.1 (`lem:3-chromatic`, line 205) | `exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem`, `exists_three_chromatic_mulCayley_of_exponent_not_mem`, `exists_loopless_three_chromatic_addCayley_of_exponent_not_mem`, `exists_three_chromatic_addCayley_of_exponent_not_mem` | Arbitrary (not necessarily abelian) groups |
| Section 2 Remark (line 233) | `chromaticNumber_mulCayley_zpowers_pair_one_four_of_even_orderOf`, `chromaticNumber_mulCayley_pair_one_four_of_even_orderOf`, `chromaticNumber_addCayley_pair_one_four_of_even_addOrderOf` | Elements `y` of finite even order `m ≥ 6` |
| Definition 3.1 (`def:homotopy`, line 248) | `WalkHomotopyStep`, `WalkHomotopic`, `IsNullHomotopic` | Elementary 4-cycle and spur steps |
| Discrete fundamental group (Section 3.1, line 259) | `WalkHomotopyClass`, `DiscreteFundamentalGroup`, `evenDiscreteFundamentalGroup` | Group structure, basepoint & isomorphism transport |
| Proposition 3.2 (`prop:pi1even`, line 264) | `evenDiscreteFundamentalGroupMulEquivFundamentalGroup` | Proved via simplicial edge-path realization isomorphism |
| Proposition 3.3 (`prop:pi1-for-abelian-Cayley-graph`, line 276) | `relationLattice`, `homotopyRelationSubgroup`, `discreteFundamentalGroupAddCayleyMulEquiv`, `discreteFundamentalGroupAddCayleyAnyBaseMulEquiv`, `mul_comm_discreteFundamentalGroup_addCayley` | Includes multi-component any-base form and commutativity |
| Section 3.2 Remark (line 301) | `evenRelationLattice`, `evenHomotopyRelationSubgroup`, `evenDiscreteFundamentalGroupAddCayleyMulEquiv`, `fundamentalGroupNeighborhoodAddCayleyMulEquiv` | Even-length lattice quotient isomorphism |
| Definition 3.5 (`def:wind`, line 311) | `coloringFinThreeToZModThree`, `coloringToCayleyZModThreeHom`, `edgeStepSign`, `walkStepSum`, `walkWinding`, `odd_walkWinding_of_odd_length` | Signed `ZMod 3` step sum divided by `3` |
| Proposition 3.6 (`prop:winding-homotopy`, line 319) | `WalkHomotopic.walkWinding_eq` | Invariance under `WalkHomotopic` |
| Remark 3.7 (`remark:pushforward`, line 333) | `windingHom`, `discreteFundamentalGroupCayleyZModThreeMulEquiv`, `discreteFundamentalGroupMap_coloring_eq_windingHom` | Pushforward along `X →g Cay(ℤ/3ℤ, {±1})` |
| Theorem 4.1 (`thm:torsion-implies-chi4`, line 348) | `chromaticNumber_ge_four_of_isMulTorsion_discreteFundamentalGroup`, `chromaticNumber_ge_four_of_forall_isMulTorsion_discreteFundamentalGroup` | Connected and multi-component forms |
| Theorem 5.1 & Figure 2 (`thm:connected-Cayley`, `fig:Z16`, lines 405, 415) | `chromaticNumber_boxProd`, `addCayley_prod_union_eq_boxProd`, `chromaticNumber_addCayley_zmodTwoPowSet`, `exists_loopless_connected_three_chromatic_addCayley_iff_exponent_not_mem`, `exists_connected_three_chromatic_addCayley_iff_exponent_not_mem`, `exists_loopless_connected_three_chromatic_mulCayley_iff_exponent_not_mem`, `exists_connected_three_chromatic_mulCayley_iff_exponent_not_mem` | Finitely generated abelian groups |
| Section 5.2 Remarks (lines 472, 477) | `exists_two_chromatic_addCayley_iff`, `exists_two_chromatic_mulCayley_iff`, `mul_comm_of_exponent_mem_one_two` | `2`-chromatic classification & exponent `{1, 2}` commutativity |
| Section 5.4 Counterexamples (line 499) | `circulantOneTwoGraph`, `connected_circulantOneTwoGraph`, `not_isBipartite_circulantOneTwoGraph`, `chromaticNumber_circulantOneTwoGraph`, `discreteFundamentalGroupCirculantOneTwoMulEquiv`, `exists_connected_nonBipartite_same_pi1_diff_chromaticNumber` | `X_n = Cay(ℤ/nℤ, {±1, ±2})` (`n ≥ 9`) |
| Section 5.5 Remarks (line 509) | `chromaticNumber_ne_three_of_discreteFundamentalGroup_zmod_two`, `not_nonempty_iso_addCayley_of_not_mul_comm_discreteFundamentalGroup` | Combinatorial Youngs' theorem & non-abelian `π₁` obstruction |
