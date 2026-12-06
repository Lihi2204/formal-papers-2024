# Formalization of *Le Conte de la Mesure sur les Complexes Cubiques CAT(0)*

- **Title**: *Le Conte de la Mesure sur les Complexes Cubiques CAT(0)*
- **Author**: Talia Fernós
- **Source**: [arXiv:2403.16360v1](https://arxiv.org/abs/2403.16360) (2024-03-24, `CC BY 4.0`)
- **Lean Namespace**: `Papers.arxiv_2403_16360`

This Lean 4 package formalizes Talia Fernós's *Le Conte de la Mesure sur les Complexes Cubiques CAT(0)* (`arXiv:2403.16360v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). While Main Theorem Part 2 (`LeConte.tex:150, 413`), the Section 1 infinite dihedral examples (`LeConte.tex:163-169`), and all results of Sections 2 and 3 are proved in full, **Main Theorem Part 1** (`LeConte.tex:147`) and the **Tits' Alternative Corollary** (`LeConte.tex:156`) are **refuted** via an explicit 6-dimensional $A_5$ counterexample (`Papers.arxiv_2403_16360.refute_main_theorem_part1`, `Papers.arxiv_2403_16360.refute_tits_alternative_cor_freely_acting`), as documented under `## Formalization Notes` and `## Refuted Key Results` below.

## Source & Attribution

- **Title**: *Le Conte de la Mesure sur les Complexes Cubiques CAT(0)*
- **Author**: Talia Fernós
- **Copyright**: Copyright (c) 2024 the author(s)
- **Source Identifier**: `arXiv:2403.16360v1` ([https://arxiv.org/abs/2403.16360](https://arxiv.org/abs/2403.16360))
- **License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer (§5)**: Offered as-is and as-available, provided without warranties or representations of any kind (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This directory contains an AI-authored Lean 4 formalization adapting and translating the mathematical definitions, statements, and proofs from `arXiv:2403.16360v1` into Lean 4. No endorsement by the original author is implied.

## Formalization Notes

During formalization of `arXiv:2403.16360v1`, the argument at `LeConte.tex:418` in Section 5 (*Proof of the Main Theorem*) was found to contain a mathematical obstruction affecting Main Theorem Part 1 (`LeConte.tex:147-149`) and the Tits' Alternative Corollary (`LeConte.tex:156-159`):

- At `LeConte.tex:418`, after decomposing $\Gamma \le \{0, 1\}^{D'} \rtimes \mathrm{Sym}(D')$ with normal translation subgroup $\Gamma_0 = \Gamma \cap \{0, 1\}^{D'}$, the proof states *"Fix a choice of right $\Gamma_0$-coset representatives $S \subset \Gamma$, with trivial $\{0, 1\}^{D'}$-coordinate."*
- A subgroup $\Gamma \le (\mathbb{Z}/2\mathbb{Z})^{D'} \rtimes S_{D'}$ need not split over $\Gamma_0$ or contain coset representatives with trivial $\{0, 1\}^{D'}$-coordinate (even when $\Gamma$ preserves the full Roller compactification).
- Consequently, both Main Theorem Part 1 (`LeConte.tex:147`, `arXiv:2403.16360v1`; refuted in `Papers.arxiv_2403_16360.refute_main_theorem_part1`) and the Tits' Alternative Corollary (`LeConte.tex:156`, `arXiv:2403.16360v1`; refuted in `Papers.arxiv_2403_16360.refute_tits_alternative_cor` and `Papers.arxiv_2403_16360.refute_tits_alternative_cor_freely_acting`) are false as stated. Every other compiled definition, example, lemma, proposition, theorem, and corollary in the paper—including all of Sections 2 and 3, the three Section 1 infinite dihedral examples (`LeConte.tex:163-169`), Caprace–Fernós–Iozzi Lemma 4.7 (`LeConte.tex:400-402`), the BCGNW embedding theorem (`LeConte.tex:331-333`), and Main Theorem Part 2 (`LeConte.tex:150, 413`; proved unconditionally without dimension assumptions)—is mathematically sound and formalized in full under standard Lean axioms.

Every compiled statement in `LeConte.tex` is explicitly addressed: Main Theorem Part 1 (`LeConte.tex:147-149`) is directly refuted under standard Lean axioms by `Papers.arxiv_2403_16360.refute_main_theorem_part1`, and no positive conditional wrappers assuming the refuted statements are included, since Tits' Alternative Corollary (`LeConte.tex:156-159`), which depends on the coset-splitting step at `LeConte.tex:418` and Main Theorem Part 1 (`LeConte.tex:147-149`), is itself directly refuted under standard Lean axioms (`Papers.arxiv_2403_16360.refute_tits_alternative_cor`, `Papers.arxiv_2403_16360.refute_tits_alternative_cor_freely_acting`). Standing-hypothesis non-vacuity for the `D = 6`, `Γ = A5Subgroup6` counterexample is proved by `Papers.arxiv_2403_16360.standing_hypotheses_nonvacuous_a5`.

## Refuted Key Results

- Theorem 1 (LeConte.tex:147) — unnumbered Introduction Main Theorem, Part 1 (`arXiv:2403.16360v1`): refuted under standard Lean axioms by `Papers.arxiv_2403_16360.refute_main_theorem_part1` (re-exported as `Papers.arxiv_2403_16360.main_results_refute_part1`), using `D = 6`, `H = Fin 6`, `V = univCube6`, `Γ = A5Subgroup6` of order 60 isomorphic to $A_5$ preserving `Set.univ : Set (Roller univCube6)`, with Roller orbits of sizes 12, 12, 20, 20.
- Corollary 1 (LeConte.tex:156) — unnumbered Corollary [Tits' Alternative] (`arXiv:2403.16360v1`): refuted under standard Lean axioms by `Papers.arxiv_2403_16360.refute_tits_alternative_cor` and `Papers.arxiv_2403_16360.refute_tits_alternative_cor_freely_acting` (re-exported as `Papers.arxiv_2403_16360.main_results_refute_tits_alternative` and `Papers.arxiv_2403_16360.main_results_refute_tits_alternative_freely_acting`), since `A5Subgroup6` is finite and admits no injective homomorphism from `FreeGroup (Fin 2)` (`no_injective_freeGroup2_a5`).

## Modules

- `Papers/arxiv_2403_16360/MedianAlgebra.lean` — self-contained median algebra axioms, intervals, convexity, halfspaces, continuous medians, Helly's theorem for median algebras (`MedianAlgebra.sInter_finset_nonempty_of_pairwise_nonempty_inter`), and signed-permutation rigidity (`exists_signedPerm_of_hammingIso`).
- `Papers/arxiv_2403_16360/Defs.lean` — halfspace structure (`HalfspaceIdx`, `cubeHalfspace`, `cubeWall`, `cubeWallspace`), Roller compactification (`Roller`, `rollerIncl`, `rollerHalfspace`, `rollerHalfspacesOf`, `rollerDist`, `halfspaceExtendedDist`), dimension predicates (`SubcubeIn`, `HasDimAtMost`, `IsFiniteDimCubeSet`), intervals (`rollerInterval`, `IsRollerInterval`, `rollerEndpoints`), and Hamming actions (`IsHammingAction`, `rollerMulAction`, `halfspaceMulAction`).
- `Papers/arxiv_2403_16360/WalledAndRoller.lean` — transversality (`AreTransverse`, `AreTransverseHyp`), facing pairs/triples (`IsFacing`, `IsFacingTriple`), finite and infinite Helly lemmas, Sageev dual complex isomorphism (`sageevCubeEquiv`), coordinate restrictions (`rollerRestrict`, `restrictedWallspace_sageevCubeEquiv`), Section 2.2 examples (`sixVertTreeV`, `no_isometric_section_sixVertTree`, `rayWedgeV`, `tendsto_rayEnd_zero`), and product decomposition (`rollerProdEquiv`).
- `Papers/arxiv_2403_16360/DimensionAndDecomposition.lean` — halfspace dichotomy, combinatorial dimension lemma (`sSup_subcubeIn_eq_sSup_transverse`), product splitting, Caprace–Sageev Proposition 2.6 (`caprace_sageev_vertexEquiv`, `caprace_sageev_rollerEquiv`, equivariance), and signed-permutation rigidity (`existsUnique_signedPerm_finBool`).
- `Papers/arxiv_2403_16360/LiftingAndMeasures.lean` — consistent halfspace ultrafilters, lifting decomposition (`rollerLift`, `isClosedEmbedding_rollerLift`, `range_rollerLift`, `rollerSMul_rollerLift`), direct proof of Caprace–Fernós–Iozzi Lemma 4.7 (`cfi_lemma_4_7`), group-invariant intervals (`invariant_inter_measHalfspaces_of_smulInvariant`), and triple-Dirac medians (`tripleDiracMeasure`).
- `Papers/arxiv_2403_16360/Intervals.lean` — halfspace tripartition of intervals, BCGNW isometric closed embedding into `Roller (intGridCubeSet D)` via `Order.exists_chain_family_of_hasBoundedAntichainWidth`, and endpoint cardinality `2 ^ N` (`rollerEndpoints_rollerInterval_equiv`, `rollerEndpoints_rollerInterval_ncard`).
- `Papers/arxiv_2403_16360/FiniteOrbitCounterexample.lean` — explicit `A₅ ≤ SignedPerm6` counterexample on `[0, 1]^6` and refutations (`standing_hypotheses_nonvacuous_a5`, `refute_main_theorem_part1`, `refute_tits_alternative_cor`, `refute_tits_alternative_cor_freely_acting`).
- `Papers/arxiv_2403_16360/Examples.lean` — the three Section 1 infinite dihedral examples (`D_∞` on `ℤ`, `D_∞^N` on `ℤ^N`, and `⨁ D_∞` on `⨁ ℤ`).
- `Papers/arxiv_2403_16360/MainResults.lean` — Section 2.2 projection corollary (`cor_roller_projection_of_involutionInvariant`), Main Theorem Part 2 (`main_theorem_part2`, `main_theorem_part2_not_finiteDim`, `main_theorem_part2_lift_equiv`), finite- and infinite-dimensional non-vacuity witnesses (`main_theorem_part2_nonvacuous`, `main_theorem_part2_not_finiteDim_nonvacuous`), and refutation exports.
- Supporting reusable prerequisite in `PaperLib/Order/UpperLower/InfiniteDilworth.lean`: infinite Dilworth chain-coloring and chain-family decomposition via Tychonoff compactness.

## Source Correspondence

| `LeConte.tex` Location | Item | Formalization |
| --- | --- | --- |
| `147-149`, `415-422` | Main Theorem, Part 1 (refuted) | `refute_main_theorem_part1`, `standing_hypotheses_nonvacuous_a5` (`FiniteOrbitCounterexample.lean`), `main_results_refute_part1`, `main_results_standing_hypotheses_nonvacuous` (`MainResults.lean`) |
| `150`, `413` | Main Theorem, Part 2 (amenable action preserves interval) | `main_theorem_part2`, `main_theorem_part2_not_finiteDim`, `main_theorem_part2_lift_equiv`, `main_theorem_part2_nonvacuous`, `main_theorem_part2_not_finiteDim_nonvacuous` (`MainResults.lean`) |
| `156-159` | Corollary: Tits' Alternative (refuted) | `refute_tits_alternative_cor`, `refute_tits_alternative_cor_freely_acting` (`FiniteOrbitCounterexample.lean`), `main_results_refute_tits_alternative`, `main_results_refute_tits_alternative_freely_acting` (`MainResults.lean`) |
| `163-169` | Section 1 Examples ($D_\infty$ on $\mathbb{Z}$, $D_\infty^N$ on $\mathbb{Z}^N$, $\bigoplus D_\infty$ on $\bigoplus \mathbb{Z}$) | `no_fixedPoint_dihedralOne_roller`, `rollerEndpoints_dihedralOne_orbit`, `orbit_intGridCorner`, `finite_orbit_iff_mem_range_intGridCorner`, `tauCeti_amenable_directSumDihedralGroup`, `infinite_orbit_directSumDihedral`, `isRollerInterval_univ_directSumIntCubeSet` (`Examples.lean`) |
| `192-222` | Section 2.1 Functoriality: Walled Spaces | `cubeWallspace_isReducedBipartitionWallspace`, `sageevCubeSet_isCATZero`, `sageevCubeEquiv` (`WalledAndRoller.lean`) |
| `224-237` | Section 2.2 Roller Compactification and $2^{\mathfrak{H}}$ metric | `Roller`, `rollerIncl`, `rollerHalfspace`, `rollerDist`, `halfspaceExtendedDist_rollerHalfspacesOf` (`Defs.lean`) |
| `239-241` | Section 2.2 Corollary (forgetful 1-Lipschitz projection) | `rollerRestrict`, `rollerRestrict_surjective`, `rollerDist_rollerRestrict_le`, `halfspaceExtendedDist_inter_rollerHalfspacesOf` (`WalledAndRoller.lean`); `cor_roller_projection_of_involutionInvariant` (`MainResults.lean`) |
| `243-249` | Counterexample (Figure 4, no isometric section) | `sixVertTreeV`, `no_isometric_section_sixVertTree` (`WalledAndRoller.lean`) |
| `251-264` | Non-locally-finite tree (Figure 5, $\infty_n \to 0$) | `rayWedgeV`, `rayEnd_mem_rollerBoundary`, `tendsto_rayEnd_zero` (`WalledAndRoller.lean`) |
| `257` | Product property $\overline{X_1 \times X_2} = \overline{X_1} \times \overline{X_2}$ | `cubeProd`, `rollerProdEquiv`, `rollerProdEquiv_median`, `rollerDist_rollerProdEquiv` (`WalledAndRoller.lean`) |
| `286-312` | Section 2.3 Halfspace dichotomy, dimension lemma, product splitting, Caprace–Sageev Prop. 2.6, facing triples | `halfspace_dichotomy`, `sSup_subcubeIn_eq_sSup_transverse`, `productSplittingRollerEquiv_of_halfspacePartition`, `caprace_sageev_vertexEquiv`, `caprace_sageev_rollerEquiv`, `caprace_sageev_equivariant`, `existsUnique_signedPerm_finBool` (`DimensionAndDecomposition.lean`) |
| `314-325` | Section 2.4 Interval halfspace tripartition & no facing triple | `sepHalfspaces_union_containing_union_disjoint`, `rollerInterval_eq_iInter_containing`, `no_facingTriple_sepHalfspaces_rollerInterval` (`Intervals.lean`) |
| `329-333` | Theorem (BCGNW embedding into $\overline{\mathbb{Z}^D}$) | `bcgnw_exists_isClosedEmbedding_median_isometry_rollerInterval`, `bcgnw_exists_isometry_rollerInterval` (`Intervals.lean`) |
| `335-337` | Corollary (endpoints have cardinality $2^N$, $0 \le N \le D$) | `rollerEndpoints_rollerInterval_equiv`, `rollerEndpoints_rollerInterval_ncard` (`Intervals.lean`) |
| `355-366` | Section 2.5 Finite and infinite Helly property | `finite_helly_cubeHalfspace`, `infinite_helly_rollerHalfspace` (`WalledAndRoller.lean`) |
| `373-393` | Section 3 Lifting Decompositions (total ultrafilters & Proposition) | `consistent_total_exists_unique`, `rollerLift`, `isClosedEmbedding_rollerLift`, `range_rollerLift`, `rollerDist_rollerLift`, `rollerSMul_rollerLift` (`LiftingAndMeasures.lean`) |
| `396-402` | Section 3.1 Probability measures and CFI Lemma 4.7 | `measHalfspaces`, `halfMeasHalfspaces`, `isConsistentHalfspaceSet_measHalfspaces`, `no_facingTriple_halfMeasHalfspaces`, `cfi_lemma_4_7`, `invariant_inter_measHalfspaces_of_smulInvariant` (`LiftingAndMeasures.lean`) |
| `404-409` | Section 3.2 Medians via triple-Dirac measures | `tripleDiracMeasure`, `notMem_halfMeasHalfspaces_tripleDirac`, `inter_measHalfspaces_tripleDirac_eq_singleton`, `tripleDirac_median_comm`, `tripleDirac_median_self_left` (`LiftingAndMeasures.lean`) |
