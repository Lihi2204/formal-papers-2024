# The Operad of Latin Hypercubes (`arXiv:2402.19077v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Markus Linckelmann, *"The operad of Latin hypercubes"*
(`arXiv:2402.19077v2`, *Glasgow Math. J.* 67 (2025), 475–486; `main.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All numbered
definitions, propositions, lemmas, theorems, and corollaries are formalized faithfully; Sentence 2
of `Remark \label{Rem-thm4}` (`main.tex:736`, asserting the lifting hypothesis in compactly generated
topological spaces) is formally refuted on `CompactlyGenerated.{0, 0}` via `SeqFan`
(`Papers.arxiv_2402_19077.not_hasBAutLiftOn_seqFanCG`,
`Papers.arxiv_2402_19077.not_hasBAutLift_compactlyGenerated`) alongside a sharp positive theorem
for compact Hausdorff spaces and an unconditional subspace internal suboperad, and the Section 5
two-common-coordinate note (`main.tex:900–902`) is refined with a `d = 3` counterexample and sharp
`d`-coordinate / `d = 2` uniqueness.

## Source & Attribution

- **Title**: *The operad of Latin hypercubes*
- **Author(s)**: Markus Linckelmann
- **Copyright**: Copyright © 2025 Markus Linckelmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19077 (`arXiv:2402.19077v2`); DOI: https://doi.org/10.1017/S0017089525000047; *Glasgow Math. J.* 67 (2025), 475–486
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All numbered definitions, propositions, lemmas, theorems, and corollaries from
`main.tex` (`arXiv:2402.19077v2`) are formalized inside
`namespace Papers.arxiv_2402_19077` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with formal disproofs and sharp refinements of the two remark-level
discrepancies noted above:

- **Positive-arity indexing convention**: Because `ℕ` in Lean is `0`-based while the paper's `ℕ`
  denotes positive integers, operadic arity `0` is empty (`arity 0 = ∅`), and every component with
  `0 < d` matches `\mathcal{L}(X^d, X)` / `\mathcal{L}_{\mathcal{C}}(X^d, X)` exactly; 1-based
  coordinate indices `1 ≤ i ≤ d` and `1 ≤ s ≤ d + 1` correspond to `0`-based `Fin d` and
  `Fin (d + 1)`.
- **Natural generality**: Section 1 (`Basic.lean`), Section 3 (`GraphsAndSections.lean`,
  `CategoricalOperad.lean`), Section 4 (`InternalOperad.lean`, `InternalLatinSuboperad.lean`), and
  Section 5 (`FurtherTopics.lean`) work over arbitrary categories with finite products (and
  monoidal closed structure / pullbacks where needed in Section 4) without essential smallness on
  `C`. Componentwise projections `IsLatinHypercube.splitEpi_comp_π` and
  `IsLatinHypercube.epi_comp_π_unconditional` hold unconditionally (`Remark 1.5`), and
  set-theoretic results in `Type v` hold without `[Nonempty X]` (with `[Nonempty X]` retained on
  `epi_π_type_of_nonempty` and `IsLatinHypercube.epi_comp_π_type` solely to mirror Section 1's
  standing assumption alongside the unconditional `IsLatinHypercube.epi_comp_π_unconditional`).
- **Formalization observations & refutations**: See [Formalization Notes](#formalization-notes) for
  the full details of both remark-level statement discrepancies, counterexamples, and sharp repairs.

## Module Map

- [Papers/arxiv_2402_19077.lean](Papers/arxiv_2402_19077/): Top-level umbrella module exporting all
  paper modules.
- [Basic.lean](Papers/arxiv_2402_19077/Basic.lean): Coordinate-dropping projections (`dropProj`), categorical Latin
  hypercubes (`IsLatinHypercube`), monomorphism and isomorphism uniqueness (`IsHypercubeIso`,
  `LatinHypercubeClass`), split and general epimorphism of component projections (`diagMorph`,
  `splitEpi_pi`, `IsLatinHypercube.splitEpi_comp_π`, `IsLatinHypercube.epi_comp_π_unconditional`,
  `IsLatinHypercube.epi_comp_π`), and the paratopism wreath product action (`wreathToAut`,
  `AreParatopic`).
- [GraphsAndSections.lean](Papers/arxiv_2402_19077/GraphsAndSections.lean): Graph sections (`prodGraph`, `latinHomSet`),
  unique section normalization (`normalizeSection`, `existsUnique_section_dropProj`), sharp
  coordinate projection identities (`normalizeSection_comp_π_succAbove`), bijection with isomorphism
  classes (`latinHypercubeClassEquivLatinHomSet`, `existsUnique_prodGraph_of_isLatinHypercube`),
  and monoidal slicing pullbacks (`prodSnocConst`, `isPullback_prodSnocConst_dropProj`,
  `IsLatinHypercube.slice_pullback`).
- [SetOperad.lean](Papers/arxiv_2402_19077/SetOperad.lean): Subset Latin hypercubes (`IsLatinHypercubeSubset`), orthogonal
  array equivalence (`isLatinHypercubeSubset_finThree_iff_isOrthogonalArray3`), unique subset and
  graph-map realizations (`graphSubset_eq_hypercubeGraph`,
  `isLatinMap_fin_iff_latinSquare_isLatinHypercube`), Latin maps (`IsLatinMap`,
  `isLatinMap_finTwo_iff_isLatinSquare`), partial-composition closure (`IsLatinMap.partialComp`,
  `setLatinSuboperad`), `d = 1` permutation group identification (`latinMapFinOneEquivPerm`), and
  the pullback characterization of partial composition (`isPullback_graphSubset_partialCompFin`).
- [CategoricalOperad.lean](Papers/arxiv_2402_19077/CategoricalOperad.lean): Coordinate-replacement characterization
  (`replaceSlot`, `isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot`), categorical partial
  composition (`cartesianPartialCompFin`), positive-arity categorical Latin suboperad
  (`cartesianLatinSuboperad`), `Type v` operad isomorphism (`cartesianLatinSuboperadTypeIso`), and
  witnesses on `AddCommGrpCat.of ℤ`.
- [InternalOperad.lean](Papers/arxiv_2402_19077/InternalOperad.lean): Positive-arity internal operads and suboperads
  (`InternalPosOperad`, `InternalPosSuboperad`) and the internal-Hom endomorphism operad
  `ihomEndOperad` (`ihomTensorUnitIso`, `ihomUnit`, `ihomReindex`, `ihomPartialComp`) in any
  Cartesian closed category.
- [InternalLatinSuboperad.lean](Papers/arxiv_2402_19077/InternalLatinSuboperad.lean): General Section 4 pullback framework
  in any `[CartesianMonoidalCategory C] [MonoidalClosed C] [HasPullbacks C]`: universal internal
  automorphism object (`bAut`, `bAutHom`, `bAutInvHom`, `isPullback_bAut`, `bAutInvolution`,
  `bAutGlobalPointEquiv`), set-level pullback (`gamma`, `autTupleIncl`, `isPullback_latinHomSet`),
  internal Latin pullback (`bCLPullback`, `bCLPullbackInclusion`, `isPullback_bCLPullback`,
  `bCLPullback_unique_up_to_unique_iso`, `bCLPullbackGlobalPointEquiv`,
  `mono_bCLPullbackInclusion`), lifting property (`HasBAutLiftOn`, `HasBAutLift`,
  `hasBAutLiftOn_of_regularMono`, `bCLPullbackSuboperadOfLift`, `bCLPullbackSuboperad`), and
  `Type v` / `Equiv.Perm (Fin 3)` witnesses.
- [InternalHomLift.lean](Papers/arxiv_2402_19077/InternalHomLift.lean): Topological specialization
  (`compactlyGeneratedLatinSuboperad`), subspace internal-Hom subobject lift (`bCL`,
  `bCLInclusion`, `instMonoBCLInclusion`, `bCLGlobalPointEquiv`, `bCLUnit`, `bCLReindex`,
  `bCLPartialComp`, `liftToBCL`, `bCLInternalSuboperad`), witnesses on `CompactlyGenerated.of ℝ`,
  and the `Remark \label{Rem-thm4}` Sentence 2 analysis (`SeqFan`, `seqFanShift`, `seqFanFam`,
  `no_inv_seqFanFam`, `exists_inv_hom_of_compact_t2`).
- [CompactlyGeneratedBridge.lean](Papers/arxiv_2402_19077/CompactlyGeneratedBridge.lean): Bridge between the general Section
  4 pullback framework and `CompactlyGenerated.{u, w}`: faithfulness `instFaithfulCoyonedaUnitCG`,
  formal refutation `not_hasBAutLiftOn_seqFanCG` and `not_hasBAutLift_compactlyGenerated`, sharp
  compact Hausdorff lifting `hasBAutLiftOn_of_compact_t2` / `bCLPullbackSuboperadOfCompactT2`, and
  canonical inclusion-commuting isomorphism `bCLPullbackIsoBCLOfCompactT2`.
- [FurtherTopics.lean](Papers/arxiv_2402_19077/FurtherTopics.lean): Categorical and set-theoretic transversals with
  Wanless's `Δ`-Lemma (`sum_altSum_transversal_eq`, `involutionSum_zmod`), hypercube graphs
  (`hypercubeGraph`, `subsetHypercubeGraph`) with the `d = 3` two-common-coordinate counterexample
  and sharp `d`-coordinate uniqueness, and the category of fixed-dimension Latin hypercubes
  (`FixedDimHypercube`, `prodGraphAutMulEquiv`) with isomorphism separation witnesses.
- `PaperLib.CategoryTheory.Operad.Suboperad`: Reusable coordinate-free suboperad API and Markl
  partial-composition generation theorem (`Operad.Suboperad.ofPartialComp`,
  `Operad.Suboperad.ofPosPartialComp`).
- `PaperLib.Combinatorics.LatinSquare.Hypercube.Basic`: Canonical `PaperLib` Latin hypercube
  and graph definitions bridged in `SetOperad.lean`.
- `PaperLib.Topology.Convenient.CartesianClosed`: Reusable coreflective Cartesian closed category
  `CompactlyGenerated.{u, w}` and compact-product machinery.

## Source-to-Lean Correspondence

| Source Reference (`main.tex` v2) | Primary Lean Declarations |
| :--- | :--- |
| `\tau^{d+1}_s` (`lines 159–182`) | `dropProj`, `dropProj_comp_π_lt`, `dropProj_comp_π_gt`, `dropProj_type_piLift_apply` |
| Definition `\label{hypercubeDef}` (`lines 184–196`) | `IsLatinHypercube`, `IsLatinHypercube.mono`, `IsHypercubeIso`, `IsLatinHypercube.iso_unique` |
| Subset & graph realizations (`lines 198–215`) | `IsLatinHypercubeSubset`, `existsUnique_subset_iso_of_isLatinHypercube`, `IsLatinMap`, `existsUnique_isLatinMap_graphSubset_eq`, `graphSubset_eq_hypercubeGraph`, `isLatinMap_finTwo_iff_isLatinSquare`, `isLatinHypercubeSubset_finThree_iff_isOrthogonalArray3`, `isLatinMap_fin_iff_latinSquare_isLatinHypercube`, `IsLatinMap.surjective` |
| Theorem `\label{thm1}` (`lines 217–220`, `230–232`) | `partialCompFin`, `IsLatinMap.partialCompFin`, `setLatinSuboperad`, `setLatinSuboperad_arity_pos`, `compactlyGeneratedLatinSuboperad`, `compactlyGeneratedLatinSuboperad_arity_pos` |
| Unary group structure (`lines 235–242`) | `latinMapFinOneEquivPerm`, `latinMapFinOneEquivPerm_partialCompFin`, `mem_graphSubset_latinMapFinOneEquivPerm_symm` |
| Remark `\label{AutLatinRemark}` & `\hat\sigma` (`lines 244–254`, `384–388`) | `hatPerm`, `baseTupleHom`, `wreathToAut`, `instMulActionWreathProductLatinHypercubeClass`, `AreParatopic` |
| Remark 1.5 (componentwise epimorphisms, `lines 256–270`) | `diagMorph`, `splitEpi_pi`, `IsLatinHypercube.splitEpi_comp_π`, `IsLatinHypercube.isSplitEpi_comp_π`, `IsLatinHypercube.epi_comp_π`, `IsLatinHypercube.epi_comp_π_unconditional`, `epi_π_type_of_nonempty`, `IsLatinHypercube.epi_comp_π_type` |
| Lemma `\label{Lem-closed}` (`lines 294–333`) | `IsLatinMap.partialComp`, `IsLatinMap.partialCompFin` |
| Remarks `\label{rem1}` & `\label{rem2}` (`lines 352–368`) | `IsLatinMap.reindex`, `IsCategoricalLatinOp.reindex`, `IsLatinHypercube.comp_hatPerm`, `IsCategoricalLatinOp`, `cartesianLatinSuboperad` |
| Definition `\label{CL-DEF}` (`lines 392–398`) | `prodGraph`, `latinHomSet` |
| Proposition `\label{monoidalProp1}` (`lines 402–426`) | `normalizeIso`, `normalizeSection`, `normalizeSection_comp_π_succAbove`, `normalizeSection_comp_π_castSucc_of_lt`, `normalizeSection_comp_π_succ_of_le`, `existsUnique_section_dropProj`, `latinHypercubeClassEquivLatinHomSet` |
| Corollary `\label{monoidalCor1}` (`lines 433–442`) | `existsUnique_prodGraph_of_isLatinHypercube`, `normalizeSection_last_eq_prodGraph` |
| Theorem `\label{thm2}` (`lines 457–548`) | `replaceSlot`, `isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot`, `IsCategoricalLatinOp`, `cartesianPartialCompFin`, `cartesianLatinSuboperad`, `cartesianLatinSuboperadTypeIso` |
| `\bAut` & internal-Hom operad (`lines 551–605`) | `InternalPosOperad`, `InternalPosSuboperad`, `ihomTensorUnitIso`, `ihomUnit`, `ihomReindex`, `ihomPartialComp`, `ihomEndOperad`, `bAut`, `bAutPair`, `bAutHom`, `bAutInvHom`, `isPullback_bAut`, `bAutInvolution`, `bAutGlobalPointEquiv`, `mono_bAutHom` |
| Theorem `\label{thm3}` & `\label{LinternalDef}` (`lines 609–619`, `647–666`) | `ihomGammaComponent`, `ihomGamma`, `bAutTupleIncl`, `bCLPullback`, `bCLPullbackInclusion`, `isPullback_bCLPullback`, `bCLPullback_unique_up_to_unique_iso`, `bCLPullbackGlobalPointEquiv`, `mono_bCLPullbackInclusion` |
| Lemma `\label{lem-3}` (`lines 625–644`) | `gammaComponent`, `mem_latinHomSet_iff_forall_isIso_gammaComponent`, `gamma`, `autTupleIncl`, `isPullback_latinHomSet` |
| Theorem `\label{thm4}` (`lines 669–730`) | `HasBAutLiftOn`, `HasBAutLift`, `bCLPullbackUnit`, `bCLPullbackReindex`, `bCLPullbackPartialComp`, `bCLPullbackSuboperadOfLift`, `bCLPullbackSuboperad` |
| Remark `\label{Rem-thm4}` (`lines 732–740`, Sentence 2 at `line 736`) | `hasBAutLiftOn_of_regularMono`, `hasBAutLiftOn_of_isRegularMono`, `SeqFan`, `no_inv_seqFanFam`, `not_hasBAutLiftOn_seqFanCG`, `not_hasBAutLift_compactlyGenerated`, `exists_inv_hom_of_compact_t2`, `hasBAutLiftOn_of_compact_t2`, `bCLPullbackSuboperadOfCompactT2`, `bCLPullbackIsoBCLOfCompactT2`, `bCL`, `bCLInclusion`, `liftToBCL`, `bCLInternalSuboperad` ([Formalization Notes](#formalization-notes)) |
| Proposition `\label{iProp}` (`lines 752–789`) | `mem_graphSubset_partialCompFin_iff`, `mem_graphSubset_partialCompFin_iff_existsUnique`, `isPullback_graphSubset_partialCompFin` |
| Lemma `\label{monoidalLemma1}` (`lines 798–824`) & Proposition `\label{monoidalProp2}` (`lines 828–856`) | `prodSnocConst`, `isPullback_prodSnocConst_dropProj`, `IsLatinHypercube.slice_of_isPullback`, `IsLatinHypercube.slice_pullback` |
| Transversals & `Δ`-Lemma (`lines 863–888`) | `IsTransversal`, `TransversalContainedIn`, `IsTransversalSubset`, `isTransversal_diagMorph`, `isTransversalSubset_zmodThree_diag`, `transversalContainedIn_zmodThree_diag`, `altSum`, `involutionSum`, `sum_altSum_transversal_eq`, `involutionSum_zmod` |
| Hypercube graphs (`lines 890–903`) | `hypercubeGraph`, `subsetHypercubeGraph`, `hypercubeGraphSubsetIso`, `IsLatinHypercubeSubset.eq_of_eq_on_ne`, `IsLatinHypercubeSubset.eq_of_two_common_coords_d2`, `erratum_hypercubeGraph_two_common_coords_d3` ([Formalization Notes](#formalization-notes)) |
| Fixed-dimension category (`lines 905–921`) | `FixedDimHypercube`, `instCategoryFixedDimHypercube`, `prodGraphAutMulEquiv`, `nonempty_iso_finThreeShift_not_areIsomorphicHypercubes`, `areIsomorphicHypercubes_finTwoDiag_isEmpty_iso` |

## Formalization Notes

Source: Markus Linckelmann, *"The operad of Latin hypercubes"*, `arXiv:2402.19077v2`
(*Glasgow Math. J.* 67 (2025), 475–486; `main.tex`).

Below are two statement observations from the compiled source together with formal counterexamples
and sharp positive results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Global-Point Inversion in Compactly Generated Spaces (`\label{Rem-thm4}`, `main.tex:736`)

- **Source statement (`Remark \label{Rem-thm4}`, `main.tex:736`, `arXiv:2402.19077v2`)**: In
  Theorem `\label{thm4}`, `\bCL` forms an internal suboperad of `\bHom` under the global-point
  lifting hypothesis `HasBAutLiftOn` (which holds whenever `\bAut(Y) \to \bHom(Y, Y)` is a regular
  monomorphism). Sentence 2 of `Remark \label{Rem-thm4}` states: *"This hypothesis holds in the
  category of compactly generated topological spaces."*
- **Observation**: In the full Cartesian closed category `CompactlyGenerated.{0, 0}` of compactly
  generated topological spaces (even among Hausdorff sequential spaces), a morphism
  `ζ : Z ⟶ (ihom Y).obj Y` whose global points uncurry to homeomorphisms `Y ≅ Y` need not admit a
  continuous pointwise-inverse morphism `ζInv : Z ⟶ (ihom Y).obj Y`, so `ζ` need not lift through
  `bAutHom Y : bAut Y ⟶ (ihom Y).obj Y`. Specifically, taking `Y` to be the countable sequential
  fan `SeqFan` (`seqFanCG`) and `Z` to be the one-point compactification `OnePoint ℕ`
  (`onePointNatCG`), the family `seqFanFam : onePointNatCG ⟶ (ihom seqFanCG).obj seqFanCG` is
  continuous (`continuous_seqFanShiftEval`) and uncurries at every global point to a homeomorphism
  (`isIso_uncurry'_comp_seqFanFam`), yet has no continuous inverse family `no_inv_seqFanFam`
  because any pointwise right-inverse evaluation map `gFun : SeqFan × OnePoint ℕ → SeqFan` sends
  `(⟨none⟩, OnePoint.infty)` to `⟨none⟩ ∈ U₀` and `(⟨some (0, k)⟩, OnePoint.some k)` to
  `⟨some (k + 1, 0)⟩ ∉ U₀` for the open set `U₀` omitting `{⟨some (_ + 1, 0)⟩}`, contradicting
  continuity at `(⟨none⟩, OnePoint.infty)`.
- **Disproof & sharp formalizations (`Papers.arxiv_2402_19077.InternalHomLift`,
  `Papers.arxiv_2402_19077.CompactlyGeneratedBridge`)**:
  - Formal disproof: `Papers.arxiv_2402_19077.not_hasBAutLiftOn_seqFanCG` and
    `Papers.arxiv_2402_19077.not_hasBAutLift_compactlyGenerated` refute
    `Papers.arxiv_2402_19077.HasBAutLift (CompactlyGenerated.{0, 0})` on standard Lean axioms (`0`
    megatheorem axioms).
  - Sharp positive theorem for compact Hausdorff spaces: whenever `Y : CompactlyGenerated.{u, w}`
    is compact Hausdorff (`[CompactSpace Y] [T2Space Y]`), continuous inversion holds
    (`Papers.arxiv_2402_19077.exists_inv_hom_of_compact_t2`), yielding
    `Papers.arxiv_2402_19077.hasBAutLiftOn_of_compact_t2`,
    `Papers.arxiv_2402_19077.bCLPullbackSuboperadOfCompactT2`, and the canonical
    inclusion-commuting isomorphism
    `Papers.arxiv_2402_19077.bCLPullbackIsoBCLOfCompactT2 : bCLPullback X d ≅ bCL X d` (`0 < d`).
  - Unconditional topological internal suboperad: for arbitrary `X : CompactlyGenerated.{u, w}`,
    the subspace subobject `bCL X d ↪ (ihom (∏ᶜ fun _ : Fin d ↦ X)).obj X` directly yields an
    internal positive-arity Latin suboperad `Papers.arxiv_2402_19077.bCLInternalSuboperad X`
    without `HasBAutLiftOn`.

### 2. Common Coordinates in the Graph Remark (`main.tex:900–902`)

- **Source statement (`main.tex:890–903`, specifically `lines 900–902`, `arXiv:2402.19077v2`)**: In
  the Section 5 remark on the graph of a $d$-dimensional Latin hypercube $L \subseteq X^{d+1}$ over
  a non-empty set $X$, the parenthetical note states: *"(Being a Latin hypercube implies that if
  two elements of $L$ have two common coordinates, then these two elements are equal.)"*
- **Observation**: By Definition 1.1, an element of a $d$-dimensional Latin
  hypercube $L \subseteq X^{d+1}$ is uniquely determined once $d$ of its $d + 1$ coordinates are
  specified. Sharing $2$ coordinates forces equality when $d \le 2$ (such as for Latin squares at
  $d = 2$), whereas for $d \ge 3$ two distinct elements of $L$ may share two coordinates.
- **Counterexample & sharp formalization (`Papers.arxiv_2402_19077.FurtherTopics`)**:
  - Counterexample: `Papers.arxiv_2402_19077.erratum_hypercubeGraph_two_common_coords_d3` and
    `Papers.arxiv_2402_19077.not_forall_eq_of_two_common_coords` on $X = \mathrm{Fin}\,2$ in
    dimension $d = 3$ for the Latin hypercube $L = \{x \in (\mathrm{Fin}\,2)^4 \mid x_0 + x_1 + x_2 = x_3\}$,
    exhibiting the distinct tuples $(0, 0, 0, 0) \in L$ and $(0, 0, 1, 1) \in L$ which share
    coordinates $0$ and $1$.
  - Sharp uniqueness results: `Papers.arxiv_2402_19077.IsLatinHypercube.eq_of_eq_on_succAbove`
    and `Papers.arxiv_2402_19077.IsLatinHypercubeSubset.eq_of_eq_on_ne` (agreement on $d$
    coordinates in general dimension $d$), together with the $d = 2$ specialization
    `Papers.arxiv_2402_19077.IsLatinHypercubeSubset.eq_of_two_common_coords_d2`.
