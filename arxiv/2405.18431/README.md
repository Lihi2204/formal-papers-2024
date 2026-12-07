# `arxiv-2405.18431`: *A Ramsey theorem for the reals*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Ramsey theorem for the reals*
- **Author(s)**: Tanmay Inamdar
- **Copyright**: Copyright © 2024 Tanmay Inamdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18431 (`arXiv:2405.18431v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 (`module` system) formalization of Tanmay C. Inamdar's proof under standard Lean axioms
of Galvin's 1970 conjecture and its generalization to regular Hausdorff spaces with a
point-countable basis (`main.tex`, `arXiv:2405.18431`).

All definitions, lemmas, and theorems in `Papers/arxiv_2405_18431/` and the two reusable
set-theoretic library leaves under `PaperLib/` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound` only, with zero `sorry`s and zero custom axioms).

Every formalizable compiled definition, lemma, proposition, fact, claim, theorem, and corollary
in `main.tex` is formalized in full, subject to the following two
scope notes:

1. **Corollary C statement discrepancy & sharp repair (`main.tex:205-208`)**: the 20-relation list
   stated in Corollary C of `main.tex:205` omits symmetric and mixed Boolean combinations of the five
   orbit pieces determined by $(=, <, <^*)$, and is refuted on $\mathbb{R}$ by Sierpiński's
   symmetric relation (`corollaryC_counterexample`, `corollaryC_counterexample_default`). We also
   prove the sharp repaired 32-relation classification (`corollaryC_repaired_32`,
   `corollaryC_repaired_32_sharp`). See [Formalization Notes](#formalization-notes) for full details.
2. **Section 1 historical survey items**: among the historical results cited in Section 1, **Ramsey's
   Theorem (1928)** (`ramsey_nat_pairs`), **Sierpiński's optimality colorings (1933)** on
   $\mathbb{R}$ and $\mathbb{Q}$ (`sierpinskiRealColoring`, `sierpinskiRatColoring`, and Galvin's
   dense-in-itself extension), and **Galvin's Conjecture (1970)** (`GalvinsConjecture`,
   `galvinsConjecture_holds`) are formalized and proved. Six purely contextual historical background
   items in Section 1 (`main.tex:158-201`) that are not invoked anywhere in the paper's proofs —
   Galvin (1969) on order-isomorphic copies of $\mathbb{Q}$, Baumgartner (1982/1986) on countable
   Hausdorff spaces, Erdős–Hajnal (1967/1971) Problem 15, Shelah (1985/1988) forcing consistency
   from an $\omega_1$-Erdős cardinal, Raghavan–Todorčević (2018/2020) large-cardinal proof, and
   Raghavan–Todorčević (2023) higher-dimensional $\aleph_n$ counterexample — are left as literature
   context rather than paper dependencies.

## Module Architecture

### Paper-Independent Library Additions (`PaperLib/`)

- `PaperLib.SetTheory.IteratedProperForcing.CountableIdeal`
  (`PaperLib/SetTheory/IteratedProperForcing/CountableIdeal.lean`): diagonal unions
  (`Set.CountableSubset.diagUnion`), fine ideals (`IsFineIdeal`), normal ideals (`IsNormalIdeal`)
  with Fodor's pressing-down equivalence (`isNormalIdeal_iff_fodor`), fine normal ideals
  (`IsFineNormalIdeal`), positive ideal restriction, Kueker Skolem-hull containment of the
  nonstationary ideal (`nonstationaryIdeal_le_of_isFineNormalIdeal`), and separating witnesses.
- `PaperLib.SetTheory.CumulativeHierarchy.ElementaryClub`
  (`PaperLib/SetTheory/CumulativeHierarchy/ElementaryClub.lean`): conversion maps
  `ZFSet.ofCountableSubset` / `ZFSet.toCountableSubset`, countable elementary submodel clubs
  (`ZFSet.isClub_isElementarySubmodel`, `ZFSet.isClub_isElementarySubmodel_hereditarilyLt`),
  fiber separation closure (`ZFSet.IsElementarySubmodel.sep_mem_mem`), and canonical embeddings into
  regular $H(\Omega)$ containing powersets (`ZFSet.exists_regular_hereditarilyLt_embedding`).

### Paper Formalization (`Papers.arxiv_2405_18431`)

Umbrella export: [`Papers/arxiv_2405_18431.lean`](Papers/arxiv_2405_18431/) (all declarations reside
strictly in `namespace Papers.arxiv_2405_18431`):

| Module | Mathematical scope |
| :--- | :--- |
| `MetricColorings.lean` | `pairImage`, metric optimality lemmas (`lemma13`, metric Sierpiński, Todorčević–Weiss), real-line `Preperfect` / `ℚ`-copy / order-isomorphic extraction |
| `IdealRank.lean` | Ideal relations `<_I`, `≤_I`, `=_I`, Galvin–Hajnal rank `idealRank`, Shelah's operator `jdfIdeal` ($\mathbf{I}[f, \mathcal{I}]$), countable and diagonal union rank bounds, fine normality, rank invariance |
| `LeftSeparation.lean` | `HasPointCountableBasis`, `IsLeftSeparated`, subspace/second-countable/metric bridges, Fleissner's topological characterization (`not_isLeftSeparated_iff_isStationary_closure_sdiff`) and metric characterization (`isLeftSeparated_iff_isSigmaDiscreteSubspace`) |
| `StartOfProof.lean` | `subsetZF`, `familyZF`, `traceX`, point-countable neighborhood absorption (`subsetZF_mem_of_mem_closure_traceX`), `exists_stationary_submodel_choice`, poset `(MemC1, le₁)`, neighborhood stabilization (`exists_subset_const_nbhd_of_memC1`), fiber nullity (`fiber_eq_mem_ideal_of_memC1`) |
| `Saturation.lean` | `colorAt`, ideal quantifiers `ExistsIdeal` / `ForallIdeal`, poset `(MemC2, le₂)`, `IsWeaklySaturated`, `IsSaturated`, symmetry and monotonicity |
| `RaghavanTodorcevic.lean` | `IsWinnerBelow`, `IsWinningPairFor`, `IsWinningPair`, lexicographic tree invariant, Raghavan–Todorčević recursive construction (`exists_homeomorph_rat_encard_le_two_of_isWinningPair`) |
| `DecisivePair.lean` | `IsUnsaturated`, `exists_isWeaklySaturated`, stabilization exhaustion (`exists_unsat_stabilizing`), diagonal-intersection ideal-extension transfer (`exists_subset_isUnsaturated_of_le`), decisive pairs (`exists_decisive_pair`) |
| `MainLemma.lean` | Well-founded tree rank `RelM`, hybrid-rank winning-pair theorem (`exists_memC1_isWinningPair`), **Theorem D** (`exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated`, `exists_homeomorph_rat_encard_le_two_of_t2_regular_not_isLeftSeparated`) |
| `MainResults.lean` | **Theorem A**, **Corollary B**, **Galvin's Conjecture**, **Ramsey 1928**, **Sierpiński 1933** on $\mathbb{R}$ and $\mathbb{Q}$, **Corollary C** counterexample + sharp 32-relation repair, and **Corollary E** + real-line witness |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_18431` / `PaperLib` |
| :--- | :--- |
| Theorem A (`main.tex:131-134, 227-229`) | `theoremA_reals`, `theoremA_reals_subset`, `theoremA_reals_ambient` |
| Corollary B (`main.tex:136-137`) & Galvin's Conjecture (`main.tex:168-169`) | `corollaryB_reals`, `GalvinsConjecture`, `galvinsConjecture_def`, `galvinsConjecture_holds` |
| Ramsey 1928 (`main.tex:141-142`) | `ramsey_nat_pairs` |
| Sierpiński 1933 on $\mathbb{R}$ & $\mathbb{Q}$ (`main.tex:145-156`) | `sierpinskiRealColoring`, `pairImage_sierpinskiRealColoring_*`, `not_exists_monochromatic_sierpinskiReal*`, `sierpinskiRatColoring`, `pairImage_sierpinskiRatColoring_*` |
| Corollary C (`main.tex:205-208`) | `corollaryCRelations`, `corollaryC_counterexample`, `corollaryC_counterexample_default`, `corollaryC_repaired_32`, `corollaryC_repaired_32_sharp` |
| Definition (`\label{defnclassofspaces}`, `main.tex:217-223`) | `regularSpace_iff_exists_disjoint_isOpen_of_isClosed`, `HasPointCountableBasis`, `IsLeftSeparated` |
| Theorem D / Corollary (`\label{maincorollary}`, `main.tex:225-226, 1007-1010`) | `exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated`, `exists_homeomorph_rat_encard_le_two_of_t2_regular_not_isLeftSeparated` |
| Fleissner metric lemma (`main.tex:237-244`) | `isLeftSeparated_iff_isSigmaDiscreteSubspace`, `isLeftSeparatedSpace_iff_isSigmaDiscreteSubspace` |
| Corollary E (`main.tex:245-246`) | `corollaryE_metric`, `not_isSigmaDiscreteSubspace_real` |
| `\label{lemma13}`, metric Sierpiński, Todorčević–Weiss (`main.tex:248-268`) | `exists_coloring_infinite_of_not_discrete`, `exists_coloring_two_of_preperfect`, `exists_coloring_two_of_homeomorph_rat`, `exists_coloring_nat_of_isSigmaDiscreteSubspace` |
| Section 2 real-line & sequence order lemmas (`main.tex:307-329`) | `colorAt`, `exists_uncountable_preperfect_subset_real`, `exists_homeomorph_rat_subset_of_preperfect`, `exists_homeomorph_rat_subset_of_uncountable_real`, `exists_orderIso_rat_subset_of_homeomorph_rat` |
| Section 3 club/stationary/ideal facts (`main.tex:334-398`) | `Set.CountableSubset` club/stationary/fine-normal ideal API in `CountableClub` & `CountableIdeal`, plus `ExistsIdeal`, `ForallIdeal` |
| Section 3.1 Shelah operator (`\label{subsectionJdf}`, `main.tex:403-500`) | `idealLt`, `idealLe`, `idealEq`, `idealRank`, `exists_idealLt_idealRank_eq`, `jdfIdeal`, `jdfIdeal_isFineNormalIdeal`, `idealRank_restrict_eq_of_notMem_jdfIdeal` |
| Section 4 (`\label{sectionstart}`, `main.tex:506-558`) | `not_isLeftSeparated_iff_isStationary_closure_sdiff`, `ZFSet.isClub_isElementarySubmodel_hereditarilyLt`, `subsetZF_mem_of_mem_closure_traceX`, `exists_stationary_submodel_choice`, `MemC1`, `le₁`, `exists_subset_const_nbhd_of_memC1`, `fiber_eq_mem_ideal_of_memC1` |
| Section 5 (`\label{sectionRT}`, `main.tex:574-737`) | `MemC2`, `le₂`, `IsWeaklySaturated`, `IsSaturated`, `IsWinnerBelow`, `IsWinningPairFor`, `IsWinningPair`, `exists_homeomorph_rat_pairImage_subset_of_isWinningPairFor`, `exists_homeomorph_rat_encard_le_two_of_isWinningPair` |
| Section 6 (`\label{sectionstartingpoint}`, `main.tex:754-891`) | `IsUnsaturated`, `exists_isWeaklySaturated`, `IsUnsaturated.mono_le₂`, `exists_unsat_stabilizing`, `exists_subset_isUnsaturated_of_le`, `isSaturated_of_le_ideal`, `exists_decisive_pair` |
| Section 7 Main Lemma (`\label{Shelahidea}`, `main.tex:909-1004`) | `exists_memC1_isWinningPair` |

## Formalization Notes

This document records formalization notes and statement discrepancies encountered when formalizing
Tanmay C. Inamdar, *A Ramsey theorem for the reals* (`main.tex`,
`arXiv:2405.18431`).

### 1. Missing binary relations in Corollary C (`main.tex:205-208`, `arXiv:2405.18431`)

### Source statement
In `main.tex` (Section 1, lines 205–208), Corollary C states:

> Let $<$ denote the usual order on $\mathbb{R}$ and let $<^*$ be a well-ordering of $\mathbb{R}$.
> Let $X \subseteq \mathbb{R}$ be an uncountable set, and let $E \subseteq X^2$ be a binary relation
> (not necessarily symmetric). Then there is $Y \subseteq X$ which is homeomorphic to $\mathbb{Q}$
> such that $E \cap Y^2$ is one of the following restricted to $Y$:
> $\top, \perp, =, \neq, <, >, \leq, \geq, <^*, >^*, \leq^*, \geq^*, < \cap <^*, < \cap >^*,
> > \cap <^*, > \cap >^*, \leq \cap <^*, \leq \cap >^*, \geq \cap <^*, \geq \cap >^*$.

### Discrepancy and counterexample
For any well-ordering $<^*$ (`r`) on $\mathbb{R}$, every pair $(x, y) \in Y^2$ falls into one of
five mutually exclusive pieces determined by $(=, <, <^*)$:
1. the diagonal $x = y$,
2. $x < y \land x <^* y$,
3. $y < x \land y <^* x$,
4. $x < y \land y <^* x$,
5. $y < x \land x <^* y$.

Because $Y \simeq \mathbb{Q}$ is dense-in-itself, Sierpiński's 1933 coloring witnesses that every
non-trivial copy $Y \subseteq \mathbb{R}$ homeomorphic to $\mathbb{Q}$ contains both pairs
$(x_1, y_1)$ with $x_1 < y_1 \land x_1 <^* y_1$ and pairs $(x_2, y_2)$ with
$x_2 < y_2 \land y_2 <^* x_2$ (each of the four off-diagonal pieces is inhabited on $Y$).
Consequently, any binary relation on $Y$ obtained by stabilizing the 8-color pair coloring
coding $(x <^* y,\; E(x, y),\; E(y, x))$ for $x < y$ (together with stabilizing the diagonal on an
uncountable subset) can realize any of the $2^5 = 32$ Boolean unions of those five elementary
pieces. Note also that because $<^*$ is irreflexive, the four relations $\leq \cap <^*$,
$\leq \cap >^*$, $\geq \cap <^*$, and $\geq \cap >^*$ coincide extensionally with $< \cap <^*$,
$< \cap >^*$, $> \cap <^*$, and $> \cap >^*$.

The 20-relation list in `main.tex:205` omits several symmetric and mixed Boolean combinations of the
five pieces. In particular, Sierpiński's symmetric binary relation
$$E_1(x, y) \iff (x < y \land x <^* y) \lor (y < x \land y <^* x)$$
is the union of pieces (2) and (3), and does not agree with any of the 20 listed relations on any
subset $Y \subseteq \mathbb{R}$ homeomorphic to $\mathbb{Q}$.

### Formal refutation and sharp repair
All formalizations below are verified in `Papers/arxiv_2405_18431/MainResults.lean` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **20-relation list**: `Papers.arxiv_2405_18431.corollaryCRelations` encodes the literal 20
  relations listed in `main.tex:205` (`corollaryCRelations_length`).
- **Counterexamples**: `Papers.arxiv_2405_18431.corollaryC_counterexample` proves for **every**
  well-ordering `r` of $\mathbb{R}$ that taking $X = \mathbb{R}$ and $E_1$ above, no subset
  $Y \subseteq X$ homeomorphic to $\mathbb{Q}$ satisfies $E_1|_Y \leftrightarrow R|_Y$ for any
  `R ∈ corollaryCRelations r`; `Papers.arxiv_2405_18431.corollaryC_counterexample_default`
  instantiates this witness explicitly at Lean's `WellOrderingRel`.
- **Repaired 32-relation classification**: `Papers.arxiv_2405_18431.corollaryC_repaired_32`
  proves that for every uncountable $X \subseteq \mathbb{R}$, every well-ordering `r` on
  $\mathbb{R}$, and every binary relation `E : X → X → Prop`, there exist $Y \subseteq X$
  homeomorphic to $\mathbb{Q}$ and five Booleans `(b_diag, a₀, b₀, a₁, b₁)` such that for all
  $x, y \in Y$:
  $$E(x, y) \iff (x = y \land b_{\mathrm{diag}}) \lor (x < y \land x <^* y \land a_0) \lor
  (y < x \land y <^* x \land b_0) \lor (x < y \land y <^* x \land a_1) \lor
  (y < x \land x <^* y \land b_1).$$
- **Sharpness of all 32 relations**: `Papers.arxiv_2405_18431.corollaryC_repaired_32_sharp`
  proves that for every uncountable $X \subseteq \mathbb{R}$, every well-ordering `r` on
  $\mathbb{R}$, and each of the $2^5 = 32$ tuples `(b_diag, a₀, b₀, a₁, b₁)`, the corresponding
  relation `E` on $X$ admits copies $Y \subseteq X$ homeomorphic to $\mathbb{Q}$ and uniquely
  determines all five Booleans on every such copy, so no proper subset of the 32 relations can
  suffice.
