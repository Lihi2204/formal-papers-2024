# Formalization of *Decorated trees* (`arXiv:2409.11559v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source pinned: Pierrette Cassou-Noguès and Daniel Daigle, *"Decorated trees"*,
`arXiv:2409.11559v3` (`articleChap1_v3.tex`).

- **Lemma 5.15 (`articleChap1_v3.tex:4064-4219`, `arXiv:2409.11559v3`)**: The unconditioned
  statement asserts that if $\mathcal{T}$ is a positive decorated tree and
  $e = \{v_1, v_2\} \in E(\mathcal{T})$, then both EN-splitting branches
  $\mathcal{T}_1, \mathcal{T}_2$ of $\mathrm{ENSpl}(\mathcal{T}, e)$ are positive and satisfy
  the signed $\Delta''$ and $\mathscr{Q}$ splitting identities in parts (c) and (d). In the proof
  (`articleChap1_v3.tex:4138-4141`), when $p(v_1, e) = 0$ and $p(v_2, e) < 0$, the newly added
  zero arrow $\alpha_1 \in \mathcal{A}_{0,1}$ of $\mathcal{T}_1$ carries multiplicity
  $N^{(1)}_{\alpha_1} = p(v_2, e) < 0$, contradicting $N^{(1)}_x > 0$ for all $x$ and introducing
  an extra factor $-t$ in $\Delta''(\mathcal{T}_1)$ and $\mathscr{Q}(\mathcal{T}_1)$.
  * **Counterexample & literal refutations**: `counterexample515` exhibits a finite positive tree
    (`counterexample515_isPositive`) refuting unconditioned positivity (`lemma_5_15_pos_false`)
    and parts (c, d) (`lemma_5_15_c_literal_false`, `lemma_5_15_d_literal_false`, via
    `enSplitLeft_counterexample515_alexDoublePrimeRat = -RatFunc.X` and
    `enSplitLeft_counterexample515_alexQRat = -RatFunc.X`) under standard Lean axioms only.
  * **Sharp repair**: Weak positivity (`IsWeaklyPositive`) holds unconditionally for both branches
    (`IsWeaklyPositive.enSplitLeft`, `IsWeaklyPositive.enSplitRight`), as do Lemma 5.15(a, b)
    (`omega_enSplitLeft`, `omega_enSplitRight`, `gcd_omega_enSplit`,
    `enSplitW_mul_omega_quotient`, `pRat_enSplitEdge`) and the absolute-multiplicity analogs of
    parts (c, d) (`IsWeaklyPositive.absAlexDoublePrimeRat_enSplitEdge`,
    `IsWeaklyPositive.absAlexQRat_enSplitEdge`). The exact sharp condition for positivity of
    each branch is $p(v_i, e) = 0 \implies p(v_{3-i}, e) > 0$ (`isPositive_enSplitLeft_iff`,
    `isPositive_enSplitRight_iff`), under which the literal parts (c, d) hold
    (`IsPositive.alexDoublePrimeRat_enSplitEdge`, `IsPositive.alexQRat_enSplitEdge`). All
    downstream results in Section 5 (including Theorem 5.16, Proposition 5.19, Corollary 5.20,
    and Lemma 5.21) hold unconditionally.
- **Section 6 realignment (`articleChap1_v3.tex:4566-4815`)**: `arXiv:2409.11559v3` merges
  earlier Sections 5 and 6 into Section 6 (*Genus formula*) and wraps the negative-determinant
  material (`HasNegativeDets`, `HasPositiveDets`, `HasNonzeroDets`, and the associated sign
  proposition and corollary in `articleChap1_v3.tex:4662-4815`) inside `\newcommand{\rien}[1]{}`
  so it is excluded from compiled numbering. Those verified declarations remain cleanly
  available in `RootedTrees.lean`.

## Source & Attribution

- **Title**: *Decorated trees*
- **Author(s)**: Pierrette Cassou-Noguès, Daniel Daigle
- **Copyright**: Copyright © 2024–2026 Pierrette Cassou-Noguès, Daniel Daigle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11559 (`arXiv:2409.11559v3`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of all definitions, constructions,
lemmas, propositions, theorems, and corollaries in Sections 1–6 of Cassou-Noguès and Daigle,
*"Decorated trees"* (`arXiv:2409.11559v3`, compiled from `articleChap1_v3.tex`).

- **Namespace**: All declarations reside inside `namespace Papers.arxiv_2409_11559` and are
  re-exported by `Papers/arxiv_2409_11559.lean`.
- **Formalization notes**: See [Formalization Notes](#formalization-notes) for the Lemma 5.15
  counterexample and sharp repair, and the Section 6 `\rien{...}` alignment.
- **Diagrams & Illustrative Examples**: All diagrams in `articleChap1_v3.tex` are inline LaTeX
  `\begin{picture}` diagrams; all definitions, sign conventions, and proof steps encoded in
  those diagrams are formalized faithfully. Concrete benchmark trees (Paragraph 1.3 / Definition
  1.4, the Section 3 two-arrow tree, a positive decorated tree `posBenchmark`, a separating-edge
  tree `sepBenchmark`, and a rooted non-vacuity benchmark) are verified in `Benchmarks.lean`,
  `PositiveTrees.lean`, and `SeparatingEdges.lean`; purely illustrative numerical walkthrough
  examples (Examples 1.10, 2.8, 2.12, 4.4, 4.20, 4.21 and the notation conventions in Paragraph
  1.9) are omitted as non-theorem illustrations.

## Module Map

All 28 modules live in `Papers/arxiv_2409_11559/` and are imported by
`Papers/arxiv_2409_11559.lean`:

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Core definitions: `DecoratedTree`, incidence/adjacent decorations, `bigQ`, `edgeDet`, `xVal`, `xHatVal`, `mult`, `M`, `pVal`, `pStarVal`, `arrowF`, `F`, `IsPseudoRoot`, `IsRoot`, `PseudoRootedTree`, `RootedTree`, `emptyDecoratedTree` (§1.1–1.6, §4.2). |
| `Basic.lean` | Basic identities, Remark 1.7, Remark 1.8, Remark 1.11, Lemma 1.12, path notation 1.18, `pathDet` (Def. 1.19), `IsLinearPath` (Def. 1.20), and Proposition 1.21. |
| `Isos.lean` | Isomorphisms of decorated, pseudo-rooted, and rooted trees (`DecoratedTree.Iso`, `PseudoRootedTree.Iso`, `RootedTree.Iso`) and preservation of all invariants. |
| `Benchmarks.lean` | Concrete finite decorated trees (Paragraph 1.3 tree, Section 3 two-arrow tree, and a rooted tree benchmark) witnessing non-vacuity and exact invariant computations. |
| `Simplifications.lean` | Dead-end and pending-vertex deletions (`deleteDeadEnd`, `deletePendingVertex`, Def. 1.13(a,b)) and invariance of $M$ and $F$ (Lemma 1.15(a,b)). |
| `ValencyTwo.lean` | Valency-2 vertex deletion (`deleteValencyTwo`, Def. 1.13(c)), Remark 1.14 characterization of zero-determinant edges, and invariance of $M$ and $F$ (Lemma 1.15(c)). |
| `EdgeContraction.lean` | `TwoPrepartition` (Def. 1.16), `IsContractibleEdge`, zero-determinant edge contraction (`contractZeroDetEdge`, Def. 1.13(d)), and invariance of $M$ and $F$ (Lemma 1.15(d)). |
| `EdgeCreation.lean` | Creation of a zero-determinant edge `edz` (Def. 1.17), inverse-to-contraction isomorphism, and EN-splitting at a vertex (Def. 2.10, Lemma 2.11(ii)). |
| `ENSplitting.lean` | Branch cutting (`cutBranch`) and EN-splitting at an edge (`enSplitLeft`, `enSplitRight`, `enSplitDegree`, `enSplitType`, Def. 2.9, Lemma 2.11(i)). |
| `GoodPairs.lean` | Good pairs (`IsGoodPair`, Def. 2.1), Remarks 2.2–2.3 (`mult` vanishing and $M$ sum reduction), and leaf-attachment tree construction. |
| `Splitting.lean` | Splitting at an edge (Def. 2.4): `splitDegree`, `splitParamA1`/`A2`/`X1`/`X2`, `splitLeft`, `splitRight`, good-pair preservation, and path identities. |
| `SplittingInvariance.lean` | Splitting at a vertex (Def. 2.5), Lemma 2.6(i,ii) ($M$, $F$, and determinant formulas), Remark 2.7 (dead-end splitting), and arrow-edge splitting (`PseudoRootedTree.splitArrowLeft`). |
| `Parity.lean` | Theorem 3.1 (`even_M_add_F`: $M(\mathcal{T}) + F(\mathcal{T})$ is even) and Notation 4.1 (`genus`, `deltaInv`, and rational/integer identities). |
| `Subtrees.lean` | Subtrees $\mathcal{T}_X$ and $\mathcal{T}_\alpha$ of a pseudo-rooted tree (`subTree`, `arrowSubTree`, Def. 4.3) and preservation of path quantities and $x$-values. |
| `SubtreeInvariance.lean` | Remark 4.5 (`subTree_arrowSubTree_iso`), Lemma 4.6 (invariance under dead-end and pending-vertex deletions), and Lemma 4.7 (`M_subTree_nonZeroArrows`, `M_arrowSubTree_of_nonZeroArrows_eq_singleton`). |
| `IntersectionNumbers.lean` | Intersection numbers `interNum`, `arrowInterNum` (Not. 4.8), Remark 4.9, Notation 4.10 (`arrowM`), Lemma 4.11, Proposition 4.12, and Proposition 4.13. |
| `InvariantsCorr.lean` | Correction term `corrM` (Not. 4.14), Remark 4.15, and arrow-splitting behavior of `interNum` and `corrM`. |
| `InvariantsM.lean` | Theorem 4.16(a,b): general additive formulas for $M(\mathcal{T})$ via arrow subtrees and arbitrary partitions. |
| `Invariants.lean` | Correction terms `corrD` and `corrG` (Not. 4.17), Remark 4.18, and Theorem 4.19(a–d) (general additive formulas for $\delta(\mathcal{T})$ and $g(\mathcal{T}) - 1$). |
| `CyclotomicSubgroup.lean` | Cyclotomic monoid `MPol`, subgroup `MSubgroup` (Not. 5.7, §5.8), finite-tree edge inequality (Lem. 5.9), `cyclotomicTreeQuotient` (Lem. 5.10), and `cyclotomicBase` (Not. 5.12). |
| `PositiveTrees.lean` | Positivity invariants `omega`, `edgeRho`, `vertRho`, `dirRho` (Def. 5.1), Lemma 5.2, `IsPositive`/`IsWeaklyPositive` (Def. 5.3, Lem. 5.4), `pRat` (Def. 5.5, Rem. 5.6), separating cells (Def. 5.17, Lem. 5.18), and `posBenchmark`. |
| `PositiveENSplitting.lean` | Proposition 5.11 (`pRat_mem_MPolRatFunc`), `enSplitW` (Def. 5.14), `counterexample515`/`lemma_5_15_pos_false`, sharp positivity repair (`isPositive_enSplit{Left,Right}_iff`), and Lemma 5.15(a,b). |
| `AlexanderPolynomial.lean` | Alexander polynomial rational functions `alexRat`, `alexPrimeRat`, `alexDoublePrimeRat`, `alexQRat` (Def. 5.13), Lemma 5.15(c,d) refutation and sharp repair, and Theorem 5.16 (`theorem_5_16`). |
| `SeparatingEdges.lean` | Separating-edge characterizations of $W(\mathcal{T}, e) = 1$ and $p(\mathcal{T}) = 1$ (Prop. 5.19(a–c), Cor. 5.20), separating subtree formula (`sepGraph`, Lem. 5.21), and `sepBenchmark`. |
| `RootedTrees.lean` | Section 6.1–6.5 (`SatisfiesPlus`, `IsCentral`, `centralCells`, `IsConnectedSubset`, `cellPartialOrder`, Lem. 6.3, Rem. 6.4) plus retained `\rien{...}` sign results (`HasNegativeDets`, etc.). |
| `OutPairs.lean` | Section 6.6–6.8: `pathPhi`, `phi`, `outCells`, `IsOutPair`, `IsInPair`, Lemma 6.8 (`pVal_eq_one_add_sum_outCells`), and the unnumbered converse remark (`forall_pVal_eq_one_add_sum_outCells_iff`). |
| `Twisting.lean` | Lemma 6.9 (`IsTwistedBy`, `twistTree`, `isTwistedBy_twistTree`, `twistTree_unique`, `existsUnique_twistTree`). |
| `GenusFormula.lean` | Root branches (`rootBranchPrime`, `rootBranch`, Def. 6.10), `deg`, Lemma 6.11 (`mult_add_mult_rootBranch`), and Theorem 6.12 (`genus_eq_deg_choose_sub_sum_deltaInv`, `cast_genus_eq_deg_choose_sub_sum_deltaInv_rat`). |

## Compiled Paper-to-Lean Correspondence

Item numbers below follow the compiled LaTeX numbering in `articleChap1_v3.tex` (where
`\begin{parag}` and `\begin{example}` share the `theorem` counter within each section).

### Section 1: Definition of decorated trees

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Def. 1.2 (decorated tree, $\mathbf{DT}$, $\mathcal{A}_0$, dead end) | `DecoratedTree`, `zeroArrows`, `nonZeroArrows`, `IsDeadEnd`, `emptyDecoratedTree` | `Defs.lean` |
| Parag. 1.3 (picture conventions) | `exampleTree13` and explicit verification | `Benchmarks.lean` |
| Def. 1.4 ($Q(x, e)$) | `bigQ`, `adjBigQ` | `Defs.lean` |
| Def. 1.5 ($\det(e)$) | `edgeDet`, `adjDet` | `Defs.lean` |
| Def. 1.6 ($x(v, \alpha)$, $\hat{x}(v, \alpha)$, $N_v$, $M$, $p(x, e)$, $F(\alpha)$, $F$) | `xVal`, `xHatVal`, `mult`, `M`, `arrowDir`, `pVal`, `pStarVal`, `arrowF`, `F` | `Defs.lean` |
| Rem. 1.7 ($N_x = Q(x, e) p(x, e) + q(x, e) p^*(x, e)$) | `mult_eq_bigQ_mul_pVal_add_incDec_mul_pStarVal` | `Basic.lean` |
| Rem. 1.8 ($F(\alpha) \ge 1$; $F(\mathcal{T}) = |\mathcal{A} \setminus \mathcal{A}_0|$ when $|f(\alpha)| = 1$) | `arrowF_pos`, `F_eq_card_nonZeroArrows` | `Basic.lean` |
| Rem. 1.11 ($N_v = q(v, e) N_\alpha$ for a dead end $e = \{v, \alpha\}$) | `mult_inl_eq_adjDec_mul_mult_inr` | `Basic.lean` |
| Lem. 1.12 ($N_v = 0 \implies q(v, e) \mid f(\alpha)$) | `adjDec_dvd_f_of_mult_inl_eq_zero`, `incDec_dvd_f_of_mult_inl_eq_zero` | `Basic.lean` |
| Def. 1.13(a,b) & Lem. 1.15(a,b) (dead-end & pending-vertex deletion) | `deleteDeadEnd`, `deletePendingVertex`, `{M,F}_deleteDeadEnd`, `{M,F}_deletePendingVertex` | `Simplifications.lean` |
| Def. 1.13(c), Rem. 1.14 & Lem. 1.15(c) (valency-2 vertex deletion) | `deleteValencyTwo`, `{M,F}_deleteValencyTwo`, `adjDet_eq_zero_iff` | `ValencyTwo.lean` |
| Def. 1.13(d), Rem. 1.14 & Lem. 1.15(d) (zero-det edge contraction) | `IsContractibleEdge`, `contractZeroDetEdge`, `{M,F}_contractZeroDetEdge` | `EdgeContraction.lean` |
| Def. 1.16 ($2$-prepartition) | `TwoPrepartition` | `EdgeContraction.lean` |
| Def. 1.17 ($\mathrm{Edz}(\mathcal{T}, v, \mathscr{P})$) | `edz`, `edz_isContractibleEdge`, `contractZeroDetEdge_edz_iso` | `EdgeCreation.lean` |
| Not. 1.18 ($q_{\mathrm{start}}$, $q_{\mathrm{end}}$, $Q(\gamma)$, $Q^*(\gamma)$) | `pathStartDec`, `pathEndDec`, `pathBigQ`, `pathQStar` | `Basic.lean` |
| Def. 1.19 & Def. 1.20 ($\det(\gamma)$, linear path) | `pathDet`, `IsLinearPath` | `Basic.lean` |
| Prop. 1.21 (linear path multiplicity/determinant identity) | `linear_path_mult_det` | `Basic.lean` |

### Section 2: Splitting and EN-Splitting

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Def. 2.1, Rem. 2.2, Rem. 2.3 (good pair $(z, v)$) | `IsGoodPair`, `IsGoodPair.mult_zeroArrow_eq_zero`, `IsGoodPair.mult_eq_zero`, `IsGoodPair.M_eq_neg_sum_erase` | `GoodPairs.lean` |
| Def. 2.4 (splitting at an edge) | `splitDegree`, `splitParamA1`/`A2`/`X1`/`X2`, `splitLeft`, `splitRight`, `isGoodPair_splitLeft`/`Right` | `Splitting.lean` |
| Def. 2.5 (splitting at a vertex) | `splitVertexDegree`, `splitVertexLeft`, `splitVertexRight` | `SplittingInvariance.lean` |
| Lem. 2.6(i,ii) ($M$, $F$, and determinant under edge/vertex splitting) | `{M,F}_splitLeft_add_*_splitRight`, `edgeDet_split{Left,Right}_eq_neg_mult_div`, `{M,F}_splitVertex*`, `edgeDet_splitVertex*` | `SplittingInvariance.lean` |
| Rem. 2.7 (splitting at a dead end) | `splitDegree_deadEnd`, `{M,F}_split{Left,Right}_deadEnd` | `SplittingInvariance.lean` |
| Def. 2.9 & Lem. 2.11(i) (EN-splitting at an edge) | `enSplitLeft`, `enSplitRight`, `enSplitDegree`, `enSplitType`, `{M,F,modEq_M_add_F}_enSplitEdge` | `ENSplitting.lean` |
| Def. 2.10 & Lem. 2.11(ii) (EN-splitting at a vertex) | `enSplitVertexLeft`, `enSplitVertexRight`, `enSplitVertexDegree`, `enSplitVertexType`, `{M,F,modEq_M_add_F}_enSplitVertex` | `EdgeCreation.lean` |

### Section 3: The number $M(\mathcal{T}) + F(\mathcal{T})$ is even

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Thm. 3.1 ($M(\mathcal{T}) + F(\mathcal{T})$ is even) | `even_M_add_F`, `two_dvd_M_add_F`, `modEq_M_add_F_zero` | `Parity.lean` |

### Section 4: Genus and $\delta$-invariant

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Not. 4.1 ($g(\mathcal{T})$ and $\delta(\mathcal{T})$) | `genus`, `deltaInv`, `two_mul_{genus,deltaInv}`, `cast_{genus,deltaInv}_rat` | `Parity.lean` |
| Def. 4.2 (pseudo-root, root, $\mathbf{DT}_{\mathrm{pr}}$, $\mathbf{DT}_{\mathrm{r}}$) | `IsPseudoRoot`, `IsRoot`, `PseudoRootedTree`, `RootedTree` | `Defs.lean` |
| Def. 4.3 (subtrees $\mathcal{T}_X$, $\mathcal{T}_\alpha$) | `subTree`, `arrowSubTree`, `pathBigQ_subTree`, `pathQStar_subTree`, `xVal_subTree` | `Subtrees.lean` |
| Rem. 4.5 ($(\mathcal{T}_X)_\alpha \cong \mathcal{T}_\alpha$) | `subTree_arrowSubTree_iso`, `{M,F}_subTree_arrowSubTree` | `SubtreeInvariance.lean` |
| Lem. 4.6 (invariance of $\mathcal{T}_X$ under dead-end/pending-vertex deletions) | `delete{DeadEnd,PendingVertex}General_subTree_iso`, `{M,F}_delete*General_subTree` | `SubtreeInvariance.lean` |
| Lem. 4.7 ($M(\mathcal{T}) = M(\mathcal{T}_{\mathcal{A} \setminus \mathcal{A}_0})$) | `M_subTree_nonZeroArrows`, `M_arrowSubTree_of_nonZeroArrows_eq_singleton` | `SubtreeInvariance.lean` |
| Not. 4.8 & Rem. 4.9 (intersection numbers $I(X, Y)$, $I(\alpha)$) | `interNum`, `arrowInterNum`, `interNum_{comm,union_self,partition,partition_fin}`, `even_interNum_self` | `IntersectionNumbers.lean` |
| Not. 4.10 ($M_\alpha(\mathcal{T})$) | `arrowM`, `M_eq_sum_arrowM` | `IntersectionNumbers.lean` |
| Lem. 4.11 ($M(\mathcal{T}_\alpha) - M_\alpha(\mathcal{T}) = I(\alpha)$ when $f \equiv 1$) | `M_arrowSubTree_sub_arrowM` | `IntersectionNumbers.lean` |
| Prop. 4.12 (additive $M$ formula when $f \equiv 1$) | `M_eq_sum_{arrowSubTree,subTree}_sub_interNum*` | `IntersectionNumbers.lean` |
| Prop. 4.13 (additive $\delta$ and $g - 1$ formulas when $f \equiv 1$) | `deltaInv_eq_sum_*`, `genus_sub_one_eq_sum_*` | `IntersectionNumbers.lean` |
| Not. 4.14 & Rem. 4.15 (correction term $c_M(X)$) | `corrM`, `cast_corrM_rat`, `corrM_eq_zero_of_f_eq_one`, `corrM_singleton` | `InvariantsCorr.lean` |
| Thm. 4.16(a,b) (general additive formulas for $M(\mathcal{T})$) | `M_eq_sum_arrowSubTree_add_corrM_sub_interNum`, `M_eq_sum_subTree_add_corrM_sub_interNum_partition*` | `InvariantsM.lean` |
| Not. 4.17 & Rem. 4.18 (correction terms $c_\delta(X)$, $c_g(X)$) | `corrD`, `corrG`, `two_mul_{corrD,corrG}`, `cast_{corrD,corrG}_rat`, `{corrD,corrG}_eq_zero_of_f_eq_one`, `{corrD,corrG}_singleton` | `Invariants.lean` |
| Thm. 4.19(a–d) (general additive formulas for $\delta(\mathcal{T})$ and $g(\mathcal{T}) - 1$) | `deltaInv_eq_sum_{arrowSubTree,subTree}_sub_corrD_*`, `genus_sub_one_eq_sum_{arrowSubTree,subTree}_sub_corrG_*` | `Invariants.lean` |

### Section 5: The Alexander polynomial of a positive decorated tree

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Def. 5.1 ($\omega(\mathcal{T})$, $\mathcal{N}(\mathcal{T})$, $E(\mathcal{T})$, $\rho_e$, $\rho_v$, $\mathcal{N}(v, e)$, $c(v, e)$) | `omega`, `posMultVerts`, `posMultEdges`, `edgeRho`, `vertRho`, `posReachVerts`, `dirRho`, `omega_eq_gcd_arrowF` | `PositiveTrees.lean` |
| Lem. 5.2(a–d) (divisibility and positivity of $\rho_v$, $\rho_e$, $c(v, e)$) | `vertRho_dvd_edgeRho`, `edgeRho_dvd_mult`, `edgeRho_pos_of_mem_posMultVerts`, `vertRho_pos_of_mem_posMultVerts`, `dirRho_pos_of_mem_posMultEdges`, `dirRho_dvd_vertRho_of_mem_posMultEdges` | `PositiveTrees.lean` |
| Def. 5.3 & Lem. 5.4 (positive decorated trees and $\omega = \gcd_{v \in \mathcal{V}} \rho_v$) | `IsPositive`, `IsWeaklyPositive`, `IsPositive.nonZeroArrows_nonempty`, `posMultVerts_eq_univ`, `posMultEdges_eq_vertEdges`, `omega_eq_gcd_vertRho`, `one_le_omega` | `PositiveTrees.lean` |
| Def. 5.5 & Rem. 5.6 ($p(\mathcal{T}) \in \mathbb{Q}(t)$ and $\|\mathcal{V}\| = 1$ case) | `pRat`, `pRat_eq_one_of_card_vert_eq_one` | `PositiveTrees.lean` |
| Not. 5.7 & Parag. 5.8 ($\mathscr{M}_{\mathrm{pol}}$, $\mathscr{M} \le \mathbb{Q}(t)^*$) | `MPol`, `MPolRatFunc`, `MSet`, `MSubgroup`, `mem_MPol_iff_exists_prod_cyclotomic`, `exists_int_poly_of_mem_MPol`, `{gcd,div_gcd_left,div_gcd_right}_mem_MPol`, `dvd_in_MPol_of_map_complex_dvd`, `MSet_inter_complexPoly` | `CyclotomicSubgroup.lean` |
| Lem. 5.9 ($|V'| \le |E'|$ in a tree) | `isTree_card_subset_le_card_incidentEdges` | `CyclotomicSubgroup.lean` |
| Lem. 5.10 (tree cyclotomic quotient $\in \mathscr{M}$) | `cyclotomicTreeQuotient`, `cyclotomicTreeQuotient_mem_MPolRatFunc` | `CyclotomicSubgroup.lean` |
| Prop. 5.11 ($p(\mathcal{T}) \in \mathscr{M}_{\mathrm{pol}}$ for positive $\mathcal{T}$) | `pRat_mem_MPolRatFunc`, `IsWeaklyPositive.pRat_mem_MPolRatFunc`, `IsPositive.pRat_mem_MPolRatFunc` | `PositiveENSplitting.lean` |
| Not. 5.12 ($\mathfrak{F}(n) = t^n - 1$ and $\mathrm{lcm}$ identity) | `cyclotomicBase`, `cyclotomicBaseRat`, `cyclotomicBase_eq_prod_cyclotomic`, `cyclotomicBase_dvd_iff`, `cyclotomicBase_eq_mul_prod_cyclotomic_of_dvd`, `cyclotomicBase_lcm_identity` | `CyclotomicSubgroup.lean` |
| Def. 5.13 ($\Delta$, $\Delta'$, $\Delta''$, $\mathscr{Q}$) | `alexRat`, `alexPrimeRat`, `alexDoublePrimeRat`, `alexQRat` | `AlexanderPolynomial.lean` |
| Def. 5.14 ($W(\mathcal{T}, e)$) | `enSplitWSet`, `enSplitW`, `enSplitWRat` | `PositiveENSplitting.lean` |
| Lem. 5.15(a–d) (EN-splitting formulas, counterexample, and sharp repair) | `counterexample515`, `lemma_5_15_pos_false`, `IsWeaklyPositive.enSplit{Left,Right}`, `isPositive_enSplit{Left,Right}_iff`, `omega_enSplit{Left,Right}`, `gcd_omega_enSplit`, `enSplitW_mul_omega_quotient`, `pRat_enSplitEdge` | `PositiveENSplitting.lean` |
| Lem. 5.15(c,d) ($\Delta''$ and $\mathscr{Q}$ EN-splitting) | `lemma_5_15_{c,d}_literal_false`, `absAlex{DoublePrime,Q}Rat_enSplitEdge`, `IsPositive.alex{DoublePrime,Q}Rat_enSplitEdge` | `AlexanderPolynomial.lean` |
| Thm. 5.16 ($\Delta = \Delta' \Delta'' = \Delta' \mathscr{Q} p^2$, $\mathscr{M}_{\mathrm{pol}}$ membership, degrees) | `alexRat_eq_alexPrime_mul_alexDoublePrime`, `alexRat_eq_alexPrime_mul_alexQ_mul_p_sq`, `IsPositive.alex{,Prime,DoublePrime,Q}Rat_mem_MPolRatFunc`, `alex{,Prime,DoublePrime}Rat_intDegree`, `theorem_5_16` | `AlexanderPolynomial.lean` |
| Def. 5.17 & Lem. 5.18 (separating edges/vertices and $\rho_e = \rho_v$) | `IsSeparatingEdge`, `IsSeparatingVert`, `edgeRho_eq_vertRho_of_arrowDir_empty`, `vertRho_dvd_of_arrowDir_empty` | `PositiveTrees.lean` |
| Prop. 5.19(a–c) ($W(\mathcal{T}, e) = 1$ and $p(\mathcal{T}) = 1$ characterizations) | `enSplitW_eq_one_iff`, `enSplitWRat_eq_one_iff`, `enSplitW_eq_one_of_not_isSeparatingEdge`, `IsWeaklyPositive.pRat_eq_one_tfae`, `pRat_eq_one_tfae` | `SeparatingEdges.lean` |
| Cor. 5.20 ($p(\mathcal{T}) = 1$ if no edge is separating) | `pRat_eq_one_of_forall_not_isSeparatingEdge` | `SeparatingEdges.lean` |
| Lem. 5.21 (separating subtree $(\mathcal{V}_{\mathrm{s}}, E_{\mathrm{s}})$ formula for $p(\mathcal{T})$) | `sepVerts`, `sepEdges`, `isConnectedSubset_sepVerts`, `sepGraph`, `sepGraph_isTree`, `pRat_eq_one_of_sepEdges_eq_empty`, `omega_eq_gcd_sepVerts`, `pRat_eq_sep_formula`, `lemma_5_21` | `SeparatingEdges.lean` |

### Section 6: Genus formula

| Paper Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Def. 6.1 (property $(+)$, $\mathrm{Cent}(\mathcal{T})$) | `SatisfiesPlus`, `IsCentral`, `centralCells` | `RootedTrees.lean` |
| Def. 6.2 & Lem. 6.3 (connected subsets; $\mathrm{Cent}(\mathcal{T})$ is connected) | `IsConnectedSubset`, `isConnectedSubset_centralCells` | `RootedTrees.lean` |
| Rem. 6.4 ($v_0$ is a root $\iff v_0 \in \mathrm{Cent}(\mathcal{T})$) | `isRoot_iff_isCentral` | `RootedTrees.lean` |
| Unnumbered paragraph after Rem. 6.4 ($\deg(\mathcal{T}) = N_{v_0}$) | `deg`, `deg_eq_sum_pVal` | `GenusFormula.lean` |
| Def. 6.5 (partial order on $\mathcal{V} \cup \mathcal{A}$ in $\mathbf{DT}_{\mathrm{r}}$) | `ancestorLE`, `ancestorLT`, `cellPartialOrder` | `RootedTrees.lean` |
| `\rien{...}` block (`articleChap1_v3.tex:4662-4815`, uncompiled in v3) | `HasNegativeDets`, `HasPositiveDets`, `HasNonzeroDets`, `pathDet_{neg,pos}_*`, `mult_{lt,le}_zero_of_lt`, `isConnectedSubset_mult_{nonneg,pos}` | `RootedTrees.lean` |
| Not. 6.6 ($\phi(\gamma)$, $\phi(x, y)$, $\mathrm{Out}(x, e)$) | `pathPhi`, `phi`, `outCells` | `OutPairs.lean` |
| Def. 6.7 (out-pair, in-pair) | `IsOutPair`, `IsInPair` | `OutPairs.lean` |
| Lem. 6.8 & unnumbered converse remark ($p(x, e) = 1 + \sum \phi(x, y)$) | `pVal_eq_one_add_sum_outCells`, `f_mem_zero_one_of_pVal_formula`, `forall_pVal_eq_one_add_sum_outCells_iff` | `OutPairs.lean` |
| Lem. 6.9 (existence and uniqueness of twisting $\mathcal{T}^{(n, \eta)}$) | `IsTwistedBy`, `twistTree`, `isTwistedBy_twistTree`, `twistTree_unique`, `existsUnique_twistTree` | `Twisting.lean` |
| Def. 6.10 (root branches $\mathcal{T}'_i$, $\mathcal{T}_i$) | `rootBranchPrime`, `rootBranch` | `GenusFormula.lean` |
| Lem. 6.11 ($N_x + N_x^{(i)} = \phi(v_0, x) \deg(\mathcal{T})$) | `mult_add_mult_rootBranch` | `GenusFormula.lean` |
| Thm. 6.12 (combinatorial genus formula $g(\mathcal{T}) = \binom{\deg(\mathcal{T}) - 1}{2} - \sum_{i=1}^n \delta(\mathcal{T}_i)$) | `two_mul_genus_add_two_mul_sum_deltaInv`, `genus_eq_deg_choose_sub_sum_deltaInv`, `cast_genus_eq_deg_choose_sub_sum_deltaInv_rat` | `GenusFormula.lean` |
