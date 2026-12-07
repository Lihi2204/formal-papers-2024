# Formalization of *q-Analogs of divisible design graphs and Deza graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *q-Analogs of divisible design graphs and Deza graphs*
- **Author(s)**: Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob
- **Copyright**: Copyright © 2025 Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13230 (`arXiv:2405.13230v1`); DOI: https://doi.org/10.1016/j.jcta.2025.106047; Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 all compiled definitions, examples, remarks, counting identities, lemmas, propositions, theorems, and corollaries of Crnković, De Boeck, Pavese, and Švob, *"q-Analogs of divisible design graphs and Deza graphs"* (`main.tex`, lines 1–799, `arXiv:2405.13230v1`), under standard Lean axioms with zero `sorry`s and zero external megatheorems. All paper-specific declarations live inside `namespace Papers.arxiv_2405_13230`, built on top of reusable `PaperLib` modules for incidence configurations, generalized hexagons, classical divisible design and Deza graphs, subspace graphs, null polarities, and strongly regular $q$-ary graphs.

## Architecture & Module Summary

### Reusable `PaperLib` Modules
- `PaperLib.Combinatorics.Configuration.LeviGraph`: bipartite Levi incidence graphs of point-line incidence structures.
- `PaperLib.Combinatorics.Configuration.GeneralizedHexagon`: generalized hexagons of order $(s, t)$, distance spheres, and Moore counting bounds.
- `PaperLib.Combinatorics.SimpleGraph.Deza`: divisible designs, neighborhood designs, classical divisible design graphs (`SimpleGraph.IsDDGWith`, `SimpleGraph.IsDDG`), polarity duality, and Deza graphs (`SimpleGraph.IsDezaGraph`).
- `PaperLib.Combinatorics.SubspaceGraph.Basic`: subspace graphs (`SubspaceGraph.IsSubspaceGraph`), closed neighborhoods (`SubspaceGraph.closedNhd`), $k$-regular subspace graphs (`SubspaceGraph.IsRegular`), edge counting, spread unions, and projective equivalence (`SubspaceGraph.ProjEquiv`).
- `PaperLib.Combinatorics.SubspaceGraph.NullPolarity`: null polarities of finite projective spaces over arbitrary fields (including characteristic $2$).
- `PaperLib.Combinatorics.SubspaceGraph.StronglyRegular`: strongly regular $q$-ary graphs (`SubspaceGraph.IsSRG`), classical SRG bridge, symplectic construction, and full classification.

### `Papers/arxiv_2405_13230/` Modules
- `Papers/arxiv_2405_13230.lean`: top-level public re-export module for the paper formalization.
- `Papers/arxiv_2405_13230/DivisibleDesign.lean`: Section 1 bridges and Section 2 ($q$-analogs of divisible design graphs: `IsQDDGWith`, `IsQDDG`, classical DDG bridge, trivial spread examples, standard parameter identity, and nonexistence of nontrivial $q$-DDGs for $2 \le n < v$).
- `Papers/arxiv_2405_13230/DezaGeneral.lean`: Section 3 general theory of $q$-Deza graphs (`IsQDeza`), repaired common-neighbor multiplicity equation and counterexamples, repaired classical Deza bridge and counterexample, common-neighbor trichotomy, parameter classification, and spread extension construction.
- `Papers/arxiv_2405_13230/BitVecBridge.lean`: 5-bit and 6-bit vector/matrix bridges over $\mathbb{F}_2^5$ and $\mathbb{F}_2^6$.
- `Papers/arxiv_2405_13230/SplitCayleyHexagon.lean` & `SplitCayleyGeometry.lean`: explicit construction of the split Cayley hexagon $\mathcal{H}(2)$ in $\mathrm{PG}(5, 2)$ (`splitCayleyGraph`), proof that it is a non-SRG $(6, 2, 1, 0; 2)$ $q$-Deza graph, its generalized hexagon structure of order $(2, 2)$, and stabilizer $G_2(2)$ of order $12096$.
- `Papers/arxiv_2405_13230/SingerDeza.lean`, `SingerOrbitsProps.lean`, & `SingerOrbits.lean`: normalizer $N$ of a Singer subgroup $H \le \mathrm{PGL}(6, 2)$ (`natCard_singerNormalizer = 378`), classification of order-$63$ subgroups (`singerH`, `singerG0`, `singerK`, `singerG2`), the $11$ line orbits of $K$, the three projectively equivalent non-SRG $(6, 2, 1, 0; 2)$ $q$-Deza orbits (`singerDezaGraph1`–`3`), and the infinite $(6t, 2, 1, 0; 2)$ family.
- `Papers/arxiv_2405_13230/HyperplaneConfig.lean`, `BadHyperplaneExample.lean`, `BadHyperplaneConfig.lean`, & `BadHyperplaneEquiv.lean`: hyperplane line/point counting (`l1`), Example `badex` (`badexLines`, $15$ lines, $7$ special points, stabilizer $S_3$ of order $6$), double-counting orbit size $1536$ (`prop-badex`), neighborhood intersection trichotomy (`l2`), solid point-line equality (`l3`), and projective equivalence classification of non-planar hyperplane configurations (`l4`).
- `Papers/arxiv_2405_13230/Case1Polarity.lean` & `ClassificationHexagon.lean`: Case 1 proof showing that if every hyperplane has planar special points, the induced incidence structure is a generalized hexagon of order $(2, 2)$ projectively equivalent to `splitCayleyGraph`.
- `Papers/arxiv_2405_13230/Case2OrbitDataBase.lean`, `Case2OrbitDataStab.lean`, `Case2Matching.lean`, `Case2GoodLines.lean`, `Case2NonSingerWitness.lean`, `Case2SingerEquiv.lean`, & `ClassificationSinger.lean`: Case 2 orbit reduction, good-line upper bound ($\le 20$), analysis of all $20$-good-line triples (including the $2$-regular non-$q$-Deza witness `e23Lines` for `(23, 9, 14)` and the $6$ Singer-equivalent triples), and the full classification theorem `classification_six_two_one_zero`.

## Main Results & Paper Mapping

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration(s) in `Papers.arxiv_2405_13230` |
|---|---|---|
| Theorem (L150–152) | Neighborhood design of a DDG is a symmetric DDG (with polarity converse) | `isSymmetricDivisibleDesign_neighborhoodBlock_of_isDDG`, `isDDG_graphOfPolarity` |
| Lemma `\ref{lem:ddgcounting}` (L156–158) | $v = mn$ and $k^2 = k + \lambda_1(n-1) + \lambda_2 n(m-1)$ | `ddg_card_eq_mul`, `ddg_param_eq` |
| Lemma `\ref{lem:dezacounting}` (L164–170) | Common-neighbor multiplicity formula in classical Deza graphs | `deza_commonNeighborMultiplicity_hi_eq`, `deza_commonNeighborMultiplicity_lo_eq` |
| Definitions (L179–200, L211–220) | $q$-ary graph, neighborhood, $k$-regularity, strongly regular $q$-ary graph | `SubspaceGraph.IsSubspaceGraph`, `SubspaceGraph.closedNhd`, `SubspaceGraph.IsRegular`, `SubspaceGraph.IsSRG` |
| Lemma `\ref{lem:numberedges}` (L204–206) | Edge count $[2]_q \lvert \mathcal{E} \rvert = [v]_q [k]_q$ | `subspaceGraph_mul_ncard_edges_eq`, `subspaceGraph_ncard_edges_eq_div` |
| Result `\ref{th:srgclass}` (L232–238) | Classification of strongly regular $q$-ary graphs | `subspaceGraph_isSRG_classification` |
| Definition & Remark (L246–254) | Vector space partition / $n$-spread and Segre's divisibility criterion $n \mid v$ | `Projectivization.IsSpread`, `isSpread_dvd_finrank`, `exists_isSpread_iff_dvd_finrank` |
| Definition `\ref{qddg}` & Remark (L256–277) | $q$-DDG definition and reduction to $q$-SRG when $n = v$ or $\lambda_1 = \lambda_2$ | `IsQDDGWith`, `IsQDDG`, `IsQDDGWith.isSRG`, `IsQDDG.isSRG` |
| Theorem `\ref{th:q-DDG->DDG}` (L281–283) | Underlying simple graph of a $q$-DDG is a classical DDG | `IsQDDGWith.isDDGWith_simpleGraph`, `IsQDDG.isDDG_simpleGraph` |
| Example (L288–295) | Trivial $q$-DDGs: complete graph, spread union of cliques, empty graph | `isQDDG_completeGraph`, `isQDDG_spreadCompleteUnion`, `isQDDG_emptyGraph` |
| Theorem `\ref{th:ddgstandardequation}` (L299–308) | Standard parameter identity for $q$-DDGs | `IsQDDGWith.param_eq_sub`, `IsQDDG.param_eq_sub`, `IsQDDGWith.param_eq` |
| Lemma `\ref{lem:lambda=mu}` (L322–324) | Every $q$-DDG with $n = v$ is trivial (empty or complete) | `IsQDDGWith.eq_empty_or_complete_of_finrank`, `IsQDDG.eq_empty_or_complete_of_finrank` |
| Lemma `\ref{lem:ddgnumbers1}` (L331–338) | Same-spread adjacency trichotomy ($\lambda_1 = 1, q = 2$ exception) | `IsQDDGWith.same_spread_trichotomy`, `IsQDDG.same_spread_trichotomy` |
| Lemma `\ref{lem:ddgnumbers2}` (L354–361) | Different-spread adjacency trichotomy ($\lambda_2 = 1, q = 2$ exception) | `IsQDDGWith.diff_spread_trichotomy`, `IsQDDG.diff_spread_trichotomy` |
| Theorem (L363–365) | Classification of $q$-DDGs with $2 \le n < v$ (all are trivial) | `IsQDDGWith.classification`, `IsQDDG.classification` |
| Definition `\ref{qDeza}` (L425–427) | $q$-ary Deza graph with parameters $(v, k, b, a; q)$ | `IsQDeza`, `IsSRG.isQDeza` |
| Theorem `\ref{th:dezastandardequation}` & Notation (L441–469) | Common-neighbor multiplicity formula (repaired) & literal counterexamples | `IsQDeza.qDezaCommonNeighborCount_hi_eq`, `IsQDeza.qDezaCommonNeighborCount_lo_eq`, `counterexample_dezastandardequation_closedNhd`, `counterexample_dezastandardequation_self` |
| Theorem `\ref{th:q-Deza->Deza}` (L473–475) | Induced classical Deza graph (repaired) & literal counterexample | `IsQDeza.isDezaGraph_simpleGraph`, `counterexample_qDeza_to_deza` |
| Definition (L479–481) | Generalized hexagon of order $(s, t)$ | `Configuration.IsMetricGeneralizedHexagonOfOrder` |
| Example `\ref{ex:DezasplitCayleyhexagon}` (L483–490) | Split Cayley hexagon $\mathcal{H}(2)$ as $(6, 2, 1, 0; 2)$ $q$-Deza graph with stabilizer $G_2(2)$ | `splitCayleyGraph`, `isQDeza_splitCayleyGraph`, `not_isSRG_splitCayleyGraph`, `isMetricGeneralizedHexagonOfOrder_splitCayleyGraph`, `natCard_stabilizerPGL_splitCayleyGraph` |
| Example `\ref{ex:singer}` (L492–524) | Singer normalizer $N$ ($|N|=378$), subgroup $K$ ($|K|=63$), and three equivalent $(6, 2, 1, 0; 2)$ $q$-Deza orbits | `natCard_singerNormalizer`, `le_singerNormalizer_order63_iff`, `singerK_point_transitive`, `not_singerG0_point_transitive`, `isQDeza_singerDezaGraph1`, `not_isSRG_singerDezaGraph1`, `projEquiv_singerDezaGraph1_2`, `projEquiv_singerDezaGraph1_3`, `stabilizerPGL_singerDezaGraph1`, `not_projEquiv_singerDezaGraph1_splitCayleyGraph` |
| Lemma `\ref{lem:dezanumbers}` (L526–533) | Common-neighbor adjacency trichotomy for $q$-Deza graphs | `isRegular_commonNeighbors_trichotomy`, `IsQDeza.param_trichotomy` |
| Theorem `\ref{th:dezaclassification}` (L547–555) | Full parameter classification of $q$-Deza graphs | `IsQDeza.classification` |
| Proposition `\ref{prop:extendthroughspread}` (L592–594) | Spread extension from $(v, k, 1, 0; q)$ to $(vt, k, 1, 0; q)$ ($t \ge 2$) | `exists_isQDeza_mul_of_isQDeza` |
| Corollary (L599–601) | Existence of $(6t, 2, 1, 0; 2)$ $q$-Deza graphs for all $t \ge 1$ | `exists_isQDeza_six_mul_two_one_zero` |
| Equation `\eqref{p}` (L608–610) | Symmetry $P \in \pi_Q \iff Q \in \pi_P$ | `le_nhdSubspace_symm_iff` |
| Lemma `\ref{l1}` (L613–615) | Hyperplane section $\mathcal{E}_H$ has $15$ lines and $7$ points of degree $3$ | `ncard_hyperplaneLines`, `ncard_hyperplaneLines_through_eq_one_or_three`, `ncard_hyperplaneSpecialPts` |
| Example `\ref{badex}` (L622–632) | $15$-line configuration $\mathcal{R}$ in $\mathrm{PG}(4, 2)$ with $7$ degree-$3$ points and stabilizer $S_3$ | `badexLines`, `ncard_badexLines`, `ncard_badexQ`, `badexLines_thirteen_two_partition`, `natCard_stabilizerPGL_badexLines` |
| Remark `\ref{prop-badex}` (L634–641) | Three unique-line solids of $\mathcal{R}$ and orbit count $1536$ | `badexSolid_characterization`, `natCard_projEquiv_orbit_badexLines`, `badex_double_counting_eq`, `natCard_badex_flag_orbit`, `natCard_badex_solid_orbit` |
| Lemma `\ref{l2}` (L643–656) | When $\mathcal{S}_H \not\subset \pi_P$ for all $P \in \mathcal{S}_H$, $|\mathcal{S}_H \cap \pi_T| \in \{3, 4\}$ and both occur | `hyperplaneSpecialPts_inter_ncard_mem` |
| Lemma `\ref{l3}` (L660–662) | Every solid $\Sigma \le H$ contains as many points of $\mathcal{S}_H$ as lines of $\mathcal{E}_H$ | `ncard_hyperplaneSpecialPts_le_solid_eq` |
| Lemma `\ref{l4}` (L667–669) | Non-planar $\mathcal{S}_H$ forces $\mathcal{E}_H$ to be projectively equivalent to `badexLines` | `projEquiv_comapLines_badexLines` |
| Proposition (L675–684) | Classification of $(6, 2, 1, 0; 2)$ $q$-Deza graphs ($\mathcal{H}(2)$ or Singer $K$-orbit) | `projEquiv_splitCayleyGraph_of_case1`, `projEquiv_singerDezaGraph1_of_case2`, `classification_six_two_one_zero` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2405.13230v1`), the following minor typographical and boundary clarifications were identified and resolved with sharp repaired statements and explicit formal counterexamples/witnesses (all compiled theorems, lemmas, propositions, and corollaries in the paper hold under these repairs):

1. **Open common neighborhoods and distinctness in Theorem `\ref{th:dezastandardequation}` (`main.tex:441–447`, `arXiv:2405.13230v1`):**
   - The literal statement of Theorem `\ref{th:dezastandardequation}` writes $|\{Y \in V \mid |N_{\mathcal{E}}(X) \cap N_{\mathcal{E}}(Y)| = \lambda_1\}|$ on the left-hand side, omitting both the exclusion $\setminus \{X, Y\}$ from the common neighborhood (cf. Definition `\ref{qDeza}` at `main.tex:426`) and the condition $Y \neq X$.
   - Under the literal closed-neighborhood expression, `counterexample_dezastandardequation_closedNhd` (in `DezaGeneral.lean`) and `counterexample_dezastandardequation_splitCayley` (in `SplitCayleyHexagon.lean`) provide explicit counterexamples (e.g., on the split Cayley hexagon $\mathcal{H}(2)$ with parameters $(6, 2, 1, 0; 2)$, the closed-neighborhood count is $24$ while the right-hand side evaluates to $30$). Even after restoring $\setminus \{X, Y\}$, retaining $Y = X$ adds $1$ when $[k+1]_q - 1 = \lambda_1$ (`counterexample_dezastandardequation_self` on the complete $2$-ary graph on $\mathbb{F}_2^2$).
   - Restricting to $Y \neq X$ and open common neighborhoods $|(N_{\mathcal{E}}(X) \cap N_{\mathcal{E}}(Y)) \setminus \{X, Y\}|$ (matching the double-counting proof in `main.tex:449–456`) yields the exact identity proved in `IsQDeza.qDezaCommonNeighborCount_eq_mul`, `IsQDeza.qDezaCommonNeighborCount_hi_eq`, `IsQDeza.qDezaCommonNeighborCount_lo_eq`, and `IsQDeza.qDezaCommonNeighborCount_eq_of_vert`.

2. **Parameter notation and bounds in Theorem `\ref{th:q-Deza->Deza}` (`main.tex:473–475`, `arXiv:2405.13230v1`):**
   - The statement in `main.tex:474` writes $([v]_q, [k+1]-1, b, a)$ with a typographical omission of the subscript $q$ in $[k+1]_q - 1$, and omits the classical Deza parameter constraints $a < b \le [k+1]_q - 1$ (from `main.tex:160`). For $k = 0, b = 1, a = 0$ on the empty $2$-ary graph over $\mathbb{F}_2^3$, `counterexample_qDeza_to_deza` proves that `IsQDeza` holds with $(0, 1, 0)$ while no simple graph can be a classical Deza graph with parameters $([3]_2, [1]_2 - 1, 1, 0)$.
   - Adding $a < b$ and $b \le [k+1]_q - 1$ yields the sharp classical Deza bridge `IsQDeza.isDezaGraph_simpleGraph`.

3. **Typographical digit transposition in Remark `\ref{prop-badex}` (`main.tex:636–640`, `arXiv:2405.13230v1`):**
   - Line 636 gives $|\mathcal{R}^{\mathrm{PGL}(5, 2)}| = |\mathrm{PGL}(5, 2)|/6 = 1666560$ (`natCard_projEquiv_orbit_badexLines`), whereas the displayed double-counting equation at line 638 transposes the digits to $1666650 \times 3 = z \times 31 \times 35 \times 3$ before concluding $z = 1536$ at line 640. The exact identity $1666560 \times 3 = 1536 \times 31 \times 35 \times 3$ (`badex_double_counting_eq`) and the flag-orbit cardinality $1536$ (`natCard_badex_flag_orbit`) are formally verified.

4. **Implicit $q$-Deza condition in the Case 2 Magma remark (`main.tex:683`, `arXiv:2405.13230v1`):**
   - In the proof of the classification proposition (`main.tex:675–684`), line 683 states that the $(H, H', H'')$ couples have at most $20$ good lines and that in case of equality the $20$ good lines together with $\mathcal{E}_H \cup \mathcal{E}_{H'} \cup \mathcal{E}_{H''}$ yield a line set projectively equivalent to Example `\ref{ex:singer}`.
   - Formal verification of all $1120$ coplanar couples confirms that $20$ is indeed the exact maximum (`Case2GoodLines.lean`) and is attained by $8$ triples (`check_matching_partition` in `Case2Matching.lean`): $6$ triples produce line sets projectively equivalent to `singerDezaGraph1` (`Case2SingerEquiv.lean`), whereas the triple `(23, 9, 14)` yields an explicit $63$-line, $2$-regular subspace graph `e23Lines` (`witness_nonSinger_twenty_goodLines` in `Case2NonSingerWitness.lean`) containing the three hyperplane configurations and $20$ good lines that is neither a $(6, 2, 1, 0; 2)$ $q$-Deza graph (`¬ IsQDeza e23Lines 2 1 0`) nor projectively equivalent to `singerDezaGraph1` (and similarly for `(25, 7, 10)`). Imposing the standing $q$-Deza hypothesis (`IsQDeza E 2 1 0`) eliminates both non-Singer triples (`nonSinger_23_impossible`, `nonSinger_25_impossible`), so the classification proposition (`classification_six_two_one_zero`) holds unconditionally.
