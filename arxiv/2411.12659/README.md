# Induced Even Cycles in Locally Sparse Graphs (`arXiv:2411.12659v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Induced even cycles in locally sparse graphs"* by Laihao Ding, Jun Gao,
Hong Liu, Bingyu Luan, and Shumin Sun (`arXiv:2411.12659v1`).

## Formalization Notes

**Paper**: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun, *"Induced even cycles in locally sparse graphs"*, `arXiv:2411.12659v1` (2024), https://arxiv.org/abs/2411.12659.

## Source & Attribution

* **Title**: *Induced even cycles in locally sparse graphs*
* **Authors / Creators**: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun
* **Copyright**: Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun (retained under Creative Commons Attribution 4.0 International)
* **Source**: https://arxiv.org/abs/2411.12659 (`arXiv:2411.12659v1`, posted 2024-11-19)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (Disclaimer of Warranties and Limitation of Liability).
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2411_12659.lean` and `Papers/arxiv_2411_12659/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source preprint `arXiv:2411.12659v1`.
* **Non-Endorsement Notice**: Adaptation of the preprint in Lean 4 does not imply endorsement of this formalization or its authors by Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, Shumin Sun, or their affiliated institutions.

## Mathematical Scope

This formalization covers all sections (Sections 1–6) of `arXiv:2411.12659v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external axiomatized
pillars, or conditional assumptions:

1. **Resolution of the Fox–Nenadov–Pham Conjecture (Theorem 1.2 & Conjecture 1.1)**: for every
   $c > 0$ and integer $\ell \ge 2$, there exists $C > 1$ such that every nonempty finite
   $(c, t)$-locally sparse graph $G$ ($t > 0$) on $n$ vertices with at least
   $C t^{1 - 1/\ell} n^{1 + 1/\ell}$ edges contains an induced copy of $C_{2\ell}$
   (`Papers.arxiv_2411_12659.exists_hasInducedCycle_two_mul_of_isLocallySparse`,
   `Papers.arxiv_2411_12659.exists_isIndContained_cycleGraph_two_mul_of_isLocallySparse`), and
   hence $\mathrm{ex}(\Gamma, \mathcal{P}_{C_{2\ell}}) \le C t^{1 - 1/\ell} n^{1 + 1/\ell}$ for
   every finite $(c, t)$-locally sparse host graph $\Gamma$ ($t \ge 0$)
   (`Papers.arxiv_2411_12659.exists_inducedRelativeExtremalNumber_cycleGraph_two_mul_le`).
2. **Cited Extremal Graph Theory Prerequisites (Section 2, Section 3.1, & Theorem 5.3)**: the
   Fox–Nenadov–Pham bounded-degree bipartite host-induced copy theorem (Corollary 2.1), the
   Hunter–Milojević–Sudakov–Tomon almost-regularization lemma (Lemma 2.2), the Fox–Nenadov–Pham
   independent tuple lemma (Lemma 2.3), and the Fox–Nenadov–Pham host-induced tree theorem
   (Theorem 5.3) are proved under standard Lean axioms across the paper-independent leaf modules of
   `PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.*`, and the bipartite
   local-sparseness bootstrapping lemma (Lemma 3.1) is formalized in
   `Papers.arxiv_2411_12659.SparsenessBootstrap`.
3. **Admissible Path Hierarchy and Key Lemma (Sections 3–5)**: unordered and ordered induced
   $s$-paths (`InducedPaths`), the induced $\ell$-path count lower bound (Lemma 3.2, `PathCounting`),
   the recursive hierarchy of admissible, good, and bad induced paths (Definition 3.3,
   `AdmissiblePaths`), the $s = 2$ dependent-random-choice argument (Section 4, `ShortPathSelection`
   and `ShortPaths`), and the $3 \le s \le \ell$ path-pruning, auxiliary-graph $(H, \Gamma)$, and
   bridge-gluing argument (Section 5, `PathPruning`, `AuxiliaryGraphs`, `AuxiliarySparseness`,
   `PathGluing`, `BridgePaths`) establishing Lemma 3.4 across all $2 \le s \le \ell$ (`MainTheorem`).
4. **Tightness, Non-Vacuity, and Open Supersaturation Problem (Sections 1 & 6)**: clique-cluster
   tightness witnesses showing sharpness of the exponent $1 - 1/\ell$ of $t$ and the formal
   statement of Problem 6.1 (`Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem` in
   `Supersaturation`), together with dense locally sparse graphs witnessing joint satisfiability of
   the hypotheses of Theorem 1.2 across all $0 < c < 1$, $C > 1$, and $\ell \ge 2$ (`NonVacuity`).

## Section-to-Module Mapping

| Paper section & labels | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1 & Section 3.2 | `Papers/arxiv_2411_12659/MainTheorem.lean` | `Papers.arxiv_2411_12659.exists_hasInducedCycle_two_mul_of_isLocallySparse`, `Papers.arxiv_2411_12659.exists_isIndContained_cycleGraph_two_mul_of_isLocallySparse`, `Papers.arxiv_2411_12659.exists_inducedRelativeExtremalNumber_cycleGraph_two_mul_le`, `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_of_badAdmissible_le` |
| Section 2 & Section 5 | `PaperLib/Combinatorics/ExtremalGraphTheory/LocallySparse/` (`Basic`, `IndependentTuples`, `MaxMinRegular`, `CommonNeighborhood`, `BoundedBipartite`, `TreeViability`, `InducedTree`) | `SimpleGraph.IsLocallySparse`, `SimpleGraph.completeBipartiteGraph_free_iff_isLocallySparse`, `SimpleGraph.card_independent_tuples_ge_of_isLocallySparse`, `SimpleGraph.IsMaxMinRegular`, `SimpleGraph.exists_nonempty_isMaxMinRegular_induce_of_edge_ge`, `SimpleGraph.exists_hasHostInducedCopy_of_isBipartiteWith_degree_le`, `SimpleGraph.exists_hasHostInducedCopy_of_isTree`, `SimpleGraph.exists_hasHostInducedCopy_pathGraph` |
| Section 3.1 | `Papers/arxiv_2411_12659/SparsenessBootstrap.lean` | `Papers.arxiv_2411_12659.exists_isLocallySparse_one_sub_of_isBipartite_not_isIndContained` |
| Section 3.1 | `Papers/arxiv_2411_12659/InducedPaths.lean`, `PathCounting.lean`, `AdmissiblePaths.lean` | `Papers.arxiv_2411_12659.IsInducedPathSet`, `Papers.arxiv_2411_12659.inducedPathFinsets`, `Papers.arxiv_2411_12659.exists_card_inducedPathFinsets_ge`, `Papers.arxiv_2411_12659.admissibleInducedPathFinsets`, `Papers.arxiv_2411_12659.goodInducedPathFinsets`, `Papers.arxiv_2411_12659.badInducedPathFinsets`, `Papers.arxiv_2411_12659.badAdmissibleInducedPathFinsets`, `Papers.arxiv_2411_12659.card_goodInducedPathFinsets_le`, `Papers.arxiv_2411_12659.card_badInducedPathFinsets_le_add` |
| Section 3.1 | `Papers/arxiv_2411_12659/MainTheorem.lean`, `Papers/arxiv_2411_12659/ShortPaths.lean` | `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible`, `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_two`, `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_ge_three` |
| Section 4 (`s = 2` proof of ) | `Papers/arxiv_2411_12659/ShortPathSelection.lean`, `ShortPaths.lean` | `Papers.arxiv_2411_12659.exists_disjoint_layers_of_badAdmissible_two`, `Papers.arxiv_2411_12659.exists_vertex_few_light_pairs`, `Papers.arxiv_2411_12659.card_bad_heavy_pair_le`, `Papers.arxiv_2411_12659.exists_hasInducedCycle_of_badAdmissible_two` |
| Section 5 | `Papers/arxiv_2411_12659/PathPruning.lean` | `Papers.arxiv_2411_12659.AreInternallyDisjointPaths`, `Papers.arxiv_2411_12659.exists_pruned_badAdmissible_family`, `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_gt`, `Papers.arxiv_2411_12659.card_maximal_internallyDisjoint_ge`, `Papers.arxiv_2411_12659.exists_internallyDisjoint_subfamily_card_eq` |
| Sections 5.1–5.2 | `Papers/arxiv_2411_12659/AuxiliaryGraphs.lean`, `AuxiliarySparseness.lean` | `Papers.arxiv_2411_12659.auxGraphH`, `Papers.arxiv_2411_12659.card_edgeFinset_auxGraphH_ge`, `Papers.arxiv_2411_12659.auxGraphGamma`, `Papers.arxiv_2411_12659.card_auxType23_pairs_le`, `Papers.arxiv_2411_12659.isLocallySparse_auxGraphGamma`, `Papers.arxiv_2411_12659.card_type2_edges_le` |
| Section 5.3 | `Papers/arxiv_2411_12659/PathGluing.lean`, `Papers/arxiv_2411_12659/BridgePaths.lean` | `Papers.arxiv_2411_12659.exists_hostInduced_even_subpath_inr`, `Papers.arxiv_2411_12659.gluedCycleEmbedding`, `Papers.arxiv_2411_12659.hasInducedCycle_of_glued_paths`, `Papers.arxiv_2411_12659.auxGraphHPrime`, `Papers.arxiv_2411_12659.inducedPath_of_auxGraphHPrime_path`, `Papers.arxiv_2411_12659.exists_glued_inducedCycle_of_auxGraphHPrime_path`, `Papers.arxiv_2411_12659.hasInducedCycle_of_pruned_badAdmissible_family` |
| Section 1 tightness/non-vacuity & Section 6 | `Papers/arxiv_2411_12659/Supersaturation.lean`, `NonVacuity.lean` | `Papers.arxiv_2411_12659.inducedCycleFinsets`, `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt`, `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem`, `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_general`, `Papers.arxiv_2411_12659.exists_nonvacuous_isLocallySparse_and_edge_ge` |
| Paper umbrella | `Papers/arxiv_2411_12659.lean` | Re-exports all paper modules and cited `LocallySparse` prerequisites |
