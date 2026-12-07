# Improved approximation ratio for covering pliable set families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeev Nutov, *"Improved approximation ratio for covering pliable set families"* (`arXiv:2404.00683v1`). All definitions, lemmas, Theorem 1, and the self-contained Table 1 applications (Near Min-Cuts Cover and Capacitated $k$-Edge Connected Spanning Subgraph) are formally verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Improved approximation ratio for covering pliable set families*
- **Author(s)**: Zeev Nutov
- **Copyright**: Zeev Nutov
- **Source**: https://arxiv.org/abs/2404.00683v1 (`arXiv:2404.00683v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper refines the primal-dual analysis of Bansal, Cheriyan, Grout, and Ibrahimpur (ICALP 2023) for the two-phase Williamson–Goemans–Mihail–Vazirani (WGMV) primal-dual algorithm with reverse delete on $\gamma$-pliable set families, improving the approximation ratio from $16$ to $10$.

All Lean declarations reside in `namespace Papers.arxiv_2404_00683` and are re-exported from [Papers/arxiv_2404_00683.lean](Papers/arxiv_2404_00683/). The formalization builds directly on upstream library carriers:

- **Multigraph edge cuts**: `Cslib.Multigraph.edgeCut`, `Cslib.Multigraph.mem_edgeCut`, `Cslib.Multigraph.edgeCut_compl` (`CslibFrontier.Foundations.Combinatorics.Multigraph`).
- **Crossing and laminar families**: `Finset.NestedOrDisjoint`, `Finset.Crosses`, `Finset.crosses_iff`, `Finset.nestedOrDisjoint_def` (`TauCeti.Data.Finset.Laminar`).
- **Rooted trees**: `SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.treeParent`, `SimpleGraph.IsTree.childrenFinset`, `SimpleGraph.IsTree.uniquePath`, `SimpleGraph.IsTree.mem_sector_ne_iff_existsUnique_child` (`PaperLib.Combinatorics.SimpleGraph.RootedTree`).

## Modules

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2404_00683.lean` | Root re-export module for the formalization. |
| `Papers/arxiv_2404_00683/Defs.lean` | Cuts, covers, residual families, cores, uncrossable / semi-uncrossable / pliable / $\gamma$-pliable set families, Section 1 hierarchy, Lemma 1, and Lemma 2. |
| `Papers/arxiv_2404_00683/LaminarWitness.lean` | Overlap uncrossing and Lemma 4 (existence of a laminar witness family for any inclusion-minimal cover of a pliable family). |
| `Papers/arxiv_2404_00683/HollowChain.lean` | Laminar-tree children, core ownership, hollow sets, Definition 2 (`HollowChain`), Lemmas 7, 8, 9, and 6, and the hollow-chain contribution bound $\le 5$. |
| `Papers/arxiv_2404_00683/CoreDegreeBound.lean` | Lemma 5 on finite rooted trees and Lemma 3 (general bound $\sum_{C \in \mathcal{C}} d_I(C) \le 5(2|\mathcal{C}| - 1)$ and symmetric bound $\le 10(|\mathcal{C}| - 1)$). |
| `Papers/arxiv_2404_00683/PrimalDual.lean` | Primal/dual LPs **(P)** and **(D)**, Weak Duality, explicit two-phase WGMV algorithm with reverse delete, suffix-minimality, and Theorem 1 (`10`-approximation). |
| `Papers/arxiv_2404_00683/Applications.lean` | Table 1 applications (`10`-approximation for Near Min-Cuts Cover, $10 \cdot \lceil k / u_{\min} \rceil$-approximation for `Cap-k-ECSS`, embedding of Near Min-Cuts Cover into `Cap-k-ECSS`) and concrete non-degenerate joint non-vacuity witnesses. |

## Correspondence with the Source Paper

All line numbers refer to `main.tex` (`arXiv:2404.00683v1`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2404_00683` |
| :--- | :--- |
| Definition 1: pliable, Property $(\gamma)$, $\gamma$-pliable (`main.tex:154-163`) | `IsPliable`, `HasPropertyGamma`, `IsGammaPliable` (`Defs.lean`) |
| Section 1 hierarchy: uncrossable $\Rightarrow$ semi-uncrossable $\Rightarrow$ $\gamma$-pliable $\Rightarrow$ pliable (`main.tex:233-236`) | `IsUncrossable.isSemiUncrossable`, `IsSemiUncrossable.isGammaPliable`, `IsGammaPliable.isPliable` (`Defs.lean`) |
| Theorem 1: $10$-approximation for Set Family Edge Cover on $\gamma$-pliable families (`main.tex:246-249`) | `wgmv_approx_ratio_ten` (`PrimalDual.lean`) |
| Table 1, Row 1: $10$-approximation for Near Min-Cuts Cover (`main.tex:173-184, 261`) | `isSymmetric_weightedNearMinCutsFamily`, `isGammaPliable_weightedNearMinCutsFamily`, `weightedNearMinCutsCover_ten_approx`, `nearMinCutsCover_ten_approx` (`Applications.lean`) |
| Table 1, Row 2: $10 \cdot \lceil k / u_{\min} \rceil$-approximation for `Cap-k-ECSS` (`main.tex:188-202, 263`) | `capKECSS_approx`, `nearMinCutsCover_as_capKECSS` (`Applications.lean`) |
| Lemma 1: closure of pliable and $\gamma$-pliable families under residual families (`main.tex:281-283`) | `IsPliable.residual`, `HasPropertyGamma.residual`, `IsGammaPliable.residual` (`Defs.lean`) |
| Lemma 2: core dichotomy and pairwise disjointness of cores (`main.tex:287-291`) | `IsPliable.core_subset_or_disjoint_or_diff_union`, `IsPliable.pairwiseDisjoint_cores` (`Defs.lean`) |
| Weak LP Duality for **(P)** and **(D)** (`main.tex:301-314, 329-330`) | `weak_duality`, `dualObj_le_edgeCost_of_isCover` (`PrimalDual.lean`) |
| Lemma 3 / Eq. (1): core degree sum bound (`main.tex:360-368`) | `sum_cutDeg_cores_le`, `sum_cutDeg_cores_le_of_isSymmetric` (`CoreDegreeBound.lean`) |
| Lemma 4: existence of a laminar witness family (`main.tex:381-384`) | `IsPliable.exists_laminar_witnessFamily` (`LaminarWitness.lean`) |
| Definition 2: core ownership, hollow sets, hollow chains (`main.tex:436-443`) | `OwnsCore`, `IsHollow`, `HollowChain`, `HollowChain.HasWitnessEdges` (`HollowChain.lean`) |
| Lemma 5: edge bound on rooted trees with hollow-degree $\ge 2$ (`main.tex:452-456`) | `tree_card_edgeFinset_le_of_partition`, `tree_card_edgeFinset_le_of_two_children_root`, `tree_card_edgeFinset_le_of_root_mem_left` (`CoreDegreeBound.lean`) |
| Lemma 6: structural bound $\ell \le 3$ and cases (a)–(c) on hollow chains (`main.tex:499-510`) | `HollowChain.main_structure`, `HollowChain.sum_coreCoverCount_le_five` (`HollowChain.lean`) |
| Lemma 7: `S \ A` contains no member of `F` when `A` is the unique child of hollow `S` (`main.tex:566-568`) | `not_mem_of_subset_sdiff_uniqueChild_of_isHollow` (`HollowChain.lean`) |
| Lemma 8: crossing property of cores meeting `S_i \ S_0` (`main.tex:576-579`) | `HollowChain.crosses_of_nonempty_inter_sdiff` (`HollowChain.lean`) |
| Lemma 9: length bounds from $a_i \in U$ and $b_{i-1} \in U$ (`main.tex:605-615`) | `HollowChain.length_eq_of_mem_coreUnion_left`, `HollowChain.length_le_add_one_of_mem_coreUnion_right` (`HollowChain.lean`) |

## Formalization Notes

Three minor boundary/index clarifications were made explicit in the standalone Lean statements of intermediate lemmas; none of them affects the proof or scope of Theorem 1:

- **Lemma 3 (`sum_cutDeg_cores_le`, `sum_cutDeg_cores_le_of_isSymmetric`)**: Assumes `F.Nonempty` (which ensures $1 \le |\mathcal{C}|$, and $2 \le |\mathcal{C}|$ when $\mathcal{F}$ is symmetric). In the standalone statement, the bounds $\sum_{C \in \mathcal{C}} d_I(C) \le 5(2|\mathcal{C}| - 1)$ and $\le 10(|\mathcal{C}| - 1)$ would fail for $\mathcal{F} = \emptyset$ (evaluating to $0 \le -5$ and $0 \le -10$ over $\mathbb{Z}$ or $\mathbb{R}$). Every active Phase 1 iteration of the WGMV algorithm has a nonempty residual family $\mathcal{F}^I$.
- **Lemma 5 (`tree_card_edgeFinset_le_of_partition`)**: Assumes `R.Nonempty`, excluding the degenerate $1$-vertex tree $V_T = \{r\}$ with $R = \emptyset$ and $W = \{r\}$ (where $|E_T| = 0 > -1 = 2|R| - 1$). The paper's proof already excludes this case implicitly via the remark "(note that $r$ is not a leaf)".
- **Lemma 9(ii) (`HollowChain.length_le_add_one_of_mem_coreUnion_right`)**: Assumes $1 \le i$ (with $i - 1 \le \ell$) rather than $i \ge 0$ as printed in the paper, correcting the minor index typo where $b_{i-1} = b_{-1}$ would be undefined at $i = 0$.

## Scope & Implementation Notes

- **Finite multigraph model**: An input graph $G = (V, E)$ is represented by finite vertex and edge types `V, E` (`[Fintype V]`, `[Fintype E]`) together with an incidence map `ends : E → Sym2 V`, supporting parallel edges and matching `Cslib.Multigraph.edgeCut`.
- **Table 1, Row 3 (`(k, 3)-FGC`)**: The third row of Table 1 (`main.tex:228-229, 265`) records the corollary $6 + 10 = 16$ for even-$k$ $(k,3)$-Flexible Graph Connectivity obtained by plugging Theorem 1 into the $6 + \alpha$ reduction of Bansal (`arXiv:2308.15714`), an external preprint not proved in this paper. The formalization proves Theorem 1 and the two self-contained applications (Near Min-Cuts Cover and `Cap-k-ECSS`) unconditionally without introducing any external assumptions.
- **Concrete non-vacuity witnesses**: `Applications.lean` includes explicit non-degenerate witnesses on finite graphs and trees (`witness_main_and_coreDegreeBound`, `witness_hollowChain_main_structure`, `witness_capKECSS_approx`, and `witness_tree_no_chain`) jointly inhabiting the hypotheses of the main theorems.
