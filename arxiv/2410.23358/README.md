# Counting the Fission Trees and Nonabelian Hodge Graphs (Untwisted Case) (`arXiv:2410.23358`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Boalch's paper *Counting the fission trees and nonabelian Hodge graphs (untwisted case)* (`arXiv:2410.23358v3`, *J. Geom. Phys.* 214 (2025) 105512), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms.

## Formalization Notes

Formalization of Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs (untwisted case)* (`arXiv:2410.23358v3`, *J. Geom. Phys.* 214 (2025) 105512), checked against `counting.tex`.

### 1. Acyclicity in the Parenthetical Definition of Star-Shaped Graphs (Lemma 9, `counting.tex:1245`)

- **Location**: Section 4, parenthetical definition preceding Lemma 9 (`counting.tex:1244`–`1249`).
- **Statement in source**: Line `counting.tex:1245` writes: *"(Here a star-shaped graph is a finite connected simple graph with at most one vertex of degree $>2$.)"* The immediately following Lemma 9 (`counting.tex:1247`–`1249`) states that there are $N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor$ star-shaped graphs with $n$ nodes.
- **Concrete 3-node counterexample without acyclicity**: Every cycle graph $C_n$ ($n \ge 3$) is finite, connected, simple, and $2$-regular (zero vertices of degree $> 2$). In particular, at $n = 3$, both the path Dynkin graph $A_3$ (`pathFissionGraph 3`) and the $3$-cycle supernova graph $\widehat{A}_2$ (`triangleSupernovaGraph`, realized by the complete core $K_3$ with zero attached legs) are $3$-node simply-laced supernova graphs with connected support and all vertex degrees $\le 2$, yet they are non-isomorphic (`IsTree` vs `¬ IsTree`), giving $2 \ne 1 = p(2) - \lfloor 2/2 \rfloor = N_2(3)$. Indeed, Table 4 (`counting.tex:1344`) lists `#starshaped = 1` and `#other = 1` at $n = 3$, counting $\widehat{A}_2$ (Figure 10, `counting.tex:1365–1366`) among the non-star-shaped supernova graphs, and §2.3 (`counting.tex:987`) describes star-shaped graphs as trees with a central node and peripheral legs.
- **Formalization resolution**: The two non-isomorphic $3$-node witnesses (`triangleSupernovaGraph` and `pathFissionGraph 3`) and $N_2(3) = 1$ are formalized in `three_node_connected_deg_le_two_counterexample` (`Papers/arxiv_2410_23358/SimplyLacedSupernovaEnum.lean`). Star-shapedness is formalized as `IsStarShapedTree` (a tree with at most one vertex of degree $> 2$), under which both the supernova star count (`lemma9_N2_star_shaped_count`) and the general star-shaped tree count (`card_starShapedTree_fissionGraphClass`) equal $p(n - 1) - \lfloor (n - 1)/2 \rfloor$.

### 2. Typographical Partition Index in the Proof of Lemma 9 (`counting.tex:1255`)

- **Location**: Section 4, proof of Lemma 9 (`counting.tex:1254`–`1256`).
- **Statement in source**: While Lemma 9 (`counting.tex:1248`) states $N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor$, the intermediate display in the proof (`counting.tex:1255`) writes $p(n) - 1 - \lfloor (n - 1)/2 \rfloor$ instead of $p(n - 1) - 1 - \lfloor (n - 1)/2 \rfloor$ for the number of partitions of $n - 1$ with at least $3$ parts, before adding $1$ (for $A_n$) to obtain $N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor$.
- **Concrete witness ($n = 4$)**: For $n = 4$, there is $1$ partition of $n - 1 = 3$ into at least $3$ parts ($1 + 1 + 1 = 3$, corresponding to $D_4$), matching $p(3) - 1 - \lfloor 3/2 \rfloor = 3 - 1 - 1 = 1$, whereas $p(4) - 1 - \lfloor 3/2 \rfloor = 5 - 1 - 1 = 3 \ne 1$.
- **Formalization resolution**: Proved with the repaired intermediate expression $p(n - 1) - 1 - \lfloor (n - 1)/2 \rfloor$ in `card_starSupernovaData` (`Papers/arxiv_2410_23358/SimplyLacedStarSupernova.lean`), yielding $N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor$.

## Source & Attribution

- **Title**: *Counting the fission trees and nonabelian Hodge graphs (untwisted case)*
- **Author(s)**: Philip Boalch
- **Copyright**: Copyright © 2025 Philip Boalch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23358 (`arXiv:2410.23358v3`); DOI: https://doi.org/10.1016/j.geomphys.2025.105512; *J. Geom. Phys.* 214 (2025) 105512
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

All declarations live inside `namespace Papers.arxiv_2410_23358` and are re-exported by `Papers/arxiv_2410_23358.lean`. Every compiled definition, construction, lemma, proposition, theorem, corollary, and numerical table in `counting.tex` is formalized under standard Lean axioms:

- **Fission trees & iterated Euler transforms (§1.1, §2, App. A–B)**:
  - `Papers/arxiv-2410.23358/EulerTransform.lean`: Multiset cardinality $\mathrm{MS}(k, n) = \binom{n + k - 1}{n}$ (Lemma 19), graded Euler transform $\mathcal{E}(S)$ (Lemma 20), infinite product generating series in `PowerSeries ℤ` (Proposition 21), and iterated Euler transforms $\mathcal{E}^k$.
  - `Papers/arxiv-2410.23358/FissionTree.lean`: Untwisted fission trees, irregular type construction (§1.1–1.2, Figures 1–2, Remarks 1–2), isomorphism classes, counts $\phi(k, n)$ and $\Phi(k, n)$, and Lemma 3 ($\phi(k, n) = \Phi(k, n) - \Phi(k - 1, n)$).
  - `Papers/arxiv-2410.23358/FissionTreeEuler.lean`: Equivalence between slope-$\le k$ fission trees and the $k$-fold iterated Euler transform $\mathcal{E}^{k - 1}$ (Lemma 4 and §2.1–2.3).
  - `Papers/arxiv-2410.23358/ColumnFormulas.lean`: Closed-form polynomial column formulas $\phi(k, 2) = 1$, $\phi(k, 3) = k$, $\phi(k, 4) = k^2$, $6\phi(k, 5) = k(5k^2 - 3k + 4)$, $3\phi(k, 6) = k(2k^3 - 2k^2 + 4k - 1)$, Table 1 (`0 ≤ k ≤ 10`, `1 ≤ n ≤ 10`), Cayley's double-partition numbers $\Phi(3, n)$, Proposition 16, and Lemma 18.
- **Weighted fission trees & fission graphs (§1.2, §2.3, §3, App. A)**:
  - `Papers/arxiv-2410.23358/WeightedFissionTree.lean`: Untwisted fission trees with positive leaf multiplicities, rank, count $\psi(k, n)$, the shift bijection $\psi(k, n) = \phi(k + 1, n)$ for $k \ge 1$ (Proposition 5), Table 2 (`0 ≤ k ≤ 10`, `1 ≤ n ≤ 10`), and Proposition 16 (`psi (k - 1) 4 = k ^ 2`).
  - `Papers/arxiv-2410.23358/FissionGraph.lean`: Fission graphs $\Gamma(\mathcal{T})$ and equipped fission graphs $(\Gamma, \mathbf{d})$ (Remark 6), ultrametric inequality, and the complete multipartite characterization of slope-$2$ support graphs (§2.3).
- **Supernova graphs & simply-laced enumeration (§1.2, §4, App. A)**:
  - `Papers/arxiv-2410.23358/SupernovaGraph.lean`: Supernova graphs $\widehat{\Gamma}(\mathbf{l})$ obtained by attaching path legs to a realized fission graph core, tree reconstruction on leaves, and intrinsic core characterization for maximum edge multiplicity $k \ge 2$.
  - `Papers/arxiv-2410.23358/SupernovaEnum.lean`: Bijection between realized equipped fission graphs and supernova graphs for $k \ge 2$ (Proposition 7: $\sigma(k, n) = \psi(k + 1, n) = \phi(k + 2, n)$), simply-laced fission graph count $\phi(2, n) = p(n) - 1$ and Figure 7 (`1 + 2 + 4 + 6 + 10 = 23 = 5 + 18`), and Proposition 17 ($k^2$ realized $4$-node fission graphs of maximum edge multiplicity $k - 1$ for $k \ge 2$).
  - `Papers/arxiv-2410.23358/SimplyLacedSupernova.lean`, `Papers/arxiv-2410.23358/SimplyLacedStarEnum.lean`, `Papers/arxiv-2410.23358/StarArmWalk.lean`, `Papers/arxiv-2410.23358/SimplyLacedStarSupernova.lean`, `Papers/arxiv-2410.23358/SimplyLacedSupernovaEnum.lean`, `Papers/arxiv-2410.23358/SimplyLacedSupernovaTables.lean`, `Papers/arxiv-2410.23358/SimplyLacedDynkinTables.lean`: Star-shaped graph characterizations, Lemma 8 ($N_1(n) = \lfloor n/2 \rfloor + p(2) + \cdots + p(n - 1) + 2 - n = \theta(n - 1) - \lceil n/2 \rceil$), Lemma 9 ($N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor$), non-star cyclic-core uniqueness, Corollary 10 ($\sigma(1, n) = \psi(2, n) + 1 - \theta(n - 2)$), Table 3 (`k ∈ {1, 2, 3}`, `1 ≤ n ≤ 10`), grounding of simply-laced ADE Dynkin diagrams in `TauCeti.DynkinType`, Table 4 (`2 ≤ n ≤ 10`), and the $1 + 4 + 12 = 17$ non-Dynkin simple supernova graphs with $3, 4$, or $5$ nodes (Figure 10).
- **Extended fission trees & tame irregular types (§5)**:
  - `Papers/arxiv-2410.23358/ExtendedFissionTree.lean` & `Papers/arxiv-2410.23358/ExtendedFissionTreeEnum.lean`: Tame fission trees and extended fission trees (Definitions 11 and 13), equivalence with finite multisets of nonzero integer partitions and $\mathrm{GL}(V)$ / $\mathbb{R}$-graded automorphism realizations via `Module.End.jordanPartition` (Lemma 12), height-shift-by-$2$ bijection (Lemma 14), Corollary 15 (counts $\psi(k + 2, n)$, $\phi(k + 2, n)$, and slope-$0$ counts $\Phi(3, n)$ and $p(n)$), and the Figure 11 witness.
