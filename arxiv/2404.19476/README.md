# Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aleksandrs Belovs, *Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem* (`arXiv:2404.19476v1`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem*
- **Author(s)**: Aleksandrs Belovs
- **Copyright**: Copyright © 2024 Aleksandrs Belovs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19476v1 (`arXiv:2404.19476v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Belovs shows that a standard discrete-time electric quantum walk $U = R_B R_A$ finds the opposite root $t$ of a depth-$n$ welded tree graph in $O(n)$ steps once a global phase flip $-U$ is applied to the walk operator, whereas for the unflipped electric walk $U$ the Theorem 5 analysis yields only an exponential upper bound (with total weight $W = 6 \cdot 2^n - 4$ and effective resistance $R_{s,t} \le 2 - 3/(2 \cdot 2^n)$, rather than proving a matching lower bound). The formalization covers all definitions, propositions, and theorems of `arXiv:2404.19476v1`:

1. **Quantum transducers** (Section 2.1): Unitary transduction on $\mathcal{H} \oplus \mathcal{L}$ (Theorem 2), transduction complexity $W(S, \xi)$, and the explicit counter-shift quantum algorithm achieving error at most $2\sqrt{W(S, \xi)/K}$ with $K$ controlled calls to $S$ (Theorem 3).
2. **Electric-network quantum walks** (Sections 2.2 and 3): Extended weighted bipartite graphs $G'$ with dangling edges $ss'$ and $t't$, star states $\psi_u$, reflections $R_A, R_B$, walk step $U = R_B R_A$ (Definition 4), unit flows and effective resistance $R_{s,t}$, and transduction of $|s\rangle$ to $|t\rangle$ with complexity at most $\frac{1}{2}(W + R_{s,t})$ and re-weighted bound $\sqrt{R_{s,t} W}$ (Theorem 5).
3. **Flattened line graphs and 1-dimensional hierarchical graphs** (Section 5): Alternating weight ratios $C_k = \prod_{i=1}^k (W_{i-1}/W_i)^{(-1)^i}$, uniqueness of the terminal dangling weight $W_{n+1} > 0$ solving $C_{n+1} = 1$, 1-dimensional hierarchical graphs (Definition 7), exact invariant-subspace reduction of $R_A, R_B, U, -U$ to the flattened line graph (Proposition 9), and the general phase-flipped transduction complexity bound $\frac{1}{2}\sum_{k=1}^n (C_k + C_k^{-1})$ (Theorem 8).
4. **Welded tree graphs** (Sections 1, 2.3, 4, and 5): Depth-$n$ welded trees with arbitrary alternating leaf Hamiltonian cycles, exact total weight $W = 6 \cdot 2^n - 4$ and effective resistance $R_{s,t} \le 2 - 3/(2 \cdot 2^n)$, odd-depth transduction of $-U$ with complexity at most $3(n+1)$ (Theorem 6), even-depth transduction with $W_0 = 1, W_{2n+2} = 4$ (Figure 6), and linear-time root finding for all depths $n$ (Theorem 1).

## Modules

- `Papers/arxiv_2404_19476.lean`: Root entry point exporting all submodules.
- `Papers/arxiv_2404_19476/Transducers.lean`: Transducers, Theorem 2, transduction complexity, and Theorem 3.
- `Papers/arxiv_2404_19476/ElectricWalk.lean`: Extended bipartite graphs, Definition 4, unit flows, effective resistance, and Theorem 5.
- `Papers/arxiv_2404_19476/LineGraph.lean`: Alternating weight ratios `ratioC`, uniqueness of `W_{n+1}`, and `-U` transduction on weighted line graphs.
- `Papers/arxiv_2404_19476/Hierarchical.lean`: Definition 7, `flattenEmbed`, Proposition 9, and Theorem 8.
- `Papers/arxiv_2404_19476/WeldedTree.lean`: Welded tree construction, exact `W` and `R_{s,t}` bounds, Theorem 6, even-depth welded trees, Theorem 1, and unconditional non-degenerate witnesses.

## Main Results

| Source reference (`arXiv:2404.19476v1`) | Lean declaration (`Papers.arxiv_2404_19476.*`) | Summary |
| :--- | :--- | :--- |
| Theorem 1 | `weldedTree_search_linear_iterations` | $O(n)$ controlled calls to `-U` detect $t$ on any depth-$n$ welded tree |
| Theorem 2 | `introTransduce`, `transduceEquiv` | Unique unitary transduction $\xi \mapsto \tau(S, \xi)$ on $\mathcal{H}$ |
| Theorem 3 | `transducer_thm`, `transducer_compilation_error` | $K$ controlled calls to $S$ achieve error $\le 2\sqrt{W(S, \xi)/K}$ |
| Definition 4 | `WeightedBipartiteGraph`, `starA`, `starB`, `reflectA`, `reflectB`, `walkStep` | Extended bipartite graph, star states, reflections $R_A, R_B$, and $U = R_B R_A$ |
| Theorem 5 | `WeightedBipartiteGraph.electricWalk_transduces`, `WeightedBipartiteGraph.electricWalk_reweighted_transduction` | $U$ transduces $|s\rangle \mapsto |t\rangle$ with complexity $\le (W + R_{s,t})/2$ and re-weighted $\le \sqrt{R_{s,t} W}$ |
| Section 4, Eq. (6) | `weldedTree_totalWeight`, `weldedTree_uniformFlow_energy`, `weldedTree_effectiveResistance_le` | $W = 6 \cdot 2^n - 4$ and $R_{s,t} \le 2 - 3/(2 \cdot 2^n)$ |
| Theorem 6 | `weldedTree_odd_transduces` | On odd-depth welded trees, $-U$ transduces $|s\rangle \mapsto |t\rangle$ with complexity $\le 3(n+1)$ |
| Definition 7 | `HierarchicalGraph` | 1-dimensional biregular hierarchical graph with $|S_0| = |S_n| = 1$ |
| Section 5 (uniqueness of $W_{n+1}$) | `existsUnique_wLast_ratioC_eq_one` | Unique positive dangling weight $W_{n+1}$ with $C_{n+1} = 1$ |
| Theorem 8 | `HierarchicalGraph.hierarchical_negWalkStep_transduces` | $-U$ transduces $|s\rangle \mapsto (-1)^{(n+1)/2}|t\rangle$ with complexity $\le \frac{1}{2}\sum_{k=1}^n (C_k + C_k^{-1})$ |
| Proposition 9 | `HierarchicalGraph.reflectA_flattenEmbed`, `reflectB_flattenEmbed`, `walkStep_flattenEmbed`, `negWalkStep_flattenEmbed` | $R_A, R_B, U, -U$ restrict on the layer-uniform subspace to the flattened line graph |
| Section 5, Figure 6 | `weldedTree_even_transduces` | Even-depth welded tree with $W_0 = 1, W_{2n+2} = 4$ transduces $|s\rangle \mapsto -|t\rangle$ with complexity $\le 3(n+1)$ |
