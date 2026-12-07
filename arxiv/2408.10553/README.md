# Implementation of Continuous-Time Quantum Walk on Sparse Graph (`arXiv:2408.10553`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Zhaoyang Chen, Guanzhong Li, and Lvzhou Li, *Implementation of Continuous-Time Quantum Walk on Sparse Graph* (`arXiv:2408.10553`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Implementation of Continuous-Time Quantum Walk on Sparse Graph*
- **Author(s)**: Zhaoyang Chen, Guanzhong Li, Lvzhou Li
- **Copyright**: Copyright © 2024 Zhaoyang Chen, Guanzhong Li, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10553 (`arXiv:2408.10553v1`); DOI: https://doi.org/10.1103/PhysRevA.110.052215
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_2408_10553/Defs.lean`](Papers/arxiv_2408_10553/Defs.lean): Spectral ($\ell^2$ operator) norm via Mathlib's `Matrix.toEuclideanCLM`, continuous-time quantum walk evolution matrix `ctqwMatrix`, star graphs, elementary 1- and 2-qubit quantum circuits on `Cslib.Quantum.Circuit` (strengthening `Cslib.Circuits.Frontier.TwoLocal` and `AllBondRankTwo`), and clean single-ancilla implementation `ImplementsWithAncilla`.
- [`Papers/arxiv_2408_10553/GraphDecomposition.lean`](Papers/arxiv_2408_10553/GraphDecomposition.lean): Lemma 3 (forest decomposition with rooted-tree orientations, Appendix A), Lemma 4 (6-coloring of rooted trees via Goldberg–Plotkin–Shannon deterministic coin-flipping), and Step 2 (star-forest partition into `6 d` edge-disjoint star forests).
- [`Papers/arxiv_2408_10553/SingleQubitAlgebra.lean`](Papers/arxiv_2408_10553/SingleQubitAlgebra.lean): Single-qubit and controlled placements, circuit adjoints (`circuitDagger`), exact `U(2)`/`SU(2)` square roots, and Barenco Lemma 4.3 `A X B X C` factorizations.
- [`Papers/arxiv_2408_10553/MultiControlled.lean`](Papers/arxiv_2408_10553/MultiControlled.lean): Sleator–Weinfurter doubly-controlled gates, controlling elementary circuits with `≤ 5×` overhead, Barenco Lemma 7.2/7.3 linear-size `C^m(X)` circuits with dirty ancillas, and zero-ancilla linear-size `C^m(U)` circuits for any `U ∈ SU(2)`.
- [`Papers/arxiv_2408_10553/StarCTQW.lean`](Papers/arxiv_2408_10553/StarCTQW.lean): Lemma 5 (sparse quantum state preparation in `O(|V| n)` elementary gates and 0 ancillas), Equations (6)–(7) (star spectrum and commuting star-forest factorization), Theorem 6 (single-ancilla star-graph CTQW circuit in `O(|V'| n)` elementary gates), star-forest CTQW composition, and the Figure 3 diagram note witness.
- [`Papers/arxiv_2408_10553/SuzukiSeries.lean`](Papers/arxiv_2408_10553/SuzukiSeries.lean): Formal Cauchy-product Taylor coefficients (`prodCoeff`), multinomial spectral-norm bounds, time-reversibility, and palindrome parity cancellation.
- [`Papers/arxiv_2408_10553/ProductFormula.lean`](Papers/arxiv_2408_10553/ProductFormula.lean): Suzuki's `2k`-th order symmetric fractal product formula `S_{2k}`, Lemma 1 (Berry–Ahokas–Cleve–Sanders 2007 Theorem 1, repaired with the standard summand norm bound `∀ j, ‖H_j‖ ≤ ‖H‖`), and the `2 × 2` counterexample showing necessity of the summand norm bound.
- [`Papers/arxiv_2408_10553/MainTheorem.lean`](Papers/arxiv_2408_10553/MainTheorem.lean): Algorithm 1 and Theorem 2 (`ctqw_sparse_graph_implementation`) together with concrete non-degenerate joint-hypothesis non-vacuity witnesses (`ctqw_sparse_graph_witness_cycleFour`, `star_ctqw_witness_nonconnected`, `sparse_qsp_witness_bellState`).
- [`Papers/arxiv_2408_10553.lean`](Papers/arxiv_2408_10553/): Root export module.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2408_10553.*`) | Notes |
| :--- | :--- | :--- |
| Lemma 1 (`\label{theorem:pf}`, `main.tex:102-108`) | `product_formula_bound` | Repaired with standard Berry et al. (2007) summand bound `∀ j, ‖H_j‖ ≤ ‖H‖`; see Formalization Notes & `product_formula_counterexample_without_term_bound` |
| Theorem 2 & Algorithm 1 (`\label{theorem:result}`, `main.tex:123-126, 137-148`) | `ctqw_sparse_graph_implementation` | Universal absolute constant `C₀ = 4000000`, spectral-norm error `≤ ε`, 1 ancilla qubit, elementary 1- and 2-qubit gates |
| Lemma 3 (`\label{lemma:forest decomposition}`, `main.tex:152-154, 282-288`) | `forest_decomposition` | Exact Appendix A higher-label edge-proposal proof producing `d` rooted forests |
| Lemma 4 (`\label{lemma:coloring}`, `main.tex:159-171`) | `rooted_tree_six_coloring` | Exact Goldberg–Plotkin–Shannon deterministic coin-flipping iteration (`coinFlipStep`) |
| Step 2 Star-Forest Partition (`main.tex:143, 173`) | `star_forest_decomposition` | Partitions `G` into `6 d` edge-disjoint star forests whose adjacency matrices sum to `A` |
| Equations (6)–(7) (`main.tex:177-184`) | `ctqw_starForest_eq_prod`, `starAdjMatrix_mulVec_eigenvecPlus`, `starAdjMatrix_mulVec_eigenvecMinus` | Exact eigenvalues `±√|V'|`, eigenvectors `|v_±⟩`, and commuting product formula on star forests |
| Lemma 5 (`\label{lemma:sparse qsp}`, `main.tex:187-190`) | `sparse_state_preparation` | Unconditional proof in `≤ 343 * |V| * n` elementary gates with 0 ancillas |
| Theorem 6 (`\label{theorem:ctqw on star}`, `main.tex:194-248`) | `ctqw_on_star`, `ctqw_on_star_forest` | Unconditional proof in `≤ 4500 * |V'| * n` elementary gates with 1 ancilla qubit (corrected central gate controls; see Formalization Notes) |

## Formalization Notes

1. **Summand norm bound in Lemma 1 (`main.tex:102-108`, `arXiv:2408.10553`):** The statement of Lemma 1 (quoting Berry–Ahokas–Cleve–Sanders 2007, Theorem 1) bounds the exponential count for a decomposition $H = \sum_{j=1}^m H_j$ in terms of $\|H\|$ without explicitly restating the hypothesis $\|H_j\| \le \|H\|$ (or $\max_j \|H_j\|$) from Berry et al. (2007). Without an upper bound on $\|H_j\|$, the literal statement does not hold for arbitrary Hermitian decompositions: `Papers.arxiv_2408_10553.product_formula_counterexample_without_term_bound` proves under standard Lean axioms that for $m = 2$, $H_0 = 2000 \sigma_z$, $H_1 = -2000 \sigma_z + \sigma_x$ (so $H = H_0 + H_1 = \sigma_x$ with $\|H\| = 1$), $k = 1$, $t = 1$, and $\epsilon = 1/2$, all stated hypotheses hold and Lemma 1 gives $N_{\exp} \le 400$, yet every product of at most $400$ exponentials $\prod_r e^{-i s_r H_{j_r}}$ has spectral-norm error strictly greater than $1/2$ from $e^{-i H}$. Adding the standard summand bound `∀ j, spectralOpNorm (H j) ≤ spectralOpNorm (∑ i, H i)` yields the sharp repaired `Papers.arxiv_2408_10553.product_formula_bound`. In the paper's sparse-graph application (Theorem 2), each summand $H_j = \gamma A_j$ is a scaled subgraph adjacency matrix ($0 \le A_j \le A$ entrywise), so $\|H_j\| \le \|H\|$ holds unconditionally (`spectralOpNorm_smul_adjMatrix_le_of_le`), and Theorem 2 requires no additional hypothesis.

2. **Ancilla control on the central rotation in Figure 3 (`main.tex:231-246`, `arXiv:2408.10553`):** Theorem 6 (`theorem:ctqw on star`) is true as stated. In the proof's Figure 3 circuit diagram, the central multi-controlled $R_x(\alpha)$ gate on the least significant working qubit is drawn with `0`-controls on the remaining $n - 1$ working qubits but no control on the ancilla qubit. On disconnected star graphs ($N \ge 4$), the basis-change subcircuit maps certain isolated vertices in $\ker(S) \otimes |0\rangle_a$ to states with nonzero amplitude on $|0^{n-1} b\rangle |1\rangle_a$, so an unguarded central $R_x(\alpha)$ disturbs isolated vertices and leaves the ancilla entangled. `Papers.arxiv_2408_10553.fig3_unguarded_diagram_fails_on_isolated_vertex` formally verifies this for $n = 2$, $c = |00\rangle$, $V' = \{|10\rangle\}$, $\alpha = \pi$, and input $|11\rangle |0\rangle_a$, which is mapped to $-i |01\rangle |1\rangle_a \ne |11\rangle |0\rangle_a$. Controlling the central rotation on the ancilla being $|0\rangle_a$ as well (which, upon conjugating by the adjacent `SWAP` gates, cancels both `SWAP`s and simplifies the central gate to an $n$-fold `0`-controlled $R_x(\alpha)$ on the ancilla qubit) fixes the circuit cleanly while preserving the $O(|V'| \log N)$ gate complexity and single ancilla qubit of Theorem 6 (`Papers.arxiv_2408_10553.ctqw_on_star`).
