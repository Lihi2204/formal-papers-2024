# Coded Computing Meets Quantum Circuit Simulation: Coded Parallel Tensor Network Contraction Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2405.13946v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_13946`.

## Formalization Notes

The notes below record two minor typographical discrepancies in illustrative display equations of
Jin Lee, Sofía González-García, Zheng Zhang, and Haewon Jeong, *"Coded Computing Meets Quantum
Circuit Simulation: Coded Parallel Tensor Network Contraction Algorithm"* (`arXiv:2405.13946v1`),
encountered during formalization. Neither affects the main theorem statements or proofs (Theorems 1
and 2, Corollary 1).

### 1. Section IV-B, Example 2 (`results.tex`, line 134): exponent of $\boldsymbol{\sigma}_{1,2}$

- **Source location**: `arXiv:2405.13946v1`, Section IV-B, Example (*Hyperedge code*),
  `results.tex` line 134.
- **Printed display**: For $n = 2$ non-adjacent sliced hyperedges with $(m_1, L_1) = (3, 2)$ and
  $(m_2, L_2) = (4, 2)$, using $\tilde{\boldsymbol{A}}^{(i)}_- = \boldsymbol{A}^{(i)}_{1,-} +
  \boldsymbol{A}^{(i)}_{2,-} x$ ($i = 1, 2, 3$) and $\tilde{\boldsymbol{B}}^{(j)}_- =
  \boldsymbol{B}^{(j)}_{1,-} + \boldsymbol{B}^{(j)}_{2,-} x^{1+3}$ ($j = 1, 2, 3, 4$), line 134
  writes
  $$\tilde{\boldsymbol{\sigma}} = \boldsymbol{\sigma}_{1,1} + \boldsymbol{\sigma}_{2,1} x^3 +
    \boldsymbol{\sigma}_{1,2} x^4 + \boldsymbol{\sigma}_{2,2} x^{19} + \dots = \mathrm{poly}(x^{19}).$$
- **Mathematical note**: Multiplying the four encoded tensors $\tilde{\boldsymbol{B}}^{(1)}_-
  \tilde{\boldsymbol{B}}^{(2)}_- \tilde{\boldsymbol{B}}^{(3)}_- \tilde{\boldsymbol{B}}^{(4)}_-$
  places the desired product $\prod_{j=1}^4 \boldsymbol{B}^{(j)}_{2,-}$ (hence
  $\boldsymbol{\sigma}_{1,2}$) at $(x^4)^4 = x^{16}$ (consistent with the printed
  $\boldsymbol{\sigma}_{2,2} x^{19}$, since $3 + 16 = 19$), whereas the $x^4$ term sums the four
  mixed cross-terms selecting slice $2$ in one $\tilde{\boldsymbol{B}}^{(j)}_-$ factor and slice
  $1$ in the other three.
- **Genuine-carrier counterexample and adjusted formulation**:
  `Papers.arxiv_2405_13946.ex2Topology_coeff_4_ne_slice_01_real` (in
  `Papers/arxiv_2405_13946/HyperedgeComparison.lean`) instantiates the 7-node multi-hyperedge
  tensor network `ex2Topology` over `ℝ` under all standing assumptions ($n = 2$ non-adjacent
  hyperedges of multiplicities $3$ and $4$ and closed dimensions $2$ and $2$) and proves that the
  degree-$4$ coefficient of `hyperedgeOutputPoly` equals $4$ while the $(0, 1)$ slice contraction
  equals $1$ (and the degree-$16$ coefficient equals $1$). General recovery at exponents
  `0, 3, 16, 19` is proved in `Papers.arxiv_2405_13946.ex2_outputPoly_coeffs`.

### 2. Appendix B (`appendix.tex`, line 165): illustrative exponent for last sliced index $n$

- **Source location**: `arXiv:2405.13946v1`, Appendix B (*Proof of Theorem 2*), `appendix.tex` line 165.
- **Printed display**: Immediately after stating on line 161 that index $i$ is encoded using
  $p_i\bigl(x^{\prod_{j=1}^{i-1} \frac{m_j^{L_j}-1}{m_j-1}}\bigr)$, line 165 illustrates the last
  sliced index $n$ as
  $$\tilde{\boldsymbol{Z}}^{(k)}_- = \sum_{j=1}^{L_n} \boldsymbol{Z}^{(k)}_{j,-}
    x^{\prod_{j=1}^{n-1} \frac{m_j^{L_j}-1}{m_j-1}} \quad (k = 1, 2, \dots, m_n),$$
  omitting the factor $\frac{m_n^{j-1}-1}{m_n-1}$ from $p_n$ in the exponent (and reusing the
  index letter $j$ in the product).
- **Mathematical note**: Without the factor $\frac{m_n^{j-1}-1}{m_n-1}$, all $L_n$ slices along
  edge $n$ receive the same monomial $x^{\prod_{\ell=1}^{n-1} \frac{m_\ell^{L_\ell}-1}{m_\ell-1}}$,
  so individual slices along edge $n$ are not separated into distinct polynomial degrees (including
  the $x^0$ constant term $\boldsymbol{\sigma}_{11\dots 1}$ and the top-degree term on lines
  170–176).
- **Genuine-carrier counterexample and adjusted formulation**:
  `Papers.arxiv_2405_13946.ex2Topology_constantExp_ne_slice_00_real` (in
  `Papers/arxiv_2405_13946/HyperedgeComparison.lean`) evaluates the unscaled last-edge display on
  `ex2Topology` over `ℝ` and proves that its degree-$0$ coefficient vanishes ($0 \ne 1$), whereas
  the $(0, 0)$ slice contraction equals $1$. The full exponent
  $\mathrm{geomSum}(m_i, j) \cdot \prod_{\ell < i} \mathrm{geomSum}(m_\ell, L_\ell)$ matching
  line 161 and Section IV-B is formalized in
  `Papers.arxiv_2405_13946.hyperedgeEncodedPoly` (`HyperedgeCode.lean`).

## Source & Attribution

- **Title**: *Coded Computing Meets Quantum Circuit Simulation: Coded Parallel Tensor Network Contraction Algorithm*
- **Author(s)**: Jin Lee, Sofía González-García, Zheng Zhang, Haewon Jeong
- **Copyright**: Copyright © 2024 Jin Lee, Sofía González-García, Zheng Zhang, Haewon Jeong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13946 (`arXiv:2405.13946v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, theorems, corollaries, worked examples,
remarks, diagram identities, master-node encoding complexity comparisons, and matrix-code
embeddings of `arXiv:2405.13946v1` (up to `\end{document}` in `main.tex` and its active `\input`
files `new_background.tex`, `new_system_problem.tex`, `results.tex`, `novelty.tex`,
`discussion.tex`, and `appendix.tex`) are formalized inside `namespace Papers.arxiv_2405_13946`.
Two minor typographical notes in illustrative display equations are recorded in `## Formalization Notes`
alongside genuine-carrier `ℝ` counterexamples and amended statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_13946.lean` | Umbrella export module and joint intended-domain `ℝ` benchmarks (`pepsTwoNodeBenchmark_joint_real`, `hyperedgeBenchmark_joint_real`). |
| `Papers/arxiv_2405_13946/TensorNetwork.lean` | Mixed-radix slice indexing (`SliceIndex`, `numSlices`, `prefixProd`), hypergraph tensor networks (`TensorNetworkTopology`), contraction (`contract`), topological contraction cost (`contractionCost`), residual sliced topologies (`sliceTopology`), `FactoredSlicedNetwork`, and `EncodedWorkerNetwork`. |
| `Papers/arxiv_2405_13946/CodedScheme.lean` | Master-worker `DistributedCodingScheme`, $f$-resilience (`IsResilient`, `isResilient_iff_failed_card_le`), naive replication threshold $N(f + 1)$ and converse (`not_isResilient_replication_of_lt`), Lagrange polynomial interpolation schemes (`singleCoeffPolyCodingScheme`, `sumCoeffPolyCodingScheme`), and coding gain $\Delta = (N - 1)(f + 1) - d$. |
| `Papers/arxiv_2405_13946/NetworkSlicing.lean` | Exact factorization of `G.contract` along $n$ pairwise non-adjacent closed edges (`contract_eq_toFactoredSlicedNetwork`), worker realization on `G.sliceTopology`, per-worker contraction-cost monotonicity and strict reduction, open-edge dimension invariance (`contractionCost_eq_of_closedDim_eq`), and topology-anchored regular/PEPS master-node encoding vs. contraction cost ($L^k < L^{m(k-1)+1}$ and $L^4 < L^7$). |
| `Papers/arxiv_2405_13946/DiagramExamples.lean` | Matrix multiplication, triangle contraction-order invariance (`triangleContraction_seq_order_invariant`), 3-node hyperedge contraction, and the 7-node sample network slicing and remainder factorization (Figures 1–3). |
| `Papers/arxiv_2405_13946/TwoNodeCode.lean` | The 2-node polynomial code (Theorem 1 & Appendix A): template and mixed-radix encoding polynomials, degree bound $2(N - 1)$, target coefficient extraction at degree $N - 1$, full open-tensor-valued $f$-resilient schemes with threshold $f + 2\prod_{i=1}^n L_i - 1$, gain $(\prod_{i=1}^n L_i - 1)(f - 1)$, and `G.sliceTopology` worker realization. |
| `Papers/arxiv_2405_13946/MatrixCodes.lean` | Uniform-dimension specialization $m_i = 2, L_i = L > 2$ (Corollary 1), concrete `(4, 3)` two-edge illustration (Example 1), MatDot single-edge specialization, open-edge Polynomial code ($pq + f$ workers, gain $(pq - 1)f$), and $(n + 1)$-matrix chain selective non-adjacent slicing (Section IV-D & Figure 5). |
| `Papers/arxiv_2405_13946/HyperedgeCode.lean` | Exact geometric sums (`geomSum`), divisibility $(m_i - 1) \mid (m_i^{L_i} - 1)$, and the general hyperedge polynomial code (Theorem 2 & Appendix B): distinct-exponent slice isolation, full open-tensor-valued $f$-resilient schemes with threshold $f + \prod_{i=1}^n \frac{m_i^{L_i} - 1}{m_i - 1}$, coding gain Eq. (12), and `G.sliceTopology` worker realization. |
| `Papers/arxiv_2405_13946/HyperedgeComparison.lean` | Hyperedge coding gain, worked $m = (3, 4), L = (2, 2)$ example on the 7-node topology `ex2Topology` (Example 2), genuine-carrier `ℝ` counterexamples for `## Formalization Notes`, and resilient-number / coding-gain comparisons between the 2-node and hyperedge codes (Remark 2). |

## Headline Results

| Source item | Primary Lean declarations |
|:--- |:--- |
| Parallel slicing factorization (§II-B, Eq. (2)) | `TensorNetworkTopology.contract_eq_toFactoredSlicedNetwork`, `TensorNetworkTopology.sliceTopology_contract_uncodedSlice` |
| Per-worker complexity preservation (§III, Eq. (3)) | `topologyTwoNodeCodingScheme_workerEval_eq_sliceTopology_contract`, `topologyHyperedgeCodingScheme_workerEval_eq_sliceTopology_contract`, `TensorNetworkTopology.sliceTopology_contractionCost_le` |
| Naive replication & polynomial code gain (§III–IV, Eq. (5)) | `naiveReplicationScheme_isResilient`, `not_isResilient_replication_of_lt`, `polynomialCodingScheme_isResilient`, `codingGain_eq` |
| Theorem 1 & Appendix A (2-node code, Eqs. (6)–(7)) | `twoNodeOutputPoly_natDegree_le`, `twoNodeOutputPoly_coeff_target`, `topologyTwoNodeCodingScheme_isResilient`, `exists_topologyTwoNodeCodingScheme_isResilient`, `twoNodeCodingGain_eq` |
| Corollary 1 (Uniform 2-node code, Eqs. (8)–(9)) | `twoNodeResilientNumber_const`, `twoNodeCodingGain_const`, `topologyTwoNodeUniform_isResilient` |
| Example 1 ($m = (2, 2), L = (4, 3)$) | `example1_resilientNumber`, `example1_codingGain`, `example1_encodedPolys`, `example1_correct_and_resilient` |
| Theorem 2 & Appendix B (Hyperedge code, Eqs. (11)–(12)) | `hyperedgeOutputPoly_natDegree_le`, `hyperedgeOutputPoly_coeff_targetDeg`, `topologyHyperedgeCodingScheme_isResilient`, `exists_topologyHyperedgeCodingScheme_isResilient_div`, `hyperedgeCodingGain_eq_div` |
| Example 2 ($m = (3, 4), L = (2, 2)$) | `ex2_outputPoly_coeffs`, `ex2_codingGain`, `ex2Topology_exists_isResilient`, `ex2Topology_coeff_4_ne_slice_01_real` |
| Remark 2 (2-node vs. hyperedge comparison) | `twoNode_resilient_le_hyperedgeResilientDiv`, `hyperedgeCodingGain_le_twoNodeGain`, `hyperedgeCodingGain_lt_twoNodeGain_of_hyperedge` |
| Master-node encoding vs. contraction cost (§IV-C) | `TensorNetworkTopology.regular_intermediateOpenEdges_eq`, `TensorNetworkTopology.regular_slicedNode_encodingCost_eq`, `regularSliceEncodingCost_lt_regularEdgeContractionCost`, `peps_encodingCost_lt_contractionCost` |
| Precedent matrix codes & chains (§IV-D, Fig. 5) | `matDotTopology_isResilient`, `matDotTopology_target_eq_mul`, `matrixMulOpenPoly_isResilient`, `TensorNetworkTopology.contractionCost_eq_of_closedDim_eq`, `chainMatrixTopology_consecutive_areAdjacent`, `chainMatrixAlternating_evenSlice_isResilient` |
