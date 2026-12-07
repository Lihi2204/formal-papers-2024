# A Partial Proof of Brouwer's Conjecture (`arXiv:2412.12952`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled mathematical definition, lemma, theorem, and numerical illustration in Slobodan Filipovski, *A partial proof of the Brouwer's conjecture* (`arXiv:2412.12952`; *Linear Algebra and its Applications*, DOI: `10.1016/j.laa.2026.05.024`).

## Source & Attribution

- **Title**: *A partial proof of the Brouwer's conjecture*
- **Author(s)**: Slobodan Filipovski
- **Copyright**: Copyright © 2026 Slobodan Filipovski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12952 (`arXiv:2412.12952v1`); DOI: https://doi.org/10.1016/j.laa.2026.05.024; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open-conjecture disclosure**: Brouwer's Conjecture is defined as a canonical `Prop` predicate (`SimpleGraph.BrouwerConjecture`, together with graph-level `SimpleGraph.SatisfiesBrouwerConjecture` and index-level `SimpleGraph.SatisfiesBrouwerBound`) in `PaperLib.Combinatorics.SpectralGraph.BrouwerConjecture` and is **never** assumed as an axiom or hypothesis on any theorem in `Papers/arxiv_2412_12952/`; all partial-proof theorems prove `SimpleGraph.SatisfiesBrouwerBound` unconditionally under standard Lean axioms for their respective $(m, n, k)$ regimes.

## Mathematical Overview

1. **Complementary Laplacian Spectrum & Partial-Sum Bound (`PartialSumBounds.lean`)**:
   - Formalizes the complementary matrix $L'(G) = J - L(G)$ (`Papers.arxiv_2412_12952.onesSubLapMatrix`) on arbitrary finite simple graphs `G : SimpleGraph V`, establishing symmetry, Hermitianness over $\mathbb{R}$, `L(G) + L'(G) = J`, and $\mathrm{tr}(L'(G)) = n - 2m$.
   - Proves **Lemma 2** via Weyl's lower additive eigenvalue inequality (`TauCeti.Analysis.Matrix.Eigenvalues.Basic`): $\mu_i(G) + \mu'_{n - i}(G) \le 0$ for $1 \le i < n$ (0-based indexing) and $\mu_0(G) + \mu'_0(G) \ge n$.
   - Reuses **Lemma 3** (de Caen's inequality and connected equality characterization) directly from `PaperLib.Combinatorics.TopologicalIndex.DeCaen` (`SimpleGraph.firstZagrebIndex_le_deCaen` and `SimpleGraph.Connected.firstZagrebIndex_eq_deCaen_iff`).
   - Proves **Theorem 4** (`Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_card_add_sqrt`) together with its Frobenius identity $\sum \mu_i^2 + \sum (\mu'_i)^2 = 2 M_1(G) + 4m + n^2$ and intermediate bounds (Eqs. (6), (8), and (9), bounding the tail sum of squares, the $M_1(G)$-dependent partial sum, and the de Caen-substituted partial sum):
     $$S_k(G) \le n + \sqrt{(k - 1)\left(\frac{2m^2}{n - 1} + mn + \frac{n^2}{4}\right)}.$$
   - Constructs connected, non-edgeless, non-complete, non-star graphs on `Fin n` for every admissible edge count $n - 1 < m < \binom{n}{2}$ (`Papers.arxiv_2412_12952.exists_connected_nondeg_simpleGraph_fin_card_edgeFinset`).
2. **Sparse-Regime Partial Proof & `100`-Vertex Table (`SparseRegime.lean`)**:
   - Proves **Theorem 5** (`Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_cube_root_le` and `Papers.arxiv_2412_12952.cube_root_lt_card_and_satisfiesBrouwerBound`): for graphs with $n \le m \le \frac{\sqrt{3} - 1}{4}(n - 1)n$, Brouwer's bound $S_k(G) \le m + \binom{k + 1}{2}$ holds for every $k \in [\sqrt[3]{\frac{8m^2}{n - 1} + 4mn + n^2}, n]$, and the interval is strictly non-degenerate ($\sqrt[3]{\dots} < n$) by irrationality of $\sqrt{3}$.
   - Formalizes **Remark 6**: proves the exact integer edge range $100 \le m \le 1811$ on $n = 100$ vertices, verifies all seven table rows $m \in \{100, 200, 300, 400, 500, 600, 700\}$, and constructs connected non-degenerate `SimpleGraph (Fin 100)` witnesses satisfying all hypotheses at interior indices $k \le 70 < 97$.
3. **Dense-Regime Partial Proof (`DenseRegime.lean`) & `100`-Vertex Table (`DenseExamples.lean`)**:
   - Proves **Theorem 7** (`Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_sqrt_interval`) via algebraic monotonicity (`MonotoneOn`) of $g(t) = nt + \sqrt{(k - 1)(\frac{2m^2}{n - 1} + mn + n^2 t(1 - t))}$ on $[0, 1]$, certifying Brouwer's bound for all $k \le n$ in $[\sqrt{2n - 2m + 2\sqrt{2m^2 + mn(n - 1)}},\; 1 + \frac{8m^2}{n^2(n - 1)} + \frac{4m}{n}]$.
   - Formalizes **Remark 8**: proves the exact $n = 100$ threshold $m \ge 1468$, verifies the six exact rows $m \in \{1500, 1600, 1700, 1800, 1900, 2000\}$, documents the $m = 2100$ table rounding note (`[83, 100]` vs. `[84, 100]`), and constructs connected non-degenerate `SimpleGraph (Fin 100)` witnesses strictly outside Theorem 5's sparse regime ($m = 2000 > 1811$).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Conjecture 1 (lines 109–112) | `PaperLib.Combinatorics.SpectralGraph.BrouwerConjecture` | `SimpleGraph.SatisfiesBrouwerBound`, `SimpleGraph.SatisfiesBrouwerConjecture`, `SimpleGraph.BrouwerConjecture` |
| Sec. 2, $L' = J - L$ & Lemma 2 (lines 124–147) | `Papers/arxiv_2412_12952/PartialSumBounds.lean` | `Papers.arxiv_2412_12952.onesSubLapMatrix`, `Papers.arxiv_2412_12952.lapMatrix_eigenvalues₀_add_onesSubLapMatrix_le_allOnes`, `Papers.arxiv_2412_12952.lapMatrix_eigenvalues₀_add_onesSubLapMatrix_nonpos`, `Papers.arxiv_2412_12952.card_le_maxLapEigenvalue_add_onesSubLapMatrix_zero` |
| Sec. 2, Lemma 3 (lines 148–153) | `PaperLib.Combinatorics.TopologicalIndex.DeCaen` | `SimpleGraph.firstZagrebIndex_le_deCaen`, `SimpleGraph.Connected.firstZagrebIndex_eq_deCaen_iff` |
| Sec. 2, Theorem 4 (lines 156–200) | `Papers/arxiv_2412_12952/PartialSumBounds.lean` | `Papers.arxiv_2412_12952.sum_lapMatrix_eigenvalues₀_sq_add_onesSubLapMatrix_sq`, `Papers.arxiv_2412_12952.sum_tail_lapMatrix_eigenvalues₀_sq_le`, `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_firstZagrebIndex`, `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_maxLapEigenvalue_add_sqrt_deCaen`, `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_card_add_sqrt` |
| Sec. 2, Theorem 5 & Remark 6 (lines 203–251) | `Papers/arxiv_2412_12952/SparseRegime.lean` | `Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_cube_root_le`, `Papers.arxiv_2412_12952.cube_root_lt_card_of_le_sqrt_three_bound`, `Papers.arxiv_2412_12952.cube_root_lt_card_and_satisfiesBrouwerBound`, `Papers.arxiv_2412_12952.sparse_edge_range_fin_hundred_iff`, `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_of_sparse_table`, `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_sparse_table_witness` |
| Sec. 2, Theorem 7 (lines 254–275) | `Papers/arxiv_2412_12952/DenseRegime.lean` | `Papers.arxiv_2412_12952.card_sq_mul_sub_one_mul_sq_le_of_le_upper`, `Papers.arxiv_2412_12952.monotoneOn_card_mul_add_sqrt_of_le_upper`, `Papers.arxiv_2412_12952.laplacianEigenvalueSum_le_card_add_sqrt_of_le_upper`, `Papers.arxiv_2412_12952.satisfiesBrouwerBound_of_sqrt_interval` |
| Sec. 2, Remark 8 (lines 252, 277–303) | `Papers/arxiv_2412_12952/DenseExamples.lean` | `Papers.arxiv_2412_12952.dense_edge_threshold_fin_hundred_iff`, `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_of_dense_table`, `Papers.arxiv_2412_12952.not_dense_interval_fin_hundred_2100_iff_84`, `Papers.arxiv_2412_12952.dense_interval_fin_hundred_2100_iff_83`, `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_2100`, `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_2100_erratum_witness`, `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_beyond_sparse_regime` |

## Formalization Notes

One numerical rounding discrepancy in Remark 8 (line 297: at $n = 100, m = 2100$, the lower endpoint is $\approx 82.9639 < 83$, so Theorem 7 certifies $k \in [83, 100]$ rather than `[84, 100]`) is documented below with a compiling Lean 4 counterexample and sharp repaired theorem.

### 1. Lower-endpoint rounding in the $m = 2100$ row of Remark 8 (`[84, 100]` vs. `[83, 100]`)

1. **Source location**: `main.tex` (`arXiv:2412.12952`), Section 2, Remark 8, final row of the $(m, k)$ table (line 297: `2100 & [84, 100] \\`).
2. **Discrepancy description**: Remark 8 tabulates the natural numbers $k \le 100$ belonging to Theorem 7's interval
   $$\left[\sqrt{2n - 2m + 2\sqrt{2m^2 + mn(n - 1)}},\; 1 + \frac{8m^2}{n^2(n - 1)} + \frac{4m}{n}\right]$$
   for $100$-vertex simple graphs ($n = 100$). At $m = 2100$, evaluating the lower endpoint gives
   $$L(100, 2100) = \sqrt{200 - 4200 + 2\sqrt{2 \cdot 2100^2 + 2100 \cdot 100 \cdot 99}} = \sqrt{-4000 + 2\sqrt{29610000}} \approx 82.963934 < 83,$$
   since $4 \cdot 29610000 = 118{,}440{,}000 < 118{,}570{,}321 = 10889^2 = (83^2 + 4000)^2$, while the upper endpoint is
   $$U(100, 2100) = 1 + \frac{8 \cdot 2100^2}{100^2 \cdot 99} + \frac{4 \cdot 2100}{100} = \frac{1327}{11} \approx 120.636364 > 100.$$
   Hence $k = 83$ already lies inside $[L(100, 2100), U(100, 2100)]$ with $83 \le 100$, so the exact set of natural numbers $k \le 100$ certified by Theorem 7 on a $100$-vertex graph with $2100$ edges is `[83, 100]` rather than `[84, 100]`. (Because `[84, 100] \subset [83, 100]`, Brouwer's bound holds for every $k$ in the printed subinterval `[84, 100]` as well.)
3. **Compiling Lean counterexample** (`Papers/arxiv_2412_12952/DenseExamples.lean`):
   - `Papers.arxiv_2412_12952.dense_interval_fin_hundred_2100_mem_83`
   - `Papers.arxiv_2412_12952.not_dense_interval_fin_hundred_2100_iff_84`
   - `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_2100_erratum_witness` (constructed on a connected, non-edgeless, non-complete, non-star `SimpleGraph (Fin 100)` with $2100$ edges satisfying Theorem 7's strict endpoint condition)
4. **Sharp repaired statements** (`Papers/arxiv_2412_12952/DenseExamples.lean`):
   - `Papers.arxiv_2412_12952.dense_interval_fin_hundred_2100_iff_83`
   - `Papers.arxiv_2412_12952.satisfiesBrouwerBound_fin_hundred_2100`
   - `Papers.arxiv_2412_12952.exists_connected_nondeg_fin_hundred_dense_table_witness`
