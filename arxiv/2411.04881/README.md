# Formalization of *Some results on $\sigma_{t}$-irregularity* (`arXiv:2411.04881v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Slobodan Filipovski, Darko Dimitrov, Martin Knor, and Riste Škrekovski, *Some results on $\sigma_{t}$-irregularity*, `arXiv:2411.04881v1` (https://arxiv.org/abs/2411.04881).

### 1. Equality Characterization in Section 4, Corollary 17 (`main.tex:655-668`)

- **Source statement (`arXiv:2411.04881v1`, Section 4, Corollary 17, `main.tex:655-668`)**:
  For a connected graph $G$ on $n$ vertices and $m$ edges with maximum degree $\Delta$,
  $$\sigma_t(G) \ge \frac{(n\Delta - 2m)^2}{n - 1},$$
  with equality stated to hold if and only if $G$ has one vertex of maximum degree $\Delta$ and the remaining $n - 1$ vertices have degree $\delta = \frac{2m - \Delta}{n - 1}$.
- **Note**:
  Theorem 16 (`main.tex:622-627`) explicitly assumes that $k < n$ vertices have maximum degree $\Delta$ (equivalently, that $G$ is not regular). In Corollary 17, the hypothesis $k < n$ is omitted. While the inequality $\sigma_t(G) \ge \frac{(n\Delta - 2m)^2}{n - 1}$ remains valid for every graph on $n \ge 2$ vertices, on any connected regular graph on $n \ge 2$ vertices one has $2m = n\Delta$, so both $\sigma_t(G)$ and $\frac{(n\Delta - 2m)^2}{n - 1}$ equal $0$, whereas all $n \ge 2$ vertices have maximum degree $\Delta$ ($k = n \ne 1$).
- **Counterexample and adjusted formulation (`Papers/arxiv_2411_04881/MinIrregularity.lean`)**:
  - `Papers.arxiv_2411_04881.cycleGraph_four_counterexample` verifies on the connected $2$-regular $4$-cycle $C_4$ (`SimpleGraph.cycleGraph 4`, $n = 4$, $m = 4$, $\Delta = 2$) that $\sigma_t(C_4) = 0 = \frac{(4 \cdot 2 - 2 \cdot 4)^2}{4 - 1}$ while `maxDegreeCard (SimpleGraph.cycleGraph 4) = 4 ≠ 1`.
  - `Papers.arxiv_2411_04881.Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff` proves the sharp equality characterization on connected graphs of order $n \ge 2$, disjoining `G.IsRegular` with the single-maximum-degree bi-degreed case.
  - `Papers.arxiv_2411_04881.Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff_of_not_isRegular` establishes the paper's single-maximum-degree characterization under `¬ G.IsRegular`.

### 2. Equality Characterization at $n = 1$ in Section 4, Corollary 18 (`main.tex:673-678`)

- **Source statement (`arXiv:2411.04881v1`, Section 4, Corollary 18, `main.tex:673-678`)**:
  For every tree $T$ on $n$ vertices, $\sigma_t(T) \ge 2n - 4$, with equality stated to hold if and only if $T$ is the path $P_n$.
- **Note**:
  While the lower bound $\sigma_t(T) \ge 2n - 4$ holds for every $n \ge 1$ (since $2(1) - 4 = -2 \le 0 = \sigma_t(P_1)$), the closed-form equality characterization $\sigma_t(T) = 2n - 4 \iff T \cong P_n$ fails at $n = 1$: the unique $1$-vertex tree $P_1$ is isomorphic to $P_1$, yet $\sigma_t(P_1) = 0 \ne -2$. (Correspondingly, the proof in `main.tex:680-687` treats $P_n$ as having $\Delta = 2$ and $k = n - 2$.)
- **Counterexample and adjusted formulation (`Papers/arxiv_2411_04881/MinIrregularity.lean` & `Defs.lean`)**:
  - `Papers.arxiv_2411_04881.pathGraph_one_counterexample` proves on `SimpleGraph.pathGraph 1` ($n = 1$) that `(SimpleGraph.pathGraph 1).IsTree` and `Nonempty (SimpleGraph.pathGraph 1 ≃g SimpleGraph.pathGraph (Fintype.card (Fin 1)))` hold while `(SimpleGraph.pathGraph 1).sigmaTotalIrregularity ≠ 2 * (Fintype.card (Fin 1) : ℝ) - 4`.
  - `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree` and `Papers.arxiv_2411_04881.Nontrivial.sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree` explicitly guard the closed-form equality equivalence with `2 ≤ Fintype.card V` / `[Nontrivial V]`.
  - `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_pathGraph_iff_of_isTree` (`Defs.lean`) provides the unconditional equality characterization $T.\sigma_t = P_{|V|}.\sigma_t \iff \mathrm{Nonempty}(T \simeq_g P_{|V|})$ valid for all $n \ge 1$.

## Source & Attribution

- **Title**: *Some results on $\sigma_{t}$-irregularity*
- **Author(s)**: Slobodan Filipovski, Darko Dimitrov, Martin Knor, Riste Škrekovski
- **Copyright**: Copyright © 2024 Slobodan Filipovski, Darko Dimitrov, Martin Knor, Riste Škrekovski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04881 (`arXiv:2411.04881v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2411.04881v1`, *Some results on $\sigma_{t}$-irregularity* by Slobodan Filipovski, Darko Dimitrov, Martin Knor, and Riste Škrekovski, inside `namespace Papers.arxiv_2411_04881` and exported by [Papers/arxiv_2411_04881.lean](Papers/arxiv_2411_04881/).

All definitions, intermediate lemmas, propositions, theorems, corollaries, and counterexamples are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization reuses shared graph-theoretic, irregularity, Turán, energy, and Laplacian Rayleigh carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`SimpleGraph.sigmaTotalIrregularity`, `SimpleGraph.sigmaIrregularity`, `SimpleGraph.degreeVariance`, `SimpleGraph.firstZagrebIndex`, `SimpleGraph.secondZagrebIndex`, `SimpleGraph.forgottenIndex`, `SimpleGraph.IsSplitGraph`, `SimpleGraph.IsCompleteBipartite`, `SimpleGraph.vertexEnergy`, `SimpleGraph.maxLapEigenvalue`, and `SimpleGraph.algebraicConnectivity`).

The two open conjectures in Section 6 (Conjectures 24 and 25) are represented as explicit `Prop` predicates (`TriangleFreeCompleteBipartiteMaxConjecture` and `TreeSigmaTotalBoundConjecture`), accompanied by unconditionally proved small-order and structural special cases. Minor boundary/equality discrepancies in Section 4, Corollaries 17 and 18 are repaired and documented with formal counterexamples (`SimpleGraph.cycleGraph 4` and `SimpleGraph.pathGraph 1`) in `## Formalization Notes`.

## Module Map

- [`Defs.lean`](Papers/arxiv_2411_04881/Defs.lean) (Section 1):
  - Bridges between `SimpleGraph.degreeVariance`, Réti's `irvIndex`, `SimpleGraph.sigmaTotalIrregularity` ($\sigma_t$), `SimpleGraph.sigmaIrregularity` ($\sigma$), Zagreb indices ($M_1, M_2$), and forgotten index ($F$).
  - Proposition 1: $\sigma_t(G) = n M_1(G) - 4m^2$.
  - Propositions 2–3: among $n$-vertex trees, $\sigma_t$ is maximized uniquely by the star $S_n$ and minimized uniquely by the path $P_n$ (with closed form $2n - 4$ for $n \ge 2$).
  - Structural predicates and formulas: `SimpleGraph.completeSplitGraph` (from `PaperLib.Combinatorics.SeagullPacking.CompleteSplit`) with $\sigma_t(S_{a,b}) = ab(b - 1)^2$, finite-part `IsCompleteSplitGraph` (bridged to `SimpleGraph.IsSplitGraph`), finite-part `IsGeneralizedCompleteKPartite`, `IsGeneralizedCompleteMultipartite`, and `maxDegreeCard`.
- [`PreliminaryLemmas.lean`](Papers/arxiv_2411_04881/PreliminaryLemmas.lean) (Section 2):
  - Lemma 4: $\sigma_t(G) = n^2 \mathrm{Var}(G)$ via `seqMean` and `seqVariance`.
  - Lemma 5: strict variance increase under unit spread (and decrease under unit contraction) of sequence entries.
  - Lemma 6: floor and ceiling identities for `splitCriticalRoot` ($j = \frac{1}{8}(5n - 2 - \sqrt{9n^2 - 4n + 4})$ for $n \ge 2$, matching $(n - 1)/4 < j < n/4$).
  - Lemma 7: strengthened AM–GM inequality $2 + \frac{(x - y)^2}{2(x^2 + y^2)} \le \sqrt{x/y} + \sqrt{y/x}$ for $x, y > 0$.
  - Lemma 8: Bhatia–Davis variance inequality $\mathrm{Var}(a) \le (M - \mu)(\mu - m)$ with equality iff every entry lies in $\{m, M\}$.
- [`MaxIrregularity.lean`](Papers/arxiv_2411_04881/MaxIrregularity.lean) (Section 3):
  - Shortest-path edge rotation showing any connected graph with $\Delta(G) < n - 1$ can increase $\sigma_t$ while preserving connectedness, Bhatia–Davis universal-vertex upper bound (`sigmaTotalIrregularity_le_of_universal_count`), and equality characterization (`IsCompleteSplitGraph`).
  - `splitPoly` derivative monotonicity around `splitCriticalRoot`, Ábrego–Bell $M_1$ maximization (`firstZagrebIndex_le_max_qsM1_qcM1`), and Theorem 9: maximum $\sigma_t(G)$ over $n$-vertex graphs (`n ≥ 3`), mod-4 values, and attainment by canonical `SimpleGraph.completeSplitGraph` witnesses $S_{\lceil n/4\rceil, \lfloor 3n/4\rfloor}$ and $S_{\lfloor n/4\rfloor, \lceil 3n/4\rceil}$.
- [`TriangleFreeAndEnergy.lean`](Papers/arxiv_2411_04881/TriangleFreeAndEnergy.lean) (Subsections 3.1–3.2):
  - Proposition 10: sharp upper bound $\sigma_t(G) \le m(n^2 - 4m)$ via spectral Turán (`CliqueFree.sum_sq_degree_le`), with equality characterization by complete bipartite graphs.
  - Small-order triangle-free maxima (`2 ≤ n ≤ 11`, including stars for `n ≤ 9`, $K_{1,9}$ and $K_{2,8}$ at $n=10$, and $K_{2,9}$ at $n=11$).
  - Proposition 11 and Remark 12: maximization of $\sigma_t$ among complete bipartite graphs $K_{a,b}$ at $\lfloor r_-(n)\rfloor, \lceil r_+(n)\rceil$ and $\lceil r_-(n)\rceil, \lfloor r_+(n)\rfloor$, and comparison with $\lfloor n/2 \rfloor \lceil n/2 \rceil$ for `n ≥ 7`.
  - Proposition 13, Arizmendi–Juárez-Romero energy bound (`energy_le_sum_sqrt_degree`), Corollary 14: strengthened McClelland bound $\mathcal{E}(G) \le \sqrt{2mn} - \frac{n\sqrt{\delta}\sigma_t(G)}{4(n^2\Delta^2 + 4m^2)}$, and Remark 15.
- [`MinIrregularity.lean`](Papers/arxiv_2411_04881/MinIrregularity.lean) (Section 4):
  - Theorem 16: $\sigma_t(G) \ge \frac{k(n\Delta - 2m)^2}{n - k}$ for connected graphs with $k < n$ maximum-degree vertices, with sharp equality characterizations.
  - Corollary 17: $\sigma_t(G) \ge \frac{(n\Delta - 2m)^2}{n - 1}$, together with the $C_4$ boundary counterexample (`cycleGraph_four_counterexample`) and amended equality condition (`Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff`).
  - Corollary 18: $\sigma_t(T) \ge 2n - 4$ for $n$-vertex trees, together with the $P_1$ boundary counterexample (`pathGraph_one_counterexample`) and equality characterization iff $T \cong P_n$ for $n \ge 2$ (`[Nontrivial V]`).
  - Theorem 19: edge-transfer decrease lemma and sharp minimum $\sigma_t$ for all non-regular $n$-vertex graphs (`sigmaTotalIrregularity_ge_of_not_isRegular`), giving $n - 1$ for odd $n$ and $2n - 4$ for even $n$, with connected non-regular tightness witnesses for $n \ge 3$ (`oddMinIrregularGraph` and $P_n$).
- [`LaplacianAndConjectures.lean`](Papers/arxiv_2411_04881/LaplacianAndConjectures.lean) (Sections 5–6):
  - Laplacian quadratic form (Eq. (23), distinct from Proposition 23 below) and Fiedler Rayleigh-quotient characterizations of $\mu_n$ and $\mu_2$ (Proposition 20).
  - Spectral bounds comparing $\sigma$ and $\sigma_t$ (Propositions 21–22): $\sigma(G) \le \frac{\mu_n}{n}\sigma_t(G)$ and $\sigma_t(G) \le \frac{n}{\mu_2}\sigma(G)$.
  - Proposition 23: $\sigma(G) = \sigma_t(G)$ iff $G$ is a generalized complete $k$-partite graph, plus bipartite (complete bipartite for irregular bipartite graphs) and tree (star) characterizations.
  - Section 6 open conjectures (`TriangleFreeCompleteBipartiteMaxConjecture`, `TreeSigmaTotalBoundConjecture`) with unconditionally proved cases `2 ≤ n ≤ 7` and `n ≤ 4`, plus path/star identities and inequalities.
