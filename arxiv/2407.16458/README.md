# Large Matchings and Nearly Spanning, Nearly Regular Subgraphs of Random Subgraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sahar Diskin, Joshua Erde, Mihyun Kang, and Michael Krivelevich, *Large matchings and nearly spanning, nearly regular subgraphs of random subgraphs* (`arXiv:2407.16458`).

## Formalization Notes

Formalization notes covering two compiled statements in Sahar Diskin, Joshua Erde, Mihyun Kang, and Michael Krivelevich, *Large matchings and nearly spanning, nearly regular subgraphs of random subgraphs* (`arXiv:2407.16458`, DOI `https://doi.org/10.37236/14036`, `main.tex`) where the literal statement as written does not hold without adjustment, together with compiling Lean 4 counterexamples and adjusted formulations verified under standard Lean axioms.

### 1. Missing Bernstein Linear Term in `Lemma \ref{l: azuma}` (`main.tex:105-110`)

- **Compiled statement**: For `X = (X_1, ..., X_m)` i.i.d. `Ber(p)` and a function `f : {0, 1}^m → ℝ` with coordinatewise bounded differences at most `K`, `Lemma \ref{l: azuma}` asserts
  $$\mathbb{P}[|f(X) - \mathbb{E}[f(X)]| \ge t] \le 2\exp\!\left(-\frac{t^2}{2 K^2 m p}\right)$$
  for every `t ≥ 0`.
- **Note**: Dropping the linear Bernstein denominator term `K * t / 3` renders the bound false for sparse Bernoulli coordinates (`p` small) and moderate `t`.
- **Counterexample (`Papers.arxiv_2407_16458.azuma_lemma_counterexample`, `Errata.lean`; `ProbabilityTheory.exists_bernoulliBoundedDifferences_without_linear_term_fails`, `PaperLib/Probability/Concentration/BernoulliBoundedDifferences.lean`)**:
  Take `m = 1`, `p = 1 / 10`, `K = 1`, `f(x) = if x 0 then 1 else 0`, and `t = 9 / 10`. Every pair of inputs differing in coordinate `0` satisfies `|f(x) - f(x')| ≤ 1`, yet `|f(X) - E[f(X)]| = 9 / 10 ≥ t` whenever `X_0 = 1`, which has probability `1 / 10 > 2 * exp (-81 / 20)`.
- **Repair (`Papers.arxiv_2407_16458.bernoulli_bounded_diff_bernstein`, `Basic.lean`)**:
  Including the standard Bernstein denominator `2 * (K^2 * m * p + K * t / 3)` restores the inequality for all `K ≥ 0`, `m`, `p ∈ [0, 1]`, and `t ≥ 0`, and yields the exact same linear-in-`n` exponential rate needed in the proof of `Theorem \ref{th: matching}` (`large_matching_whp`, `LargeMatching.lean`).

### 2. Missing Vertex-Count Bound in `Theorem \ref{th: general}` (`main.tex:253-255`)

- **Compiled statement**: `Theorem \ref{th: general}` states that for any `d`-regular graph `G` with `d = ω(1)` satisfying `|N(u) ∩ ⋃_{i=1}^k N^i(v)| = O(log d)` for all `v`, `k ≤ log d`, and `u ∈ N^k(v)`, at `p ≥ (log d)^5 / d` with high probability as `d → ∞`, `G_p` contains an induced subgraph `H` with `|V(H)| = (1 - o_d(1)) |V(G)|` and `d_H(v) = (1 ± o_d(1)) d p` for all `v ∈ V(H)`.
- **Note**: Because the statement omits any upper bound on `|V(G)|` as a function of `d`, a union bound over all vertices `v ∈ V(G)` (analogous to lines 232–234 of `main.tex` for `Q^d`) fails when `|V(G)|` is arbitrarily large relative to `d`.
- **Counterexample (`Papers.arxiv_2407_16458.general_theorem_counterexample`, `Errata.lean`)**:
  Given any threshold `d₀ : ℕ`, choose an even `d ≥ max d₀ (2 * 10^26)` (so `(log d)^5 / d ≤ 3 / 4`) and let `ℓ = 2 * ⌊log d⌋ + 3`. By `SimpleGraph.exists_erdos_sachs`, there is a nonempty `d`-regular graph `G₀` on `n₀` vertices with girth at least `ℓ`. Since every vertex of `G₀` has even degree, `exists_balanced_orientation` equips `G₀` with a balanced orientation of out-degree and in-degree `d / 2` at every vertex. Taking its `(2 m)`-fold cyclic lift `G = cyclicLift G₀ dir (2 * m)` on `Fin n₀ × ZMod (2 * m)` preserves `d`-regularity (`cyclicLift_isRegularOfDegree`) and does not decrease girth (`le_egirth_cyclicLift`), so `G` satisfies `|N(u) ∩ ⋃_{i=1}^k N^i(v)| ≤ 1 ≤ log d` uniformly for all `1 ≤ k ≤ log d` (`card_backward_neighbors_le_one_of_le_egirth`). At `p = 3 / 4`, the `m` even edge blocks `cyclicLiftBlockEdges G₀ dir j` (`j : Fin m`) are pairwise disjoint sets of `n₀ * (d / 2)` edges; choosing `m ≥ max 2 (100 * 4^(n₀ * (d / 2)))` ensures that with probability at least `99 / 100`, some even block is completely closed in `G_p`. Whenever an even block is closed, `empty_block_cascade` forces every nonempty subgraph `H ⊆ G_p` to contain a vertex of degree at most `d / 2 < (9 / 16) * d = (1 - 1 / 4) * d * p`, ruling out any `(1 / 4)`-nearly regular spanning subgraph.
- **Repair (`Papers.arxiv_2407_16458.general_nearly_regular_subgraph`, `GeneralGraph.lean`)**:
  Adding an exponential vertex-count bound `|V(G)| ≤ exp (K * d)` for a fixed constant `K ≥ 0` (which holds for `Q^d` and for `t`-dimensional Cartesian products of bounded-order regular graphs mentioned at `main.tex:252`) restores the union bound over `v ∈ V(G)` at step `t = ⌊log d⌋` and establishes the theorem under standard Lean axioms.

## Source & Attribution

- **Title**: *Large Matchings and nearly Spanning, nearly Regular Subgraphs of Random Subgraphs*
- **Author(s)**: Sahar Diskin, Joshua Erde, Mihyun Kang, Michael Krivelevich
- **Copyright**: Copyright © 2026 Sahar Diskin, Joshua Erde, Mihyun Kang, Michael Krivelevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16458 (`arXiv:2407.16458v1`); DOI: https://doi.org/10.37236/14036; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem and proof is formalized inside `namespace Papers.arxiv_2407_16458` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

- **Compiled results covered (`main.tex`)**:
  - `Theorem \ref{th: matching}` (`main.tex:78-80`) → `large_matching_whp` (`LargeMatching.lean`).
  - `Theorem \ref{th: induced}` (`main.tex:86-88`) → `induced_nearly_regular_hypercube` (`HypercubeSubgraph.lean`).
  - `Lemma \ref{l: chernoff}` (`main.tex:97-102`) → `chernoff_binomial_abs_sub_gt_le` (`Basic.lean`).
  - `Lemma \ref{l: azuma}` (`main.tex:105-110`) → repaired via Bernstein bounded-differences `bernoulli_bounded_diff_bernstein` (`Basic.lean`), with a counterexample to the stated denominator in `azuma_lemma_counterexample` (`Errata.lean`; see `## Formalization Notes`).
  - `Equation \eqref{e:cubestructure}` (`main.tex:169-174`) → `hypercube_sphere_neighbor_card` (`Basic.lean`).
  - `Claim \ref{c: helping lemma}` (`main.tex:177-179`) → `helping_claim_hypercube` (`PruningProcess.lean`), generalized to all `k ∈ [1, τ]` (and clarifying the `A_{t-{i+1}}` index notation to `A_{t-(i+1)}` for `S_{i+1}` in the proof of `\ref{l: key lemma}`).
  - `Lemma \ref{l: key lemma}` (`main.tex:161-166`) → `key_lemma_hypercube` (`PruningProcess.lean`).
  - `Equation \eqref{e:pvinAt}` (`main.tex:204-206`) → `prob_mem_pruneSet_le` (`HypercubeSubgraph.lean`).
  - `Theorem \ref{th: general}` (`main.tex:253-255`) → repaired via exponential vertex-count bound `|V(G)| ≤ exp (K * d)` in `general_nearly_regular_subgraph` (`GeneralGraph.lean`), with a counterexample to the unbounded-order statement in `general_theorem_counterexample` (`Errata.lean`; see `## Formalization Notes`).
- **Non-theorem prose**: Section 3's open-ended `Question` (`main.tex:258-260`) and speculative remark on the matching defect set (`main.tex:262`) are discussion items outside the theorem/lemma statements.

## Module Structure

- `Papers/arxiv_2407_16458.lean`: Root export module re-exporting all six submodules.
- `Papers/arxiv_2407_16458/Basic.lean`: Binomial Chernoff inequalities, Bernstein bounded-differences specialization, bond-percolation degree laws and independent-set degree independence, and hypercube sphere neighbor counts.
- `Papers/arxiv_2407_16458/LargeMatching.lean`: High-degree vertex and bad-edge pruning (`highDegreeVerts`, `badEdges`, `prunedGraph`) and Vizing-based proof of `large_matching_whp`.
- `Papers/arxiv_2407_16458/PruningProcess.lean`: Iterative vertex-pruning setup (`tau`, `deltaStep`, `pruneSet`, `pruneCumul`, `pruneActive`, `pruneSubgraph`, `totalPruned`), observations (i)–(ii), `helping_claim_hypercube`, and `key_lemma_hypercube`.
- `Papers/arxiv_2407_16458/HypercubeSubgraph.lean`: Hypercube distance-sphere independence and size bounds, `prob_mem_pruneSet_le`, and `induced_nearly_regular_hypercube`.
- `Papers/arxiv_2407_16458/GeneralGraph.lean`: Extended-distance spheres (`edistSphere`), backward-degree condition (`HasLogBackwardDegree`), greedy independent-set extraction, generalized pruning lemmas (`helping_claim_general`, `key_lemma_general`), and repaired `general_nearly_regular_subgraph`.
- `Papers/arxiv_2407_16458/Errata.lean`: Counterexamples `azuma_lemma_counterexample` and `general_theorem_counterexample` (using balanced Eulerian orientations and cyclic lifts of Erdős–Sachs graphs).
- Reusable library dependency added: `PaperLib/Probability/Concentration/BernoulliBoundedDifferencesExt.lean` (paper-independent Bernstein bounded-differences inequality on finite Bernoulli product measures, verified under standard Lean axioms).
