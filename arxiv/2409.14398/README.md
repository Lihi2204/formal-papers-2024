# Minimum degree $k$ and $k$-connectedness usually arrive together

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Sahar Diskin and Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually
arrive together* (`arXiv:2409.14398v2`).

## Formalization Notes

All statements in the source paper are formalized faithfully under standard Lean axioms with zero
`sorry`s. Two implicit conventions in the source paper are made explicit in the Lean statements:

- **Explicit divisibility conditions in Theorem 2 (`theorem_tight`)**: In the remark immediately
  following Theorem 2, the authors note that suitable parity/divisibility assumptions on $n$ and $d$
  are left implicit in the theorem statement. In the Section 4 host-graph construction, the base
  expander has order $N = n / (d + 2)$ and degree $d_1 = \frac{10}{19} d$, with a matching of size
  $(d - d_1) / 2 = \frac{9}{38} d$ removed from each $(d + 1)$-clique. Accordingly,
  `Papers.arxiv_2409_14398.theorem_tight` states the divisibility conditions `38 ∣ d m` and
  `(d m + 2) ∣ n m` explicitly (jointly inhabited and witnessed by
  `exists_nontrivial_tightGraph_witness`).
- **Subpolynomial growth in Proposition 3.1 (`proposition_sufficient`)**: The source statement
  assumes that $\phi$ tends "arbitrarily slowly to infinity with $n$." The formalization
  `Papers.arxiv_2409_14398.proposition_sufficient` makes this quantitative via
  `Tendsto φ atTop atTop` together with the subpolynomial growth condition
  `∀ δ > 0, ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ` (i.e., $\phi \le n^\delta$
  eventually for every $\delta > 0$).

## Source & Attribution

- **Title**: *Minimum degree $k$ and $k$-connectedness usually arrive together*
- **Author(s)**: Sahar Diskin, Anna Geisler
- **Copyright**: Copyright © 2024 Sahar Diskin, Anna Geisler (`arXiv:2409.14398v2` preprint; published in *Discrete Mathematics*, 2025; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14398 (`arXiv:2409.14398v2`, September 2024); subsequently published in *Discrete Mathematics* (2025), DOI: https://doi.org/10.1016/j.disc.2025.114453
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, claim, and proof argument in the compiled source
(`main.tex`) is formalized unconditionally under standard Lean
axioms, with no `sorry`s and no additional axioms:

- **Section 1 & 2 (Preliminaries)**: tree-counting bound (Lemma 2.1), percolated matching lemma
  (Lemma 2.2), deterministic hitting-time inequalities, and $k$-connectivity of expanding host
  graphs.
- **Section 3 (Proof of Theorem 1)**: threshold parameterization and the $dp = O(\log n)$ bound
  (Equation (1)), sprinkling parameter decomposition, non-adjacency of low-degree vertices
  (Lemma 3.2), second-moment existence of isolated vertices, absence of intermediate components
  (Lemma 3.3), single-partition high-degree sprinkling merge, union bound over vertex cuts and
  partitions, Proposition 3.1, and Theorem 1.
- **Section 4 (Proof of Theorem 2)**: base regular edge-expander construction at arbitrary
  density, clique-minus-matching blow-up host graph $G$, global $1/10$-edge-expansion (Claim 4.1),
  local $(1 - \varepsilon) d$-edge-expansion up to order $\varepsilon d / 3$ (Claim 4.2),
  connectivity of $G$, threshold separation between $\delta(G_p) \ge 1$ and connectivity, and
  Theorem 2 (making explicit the parity/divisibility conditions $38 \mid d$ and $(d + 2) \mid n$
  noted in the remark following Theorem 2 in the source).
- **Hypercube Application (Section 1 remark)**: Harper/Hart edge-isoperimetric inequality for the
  binary hypercube $Q^d$ and direct instantiation of Theorem 1 on the hypercube sequence $Q^m$,
  confirming joint inhabitability of all hypotheses on a canonical regular graph family.

## Module Map

All declarations live in `namespace Papers.arxiv_2409_14398` and are re-exported by
`Papers/arxiv_2409_14398.lean`.

| Module | Source section | Key declarations |
| --- | --- | --- |
| `Papers/arxiv_2409_14398/Preliminaries.lean` | Sections 1–2 (Lemmas 2.1–2.2) | `ncard_rootedSubtrees_le_exp_mul_pow_of_regular`, `exists_delta_bondMeasure_exists_matching_ge`, `isVertexConnected_of_global_and_local_expansion` |
| `Papers/arxiv_2409_14398/TightHostGraph.lean` | Section 4 (host graph construction) | `exists_regular_edgeExpander_any_density`, `tightGraph`, `isRegularOfDegree_tightGraph` |
| `Papers/arxiv_2409_14398/TightExpansion.lean` | Section 4 (Claims 4.1 & 4.2) | `tightGraph_global_expansion`, `tightGraph_local_expansion`, `connected_tightGraph` |
| `Papers/arxiv_2409_14398/TightThreshold.lean` | Section 4 (Theorem 2) | `tightThresholdProb`, `bondMeasure_real_tightGraph_separation_ge`, `theorem_tight` |
| `Papers/arxiv_2409_14398/SufficientThreshold.lean` | Section 3 (Equation (1), $dp = O(\log n)$, sprinkling, binomial tails) | `thresholdProb`, `mul_thresholdProb_le_log`, `sprinkling_thresholdProb_params`, `binomial_tail_le_exp_mul_pow` |
| `Papers/arxiv_2409_14398/SufficientDistance.lean` | Section 3 (Lemma 3.2, isolated vertices) | `tendsto_bondMeasure_no_adj_lt_degree`, `tendsto_bondMeasure_no_two_lt_degree_neighbors`, `tendsto_bondMeasure_exists_isolated` |
| `Papers/arxiv_2409_14398/SufficientGap.lean` | Section 3 (Lemma 3.3, core components) | `tendsto_bondMeasure_gap`, `tendsto_bondMeasure_highDeg_components_large` |
| `Papers/arxiv_2409_14398/SufficientSprinkling.lean` | Section 3 (single-partition sprinkling bridge) | `starOpenConst`, `sufficientC`, `crossEdges`, `bondMeasure_real_no_highDeg_bridge_le` |
| `Papers/arxiv_2409_14398/SufficientMerge.lean` | Section 3 (core connectivity & union bound) | `isVertexConnected_highDeg_of_bridges`, `isVertexConnected_subset_highDeg`, `bondMeasure_real_sprinkling_merge_bad_le` |
| `Papers/arxiv_2409_14398/SufficientTheorem.lean` | Section 3 (Proposition 3.1 & Theorem 1) | `proposition_sufficient`, `theorem_sufficient` |
| `Papers/arxiv_2409_14398/HypercubeCorollary.lean` | Section 1 (hypercube $Q^d$ application) | `hypercubeGraph_edgeBoundary_ge`, `theorem_sufficient_hypercube` |
