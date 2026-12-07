# Nonlinear Identifiability of Directed Acyclic Graphs with Partial Excitation and Measurement

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2409.03559v1` (*Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement*, submitted `2024-09-05`), exported via [`Papers/arxiv_2409_03559.lean`](Papers/arxiv_2409_03559/).

## Formalization Notes

The notes below record the statement discrepancy encountered while formalizing `arXiv:2409.03559v1` (*Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement*, submitted `2024-09-05`, `arXiv.tex`).

### 1. Remark 1 (`arXiv.tex:510–512`): Removing an Excited-and-Measured Sink from $\mathcal{N}^m$

- **Source statement**: In Section 4 (`Remark 1: Patterns with N^{m,e} > n`, `arXiv.tex:510–512`), the paper writes that if a DAG is identifiable under $(\mathcal{N}^e, \mathcal{N}^m)$ with $N^{m,e} > n$ and $\ell \in \mathcal{N}^e \cap \mathcal{N}^m$, then it remains identifiable under the reduced pattern $\hat{\mathcal{N}}^e = \mathcal{N}^e$, $\hat{\mathcal{N}}^m = \mathcal{N}^m \setminus \{\ell\}$.
- **Counterexample when $\ell$ is a sink**: Consider the 2-vertex directed edge $G = (\{0, 1\}, \{(0, 1)\})$ (`0 → 1`) with delays $m \equiv 1$ and identification pattern $P = (\{0, 1\}, \{1\})$. All standing assumptions hold ($G$ is a weakly connected DAG, source `0` is excited, sink `1` is measured, every vertex lies in $\mathcal{N}^e \cup \mathcal{N}^m$, and $N^{m,e} = 3 > 2$), node `1` lies in $\mathcal{N}^e \cap \mathcal{N}^m$, and $G$ is uniformly identifiable in $\mathcal{F}_{Z,NL}$ under $P$ (`ioMap_def` at sink `1` recovers $f_{1,0}(x)$ directly via constant excitation $u_0 \equiv x, u_1 \equiv 0$). Removing sink `1` from $\mathcal{N}^m$ produces $\hat{P} = (\{0, 1\}, \emptyset)$ with zero measured nodes, under which `f(x) = x^3` and `f'(x) = 2 x^3` cannot be distinguished (`finTwo_remark_sink_counterexample` in `FullMeasurement.lean`).
- **Sharp resolution formalized**:
  1. **Non-sink case (`networkIdentifiable_erase_measured_of_not_isSink`)**: Whenever $\ell \in \mathcal{N}^e \cap \mathcal{N}^m$ is *not* a sink (so sink measurement is preserved), removing $\ell$ from $\mathcal{N}^m$ preserves uniform identifiability in $\mathcal{F}_{Z,NL}$.
  2. **Sink case (`networkIdentifiable_erase_excited_of_isSink`)**: Whenever $\ell \in \mathcal{N}^e \cap \mathcal{N}^m$ *is* a sink, removing $\ell$ from $\mathcal{N}^e$ leaves every causal input–output map `ioMap` unchanged (`ioMap_erase_of_isSink`) and preserves network identifiability in every function class.
  3. **Action-count reduction (`exists_reduced_pattern_of_card_lt_numActions`)**: For every weakly connected DAG with $N^{m,e} > n$, there exists $\ell \in \mathcal{N}^e \cap \mathcal{N}^m$ whose erasure (from $\mathcal{N}^m$ when $\ell$ is not a sink, and from $\mathcal{N}^e$ when $\ell$ is a sink) reduces $N^{m,e}$ by $1$ while preserving source excitation, sink measurement, vertex coverage, and identifiability in $\mathcal{F}_{Z,NL}$.

## Source & Attribution

- **Title**: *Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement*
- **Author(s)**: Renato Vizuete, Julien M. Hendrickx
- **Copyright**: Copyright © 2024 Renato Vizuete, Julien M. Hendrickx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03559 (`arXiv:2409.03559v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, proposition, and concrete witness in `Papers.arxiv_2409_03559`—including the cited external results used in the paper's proofs (`[Vizuete–Hendrickx 2023, Prop. 1 & Thm. 2]`, `[Vizuete–Hendrickx 2024, Lemmas 4–5]`, `[Hendrickx–Gevers–Bazanella 2019, Prop. V.1]`, `[Laczkovich–Sós 2017, Thm. 2.35]`, and `[Krantz–Parks 2002]`)—is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Standing graph convention**: Weakly connected DAGs with non-empty edge sets carry at least two vertices (`[Nontrivial V]`), made explicit in the necessary-condition and tree characterizations in `Necessary.lean` and `Trees.lean`.
- **Statement discrepancy (Remark 1)**: Section 4, Remark 1 (`arXiv.tex:510–512`) asserts that when $N^{m,e} > n$, removing an excited-and-measured vertex $\ell \in \mathcal{N}^e \cap \mathcal{N}^m$ from $\mathcal{N}^m$ preserves identifiability; this holds for every non-sink (`networkIdentifiable_erase_measured_of_not_isSink`), while for a sink vertex $\ell$ it can fail (witnessed by `finTwo_remark_sink_counterexample`) and identifiability is instead preserved by removing $\ell$ from $\mathcal{N}^e$ (`networkIdentifiable_erase_excited_of_isSink`). See `## Formalization Notes`.

## Module & Result Index

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2409_03559/Model.lean) | Sec. 2 (Eqs. (1)–(2), Defs. 1–5, Ass. 1) | `evalOutput`, `ioMap`, `IsTrajectory`, `trajectoryAt`, `IdentificationPattern`, `IdentificationPattern.numActions`, `measuredFunctions`, `EdgeInClass`, `NonzeroOnEdges`, `EdgeIdentifiableAt`, `NetworkIdentifiableAt`, `EdgeIdentifiable`, `NetworkIdentifiable`, `PureNonlinear`, `pureNonlinear_iff_not_exists_mul`, `finThree_chain_networkIdentifiable_witness` |
| [`Necessary.lean`](Papers/arxiv_2409_03559/Necessary.lean) | Sec. 3 (Lemma 1, Prop. 1, $N^{m,e} \ge n$) | `lemma_sinks_sources`, `lemma_sinks_sources_at`, `prop_excite_measure`, `prop_excite_measure_at`, `card_le_numActions_of_networkIdentifiable`, `necessary_pattern_conditions_of_networkIdentifiable`, `finThree_chain_necessary_patterns_witness` |
| [`FullMeasurement.lean`](Papers/arxiv_2409_03559/FullMeasurement.lean) | Sec. 3 (Prop. 2), Sec. 4 (Prop. 3, Lemmas 2–3, Remark 1) | `lemma_removal_node`, `lemma_auxiliary`, `ioMap_eq_forall_of_measuredFunctions_eq`, `networkIdentifiableAt_iff_withFullMeasurement`, `prop_full_measurement_equivalence`, `networkIdentifiable_erase_measured_of_not_isSink`, `networkIdentifiable_erase_excited_of_isSink`, `exists_reduced_pattern_of_card_lt_numActions`, `finTwo_remark_sink_counterexample`, `fullExcitation_sinksMeasured_networkIdentifiable`, `exists_pattern_numActions_eq_card_networkIdentifiable` |
| [`Trees.lean`](Papers/arxiv_2409_03559/Trees.lean) | Sec. 5.1 (Prop. 4, symmetry) | `networkIdentifiable_of_isOrientedTree`, `prop_trees_partial_at`, `prop_trees_partial`, `prop_trees_partial_of_numActions_eq_card`, `prop_trees_fullMeasurement_iff_sources_excited`, `prop_trees_fullExcitation_iff_sinks_measured`, `sourcesExcitedPattern`, `sourcesExcited_nonSourcesMeasured_networkIdentifiable`, `orientedPath_four_partial_patterns_witness`, `inStar_three_partial_patterns_witness` |
| [`NetworkMatrix.lean`](Papers/arxiv_2409_03559/NetworkMatrix.lean) | Sec. 5.2 (Fig. 2, Eqs. (6)–(8), $J_G(v)$, $T_G(v)$, Def. 6, Ass. 2) | `steadyStateExc`, `analyticOnNhd_steadyStateExc`, `nonlinearNetworkMatrix`, `transferMatrix`, `fderiv_steadyStateExc_toMatrix`, `GenericNetworkMatrix`, `genericNetworkMatrix_iff_forall_isSupportedOn_rank_le`, `exists_fderiv_steadyStateExc_submatrix_surjective_of_generic`, `walkDelay`, `HasAlignedDelays`, `ioMap_eq_sum_steadyStateExc_of_hasAlignedDelays`, `hasAlignedDelays_of_layered`, `figTwoMultipartite_hasAlignedDelays_witness`, `figThreeDAG_unidentifiable_not_genericNetworkMatrix_witness` |
| [`DAGIdentifiability.lean`](Papers/arxiv_2409_03559/DAGIdentifiability.lean) | Sec. 5.3 (Def. 7, Lemma 4, Thm. 1) | `HasDisjointPathsFromExcited`, `hasDisjointPathsFromExcited_of_inNeighbors_excited`, `lemma_mapping`, `range_mem_nhds_of_analyticOnNhd_surjective`, `thm_DAG`, `thm_DAG_of_numActions_eq_card`, `finThree_chain_thm_DAG_witness` |
| [`Witnesses.lean`](Papers/arxiv_2409_03559/Witnesses.lean) | Sec. 5.2–5.3 (Figs. 3, 5, 6; Exs. 1–2) | `pureNonlinear_pow_nine`, `figThreeDAG_ex_particular_choice_witness`, `figFiveDiamond_ex_counterexample_witness`, `figSixDigraph`, `figSixDAG_identifiable_witness` |

## Reusable Infrastructure

- [`PaperLib/Analysis/Analytic/ShiftUniqueness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Analytic/ShiftUniqueness.lean): derivative and formal Taylor-series characterizations of non-affine real- and complex-analytic functions together with local and connected-domain translation rigidity (`AnalyticOnNhd.eq_of_shift_eq_add`).
- [`PaperLib/Combinatorics/Network/NeumannInvertible.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Network/NeumannInvertible.lean): finite Neumann series, transfer-matrix path expansions, symbolic Lindström–Gessel–Viennot minor nonvanishing, maximal generic rank, and positive real valuation witnesses on finite acyclic digraphs.
