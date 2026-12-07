# Investigation of Triangle Counts in Graphs Evolved by Uniform Clustering Attachment

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. M. Markovich and M. Vaičiulis, *"Investigation of triangle counts in graphs evolved by uniform clustering attachment"* (`arXiv:2401.11548v1`).

## Formalization Notes

All references below are to `arXiv:2401.11548v1` (N. M. Markovich and M. Vaičiulis, *"Investigation of triangle counts in graphs evolved by uniform clustering attachment"*). Every statement discrepancy noted below has a machine-checked counterexample or boundary witness in `Papers.arxiv_2401_11548` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proof of Lemma 1: Active-Edge Count Formula `#(Ẽ₁ ∩ E₁) = #Ṽ₁ + 1`

- **Source statement**: In the proof of Lemma 1, the preprint states that when `#Ṽ₁ > 3`, the active graph with the minimum number of edges consists of `#Ṽ₁ - 2` triangles sharing one common edge and therefore satisfies `#(Ẽ₁ ∩ E₁) = #Ṽ₁ + 1`.
- **Note**: For general finite initial graphs `G₁` (including connected graphs), `#(Ẽ₁ ∩ E₁)` need not equal `#Ṽ₁ + 1` when `#Ṽ₁ > 3`, because the active subgraph `G₁[Ṽ₁]` need not consist of `#Ṽ₁ - 2` triangles sharing a common edge. For instance, two disjoint triangles (`twoTrianglesGraph` on `6` vertices) or two triangles connected by an inactive bridge edge (`connectedTwoTrianglesGraph` on `7` vertices) have `#Ṽ₁ = 6 > 3` and `#(Ẽ₁ ∩ E₁) = 6 ≠ 7 = #Ṽ₁ + 1`, since the bridge edge participates in zero triangles and is therefore inactive.
- **Formalized resolution & counterexamples**:
  - `ca_lem0_erratum_counterexamples` (`TriangleBirthAsymptotics.lean`) proves that both the disconnected two-triangle graph (`twoTrianglesGraph` on `Fin 6`) and the connected bridged two-triangle graph (`connectedTwoTrianglesGraph` on `Fin 7`) satisfy `#Ṽ₁ = 6 > 3` and `#(Ẽ₁ ∩ E₁) = 6 ≠ 7 = #Ṽ₁ + 1`.
  - The downstream bounds in Eq. (16) (in the proof of Lemma 1) and Corollary 2 only require `#(Ẽ₁ ∩ E₁) > #Ṽ₁ - 1`, which holds for every finite graph with at least one triangle (`card_activeVertexFinset_sub_one_lt_card_inter_edgeFinset` in `ClusteringAttachment.lean`, `ca_lem0_active_handshaking_ae` in `TriangleBirthAsymptotics.lean`).

### 2. Lemma 2 (Eq. (17)): Boundary Equality at `n = 2` on `K₃`

- **Source statement**: Lemma 2 (Eq. (17)) states the strict inequality `P(B_n | B_1 ∩ … ∩ B_{n-1}) < P(B_n)` for all `n ≥ 2`.
- **Note**: When `n = 2` and `G₁` is a single triangle `K₃` (`#Ṽ₁ = 3`, `#(Ẽ₁ ∩ E₁) = 3`), the first step always creates a triangle (`P(B₁) = p₁(G₁) = 1`), so conditioning on `B₁` does not change the event probability:
  `P(B₂ | B₁) = p₂(G₁) = 5 / 6` and `P(B₂) = p₁(G₁) p₂(G₁) + (1 - p₁(G₁)) p₁(G₁) = 5 / 6`.
- **Formalized resolution & witness**:
  - `ca_lem2_erratum_equality_at_two` (`TriangleBirthAsymptotics.lean`) proves `P(B₂ | B₁) = 5 / 6` and `P(B₂) = 5 / 6` on `triangleInitialGraph` (`K₃`).
  - `ca_lem2_cond_le_prob` proves non-strict inequality `P(B_n | B_1 ∩ … ∩ B_{n-1}) ≤ P(B_n)` for all `n ≥ 2`, and `ca_lem2_cond_lt_prob` proves strict inequality for all `n ≥ 2` whenever `n ≥ 3` or `G₁[Ṽ₁]` is incomplete.

### 3. Proof of Lemma 4 (Eq. (21)): Missing Normalization Factor `1 / P(B_n)` in Conditional Expansion

- **Source statement**: In the proof of Lemma 4, Eq. (21) expands `P(B_{n+k} | B_n)` as a sum of cylinder probabilities without dividing by `P(B_n)`.
- **Note**: For `n = 1, k = 2` on `quadDiagGraph` (`K₄` minus one edge, `#Ṽ₁ = 4`, `#(Ẽ₁ ∩ E₁) = 5`), `P(B₁) = 5 / 6 ≠ 1`; the unnormalized sum in Eq. (21) evaluates to `113 / 180`, whereas the true conditional probability `P(B₃ | B₁)` equals `63 / 100`.
- **Formalized resolution & witness**:
  - `ca_lem4_erratum_counterexample` (`TriangleBirthAsymptotics.lean`) verifies `rhsUnnorm = 113 / 180`, `condTrue = 63 / 100`, `P(B₃ | B₁) = condTrue` under `caTrajMeasure quadDiagGraph`, and `rhsUnnorm ≠ condTrue`.
  - The conclusion of Lemma 4 (`P(B_u ∩ B_v) ≤ P(B_u) P(B_v)` for all `1 ≤ u ≠ v`) holds unconditionally and is proved in `ca_lem4_pairwise_neg_corr` via the exact marginal recursion `caIterProb` (`BirthCorrelation.lean`).

### 4. Proof of Theorem 1 / Corollary 2 (Eq. (26)): Boundary Equality at `#Ṽ₁ = 3`

- **Source statement**: Eq. (26) writes the strict inequality
  `(#(Ẽ₁ ∩ E₁) + 2(n - 1)) / (n #Ẽ₁ + (n - 1)(n - 2)/2) < p_n(G₁)` for `n ≥ 3`.
- **Note**: When `#Ṽ₁ = 3` (`#Ẽ₁ = 3`), `#Ẽ₁ = #Ṽ₁ = 3`, so both sides are identically equal to `(#(Ẽ₁ ∩ E₁) + 2(n - 1)) / (3n + (n - 1)(n - 2)/2)` for every `n ≥ 1`.
- **Formalized resolution & witness**:
  - `ca_c11a_erratum_equality_on_triangle` (`TriangleBirthAsymptotics.lean`) verifies equality for all `n ≥ 1` when `#Ṽ₁ = 3`.
  - `ca_c11a_le` proves non-strict inequality for all `n ≥ 3`, and `ca_c11a_strict_of_four_le` proves strict inequality for all `n ≥ 3` whenever `#Ṽ₁ ≥ 4`. Since the subsequent bound `ln(n - 1) < ∑_{j=1}^{n-1} 1 / j` (`log_add_one_lt_sum_Icc_one_div`) is strict for every `n ≥ 2`, Corollary 2 (`ca_cor_expectation_totalTriangles_gt_log`) holds strictly for all `n ≥ 2` and all `#Ṽ₁ ≥ 3`.

### 5. Section 6, Algorithm 1: Square-Root Subscript Typo `#Ẽ_{n+1}`

- **Source statement**: In Section 6 (*Monte-Carlo simulation*), the urn-replenishment rule in the text adds `2` white balls and `(1/2)(1 + √(1 + 8 #Ẽ_n)) - 2` black balls upon a white draw (so `#Ẽ_{n+1} = #Ẽ_n + #Ṽ_n`), whereas Algorithm 1 writes
  `#Ẽ_{n+1} := #(Ẽ_n ∩ E_n) + #(Ẽ_n \ (Ẽ_n ∩ E_n)) + (1/2)(1 + √(1 + 8 #Ẽ_{n+1}))`
  with `#Ẽ_{n+1}` instead of `#Ẽ_n` inside the square root on the right-hand side.
- **Note**: Substituting `#Ẽ_{n+1}` into the right-hand side makes the update self-referential and shifts the added active-vertex count from `#Ṽ_n` to `#Ṽ_{n+1} = #Ṽ_n + 1`; on `K₃` (`#Ṽ₁ = 3`, `#Ẽ₁ = 3`, `#Ẽ₂ = 6`), using `#Ẽ_n = 3` gives `3 + (1/2)(1 + √(1 + 8 · 3)) = 6 = #Ẽ₂`, whereas substituting `#Ẽ_{n+1} = 6` gives `3 + (1/2)(1 + √(1 + 8 · 6)) = 7 ≠ 6`.
- **Formalized resolution & witness**:
  - `urn_subscript_typo_counterexample` (`PolyaUrnSimulation.lean`) verifies on `triangleInitialGraph` (`K₃`) that the `#Ẽ_n` formula evaluates to `6 = #Ẽ₂`, whereas the `#Ẽ_{n+1}` formula evaluates to `7 ≠ 6`.
  - `caUrnStepPMF_eq_map_caStepPMF` (`PolyaUrnSimulation.lean`) proves that with `#Ẽ_n` (`caUrnStepWhite`), the pushforward of `caStepPMF` under `caUrnAt (k + 2)` equals `caUrnStepPMF` identically.

## Source & Attribution

- **Title**: *Investigation of triangle counts in graphs evolved by uniform clustering attachment*
- **Author(s)**: N. M. Markovich, M. Vaičiulis
- **Copyright**: Copyright © 2024 N. M. Markovich, M. Vaičiulis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11548 (`arXiv:2401.11548v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, Pólya–Eggenberger urn coupling identities, and formalization notes counterexamples from `arXiv:2401.11548v1` are formalized in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations in this formalization are scoped inside `namespace Papers.arxiv_2401_11548` and built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.vertexClusteringCoeff`, `SimpleGraph.triangleCountAt`, `PMF`, `ProbabilityTheory.Kernel.traj`, `ProbabilityTheory.cond`, `ProbabilityTheory.IsPairwiseQuasiIndepSet`).

## Module Structure

- [`ClusteringAttachment.lean`](Papers/arxiv_2401_11548/ClusteringAttachment.lean): Clustering attachment functions (`IsValidAttachmentFun`, `IsZeroAtZeroPosOnIoc`, `powerAttachmentFun`, `uniformAttachmentFun`), vertex triangle counts (`vertexTriangleCount`), active vertex and pair sets (`activeVertexFinset`, `caActiveVertices`, `caActiveCompleteEdges`, `caActiveEdges`), one-step attachment evolution (`caAppendStep`), and initial graph witnesses (`triangleInitialGraph`, `quadDiagGraph`, `twoTrianglesGraph`, `connectedTwoTrianglesGraph`).
- [`TrajectoryMeasure.lean`](Papers/arxiv_2401_11548/TrajectoryMeasure.lean): Successive without-replacement sampling PMF (`successiveSamplePMF`), Markov transition kernel (`caTransitionKernel`), Ionescu–Tulcea trajectory measure (`caTrajMeasure`), and almost-sure feasibility and edge-count invariants.
- [`StepProbability.lean`](Papers/arxiv_2401_11548/StepProbability.lean): Analytical properties of the conditional birth probability `caStepProb`, harmonic-series lower bound (`sum_caStepProb_gt_log`), series divergence (`not_summable_caStepProb`), and pairwise negatively correlated second Borel–Cantelli lemma (`measureReal_limsup_eq_one_of_pairwise_neg_corr`).
- [`BirthCorrelation.lean`](Papers/arxiv_2401_11548/BirthCorrelation.lean): Pure-birth cylinder law (`HasPureBirthCylinderLaw`), exact marginal recursion (`caIterProb`), conditional birth probabilities, pairwise negative correlation (`pairwise_neg_corr`), and almost-sure infinite recurrence.
- [`UniformTriangleGrowth.lean`](Papers/arxiv_2401_11548/UniformTriangleGrowth.lean): `1`-indexed trajectory observables (`caGraphAt`, `caActiveVerticesAt`, `caActiveCompleteEdgesAt`, `caActiveEdgesAt`, `caTotalTrianglesAt`, `caBirthEvent`), uniform pair sampling (`caPairPMF`, Proposition 1), valid trajectory invariants (`ValidCATraj`, `validCATraj_cumulative_counts`), and one-step birth probability (`caStepPMF_birthSet_real`).
- [`TriangleBirthAsymptotics.lean`](Papers/arxiv_2401_11548/TriangleBirthAsymptotics.lean): Finite-horizon Markov bridge (`hasPureBirthCylinderLaw_caBirthEvent`), Lemmas 1–4 (`ca_lem0_*`, `ca_lem2_*`, `ca_lem3_borel_cantelli`, `ca_lem4_pairwise_neg_corr`), Theorem 1 (`ca_main_totalTriangles_tendsto_atTop_ae`), Corollaries 1–2 (`ca_cor0_card_activeVertices_tendsto_atTop_ae`, `ca_cor_expectation_totalTriangles_gt_log`, `ca_c11a_le`, `ca_c11a_strict_of_four_le`), non-vacuity theorems, and formalization notes counterexamples.
- [`PolyaUrnSimulation.lean`](Papers/arxiv_2401_11548/PolyaUrnSimulation.lean): Exact two-color Pólya–Eggenberger urn coupling (`UrnState`, `caUrnStepPMF_eq_map_caStepPMF`), Algorithm 1 subscript-shift counterexample (`urn_subscript_typo_counterexample`), and Table 1 complete-graph `K₃`/`K₁₇`/`K₅₁` triangle counts from Section 6.

## Main Results

| Source Reference (`arXiv:2401.11548v1`) | Lean Declaration (`Papers.arxiv_2401_11548.*`) | Summary |
|:--- |:--- |:--- |
| Proposition 1, Eqs. (11) and (12) | `caPairPMF_apply_mem_active`, `caPairPMF_sum_active_edges_eq` | Uniformity of `W_n` on `Ẽ_n` and `P(W_n ∈ Ẽ_n ∩ E_n) = #(Ẽ_n ∩ E_n) / #Ẽ_n` |
| Eqs. (22), (23), and (24) | `caTotalTrianglesAt_sub_init_ae`, `caCardActiveVerticesAt_sub_init_ae`, `caTotalTrianglesAt_eq_card_active_ae` | Almost-sure cumulative birth-indicator identities for `Δ_n` and `#Ṽ_n` |
| Lemma 1, Eqs. (14)–(16) | `ca_lem0_stepProb_pos`, `ca_lem0_stepProb_strictAnti`, `ca_lem0_active_handshaking_ae` | Positivity, strict monotonicity of `p_n(G_k)`, and `#Ṽ_k - 1 < #(Ẽ_k ∩ E_k)` a.s. |
| Lemma 2, Eq. (17) | `ca_lem2_cond_le_prob`, `ca_lem2_cond_lt_prob` | `P(B_n | B_1 ∩ … ∩ B_{n-1}) ≤ P(B_n)` (strict for `n ≥ 3` or incomplete `G₁[Ṽ₁]`) |
| Lemma 3 | `ca_lem3_borel_cantelli` | Pairwise negatively correlated second Borel–Cantelli lemma |
| Lemma 4, Eq. (18) | `ca_lem4_pairwise_neg_corr` | Pairwise negative correlation `P(B_u ∩ B_v) ≤ P(B_u) P(B_v)` for `1 ≤ u ≠ v` |
| Theorem 1, Eq. (7) | `ca_main_totalTriangles_tendsto_atTop_ae` | `Δ_n → +∞` almost surely as `n → ∞` whenever `#Ṽ₁ ≥ 2` |
| Corollary 1 | `ca_cor0_card_activeVertices_tendsto_atTop_ae` | `#Ṽ_n → +∞` almost surely as `n → ∞` whenever `#Ṽ₁ ≥ 2` |
| Corollary 2, Eqs. (8) and (26) | `ca_cor_expectation_totalTriangles_gt_log`, `ca_c11a_le`, `ca_c11a_strict_of_four_le` | `E[Δ_n] - Δ_1 > (#(Ẽ_1 ∩ E_1) / (3 #Ẽ_1)) ln(n - 1)` for all `n ≥ 2` |
| Section 6 Pólya urn, Algorithm 1 | `caUrnStepPMF_eq_map_caStepPMF` | Exact pushforward equivalence with two-color Pólya–Eggenberger urn dynamics |
