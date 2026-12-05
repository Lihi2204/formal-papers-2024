# Formalization of Mark Goh, *The Overlap Gap Property limits limit swapping in the QAOA*

Lean 4 (`v4.36.0`) formalization of Mark Goh, *The Overlap Gap Property limits limit swapping in the QAOA* (`arXiv:2404.06087`, DOI `10.2478/qic-2025-0018`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *The Overlap Gap Property limits limit swapping in the QAOA*
- **Author(s)**: Mark Goh
- **Copyright**: Copyright © 2024 Mark Goh (2024 arXiv preprint; journal version published 2025, DOI `10.2478/qic-2025-0018`; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06087 (`arXiv:2404.06087`); DOI: https://doi.org/10.2478/qic-2025-0018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all sound definitions, quantum-circuit constructions, structural random-hypergraph lemmas, and asymptotic calculations in `main.tex` (`arXiv:2404.06087`), and establishes unconditional Lean 4 disproofs under standard Lean axioms for the paper's central local-algorithm transfer claim (**Theorem 4.1**, `thm:algo_limit`), two intermediate claims in its proof, and the OGP monotonicity conjecture (**Conjecture 4.8 / Conjecture A.1**), together with a public standing-hypothesis non-vacuity witness and sharp repaired transfer bounds.

- **Proved in full (standard Lean axioms):**
  - **Section 2 definitions & properties** (`Defs.lean`, `QAOA.lean`, `QAOALocality.lean`): spin-glass and Max-$q$-XORSAT objectives, Overlap Gap Property and Hamming-gap equivalence, hypergraph distances, $p$-neighbourhoods, hypertrees and $(p,\varepsilon)$-locally treelike hypergraphs, Erdős–Rényi and configuration-model random hypergraphs, $p$-local and isomorphism-invariant algorithms, explicit $p$-layer QAOA quantum circuit (`qaoaState`, `qaoaPMF`, `qaoaExpectation`, `qaoaMaxQXorsatAlg`), and proofs that $p$-layer QAOA is isomorphism-invariant and $p$-local via the Heisenberg light-cone.
  - **Section 4.1 structural Lemmas 4.3–4.6** (`EdgeRemoval.lean`, `LeviTree.lean`, `LocallyTreelike.lean`, `ConfigModel.lean`, `RegularTreelike.lean`): high-probability $n \cdot O_\lambda(\lambda^{-c\log\lambda})$ excess-degree edge removal bound in $\mathbb{G}^q_{ER}(n,m)$, $(l(n),\delta)$-local treelikeness of $\mathbb{G}^q_{ER}(n,p)$ at logarithmic depth $l(n) \le \varepsilon \log n$, preservation of local treelikeness under residual configuration-model edge addition, and local treelikeness of random $D$-regular configuration-model hypergraphs.
  - **Appendix A asymptotics** (`AppendixA.lean`): Dudek–Frieze–Ruciński–Šileikis threshold convergence (`dudekThreshold_tendsto_zero`), sparse-edge budget compatibility (`eventually_sparse_edges_le_dudek_budget`), and Ellis–Linial girth upper-bound limits (`ellisLinialUpper_tendsto_of_rpow`, `ellisLinialUpper_sqrt_tendsto_six`).
  - **Sharp repairs & non-vacuity** (`RepairAndWitness.lean`): clause-level performance transfer under signed $p$-ball agreement (`repaired_local_transfer_of_ball_agreement`), 1-local excess-degree trimming wrapper (`localTrimWrap`, `localTrimWrap_eq_on_regular`, `localTrimWrap_isIsoInvariant`, `localTrimG_er_removed_le`), and joint non-vacuity of the standing hypotheses (`nonvacuity_standing_hypotheses`).
- **Refuted under standard Lean axioms & omitted dependents:** Theorem 4.1 (`thm:algo_limit`), two intermediate claims in Section 4.1 (`main.tex:375-380`, `main.tex:489`), and Conjecture 4.8 / Conjecture A.1 (`main.tex:500-502, 581-583`) are refuted unconditionally; the four downstream results that depend directly on `thm:algo_limit` (Theorem 4.2 and Corollaries 4.2.1–4.2.3) are omitted rather than wrapped in vacuous hypotheses.

## Refuted Key Results

All disproofs below are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical hypergraph and algorithm definitions, with joint satisfiability of the standing hypotheses witnessed unconditionally by `Papers.arxiv_2404_06087.nonvacuity_standing_hypotheses` (on the explicit $2$-regular $4$-uniform hypergraph `Papers.arxiv_2404_06087.witnessHypergraph4Reg2` with $n = 8$, $q = 4$, $D = 2$, depth-$1$ QAOA, and both $2$-local counterexample algorithms).

- **Theorem 4.1 (`thm:algo_limit`, `main.tex:329-332`; informal Theorem 1.1, `main.tex:92-94`, `arXiv:2404.06087`)**: disproved under fixed `+1` signs by `Papers.arxiv_2404_06087.not_thm_algo_limit_fixed_signs` (and constructive separation `Papers.arxiv_2404_06087.refute_thm_algo_limit_fixed_signs` via the $2$-local isomorphism-invariant algorithm `Papers.arxiv_2404_06087.regularityGatedAllPlus`) and under i.i.d. uniform random signs for every $q \ge 2$ (including even $q \ge 4$) by `Papers.arxiv_2404_06087.not_thm_algo_limit_random_signs` (and `Papers.arxiv_2404_06087.refute_thm_algo_limit_random_signs` via `Papers.arxiv_2404_06087.regularityGatedActiveMajority`).
- **Section 4.1 $o_\lambda(1/\sqrt{\lambda})$ edge-modification claim (`main.tex:375-380`, `arXiv:2404.06087`)**: disproved by `Papers.arxiv_2404_06087.not_sub_inv_sqrt_edge_modification` (and quantitative lower bounds `Papers.arxiv_2404_06087.refute_sub_inv_sqrt_edge_modification`), proving both the deterministic degree-variation lower bound $\sum_v |\deg_G(v) - D| \le q(|E(G)\setminus E(H)| + |E(H)\setminus E(G)|)$ and that completing any trimmed hypergraph with $\le m$ edges to a $\lambda'$-regular hypergraph ($\lambda' = \lceil \lambda + \sqrt{\lambda}\log\lambda\rceil$, $\lambda = qm/n \ge 1$) adds at least $m \log\lambda / \sqrt{\lambda}$ edges.
- **Section 4.1 `"both graphs are p-locally the same"` claim (`main.tex:489`, `arXiv:2404.06087`)**: disproved by `Papers.arxiv_2404_06087.not_p_locally_same` (and quantitative bound `Papers.arxiv_2404_06087.refute_p_locally_same`): already at depth $p = 1$, every $D$-regular hypergraph has fraction $1$ of degree-$D$ vertices, whereas in $\mathbb{G}^q_{ER}(n,p)$ with mean degree $\lambda$ the expected fraction of degree-$D$ vertices is at most $12 / \sqrt{\lambda}$ uniformly in $D$.
- **Conjecture 4.8 / Conjecture A.1 (`MonotonicityOfOGPConjecture`, `main.tex:500-502, 581-583`, `arXiv:2404.06087`)**: disproved by `Papers.arxiv_2404_06087.not_monotonicityOfOGPConjecture`: for every $0 < \varepsilon < 1$ and $0 \le \mu_1 < \frac{1}{2} < \mu_2 \le 1$, adding the single antiferromagnetic edge $\{0, 3\}$ to the $4$-vertex ferromagnetic path $P_4$ destroys $(\varepsilon, \mu_1, \mu_2)$-OGP.

Downstream results not formalized (depend on refuted `thm:algo_limit`): Theorem 4.2 (`conjec`, `main.tex:335-341`; informal Theorem 1.2, `main.tex:100-102`), Corollary 4.2.1 (`thm:novel`, `main.tex:344-347`; informal Corollary 1.2.1, `main.tex:105-107`), Corollary 4.2.2 (`cor:spinglass`, `main.tex:355-358`; informal Corollary 1.2.2, `main.tex:111-113`), and Corollary 4.2.3 (QAA spectral-gap corollary, `main.tex:367-369`; informal Corollary 1.2.3, `main.tex:115-117`).

## Formalization Notes

1. **Local-algorithm transfer (`thm:algo_limit`, `main.tex:329-332`, `arXiv:2404.06087`) and local regularity gating**:
   The proof outline in Section 4.1 shows that both $\mathbb{G}^q_{ER}(n,p)$ and random $D$-regular hypergraphs are locally treelike (Lemmas 4.3–4.6), and concludes at `main.tex:489` that `"both graphs are p-locally the same"`. However, two locally treelike hypergraphs can still have completely disjoint local degree profiles: every vertex of a $D$-regular hypergraph has exact degree $D$ and agrees in degree with all its neighbours, whereas in $\mathbb{G}^q_{ER}(n,p)$ the probability that a vertex has any prescribed degree $D$ is $O(1/\sqrt{\lambda})$ (`not_p_locally_same`, `refute_p_locally_same`). Consequently, a $2$-local isomorphism-invariant algorithm can inspect the degree of a vertex and its distance-$1$ neighbours (via `passesRegGate`) to behave nontrivially on regular hypergraphs while outputting uniform random spins on almost all vertices of $\mathbb{G}^q_{ER}(n,p)$. This separates regular and Erdős–Rényi performance under both fixed signs (`not_thm_algo_limit_fixed_signs`, `refute_thm_algo_limit_fixed_signs`) and i.i.d. uniform random signs for every $q \ge 2$ (`not_thm_algo_limit_random_signs`, `refute_thm_algo_limit_random_signs`). What does hold for arbitrary $p$-local algorithms is clause-level transfer controlled by the symmetric difference of edge sets plus the number of shared edges whose signed $p$-balls differ (`repaired_local_transfer_of_ball_agreement`); in addition, wrapping an algorithm in 1-local excess-degree trimming preserves regular-graph behavior and isomorphism invariance while discarding at most $25 n \lambda^{-(\log\lambda)/6}$ expected edges on $\mathbb{G}^q_{ER}(n,p)$ (`localTrimWrap`, `localTrimWrap_eq_on_regular`, `localTrimWrap_isIsoInvariant`, `localTrimG_er_removed_le`).

2. **Edge-modification count in Section 4.1 (`main.tex:375-380`, `arXiv:2404.06087`)**:
   While Step 1 (trimming vertices of degree $> \lambda' = \lceil \lambda + \sqrt{\lambda}\log\lambda \rceil$) removes only $n \cdot O_\lambda(\lambda^{-c\log\lambda})$ edges (`lemma_4_3_edges_removed_whp`), Step 2 raises the average degree from $\le \lambda$ to $\lambda' \ge \lambda + \sqrt{\lambda}\log\lambda$, which necessarily adds at least $\frac{n}{q}\sqrt{\lambda}\log\lambda = m \log\lambda / \sqrt{\lambda}$ edges (`not_sub_inv_sqrt_edge_modification`, `refute_sub_inv_sqrt_edge_modification`), exceeding $o_\lambda(m/\sqrt{\lambda})$.

3. **Proof structure of Lemmas 4.3–4.6 (`main.tex:385-487`, `arXiv:2404.06087`)**:
   - **Lemma 4.3 (`main.tex:385-420`, `lemma_4_3_edges_removed_whp`)**: In the multi-hypergraph $\mathbb{G}^q_{ER}(n,m)$ each $q$-edge is incident to $q$ vertices, so each vertex degree follows $\mathrm{Bin}(m, q/n)$ (rather than $\mathrm{Bin}(m, 1/n)$ as written at `main.tex:390`), and the excess degrees $\Delta_i = (d_i - \lambda')_+$ need not be negatively correlated. The formalization proves the stated $n \cdot O_\lambda(\lambda^{-c\log\lambda})$ high-probability bound unconditionally using a binomial Chernoff bound at parameter $q/n$ combined with McDiarmid's bounded-differences inequality (`CslibFrontier.Probability.Concentration.McDiarmid`).
   - **Lemma 4.4 (`main.tex:424-450`, `lemma_4_4_er_locally_treelike`)**: The lemma statement fixes a constant average degree $\lambda$, whereas the proof body writes $p = (c + \log n + \lambda \log\log n)/\binom{n}{q-1}$ (which corresponds to growing average degree $\Theta(\log n)$). We prove the lemma in the stated constant-average-degree regime $\binom{n-1}{q-1} p(n) \le \lambda$ for all $q \ge 2$ via rooted Levi-tree cycle witnesses (`LeviTree.lean`) and Markov's inequality.
   - **Lemma 4.5 (`main.tex:452-460`, `lemma_4_5_edge_addition_preserves_treelike`)**: We state the residual configuration-model edge-addition lemma with the explicit base-graph rate $(qD+1)^{l(n)} \cdot |\{u : \neg \mathrm{IsTreelikeAt}(H_0, u, 2l(n)+1)\}| / n \to 0$ (which vanishes identically on the empty base hypergraph, giving Lemma 4.6 as an immediate corollary).
   - **Lemma 4.6 (`main.tex:462-487`, `lemma_4_6_regular_locally_treelike`)**: Formalized directly for the random $D$-regular configuration-model hypergraph `configModelHypergraph` under `configModelPMF n D`.

4. **OGP monotonicity conjecture and Ellis–Linial girth rate (`main.tex:500-502, 581-583, 606-612`, `arXiv:2404.06087`)**:
   - Fixed-parameter $(\varepsilon, \mu_1, \mu_2)$-OGP is not closed under adding edges (`not_monotonicityOfOGPConjecture`, via the ferromagnetic path $P_4$ plus the antiferromagnetic closing edge $\{0,3\}$).
   - In Appendix A (`main.tex:606-612`), the Ellis–Linial girth upper bound $2\log n / (\log(q-1)+\log(d-1)) + 2$ requires $d = n^{o(1)}$ to diverge: for $d = \lfloor n^\varepsilon \rfloor$ ($\varepsilon > 0$) it converges to $2/\varepsilon + 2$ (`ellisLinialUpper_tendsto_of_rpow`), and in particular for $d = \lfloor \sqrt{n} \rfloor$ (which satisfies $d/n \to 0$) it converges to $6$ (`ellisLinialUpper_sqrt_tendsto_six`).

## Module Structure

All modules live under `namespace Papers.arxiv_2404_06087` and are re-exported by `Papers/arxiv_2404_06087.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Spin strings, SK / $q$-spin / Max-$q$-XORSAT objectives, OGP & Hamming gap, `TauCeti.UniformHypergraph` degree / distance / $p$-balls / Levi-graph hypertrees, Erdős–Rényi & configuration-model PMFs, `SignedHypergraph`, `IsPLocal`, `IsIsoInvariant`, `MonotonicityOfOGPConjecture` |
| `QAOA.lean` | Explicit $p$-layer QAOA Hilbert-space circuit (`plusState`, `mixerUnitary`, `phaseSeparator`, `qaoaState`, `qaoaPMF`, `qaoaExpectation`, `qaoaMaxQXorsatAlg`) and vertex-relabeling invariance (`qaoaMaxQXorsatAlg_isIsoInvariant`) |
| `QAOALocality.lean` | Heisenberg light-cone proof that $p$-layer QAOA satisfies `IsPLocal p` (`qaoaMaxQXorsatAlg_isPLocal`) |
| `EdgeRemoval.lean` | Lemma 4.3 (`lemma_4_3_edges_removed_whp`) via binomial Chernoff + McDiarmid bounded differences, and `G^q_{ER}(n,p)` excess-degree expectation bound (`expect_er_excessIncident_le`) |
| `LeviTree.lean` | Levi-graph connectivity and decomposition of non-treelike $l$-balls into rooted 2-pin / 3-pin cycle witnesses (`exists_rooted_witness_of_not_treelike`) |
| `LocallyTreelike.lean` | Lemma 4.4 (`lemma_4_4_er_locally_treelike`) and non-treelike vertex-probability bound (`er_prob_not_treelike_le`, `prob_not_locallyTreelike_le_div`) |
| `ConfigModel.lean` | Hypergraph ball-size bound (`card_pBallVerts_le_of_maxDeg`), configuration-model residual stub matching (`residualConfigHypergraph`, `configModelHypergraph`), and disjoint-pair matching probability bound (`perm_prob_disjoint_pairs_in_blocks`) |
| `RegularTreelike.lean` | Lemma 4.5 (`lemma_4_5_edge_addition_preserves_treelike`) and Lemma 4.6 (`lemma_4_6_regular_locally_treelike`) |
| `RefutationHelpers.lean` | Binomial anti-concentration (`binomWeight_le_div_sqrt`, `er_prob_vertexDegree_eq_le`), 2-local regularity gate (`passesRegGate`), weighted gate expectation bound, and Rademacher Khintchine lower bound (`rademacher_abs_sum_mean_ge`) |
| `Refutation.lean` | Fixed-sign counterexample algorithm `regularityGatedAllPlus` (`IsPLocal 2`, `IsIsoInvariant`), `completeUniformHypergraph`, `refute_thm_algo_limit_fixed_signs`, and `not_thm_algo_limit_fixed_signs` |
| `RandomSignRefutation.lean` | Random-sign counterexample algorithm `regularityGatedActiveMajority` (`IsPLocal 2`, `IsIsoInvariant`), `refute_thm_algo_limit_random_signs`, and `not_thm_algo_limit_random_signs` (all $q \ge 2$) |
| `RepairAndWitness.lean` | Disproofs `refute_p_locally_same`, `not_p_locally_same`, `refute_sub_inv_sqrt_edge_modification`, `not_sub_inv_sqrt_edge_modification`, non-vacuity witness `nonvacuity_standing_hypotheses`, and sharp repairs `repaired_local_transfer_of_ball_agreement` and `localTrimWrap` / `localTrimG_er_removed_le` |
| `AppendixA.lean` | Dudek threshold and Ellis–Linial girth asymptotics (`dudekThreshold_tendsto_zero`, `eventually_sparse_edges_le_dudek_budget`, `ellisLinialUpper_tendsto_of_rpow`, `ellisLinialUpper_sqrt_tendsto_six`) and OGP monotonicity disproof (`not_monotonicityOfOGPConjecture`) |

## Paper-to-Lean Coverage Table

| Source item (`main.tex` lines) | Status | Lean declaration(s) |
| :--- | :--- | :--- |
| §1.1 Theorem 1.1 (`92-94`, informal `thm:algo_limit`) | Refuted | `not_thm_algo_limit_fixed_signs`, `not_thm_algo_limit_random_signs`, `refute_thm_algo_limit_fixed_signs`, `refute_thm_algo_limit_random_signs` |
| §1.1 Theorem 1.2 (`100-102`), Cor. 1.2.1–1.2.3 (`105-117`) | Omitted (depend on refuted `thm:algo_limit`) | See `## Refuted Key Results` |
| §2.1 Random hypergraphs (`122-126`) | Formalized | `erdosRenyiHypergraphPMF`, `erdosRenyiMultiPMF`, `configModelPMF`, `configModelHypergraph`, `IsDRegular`, `IsDRegular.handshaking` |
| §2.2 Spin glass & Max-$q$-XORSAT (`128-165`) | Formalized | `SpinString`, `skHamiltonian`, `qSpinHamiltonian`, `maxQXorsatCost`, `maxQXorsatFraction`, `clauseSatisfied`, `maxQXorsatCost_eq_card_satisfied`, `maxCut_clauseSatisfied_iff` |
| §2.2 Theorem 2.1 (`167-173`, cited `[tight_Threshold]`) | Cited literature background | — |
| §2.3 Definition 2.1 OGP & Hamming gap (`187-202`) | Formalized | `normalizedOverlap`, `hammingDist_div_eq_half_abs_one_sub_overlap`, `IsEpsOptimal`, `HasOverlapGap`, `HasHammingGap`, `hamming_gap_of_overlap_gap_nonneg` |
| §2.4 Definition 2.2 $p$-neighbourhood (`210-217`) | Formalized | `hypergraphDist`, `pBallVerts`, `pBallInducedEdges`, `SignedHypergraph.ballSubgraph` |
| §2.4 Definition 2.3 $p$-local hypertree (`219-221`) | Formalized | `subLeviGraph`, `IsSubHypertree`, `IsTreelikeAt`, `IsLocallyTreelike` |
| §2.4 Definition 2.4 $p$-local algorithm (`223-229`) | Formalized | `IsPLocal`, `IsIsoInvariant` |
| §2.4 QAOA circuit & locality (`231-236`) | Formalized | `qaoaState`, `qaoaPMF`, `qaoaExpectation`, `qaoaMaxQXorsatAlg`, `qaoaMaxQXorsatAlg_isIsoInvariant`, `qaoaMaxQXorsatAlg_isPLocal` |
| §3 Theorems 3.1–3.2, 3.4–3.6 & Conj. 3.3 (`248-320`) | Cited literature background | — |
| §3.1 Hypertree ball cardinality (`290`) | Formalized | `regularHypertreeEdgeBallCard`, `card_pBallVerts_le_of_maxDeg` |
| §4 Theorem 4.1 (`thm:algo_limit`, `329-332`) | Refuted (+ sharp repairs) | `not_thm_algo_limit_fixed_signs`, `not_thm_algo_limit_random_signs`, `refute_thm_algo_limit_fixed_signs`, `refute_thm_algo_limit_random_signs`, `nonvacuity_standing_hypotheses`, `repaired_local_transfer_of_ball_agreement`, `localTrimWrap` |
| §4 Theorem 4.2 (`conjec`, `335-341`) | Omitted (depends on refuted `thm:algo_limit`) | See `## Refuted Key Results` |
| §4 Corollaries 4.2.1–4.2.3 (`344-369`) | Omitted (depends on refuted `thm:algo_limit`) | See `## Refuted Key Results` |
| §4.1 $o_\lambda(1/\sqrt{\lambda})$ edge-modification claim (`375-380`) | Refuted | `not_sub_inv_sqrt_edge_modification`, `refute_sub_inv_sqrt_edge_modification` |
| §4.1 Lemma 4.3 (`385-420`) | Proved | `lemma_4_3_edges_removed_whp`, `expect_er_excessIncident_le` |
| §4.1 Lemma 4.4 (`424-450`) | Proved | `lemma_4_4_er_locally_treelike` |
| §4.1 Lemma 4.5 (`452-460`) | Proved | `lemma_4_5_edge_addition_preserves_treelike` |
| §4.1 Lemma 4.6 (`462-487`) | Proved | `lemma_4_6_regular_locally_treelike` |
| §4.1 `"both graphs are p-locally the same"` (`489`) | Refuted | `not_p_locally_same`, `refute_p_locally_same` |
| §4.1 Conjecture 4.7 (`493-495`, open conjecture) | Open conjecture (not claimed proved) | — |
| §4.1 Conjecture 4.8 & App. A Conjecture A.1 (`500-502, 581-583`) | Refuted | `MonotonicityOfOGPConjecture`, `not_monotonicityOfOGPConjecture` |
| App. A Theorem A.2 (`586-603`, cited `[Dudek_2017]`) | Cited literature background | — |
| App. A Dudek & Ellis–Linial asymptotics (`606-622`) | Proved | `dudekThreshold_tendsto_zero`, `eventually_sparse_edges_le_dudek_budget`, `ellisLinialUpper_tendsto_of_rpow`, `ellisLinialUpper_sqrt_tendsto_six` |

## Upstream Libraries Reused

- **`Mathlib`**: finite sets, combinatorics (`Nat.choose`), `SimpleGraph` and `edist`, Hilbert-space/linear-isometry operators (`EuclideanSpace`, `LinearIsometry`), real analysis (`Real.log`, `Real.rpow`, `Real.sqrt`, `Filter.Tendsto`), and `PMF`.
- **`TauCeti`**: `TauCeti.Combinatorics.Hypergraph.Uniform` (`TauCeti.UniformHypergraph`, `toHypergraph`, `primalGraph`).
- **`Cslib` & `CslibFrontier`**: `Cslib.Probability.PMF.*` (`PMF.pi`, `PMF.uniformOfFintype`, `PMF.map`), `CslibFrontier.Probability.PMF.Event` (`toOuterMeasure_toReal_eq_sum_ite`, `toOuterMeasure_toReal_add_compl`, `toOuterMeasure_le_one`), and `CslibFrontier.Probability.Concentration.McDiarmid` (`HasBoundedDifferences`, `pi_ge_mean_add`).
