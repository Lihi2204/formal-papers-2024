# Cache-Aided MIMO Communications: DoF Analysis and Transmitter Optimization (`arXiv:2407.15743v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cache-Aided MIMO Communications: DoF Analysis and Transmitter Optimization*
- **Author(s)**: Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli
- **Copyright**: Copyright © 2025 Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15743 (`arXiv:2407.15743v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `arXiv:2407.15743v3` (following the active `\input` graph of `main.tex` strictly prior to `\end{document}`: Sections II–IV and Appendix A). All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or open-conjecture assumptions.

Exact scope boundaries:

- **Compiled sections formalized**:
  - **Section II (`SystemModel.tex`, Figure 1)**: placement/delivery model, bit-domain XOR multicasting, complex MIMO baseband received signal decomposition, symmetric rate, Figure 1 & 2-user benchmarks, and the i.i.d. complex Gaussian MIMO channel measure (`iidComplexGaussianChannelMeasure` via `ProbabilityTheory.stdComplexGaussianMeasure`) with Zariski-open/dense/almost-sure generic-channel ZF linear decodability (`SystemModel.lean`, `GenericChannelZf.lean`).
  - **Section III (`DoF.tex`, Figure 2 / `Plot_DoF_behaviour.tex`)**: `IsDoFFeasible` equivalences, **Theorem 1** necessity (with the $\beta < G$ receive interference alignment counterexample, full-rank converse, and alignment-free $\beta = G$ generic-channel converse in `DoFConverse.lean`), **Theorem 2** achievability via cyclic deterministic tie-breaking in **Algorithm 1** plus arbitrary tie-breaking counterexample, **Corollary 1**, **Lemma 1** (general $\Omega \le \lfloor L/G \rfloor + t + 1$ bound for $\beta = G$), **Example 2** & **Remark 2**, **Lemma 2** (general non-divisible lower bound $G(t + \lfloor L/G \rfloor) \le \mathrm{DoF}_{\max}$ for $L \ge G$ and $2(G - 1)$ gap upper bound), and **Examples 1 & 3** (in `DoFExamples.lean`).
  - **Section IV (`LinearAchievableTransmissionSchemes.tex`, Figure 3 / `TH2_fig_scheduling3.pdf`)**: multi-server baseline, Bézout divisibility (**Lemma 1 (Section IV)**), **Theorem 3** via Baranyai hypergraph factorization, **Theorem 4** table concatenation and generic-channel ZF linear stream decodability, and **Example 4** ($\Omega \in \{2, 4, 5, 7\}$) with a user-distinct full-rank $\Omega = 4$ witness (`MulticastScheduling.lean`).
  - **Appendix A (`Linear.tex`, active `Linear_old.tex` lines 1–60)**: scheduled stream partitions (received signal model), SINR formulation, max-min group rate optimization, closed-form LMMSE receiver optimality, MMSE–SINR relation, SINR/MSE/max-min group-rate optimality, and a 3-user MIMO-CC non-vacuity witness (`LinearBeamforming.lean`).
- **Supplementary module (`LogDet.lean`)**: formalizes the multi-group multicast MAC log-determinant transmit covariance SCA design (`LogDet.tex`), which was present in an earlier revision and is omitted from compiled `arXiv:2407.15743v3` (`%\input{LogDet}` is commented out at `main.tex:241`).
- **Out of scope**: Empirical simulation plots in Section V (`SimulationResults_Revised.tex`), narrative conclusions in Section VI (`conclusions.tex`), and transmitter-side SCA/KKT details relegated by `Linear_old.tex:59` to `[kaleva2016decentralized, mahmoodi2021low]`.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2407_15743` and are exported via [`Papers/arxiv_2407_15743.lean`](Papers/arxiv_2407_15743/):

| Paper Section & Source File | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Sec. II (`SystemModel.tex`, Fig. 1) | [`SystemModel.lean`](Papers/arxiv_2407_15743/SystemModel.lean) | `CacheNetwork`, placement/cache combinatorics, XOR multicast decoding (`multicastXor_decode`), complex MIMO baseband signal decomposition (`rxSignal_unicast_decomp`), symmetric rate (`symmetricRate_eq_mul_div_sum_inv`), Fig. 1 & 2-user benchmarks. |
| Sec. II–IV (`SystemModel.tex`, `DoF.tex`, `LinearAchievableTransmissionSchemes.tex`) | [`GenericChannelZf.lean`](Papers/arxiv_2407_15743/GenericChannelZf.lean) | `iidComplexGaussianChannelMeasure`, `stdRxCombiner`, Zariski-open/dense/almost-sure complex polynomial nonvanishing (`ae_mvPolynomial_eval_ne_zero_iidComplexGaussian`), and the unified generic-channel ZF linear-decodability theorem (`exists_generic_channel_set_zf_blocks_decodable`). |
| Sec. III (`DoF.tex`, Thm. 2, Cor. 1, Lem. 1–2) | [`DoF.lean`](Papers/arxiv_2407_15743/DoF.lean) | `IsDoFFeasible` equivalences, cyclic greedy max-cardinality schedule (`greedySlotSet_bucket_count_bounds`), Algorithm 1 tie-breaking counterexample (`greedy_random_tiebreak_counterexample`), equivalent interference channel rank-nullity, **Theorem 2** (`thm_dof_schedule_and_beamformers`, `thm_dof_achievable`), **Corollary 1** (`maxAchievableDoF`, `cor_dof_achievable`, `cor_maxAchievableDoF_achievable`, `exists_min_beta_optimal_dof_pair`), **Lemma 1** (`omega_le_of_isDoFFeasible_full_rx`), **Example 2** (`maxAchievableDoF_nonmonotone_in_beta`, `exmp2_dof_behavior_G8`), **Lemma 2** (`prior_dof_floor_le_maxAchievableDoF`, `maxAchievableDoF_sub_prior_le`, `prior_dof_bound_le_maxAchievableDoF`), zero-channel check (`not_dof_achievable_zero_channel`). |
| Sec. III (`DoF.tex`, Thm. 1) | [`DoFConverse.lean`](Papers/arxiv_2407_15743/DoFConverse.lean) | **Theorem 1** necessity: pigeonhole multiplicity & linear-decodability rank bounds (`beta_le_G_and_linearIndependent_w_of_rx`), repaired full-rank converse (`thm_dof_converse`, `thm_dof_converse_of_exact_decoding`), unconditional alignment-free generic-channel converse for $\beta = G$ (`thm_dof_converse_full_rx_generic`), and receive-interference-alignment counterexample for $\beta < G$ (`thm_dof_converse_counterexample_alignment`). |
| Sec. III Examples (`DoF.tex`) | [`DoFExamples.lean`](Papers/arxiv_2407_15743/DoFExamples.lean) | Concrete complex MIMO-CC Examples 1 & 3 (`exmp1_maxAchievableDoF`, `exmp1_zf_conditions`, `exmp1_exact_decoding`, `exmp2_maxAchievableDoF_unique`, `exmp2_nullity_and_orthogonality`, `exmp2_exact_decoding`). |
| Sec. IV (`LinearAchievableTransmissionSchemes.tex`, Fig. 3) | [`MulticastScheduling.lean`](Papers/arxiv_2407_15743/MulticastScheduling.lean) | Multi-server baseline (`card_msUserCodewordGroups`), Bézout identity & **Lemma 1 (Section IV)** (`bezout_slotCount_eq`, `lemma_multicast_divisibility`), **Theorem 3** (`thm_base_scheduling`, `thm_base_scheduling_oneFactor`), table concatenation `schedBlock`, feasible stream set `feasibleMulticastStreams`, **Theorem 4** with linear stream decoding (`exists_multicast_linear_decoder`, `thm_multicast_scheduling`), Example 4 ($\Omega \in \{2, 4, 5, 7\}$) and user-distinct full-rank decoding witness `schedBenchmark_omega4_nonvacuity`. |
| App. A (`Linear.tex`, active `Linear_old.tex` L1–60) | [`LinearBeamforming.lean`](Papers/arxiv_2407_15743/LinearBeamforming.lean) | Scheduled stream partitions, `rxSignal_scheduled_decomp`, SINR/MSE/LMMSE receiver (`lmmse_streamSinr_eq`, `lmmse_streamMse_eq_inv_one_add_sinr`, `lmmse_streamMse_le`, `lmmse_streamMse_eq_iff`, `lmmse_streamSinr_ge`, `lmmse_minGroupRate_ge`), and 3-user MIMO-CC witness (`threeUserExmp_lmmse_witness`). |
| Supplementary (`LogDet.tex`, commented in `main.tex:241`) | [`LogDet.lean`](Papers/arxiv_2407_15743/LogDet.lean) | Multicast MAC groups, `rxSignal_mac_decomp`, PSD covariance cone (`convex_psdCovCone`), `macRateBound_eq_macRateDiff`, `macSymmetricRate_epigraph_equiv`, DC first-order Taylor surrogate (`scaNegLogDetSurrogate_le_neg_log_det`, `scaRateSurrogate_le_macRate`, `concaveOn_scaRateSurrogate`), SCA subproblem convexity (`convex_scaSubproblemFeasible`), iterate monotonicity (`scaStep_feasible_of_prev`, `macFeasible_of_scaStep`), concrete MIMO-CC witness (`logDet_sca_witness`). |

Two reusable background library modules supporting Section IV and Appendix A are also used from `PaperLib/`:

- `PaperLib.Combinatorics.Hypergraph.BaranyaiRegular`: Baranyai's generalized regular hypergraph factorization theorem via network-flow integrality (supporting Theorem 3 in `MulticastScheduling.lean`).
- `PaperLib.Analysis.Matrix.LogDetTangent`: first-order tangent inequality and convexity corollaries for `log det` on Hermitian positive-definite matrices and LMMSE/MMSE–SINR matrix optimality (supporting `LogDet.lean` and `LinearBeamforming.lean`).

## Formalization Notes

All entries below pertain strictly to the active compiled source of `arXiv:2407.15743v3`. Each item is accompanied by a formally verified Lean 4 witness on genuine MIMO-CC system parameters satisfying all standing hypotheses of the paper, together with the corresponding repaired statement proved under standard Lean axioms.

### 1. Greedy Tie-Breaking in Algorithm 1 / Proof of Theorem 2 (Section III)

- **Compiled source location**: `DoF.tex` (`arXiv:2407.15743v3`), Algorithm 1 (line 344: `\CP^* \gets \arg\max_{\CP} |\CN_{\CP,k}|`) and proof of Theorem 2 (line 555).
- **Note**: When multiple packet-index sets $\mathcal{N}_{\mathcal{P},k}$ attain the same maximum remaining cardinality in line 344, the tie-breaking rule is unspecified, and line 555 concludes that the number of subpackets in $\mathcal{M}_k(s)$ with the same packet index is at most $\lceil \beta / S \rceil$. Arbitrary tie-breaking among tied largest-remaining buckets does not preserve this per-slot upper bound: on a DoF-feasible system with $K = 4, L = 5, G = 2, t = 1, \Omega = 4, \beta = 2$ (where $S = \binom{3}{1} = 3$, $\lceil \beta / S \rceil = 1$, and the ZF nullity is $L - (\Omega - t - 1)\beta = 5 - 4 = 1$), slot $1$ picks $\{1\}, \{2\}$ leaving counts $(1, 1, 2)$, and slot $2$ picks $\{3\}$ first (leaving $(1, 1, 1)$) and may then select $\{3\}$ again under a valid $\arg\max$ tie-break, producing per-slot multiplicity $2 > \lceil 2/3 \rceil = 1$.
- **Lean witness**: `Papers.arxiv_2407_15743.greedy_random_tiebreak_counterexample` in [`DoF.lean`](Papers/arxiv_2407_15743/DoF.lean).
- **Repaired proof**: Replacing unspecified tie-breaking with deterministic cyclic (round-robin) max-cardinality selection guarantees that every bucket attains maximum remaining cardinality at every step (`greedyPick_attains_max_remaining`), empties completely after $S\beta$ picks (`greedyRemainingCount_end_eq_zero`), and appears in every slot either $\lfloor \beta / S \rfloor$ or $\lceil \beta / S \rceil$ times (`greedySlotSet_bucket_count_bounds`). Theorem 2 itself (`thm_dof_schedule_and_beamformers`, `thm_dof_achievable`) therefore holds unchanged as stated.

### 2. Receive Interference Alignment Gap in Theorem 1 (Section III)

- **Compiled source location**: `DoF.tex` (`arXiv:2407.15743v3`), Theorem 1 (lines 222–236) and its proof (the rank-nullity nullspace dimension equation at line 289).
- **Note**: Theorem 1 states that linear decodability of $\beta$ streams per user in $\mathcal{K}$ ($|\mathcal{K}| = \Omega$) necessarily implies $\beta \le \min(G, (L - (\Omega - t - 1)\beta)\binom{\Omega-1}{t})$, asserting at line 289 that $\mathrm{nullity}(\bar{\mathbf{H}}_{\mathcal{P},k}(s)) = L - (\Omega - t - 1)\beta$ (i.e., that the $(\Omega - t - 1)\beta \times L$ equivalent interference channel matrix $\bar{\mathbf{H}}_{\mathcal{P},k}(s)$ has full row rank $(\Omega - t - 1)\beta$). When $\beta < G$, receive combiners $\mathbf{U}_i \in \mathbb{C}^{G \times \beta}$ can align interference subspaces across distinct users $i \in \mathcal{K} \setminus (\mathcal{P} \cup \{k\})$, reducing $\mathrm{rank}(\bar{\mathbf{H}}_{\mathcal{P},k})$ below $(\Omega - t - 1)\beta$ and violating necessity even for generic invertible channel matrices: at $(K, L, G, t, \Omega, \beta) = (4, 2, 2, 1, 4, 1)$, `IsDoFFeasible 2 2 1 4 1` is false, yet taking $\mathbf{w}_0 = \mathbf{w}_1 = \mathbf{e}_0$, $\mathbf{w}_2 = \mathbf{w}_3 = \mathbf{e}_1$, and $\mathbf{u}_k = (\mathbf{H}_k^{\mathrm{H}})^{-1}\mathbf{w}_k$ achieves exact zero-forcing and linear decodability for every tuple of invertible $2 \times 2$ complex channels (an open, dense, almost-sure set under both `iidComplexGaussianChannelMeasure 4 2 2` and Lebesgue `volume`).
- **Lean witness**: `Papers.arxiv_2407_15743.thm_dof_converse_counterexample_alignment` in [`DoFConverse.lean`](Papers/arxiv_2407_15743/DoFConverse.lean).
- **Repaired statement**: Under the paper's full-rank / non-alignment hypothesis on the equivalent interference channel ($\min(L, (\Omega - t - 1)\beta) \le \mathrm{rank}(\bar{\mathbf{H}}_{\mathcal{P},k})$), linear ZF decodability implies `IsDoFFeasible L G t Ω β` (`thm_dof_converse`, `thm_dof_converse_of_exact_decoding`). Moreover, at full receiver multiplexing gain $\beta = G$, invertibility of $\mathbf{U}_i \in \mathbb{C}^{G \times G}$ follows automatically from linear decodability, so necessity (`IsDoFFeasible L G t Ω G`) holds unconditionally on an open, dense, almost-sure set of MIMO channels without any extra non-alignment assumption on $\mathbf{U}_i$ (`thm_dof_converse_full_rx_generic`).

## Verification

Build the paper formalization:

```bash
lake build
```
