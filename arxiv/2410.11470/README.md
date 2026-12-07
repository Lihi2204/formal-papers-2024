# Almost Optimal Fully Dynamic $k$-Center Clustering with Recourse (`arXiv:2410.11470`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sayan Bhattacharya, Martín Costa, Ermiya Farokhnejad, Silvio
Lattanzi, and Nikos Parotsidis, *Almost Optimal Fully Dynamic $k$-Center Clustering with Recourse*
(`arXiv:2410.11470v2`, ICML 2025), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms. All definitions and theorems live in
`namespace Papers.arxiv_2410_11470` across the modules in
[`Papers/arxiv_2410_11470/`](Papers/arxiv_2410_11470/).

## Source & Attribution

- **Title**: *Almost Optimal Fully Dynamic $k$-Center Clustering with Recourse*
- **Author(s)**: Sayan Bhattacharya, Martín Costa, Ermiya Farokhnejad, Silvio Lattanzi, Nikos Parotsidis
- **Year**: 2025 (ICML 2025; `arXiv:2410.11470v2`)
- **Copyright**: Copyright © 2025 Sayan Bhattacharya, Martín Costa, Ermiya Farokhnejad, Silvio Lattanzi, Nikos Parotsidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11470 (`arXiv:2410.11470v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization directly bridges to and builds upon upstream library declarations:

- `Cslib.Algorithms.Lean.KCenter` (`centerDist`, `radius`, `optRadius`, `exists_radius_eq_optRadius`, `optRadius_le_radius`, bridged in `Defs.lean` via `clusterCost_eq_cslib_radius` and `optKCenter_eq_cslib_optRadius`);
- `Cslib.Probability.PMF` and `CslibFrontier.Probability.PMF.Event` (discrete probability distributions and outer-measure bounds for `AlmostCover` and the multi-step Markov transition `runSparsifierPMF`);
- `Mathlib` metric spaces, finite sets, simple graphs, real logarithms, and probability mass functions.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2410_11470/Defs.lean) | Metric $k$-center costs (`clusterCost`, `optKCenter`, `optKCenterAmbient`), Cslib bridges, threshold graphs (`thresholdGraph`, Definition 1.6), dynamic update streams (`DynamicUpdate`, `spaceAt`, `ValidUpdateSeq`), partial cover diameter $\mu_k^\beta$ (`muCover`) |
| [`DynamicMIS.lean`](Papers/arxiv_2410_11470/DynamicMIS.lean) | Lexicographic greedy MIS (`lexMIS`) over random permutations (`avgPerm`), single-update recourse $\le 1$ and batch recourse bounds |
| [`DynamicMISExec.lean`](Papers/arxiv_2410_11470/DynamicMISExec.lean) | Executable dynamic MIS algorithm (`MISState`, `stepMISDelete`, `stepMISInsert`) proving Lemma 2.1 (expected recourse $\le 1$, expected work $\le 6(n+1)$) |
| [`DynamicMISBatch.lean`](Papers/arxiv_2410_11470/DynamicMISBatch.lean) | Batch dynamic MIS transition (`batchMISExec`) with expected work $\le 6(n+1) \lvert A \triangle B \rvert$ |
| [`Sparsification.lean`](Papers/arxiv_2410_11470/Sparsification.lean) | Claim 3.2, Lemma B.1, Theorem 3.1, Claim 3.6, Claim 3.7, Claim 3.8, and `muCover_lazy_updates` |
| [`AlmostCover.lean`](Papers/arxiv_2410_11470/AlmostCover.lean) | `almostCover` and `boostedAlmostCover` algorithms, operational work bounds, Claim 3.9, and boosted failure-probability bound |
| [`DynKCenterCore.lean`](Papers/arxiv_2410_11470/DynKCenterCore.lean) | Permutation-tuple expectations (`avgPermTuple`), finite-horizon Doob optional stopping, `Dynk` hierarchy (`dynMISLevel`, `starIndex`, `dynKCenterOutput`), Lemma 2.2, Lemma 2.3, and deterministic $8$-approximation |
| [`DynKCenter.lean`](Papers/arxiv_2410_11470/DynKCenter.lean) | Lemma 2.4, Claim 2.6, Lemma 2.5 (unconditional $\le 8$ and fixed-level $\le 4$), `Dynk` step work, and **Theorem 1.2** (`theorem_result1`) |
| [`SparsifierCore.lean`](Papers/arxiv_2410_11470/SparsifierCore.lean) | `SparsifierLayer`/`SparsifierState` hierarchy, lazy updates, Lemma 3.11, Lemma 3.4, and deterministic $4$-approximation core |
| [`SparsifierMarkov.lean`](Papers/arxiv_2410_11470/SparsifierMarkov.lean) | Probabilistic Markov kernel (`buildSuffixPMF`, `initSparsifierPMF`, `stepSparsifierPMF`, `runSparsifierPMF`) and full trace invariants (`TraceValid`) |
| [`SparsifierApprox.lean`](Papers/arxiv_2410_11470/SparsifierApprox.lean) | Union-bound w.h.p. proof of Lemma 3.5 (`sparsifier_approx_whp`, `sparsifier_approx_whp_poly`) |
| [`Sparsifier.lean`](Papers/arxiv_2410_11470/Sparsifier.lean) | Backwards charging windows, Claim 3.12, Lemma 3.10 ($O(1)$ amortized recourse, $\le 8706$), Lemma 3.13 ($O(k M \log(n/k))$ amortized update time), Lemma 3.3, batch `Dynk` recourse, and **Theorems 1.1 & 1.3** (`theorem_result2`) |
| [`LazyUpdates.lean`](Papers/arxiv_2410_11470/LazyUpdates.lean) | Appendix C.2 Lemma C.1 counterexample on $K_{1,3}$ (`Star4`) and sharp repairs (`lazy_updates_internal_two_mul`, `lazy_updates_ambient`, `lazy_updates_of_subset`) |
| [`BufferedSparsifier.lean`](Papers/arxiv_2410_11470/BufferedSparsifier.lean) | Lemma C.2 (`BufferedSparsifier` $4$-approximation w.h.p.), Lemma C.3 ($(2 R_A + \varepsilon)$ amortized recourse), and composition with `Dynk` ($20$-approx w.h.p., $16 + \varepsilon$ amortized recourse, $\tilde{O}((k/\varepsilon)\log\Delta)$ expected amortized update time) |
| [`AmbientAndWitnesses.lean`](Papers/arxiv_2410_11470/AmbientAndWitnesses.lean) | Appendix C Remark C.4 ambient-center variant (lazy recourse $\le 1$, amortized recourse $R_A + \varepsilon$, $44$/$26$-approx with `Dynk`, $\tilde{O}((k/\varepsilon)\log\Delta)$ expected amortized update time, and black-box $20$-approx counterexample for $U \not\subseteq V$) |
| [`JointWitnesses.lean`](Papers/arxiv_2410_11470/JointWitnesses.lean) | Concrete non-degenerate joint non-vacuity witness on $\mathbb{R}$ (`headline_theorems_nonvacuous_witness`) instantiating all headline theorems |

## Statement Mapping

| Paper statement | Lean declaration(s) in `Papers.arxiv_2410_11470` | Notes |
| :--- | :--- | :--- |
| Definitions 1.5–1.8 (Section 1.2: metric $k$-center, $\lambda$-threshold graph, bicriteria approximation, $(\alpha,\beta)$-sparsifier) | `pointDist`, `clusterCost`, `optKCenter`, `optKCenterAmbient`, `HasBoundedDistances`, `thresholdGraph`, `IsBicriteriaApprox` | Bridged to `Cslib.Algorithms.Lean.KCenter` |
| Lemma 2.1 (Section 2.1) | `avgPerm_lexMIS_delete_recourse_le_one`, `lem_soheil_delete`, `lem_soheil_insert`, `avgPerm_batchMISExec_spec` | Expected recourse $\le 1$, expected work $\le 6(n+1)$ |
| Lemma 2.2 (Section 2.3) | `lem_apx_1` | $\mathrm{cl}(I_i, W) \le 2\lambda_i$ |
| Lemma 2.3 (Section 2.3) & $8$-approx | `lem_apx_2`, `lem_apx_2_strict`, `dynKCenterOutput_eight_approx` | Deterministic $8$-approximation |
| Lemma 2.4 (Section 2.3) | `lem_rec_bound`, `avgPermTuple_optional_stopping`, `avgPermTuple_starIndex_recourse_le` | Expected recourse $\le 1$ at stopping-time level $i^\star$ |
| Claim 2.6 (Section 2.3) | `claim_output_symmDiff_le` | $\lvert S^{(t-1)} \triangle S^{(t)} \rvert \le 2\lvert \delta_t(I_j) \rvert + 2\lvert \delta_t(I_{j-1}) \rvert$ |
| Lemma 2.5 (Section 2.3) | `lem_exp_delta_S_bound`, `lem_exp_delta_S_bound_of_fixed_level` | Unconditional $\le 8$; fixed-level $\le 4$ (see Formalization Notes) |
| **Theorem 1.2** (Section 1.1) | `theorem_result1` | Deterministic $8$-approx, $\le 8$ expected recourse, $O(n \log \Delta)$ expected work |
| Claim 3.2 (Section 3.1) | `clusterCost_triangle` | $\mathrm{cl}(S, W) \le \mathrm{cl}(U, W) + \mathrm{cl}(S, U)$ |
| Lemma B.1 (Appendix B) | `optKCenter_subset_le_two_mul` | $\mathrm{Opt}_k(W) \le 2\,\mathrm{Opt}_k(V)$ for $W \subseteq V$ |
| **Theorem 3.1** (Section 3.1) | `black_box_sparsification_approx`, `black_box_sparsification_composed` | $(\alpha_S + 2\alpha_A)$-approx black-box composition |
| Claim 3.6 (Section 3.3.1) | `muCover_one_le_two_mul_optKCenter` | $\mu_k^1(W) \le 2\,\mathrm{Opt}_k(W)$ |
| Claim 3.7 (Section 3.3.1) | `muCover_one_mono` | $\mu_k^1(W') \le \mu_k^1(W)$ for $W' \subseteq W$ |
| Claim 3.8 (Section 3.3.1) | `muCover_half_le_muCover_one_of_symmDiff` | $\mu_k^{1/2}(W^{\mathrm{old}}) \le \mu_k^1(W^{\mathrm{new}})$ |
| Claim 3.9 (Section 3.3.1) | `almostCover_prob_le_muCover_half`, `boostedAlmostCover_fail_prob_le` | Success prob $\ge (1 - 2e^{-1})/3$; boosted fail $\le (1 - p_0)^M$ |
| Lemma 3.11 (Section 3.3.2) | `sparsifier_decaying_layers` | $16 \lvert U_{i+1} \rvert \le 15 \lvert U_i \rvert$ |
| Lemma 3.4 (Section 3.3.1) | `sparsifier_size_guarantee` | $L \le 16 \log \max(1, \lvert V \rvert / k)$, $\lvert U \rvert \le 2kL + 39k$ |
| Lemma 3.5 (Section 3.3.1) | `sparsifier_four_approx_of_allGood`, `sparsifier_approx_whp`, `sparsifier_approx_whp_poly` | $4$-approximation simultaneously across all steps w.h.p. |
| Claim 3.12 (Section 3.3.2) | `sparsifier_layer_reconstruct_recourse_le` | $O(k \log(\lvert U_j \rvert / k))$ reconstruction recourse |
| Lemma 3.10 (Section 3.3.2) | `sparsifier_amortized_recourse_le` | $\le 8706$ amortized recourse per update |
| Lemma 3.13 (Section 3.3.3) | `sparsifier_amortized_work_le` | $O(k M \log(n/k))$ amortized work |
| Lemma 3.3 (Section 3.2) | `corollary_guarantee_of_sparsifier`, `sparsifier_approx_whp_poly` | Combined `Sparsifier` guarantee (see Formalization Notes) |
| **Theorem 1.1** (informal, Section 1) & **Theorem 1.3** (Section 1.1) | `theorem_result2`, `sparsifier_approx_whp_poly` | $20$-approx w.h.p., $O(1)$ expected amortized recourse, $O(k \log(n/k)(M + \log \Delta))$ expected amortized work |
| Lemma C.1 (Appendix C.2) | `lazy_updates_internal_counterexample`, `lazy_updates_internal_two_mul`, `lazy_updates_ambient`, `lazy_updates_of_subset`, `muCover_lazy_updates` | Disproved for internal centers on $K_{1,3}$; 4 sharp repairs (see Formalization Notes) |
| Lemma C.2 (Appendix C.2) | `bufferedSparsifier_epoch_four_approx`, `bufferedSparsifier_multi_epoch_approx_whp` | Exact $4$-approximation w.h.p. via `muCover_lazy_updates` |
| Lemma C.3 (Appendix C.2) | `bufferedSparsifier_amortized_recourse_le`, `bufferedSparsifier_dynKCenter_guarantee`, `buffered_dynKCenter_work_bound` | $2 R_A + \varepsilon$ general bound ($8 + \varepsilon$ for $R_A = 4$; $16 + \varepsilon$, $20$-approx w.h.p., and $\tilde{O}((k/\varepsilon)\log\Delta)$ expected amortized work with `Dynk`) |
| Remark C.4 (Appendix C.2) | `ambientLazyStep_recourse_le_one`, `ambientBufferedSparsifier_amortized_recourse_le`, `ambient_dynKCenter_approx_of_witness`, `ambientBufferedSparsifier_dynKCenter_guarantee`, `ambient_blackbox_twenty_counterexample` | Lazy recourse $\le 1$, $R_A + \varepsilon$ amortized recourse, $44$/$26$-approx, and $\tilde{O}((k/\varepsilon)\log\Delta)$ expected amortized work with `Dynk` (see Formalization Notes) |

## Formalization Notes

During formalization of the source paper (`arXiv:2410.11470v2`, ICML 2025), four localized
mathematical subtleties arose; each is resolved cleanly with compiling Lean proofs and witnesses
under standard Lean axioms:

1. **Internal-center Lemma C.1 (Appendix C.2)**:
   Under the paper's internal-center definition (`S ⊆ V`), the literal inequality
   $\mathrm{Opt}_{k+s}(V) \le \mathrm{Opt}_k(V')$ for $\lvert V \triangle V' \rvert \le s$ does
   not hold when the removed point is an optimal center. In `LazyUpdates.lean`,
   `lazy_updates_internal_counterexample` constructs the 4-point star metric $K_{1,3}$ (`Star4`)
   with $V = \{1, 2, 3\}$, $V' = \{0, 1, 2, 3\}$, $k = 1$, $s = 1$, where
   $\lvert V \triangle V' \rvert = 1$, $\mathrm{Opt}_1(V') = 1$, and $\mathrm{Opt}_2(V) = 2$.
   We prove four sharp repairs:
   - `lazy_updates_internal_two_mul`: $\mathrm{Opt}_{k+s}(V) \le 2\,\mathrm{Opt}_k(V')$ (tight on `Star4`);
   - `lazy_updates_ambient`: $\mathrm{Opt}_{k+s}^U(V) \le \mathrm{Opt}_k^U(V')$ when ambient centers are allowed;
   - `lazy_updates_of_subset`: $\mathrm{Opt}_{k+s}(V) \le \mathrm{Opt}_k(V')$ when $V' \subseteq V$;
   - `muCover_lazy_updates` (`Sparsification.lean`): $\mu_{k+s}^1(V) \le 2\,\mathrm{Opt}_k(V')$,
     which directly yields the exact $4$-approximation of `BufferedSparsifier` (Lemma C.2,
     `bufferedSparsifier_epoch_four_approx` and `bufferedSparsifier_multi_epoch_approx_whp`)
     without losing a factor of $2$.

2. **Stopping-time step at level $i^\star - 1$ in Lemma 2.5 (Section 2.3)**:
   Claim 2.6 (`claim_output_symmDiff_le`) and Doob optional stopping at the stopping time
   $i^\star$ (Lemma 2.4, `lem_rec_bound`, `avgPermTuple_starIndex_recourse_le`) hold as stated.
   However, the final step of the proof of Lemma 2.5 applies Lemma 2.4 directly to level
   $i^\star - 1$, where the event $\{i^\star = j\}$ depends on the permutation $\pi_{j-1}$ at
   level $j - 1$, so level $i^\star - 1$ is not independent of the index event. We prove the
   unconditional expectation bound $\mathbb{E}[\lvert \delta_t(S) \rvert] \le 8$
   (`lem_exp_delta_S_bound`) by showing that $i^\star(t-1) - 1$ can take at most three values
   determined solely by the metric space (`starIndex_mem_three_values`), together with the tighter
   bound $\le 4$ on any fixed level (`lem_exp_delta_S_bound_of_fixed_level`). Downstream in
   Appendix C (Lemma C.3 and Remark C.4), `bufferedSparsifier_amortized_recourse_le` and
   `ambientBufferedSparsifier_amortized_recourse_le` are stated parametrically in the inner
   algorithm's expected recourse $R_A$ ($2 R_A + \varepsilon$ and $R_A + \varepsilon$, giving
   $8 + \varepsilon$ / $4 + \varepsilon$ for $R_A = 4$ and $16 + \varepsilon$ / $8 + \varepsilon$
   when instantiated directly with `Dynk`'s proved $R_A = 8$).

3. **Boosting factor $M = \Theta(\log n)$ in Lemma 3.3 (Section 3.2 vs. Section 3.3.3)**:
   Lemma 3.3 states update time $O(k \log(n/k))$, whereas the update-time analysis in Lemma 3.13
   (Section 3.3.3) accounts for the $M = \Theta(\log n)$ independent repetitions of `AlmostCover`
   in Algorithm 1 (giving $O(k \log(n/k) \log n) \le O(k \log^2 n)$). Our formalization
   (`sparsifier_amortized_work_le`, `corollary_guarantee_of_sparsifier`, `theorem_result2`) states
   the exact $M$-parameterized bound $O(k M \log(n/k))$, recovering both the unboosted $M = 1$
   bound and the w.h.p. $M = \Theta(\log n)$ bound.

4. **Approximation constant for the ambient-center variant (Remark C.4, Appendix C.2)**:
   Keeping deleted cluster centers open until their cluster empties indeed reduces lazy recourse to
   $\le 1$ per update (`ambientLazyStep_recourse_le_one`) and amortized recourse to $R_A + \varepsilon$
   (`ambientBufferedSparsifier_amortized_recourse_le`). Because the resulting ambient sparsifier
   need not satisfy $U \subseteq V$, Lemma B.1 ($\mathrm{Opt}_k(U) \le 2\,\mathrm{Opt}_k(V)$)
   does not apply verbatim: `ambient_blackbox_twenty_counterexample` (`AmbientAndWitnesses.lean`)
   gives $V = \{0, 1, 2, 30\}$ and ambient $U = \{-1, 4, 30\}$ in $\mathbb{R}$ ($k = 2$) with
   $\mathrm{Opt}_2(V) = 1$, $\mathrm{cl}(U, V) \le 2$, and $\mathrm{Opt}_2(U) = 5$, where
   $S = \{-1, 4\} \subseteq U$ is $8$-approximate on $U$ yet has $\mathrm{cl}(S, V) = 26 > 20\,\mathrm{Opt}_2(V)$.
   Using direct pigeonhole on `Dynk`'s threshold levels (`ambient_dynKCenter_approx_of_witness`),
   we prove unconditional constant-factor approximation ratios for `Dynk` on ambient sparsifiers:
   $44$-approximation w.h.p. over a standard `Sparsifier` snapshot
   (`ambientBufferedSparsifier_dynKCenter_guarantee`), and $26$-approximation when snapshot centers
   are unreplaced.
