# Formalization of *Subtractive random forests with two choices* (`arXiv:2405.10455`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of the preprint *Subtractive random forests with two choices* by Francisco Calvillo, Luc Devroye, and Gábor Lugosi (`Surf2arXiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero new `axiom` or `megatheorem` declarations.

## Source & Attribution

- **Title**: *Subtractive random forests with two choices*
- **Author(s)**: Francisco Calvillo, Luc Devroye, Gábor Lugosi
- **Copyright**: Copyright © 2025 Francisco Calvillo, Luc Devroye, Gábor Lugosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10455 (`arXiv:2405.10455v2`, initial submission 2024; revised 2025-10-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live strictly in `namespace Papers.arxiv_2405_10455` and are re-exported by [`Papers/arxiv-2405.10455.lean`](Papers/arxiv_2405_10455/).

- [`Defs.lean`](Papers/arxiv_2405_10455/Defs.lean): Deterministic one-choice and two-choice chains (`zChain`, `sChain`, `reachSet`), leaf sets (`leafSet`), extremal leaves (`leftmostLeaf`, `rightmostLeaf`), leaf counts (`numLeaves`), monotonicity/subchain inequalities, and the sharp bound `numLeaves_le_natAbs_leftmostLeaf_add_one`.
- [`ChainDefs.lean`](Papers/arxiv_2405_10455/ChainDefs.lean): Sequential greedy colouring and preference values (`colourAndPref`, `colour`, `prefVal`), `c`-choice generalizations (`kReachSet`, `kSChain`, `kLeafSet`, `kLeftmostLeaf`, `kRightmostLeaf`, `kNumLeaves`), two-choice embeddings, and prefix-measurability lemmas (`measurable_of_prefix_k`, `measurable_leftmostLeaf`, `measurable_rightmostLeaf`, `measurable_numLeaves`, `measurable_kLeftmostLeaf`, `measurable_kRightmostLeaf`, `measurable_kNumLeaves`).
- [`ProbDefs.lean`](Papers/arxiv_2405_10455/ProbDefs.lean): Delay law statistics (`qProb`, `pProb`, `pStarProb`, `rProb`, `minLaw`, `vProb`), aperiodicity (`IsAperiodicDist`), preference configurations (`IsConfigOne`, `IsConfigTwo`), weak/strong consistency predicates (`IsWeaklyConsistent*`, `IsStronglyConsistent*`), moment-tail-sum equivalences, and renewal recursions (`rProb_succ`, `rProb_succ_eq_sum_range`).
- [`OneChoice.lean`](Papers/arxiv_2405_10455/OneChoice.lean): Section 2 one-choice theorems (`th1_surf`, `corollary_surf`, `th2_surf` proved via Birkhoff/ergodic shift and martingale convergence) plus the `q_1 > 0`-free finite-window barrier lemmas (`exists_windowBarrierTime_of_integrable`, `exists_window_barrier_of_integrable`).
- [`ParetoRenewal.lean`](Papers/arxiv_2405_10455/ParetoRenewal.lean): Analytic Parseval/generating-function proof that Pareto tails with `0 < α < 1/2` satisfy `∑_{n ≥ 0} r_n^2 < ∞` (`summable_rProb_sq_of_pareto_lower`, `summable_rProb_sq_of_pareto_lower'`, `rProb_map_max_one`).
- [`ExtremalLeaves.lean`](Papers/arxiv_2405_10455/ExtremalLeaves.lean): Section 1.1 preference-value bridges (`prefVal_configOne`, `prefVal_configTwo`, `tendsto_prefVal_iff_rightmostLeaf_zero`, `tendsto_prefVal_configTwo_iff`, `prob_prefVal_gt_configThree`, `isWeaklyConsistentConfigThree_iff_tendsto_prob_prefVal`, `ae_tendsto_prefVal_of_isStronglyConsistentConfigThree`), Section 1.3 Pareto regime classification (`HasParetoTails`, `hasParetoTails_pProb_bounds`, `pareto_regimes`), `thm_M_bounded_as`, `as_thm_Emin_eq_infty`, `M_diverges_as`, `M_diverges_weak`, `as_thm_Emin_lt_infty`, and `numLeaves_le_natAbs_leftmostLeaf_errata_counterexample`.
- [`ModerateMoments.lean`](Papers/arxiv_2405_10455/ModerateMoments.lean): Erdős–Feller–Pollard renewal limits (`rProb_eq_renewalMeasure`, `rProb_tendsto_inv_mean`, `rProb_tendsto_zero`, `vProb_tendsto`), edge-opportunity counts (`kJCount`, `jCount`, `kLSetStar`, `kDCount`), and Section 4.1 divergence and second-moment lemmas (`k_lemma_Divergence`, `lemma_Divergence`, `k_lemma_second_moment`, `lemma_second_moment`).
- [`HeavyTails.lean`](Papers/arxiv_2405_10455/HeavyTails.lean): Section 4.2 heavy-tail lemma `r_bound`, `not_integrable_min_of_summable_rProb_sq`, and `weak_thm_Emin_eq_infty`.
- [`ModerateTails.lean`](Papers/arxiv_2405_10455/ModerateTails.lean): Multiplicative Chernoff bound (`chernoff_kDCount_le`) and Section 4.1 / Section 5 moderate-tail weak and almost sure divergence (`k_weak_behavior_case_2`, `weak_behavior_case_2`, `k_L_to_infinity_as`, `L_to_infinity_as`, `ae_tendsto_prefVal_moderate_configThree`).
- [`KChoice.lean`](Papers/arxiv_2405_10455/KChoice.lean): Section 5 `c`-choice (`c ≥ 2`) preference values (`kColour`, `kPrefVal`) and theorems (`k_M_diverges_as`, `k_M_diverges_weak`, `k_thm_M_bounded_as`, `k_as_thm_Emin_eq_infty`, `k_as_thm_Emin_lt_infty`, `k_weak_thm_Emin_eq_infty`, `ae_tendsto_kPrefVal_moderate_configThree`).
- [`SummaryWitnesses.lean`](Papers/arxiv_2405_10455/SummaryWitnesses.lean): Section 1.4 and Section 5 summary classification theorems (`two_choice_summary_table`, `k_choice_summary_table`), five non-vacuity probability-space witnesses across all regimes (`light_regime_witness`, `moderate_regime_configThree_witness`, `heavy_regime_witness`, `k_moderate_regime_configThree_witness`, `k_heavy_regime_witness`), and `corollary_surf_counterexample_without_q1_pos`.

## Source-to-Lean Result Map

| Source Location (`Surf2arXiv.tex`) | Paper Result / Concept | Lean Declaration |
| --- | --- | --- |
| Sec. 1.1 (`:280-365`) | `T_n`, `Lset_n`, `L_n`, `R_n`, `Λ_n`, `T_n^Z`, `S_n`, `C_n`, `V_n`, `q_i`, `p_i`, `r_n` | `reachSet`, `leafSet`, `leftmostLeaf`, `rightmostLeaf`, `numLeaves`, `zChain`, `sChain`, `colour`, `prefVal`, `qProb`, `pProb`, `rProb`, `rProb_rec` |
| Sec. 1.3 Def. (`:426-434`) | Weak/strong consistency in configs (i)–(iii) | `IsWeaklyConsistentConfigOne`..`IsStronglyConsistentConfigThree`, equivalence bridges in `ExtremalLeaves.lean` & `KChoice.lean` |
| Sec. 1.3 Remark 1 (`:436-446`) | Pareto tails `q_n = Θ(n^{-(1+α)})`, regimes | `HasParetoTails`, `hasParetoTails_pProb_bounds`, `pareto_regimes`, `summable_rProb_sq_of_pareto_lower` |
| Sec. 1.3 Theorem 2 (`:455-470`) | Light tails `E Z < ∞` | `thm_M_bounded_as`, `prob_exists_leftmostLeaf_le_le` |
| Sec. 1.3 Theorem 3 (`:477-497`) | Heavy-tail non-strong consistency of `Λ_n` | `as_thm_Emin_eq_infty` |
| Sec. 1.3 & 3 Theorem 4 (`:505-510, 682-690`) | Leftmost leaf `L_n → -∞` a.s. | `M_diverges_as`, `M_diverges_weak` |
| Sec. 1.3 & 3 Theorem 5 (`:516-523, 692-699`) | Rightmost leaf `(R_n)` bounded vs. unbounded | `as_thm_Emin_lt_infty_part1`, `as_thm_Emin_lt_infty_part2`, `as_thm_Emin_lt_infty` |
| Sec. 1.3 & 4.1 Theorem 6 (`:535-538, 917-952`) | Moderate-tail `Λ_n → ∞` a.s. and `V_n → 0` a.s. | `L_to_infinity_as`, `ae_tendsto_prefVal_moderate_configThree` |
| Sec. 1.3 & 4.2 Theorem 7 (`:542-544, 981-1022`) | Heavy-tail `Λ_n → ∞` in probability (`∑ r_n^2 < ∞`) | `weak_thm_Emin_eq_infty` |
| Sec. 1.4 (`:551-582`) | Summary consistency table | `two_choice_summary_table` |
| Sec. 2 (`:646-675`, Theorem 8, Corollary 9, Theorem 10) | One-choice theorems and `S_n` corollary | `th1_surf`, `corollary_surf`, `th2_surf` |
| Sec. 4.1 Proposition 11 (`:718-723, 878-911`) | Moderate-tail `Λ_n → ∞` in probability | `weak_behavior_case_2` |
| Sec. 4.1 Lemma 12 (`:736-773`) | Renewal limit `v_n → 1/E min(Z,W)` and `E J_n → ∞` | `vProb_tendsto`, `lemma_Divergence`, `k_lemma_Divergence` |
| Sec. 4.1 Lemma 13 (`:780-872`) | `Var(J_n) / (E J_n)^2 → 0` and `J_n → ∞` in prob. | `lemma_second_moment`, `k_lemma_second_moment` |
| Sec. 4.2 Lemma 14 (`:967-980`) | `P(k ∈ T_n^Z) ≤ r_{n-k}` | `r_bound` |
| Sec. 5 (`:1024-1088`, Theorems 15–19) | `c`-choice (`c ≥ 2`) model and all five theorems | `kColour`, `kPrefVal`, `k_M_diverges_as`, `k_L_to_infinity_as`, `k_thm_M_bounded_as`, `k_as_thm_Emin_eq_infty`, `k_as_thm_Emin_lt_infty`, `k_weak_thm_Emin_eq_infty`, `k_choice_summary_table` |

## Scope & Verification Notes

- **Axioms**: Every theorem compiles cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Errata adaptations**: Two proofs in the preprint (`Surf2arXiv.tex:469` and `Surf2arXiv.tex:693, 922`) contain gaps under the stated hypotheses (`|L_n| ≥ Λ_n` vs. `|L_n| + 1 ≥ Λ_n`, and invoking Corollary 9 without assuming `q_1 > 0`); both are repaired sharply as documented in [Formalization Notes](#formalization-notes).
- **Open problems & empirical prose in the source**: As noted in the paper (`Surf2arXiv.tex:579, 1093, 1129`), tightness of `(R_n)` in the heavy-tailed regime (`E min(Z, W) = ∞`) and distinctions among intermediate `ℓ`-choice regimes (`Surf2arXiv.tex:1118-1123`) are open problems left unresolved by the source paper, and the empirical simulation plots in Section 1.4 (`Surf2arXiv.tex:595-639`) are excluded as non-theorem visualizations.

## Formalization Notes

### Mathematical Errata for `arXiv:2405.10455`

Source file audited: `Surf2arXiv.tex` (*Subtractive random forests with two choices*, Francisco Calvillo, Luc Devroye, Gábor Lugosi, `arXiv:2405.10455`, 2025-10-17).

1. **`Surf2arXiv.tex:469` (proof of Theorem 2): inequality $|L_n| \ge \Lambda_n$**
   - **Compiled claim**: In the proof of Theorem 2 (`Surf2arXiv.tex:455-470`), the authors write `"Since |\leftmost_n|\ge \leaves_n and |\leftmost_n|\ge |\rightmost_n|, this also implies that (\leaves_n)_{n\in \N} and (\rightmost_n)_{n\in\N} are almost surely bounded."`
   - **Why false under standing assumptions**: Every leaf in $\mathcal{L}_n$ lies in $\{L_n, L_n + 1, \dots, 0\}$, which contains $|L_n| + 1$ elements because vertex $0$ is included as a leaf (`Surf2arXiv.tex:276, 303`). Consequently $\Lambda_n$ can exceed $|L_n|$ by $1$. Under the standing assumption $Z, W \in \{1, 2, \dots\}$ and $n \ge 1$, taking deterministic delays $Z_1 = W_1 = 1$ (point mass $q_1 = 1$, satisfying $\mathbb{E}[Z] = 1 < \infty$) and $n = 1$ yields $T_1 = \{1, 0\}$ and $\mathcal{L}_1 = \{0\}$, so $L_1 = 0$ and $\Lambda_1 = 1 > 0 = |L_1|$.
   - **Formalized counterexample**: `Papers.arxiv_2405_10455.numLeaves_le_natAbs_leftmostLeaf_errata_counterexample` in `Papers/arxiv-2405.10455/ExtremalLeaves.lean`.
   - **Sharp repair**: `Papers.arxiv_2405_10455.numLeaves_le_natAbs_leftmostLeaf_add_one` (`Papers/arxiv-2405.10455/Defs.lean`) and `Papers.arxiv_2405_10455.kNumLeaves_le_natAbs_kLeftmostLeaf_add_one` (`Papers/arxiv-2405.10455/ChainDefs.lean`) establish $\Lambda_n \le |L_n| + 1$ for all delay sequences and $n \in \mathbb{Z}$, which suffices for almost sure boundedness of $(\Lambda_n)_{n \ge 1}$ in `thm_M_bounded_as` and `k_thm_M_bounded_as`.

2. **`Surf2arXiv.tex:693` (proof of Theorem 5, part (i)) and `Surf2arXiv.tex:922` (proof of Theorem 6): invoking Corollary 9 without $q_1 > 0$**
   - **Compiled claim**: Both proofs apply Corollary 9 (`Surf2arXiv.tex:661-667`), whose hypotheses explicitly include $q_1 > 0$, to obtain an almost surely finite positive random variable $N$ satisfying $N \in S_n$ for all $n \ge N$. Neither Theorem 5 (`Surf2arXiv.tex:516-523`) nor Theorem 6 (`Surf2arXiv.tex:535-538`, which assumes only aperiodicity $\gcd(\operatorname{supp}(Z)) = 1$) assumes $q_1 > 0$.
   - **Why false as invoked under standing assumptions**: Whenever $q_1 = 0$ — even for an aperiodic, bounded delay distribution such as $q_2 = q_3 = 1/2$ ($\mathbb{E}[Z] = 5/2 < \infty$, $\mathbb{E}[\min(Z, W)] < \infty$) — every step satisfies $\min(Z_{N+1}, W_{N+1}) \ge 2$ almost surely, so vertex $N + 1$ jumps past $N$ directly to $N + 1 - \min(Z_{N+1}, W_{N+1}) \le N - 1 < N$ and thus $N \notin S_{N+1}$ for every positive $N$. Hence the conclusion of Corollary 9 fails almost surely whenever $q_1 = 0$.
   - **Formalized counterexample**: `Papers.arxiv_2405_10455.corollary_surf_counterexample_without_q1_pos` in `Papers/arxiv-2405.10455/SummaryWitnesses.lean`.
   - **Sharp repair**: `Papers.arxiv_2405_10455.exists_window_barrier_of_integrable` and `Papers.arxiv_2405_10455.exists_windowBarrierTime_of_integrable` (`Papers/arxiv-2405.10455/OneChoice.lean`) prove, without assuming $q_1 > 0$, that finite mean implies the existence of a deterministic window width $K \ge 1$ and an almost surely finite barrier time $M(\omega) \ge 1$ such that every $n \ge M(\omega) + K$ reaches at least one vertex in $[M(\omega), M(\omega) + K)$ along $S_n$ (equivalently $R_n \ge \min_{M(\omega) \le j < M(\omega) + K} R_j$ and $\Lambda_n \ge \min_{M(\omega) \le j < M(\omega) + K} \Lambda_j$). This yields full unconditional proofs of `as_thm_Emin_lt_infty_part1`, `L_to_infinity_as`, `k_L_to_infinity_as`, `k_as_thm_Emin_lt_infty_part1`, and `ae_tendsto_kPrefVal_of_isStronglyConsistentConfigThree` without requiring $q_1 > 0$.
