# Towards a Theory of Pragmatic Information (`arXiv:2403.12324v8`)

Lean 4 formalization of Edward D. Weinberger, *Towards a Theory of Pragmatic Information*
(`arXiv:2403.12324v8`).

## Source & Attribution

- **Title**: *Towards a Theory of Pragmatic Information*
- **Author(s)**: Edward D. Weinberger (Department of Finance and Risk Engineering, NYU Tandon School of Engineering)
- **Copyright**: Copyright © 2026 Edward D. Weinberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12324 (`arXiv:2403.12324v8`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2403_12324.lean` and `Papers/arxiv_2403_12324/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2403.12324v8` by translating its definitions, examples, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, theorem, corollary, figure claim (`Figure1.png`), and quantitative example in
Sections 2–7 of `arXiv:2403.12324v8`
(`082526_first_prag_info_paper.tex`) is formalized in
`namespace Papers.arxiv_2403_12324`. Where a literal reading of the source statement fails as
written (specifically, one-shot integer codeword equality in Theorems 2.3.1 and 3.2.3), the
formalization provides both standard-Lean-axioms counterexample theorems and the repaired /
intended mathematical formulations (ideal self-information lengths, dyadic distributions,
unit-width bounds, and asymptotic $n$-block coding rates), with zero omitted downstream results
(see [Refuted Key Results](#refuted-key-results)). Additional implicit-quantifier clarifications,
subtle side-condition refinements, and minor typographical notes are documented in
[Formalization Notes](#formalization-notes).

## Module Structure and Section Correspondence

| Paper Section | Lean Module | Main Formalized Results |
| :--- | :--- | :--- |
| Section 2.2, Section 2.3 (Theorems 2.3.2–2.3.4, Corollary), and Section 3 base definition | `Papers/arxiv_2403_12324/SingleMessage.lean` | Single-message pragmatic information $D_\Delta(\mathbf{p}_m \parallel \mathbf{q})$ (`Papers.arxiv_2403_12324.pragmaticInfo`, `Papers.arxiv_2403_12324.pmfPragmaticInfo`) bridged to `InformationTheory.discreteKLDiv`, `InformationTheory.pmfKLDivBase2`, and `InformationTheory.klDiv`; zero update, message-length invariance (`Papers.arxiv_2403_12324.pragmaticInfo_congr_msg`, `Papers.arxiv_2403_12324.exists_list_bool_ne_length_pragmaticInfo_eq`), strict mixture novelty monotonicity (`Papers.arxiv_2403_12324.pragmaticInfo_mix_prior_strictMonoOn`), and the shopkeeper contrast (`Papers.arxiv_2403_12324.pragmaticInfo_shopkeeper_pos_and_zero_ignore`); KL chain rule Theorem 2.3.2 (`Papers.arxiv_2403_12324.pragmaticInfo_chain_rule`) and independent additivity (`Papers.arxiv_2403_12324.pragmaticInfo_add_of_indep`, `Papers.arxiv_2403_12324.pmfPragmaticInfo_pi_const`); non-negativity and Gibbs equality Theorem 2.3.3 (`Papers.arxiv_2403_12324.pragmaticInfo_nonneg`, `Papers.arxiv_2403_12324.pragmaticInfo_eq_zero_iff`); joint convexity Theorem 2.3.4 (`Papers.arxiv_2403_12324.pragmaticInfo_convex`, `Papers.arxiv_2403_12324.pragmaticInfo_convex_finset`); pragmatically definitive messages (`Papers.arxiv_2403_12324.IsPragmaticallyDefinitive`, `Papers.arxiv_2403_12324.unitDist`) and the $\max_i (-\log_2 q_i)$ bound and attainment (`Papers.arxiv_2403_12324.pragmaticInfo_le_sup'_neg_logb`, `Papers.arxiv_2403_12324.exists_isPragmaticallyDefinitive_pragmaticInfo_eq_sup'`); ensemble definition (`Papers.arxiv_2403_12324.ensemblePragmaticInfo`). |
| Section 2.3 (Theorem 2.3.1) and Section 3.2 (Theorem 3.2.3) | `Papers/arxiv_2403_12324/WrongCode.lean` | Ideal self-information lengths and exact single-message/ensemble Wrong Code equalities (`Papers.arxiv_2403_12324.idealBinaryCodeLength`, `Papers.arxiv_2403_12324.expected_idealBinaryCodeLength_sub_eq_pragmaticInfo`, `Papers.arxiv_2403_12324.sum_expected_idealBinaryCodeLength_sub_eq_ensemblePragmaticInfo`); dyadic exact equality and optimal prefix-free existence (`Papers.arxiv_2403_12324.expectedCodeLength_sub_eq_pmfPragmaticInfo_of_dyadic`, `Papers.arxiv_2403_12324.exists_isOptimalBinaryPrefixFreeCode_sub_eq_of_dyadic`, `Papers.arxiv_2403_12324.exists_dyadic_bool_optimalPrefixFreeCode_eq_pmfPragmaticInfo`); Cover–Thomas Shannon ceiling code inequalities and unit-interval sandwich, both full-support and support-restricted (`Papers.arxiv_2403_12324.pmfEntropyBase_two_add_pmfPragmaticInfo_le_expectedCodeLength_shannon`, `Papers.arxiv_2403_12324.expectedCodeLength_shannon_lt_pmfEntropyBase_two_add_pragmatic_add_one`, `Papers.arxiv_2403_12324.pmfPragmaticInfo_sub_one_lt_expectedCodeLength_sub_and_lt_add_one`, `Papers.arxiv_2403_12324.exists_isPrefixFreeCode_support_wrongCode_bounds`, `Papers.arxiv_2403_12324.ensemble_shannonCodeLength_sub_bounds`); asymptotic $n$-block prefix-free coding rate convergence (`Papers.arxiv_2403_12324.tendsto_block_wrongCode_rate`, `Papers.arxiv_2403_12324.tendsto_block_support_wrongCode_rate`, `Papers.arxiv_2403_12324.tendsto_ensemble_block_wrongCode_rate`); non-dyadic `Bool` counterexamples for Shannon ceiling, optimal prefix-free, optimal uniquely decodable, and ensemble prefix-free codes (`Papers.arxiv_2403_12324.exists_pmf_bool_wrongCode_shannonCodeLength_ne_pmfPragmaticInfo`, `Papers.arxiv_2403_12324.exists_pmf_bool_optimalPrefixFreeCode_ne_pmfPragmaticInfo`, `Papers.arxiv_2403_12324.exists_pmf_bool_optimalUDCode_ne_pmfPragmaticInfo`, `Papers.arxiv_2403_12324.exists_ensemble_bool_optimalPrefixFreeCode_ne`). |
| Section 2.1 and Section 3.1 (static trial-$(T+1)$ model) | `Papers/arxiv_2403_12324/OneArmedBandit.lean` | Laplace's Rule of Succession $\hat{\pi}(w, T) = \frac{w+1}{T+2}$ (`Papers.arxiv_2403_12324.laplaceSuccession`), decreasing single-trial sensitivity (`Papers.arxiv_2403_12324.laplaceSuccession_win_sub_loss`, `Papers.arxiv_2403_12324.laplaceSuccession_win_sub_loss_strictAntiOn`, `Papers.arxiv_2403_12324.tendsto_laplaceSuccession_win_sub_loss`), and per-play / $T$-trial binary Shannon entropy (`Papers.arxiv_2403_12324.binaryTrialShannonEntropy`, `Papers.arxiv_2403_12324.shannonEntropyRVReal_const_of_hasLaw_bernoulliTrial`, `Papers.arxiv_2403_12324.totalShannonEntropy_iid_bernoulliTrial_pmf`, `Papers.arxiv_2403_12324.shannonEntropyRVReal_pi_bernoulliTrial`, plus display sign-omission witnesses `Papers.arxiv_2403_12324.binaryTrialShannonEntropy_literal_neg` and `Papers.arxiv_2403_12324.binaryTrialShannonEntropy_literal_total_neg`); trial-$(T+1)$ prior and win/loss posteriors (`Papers.arxiv_2403_12324.banditPrior`, `Papers.arxiv_2403_12324.banditWinPosterior`, `Papers.arxiv_2403_12324.banditLossPosterior`, plus line-289 typo witness `Papers.arxiv_2403_12324.laplaceSuccession_succ_ne_loss_formula`); closed-form formulas, win–loss symmetry, and strict positivity (`Papers.arxiv_2403_12324.pragmaticInfo_banditWinPosterior`, `Papers.arxiv_2403_12324.pragmaticInfo_banditLossPosterior`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_bandit_eq_closed_form`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_bandit_one_sub_mul`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_bandit_pos`). |
| Section 3.1 (asymptotics, monotonicity, Figure 1) | `Papers/arxiv_2403_12324/OneArmedBanditAsymptotics.lean` | Kolmogorov SLLN convergence for i.i.d. Bernoulli trials and `Measure.infinitePi` across all $\pi \in [0, 1]$ (`Papers.arxiv_2403_12324.banditWinCount`, `Papers.arxiv_2403_12324.ae_tendsto_banditWinCount_div_of_iid`, `Papers.arxiv_2403_12324.tendsto_ensemblePragmaticInfo_bandit_of_tendsto_div`, `Papers.arxiv_2403_12324.ae_tendsto_ensemblePragmaticInfo_bandit_of_iid`, `Papers.arxiv_2403_12324.ae_tendsto_ensemblePragmaticInfo_bandit_infinitePi`, `Papers.arxiv_2403_12324.tendsto_ensemblePragmaticInfo_bandit`); logarithm-argument monotonicity bands, endpoint limits at $\pi = 0, 1$ (`Papers.arxiv_2403_12324.tendsto_banditWinLogArg_zero`, `Papers.arxiv_2403_12324.banditWinLogArg_zero_strictMonoOn`), and small-$T$ counterexamples (`Papers.arxiv_2403_12324.banditWinLogArg_one_fourth_zero_lt_one`, `Papers.arxiv_2403_12324.banditLossLogArg_three_fourths_zero_lt_one`); global strict $T$-decrease of $\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$ (`Papers.arxiv_2403_12324.strictAntiOn_ensemblePragmaticInfo_bandit_mul`) and Figure 1 ordering across $\pi = 0.3 < 0.4 < 0.5$ (`Papers.arxiv_2403_12324.ensemblePragmaticInfo_bandit_figure1_ordering`). |
| Section 3 preamble and Section 3.2 (Theorems 3.2.1, 3.2.2, 3.2.4) | `Papers/arxiv_2403_12324/Ensemble.lean` | Sample averages $\Phi_N$, empirical-frequency limit, Birkhoff pointwise ergodic theorem, and Kolmogorov SLLN for i.i.d. and `Measure.infinitePi` sequences (`Papers.arxiv_2403_12324.sampleAvgPragmaticInfo`, `Papers.arxiv_2403_12324.tendsto_sampleAvgPragmaticInfo_of_empiricalFreq`, `Papers.arxiv_2403_12324.ae_tendsto_sampleAvgPragmaticInfo_of_ergodic`, `Papers.arxiv_2403_12324.ae_tendsto_sampleAvgPragmaticInfo_of_iid`, `Papers.arxiv_2403_12324.ae_tendsto_sampleAvgPragmaticInfo_infinitePi`); non-negativity Theorem 3.2.1 (`Papers.arxiv_2403_12324.ensemblePragmaticInfo_nonneg`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_zero_iff`); pragmatically definitive ensembles and Upper Bound Theorem 3.2.2 (`Papers.arxiv_2403_12324.IsPragmaticallyDefinitiveEnsemble`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_unitDist`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_neg_sum_of_isPragmaticallyDefinitiveEnsemble`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_le_neg_sum_mul_logb`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_le_sup'_neg_logb`, `Papers.arxiv_2403_12324.exists_map_ensemblePragmaticInfo_le_neg_sum_mul_logb_le_sup'`, plus uncoupled-$k$ counterexample `Papers.arxiv_2403_12324.exists_bool_not_ensemblePragmaticInfo_le_neg_sum_mul_logb_arbitrary_map`); joint/conditional pragmatic information and Chain Rule Theorem 3.2.4 (`Papers.arxiv_2403_12324.jointEnsemblePragmaticInfo`, `Papers.arxiv_2403_12324.condEnsemblePragmaticInfo`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_chain_rule`). |
| Section 3.2 (worked Boolean example) and Section 3.3 | `Papers/arxiv_2403_12324/PragmaticIndependence.lean` | Worked Boolean example showing conditioning can strictly increase pragmatic information ($\Phi_{\Delta,\Delta'} = 2$, $\Phi_{\Delta'|\Delta} = 1$, $\Phi_\Delta = 1$, $\Phi_{\Delta'} = 3/4 < 1$, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_boolExample_M'_lt_cond`, `Papers.arxiv_2403_12324.boolExample_chain_rule`); pragmatic independence (`Papers.arxiv_2403_12324.ArePragmaticallyIndependent`), product additivity (`Papers.arxiv_2403_12324.arePragmaticallyIndependent_of_fullJoint_prod`, `Papers.arxiv_2403_12324.arePragmaticallyIndependent_of_product`), non-necessity under conditional uninformativeness (`Papers.arxiv_2403_12324.arePragmaticallyIndependent_of_uninformative_right`, `Papers.arxiv_2403_12324.exists_bool_arePragmaticallyIndependent_not_product_msgDist`), XOR one-time-pad counterexample to marginal-only uninformativeness (`Papers.arxiv_2403_12324.exists_bool_not_arePragmaticallyIndependent_of_uninformative_right_marginal`), and non-sufficiency of probabilistic message independence (`Papers.arxiv_2403_12324.not_arePragmaticallyIndependent_boolExample`). |
| Section 4, Section 5, Section 6 & Section 7 | `Papers/arxiv_2403_12324/MutualInfoAndDisinformation.lean` | Section 4 disinformation partition $\mathcal{M} = \mathcal{I}_\Delta \cup \mathcal{D}_\Delta \cup \mathcal{U}_\Delta$, value-function partition `Papers.arxiv_2403_12324.MessageUtilityPartition.ofValue`, and pragmatic noise `Papers.arxiv_2403_12324.MessageUtilityPartition.pragmaticNoise` (`Papers.arxiv_2403_12324.subEnsemblePragmaticInfo`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_add_of_partition`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_pragmaticNoise_add_useful`, `Papers.arxiv_2403_12324.exists_fin3_ofValue_partition_and_pragmaticNoise`, plus line 545–546 union typo witnesses `Papers.arxiv_2403_12324.irrelevant_union_useful_ne_pragmaticNoise` and `Papers.arxiv_2403_12324.exists_fin3_ofValue_irrelevant_union_useful_ne_pragmaticNoise`); Section 5 marginal posterior $\mathbf{p}$ (`Papers.arxiv_2403_12324.marginalPosterior`), base-2 mutual information $\mathcal{I}(\mathcal{M}; \Omega)$ (`Papers.arxiv_2403_12324.ensembleMutualInfo`), and Free-Information Decomposition ($\Phi_\Delta = \mathcal{I} + D_\Delta(\mathbf{p} \parallel \mathbf{q}) = \mathcal{H}(\mathcal{M}) - H(\mathcal{M} \mid \Omega) + D_\Delta(\mathbf{p} \parallel \mathbf{q})$, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_ensembleMutualInfo_add_pragmaticInfo_marginal`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_messageShannonEntropy_sub_cond_add_pragmaticInfo_marginal`), bridged to `InformationTheory.entropyRVBits`, `InformationTheory.condEntropyRVBits`, `InformationTheory.mutualInfoRVBase2`, and `InformationTheory.klDiv` via `Papers.arxiv_2403_12324.ensembleJointPMF`, mutual information lower bound (`Papers.arxiv_2403_12324.ensembleMutualInfo_le_ensemblePragmaticInfo`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_ensembleMutualInfo_iff`), and bijective reduction (`Papers.arxiv_2403_12324.ensemblePragmaticInfo_unitDist_equiv_eq_messageShannonEntropy`); Sections 6–7 participant-relative Efficient Market Hypothesis (`Papers.arxiv_2403_12324.IsParticipantMarketEfficient`), Fama monotonicity (`Papers.arxiv_2403_12324.IsParticipantMarketEfficient.mono`), zero-computation efficiency (`Papers.arxiv_2403_12324.isParticipantMarketEfficient_of_forall_eq_prior`, `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_zero_of_forall_eq_prior_regardless_of_len`), and multi-participant heterogeneity (`Papers.arxiv_2403_12324.exists_bool_market_efficient_for_one_participant_and_not_another`). |
| Umbrella | `Papers/arxiv_2403_12324.lean` | Re-exports all seven leaf modules in `Papers/arxiv_2403_12324/`. |

## Refuted Key Results

Where a headline theorem in `arXiv:2403.12324v8` (`082526_first_prag_info_paper.tex`) fails as
literally stated under standard hypotheses, this formalization proves public `0`-`sorry`
standard-Lean-axioms counterexample theorems alongside the repaired mathematical statements (with
zero omitted downstream theorems):

- **Theorem 2.3.1 (*Wrong Code Theorem*, `082526_first_prag_info_paper.tex:144`, `arXiv:2403.12324v8`) & Theorem 3.2.3 (`082526_first_prag_info_paper.tex:351`, `arXiv:2403.12324v8`)**: Under one-shot integer binary codeword lengths, exact equality $\mathcal{E}[L_{\mathbf{q}}(\omega) - L_{\mathbf{p}_m}(\omega)] = D_\Delta(\mathbf{p}_m \parallel \mathbf{q})$ (and its ensemble counterpart) is refuted on `Bool` for Shannon ceiling codes (`Papers.arxiv_2403_12324.exists_pmf_bool_wrongCode_shannonCodeLength_ne_pmfPragmaticInfo`), optimal binary prefix-free codes (`Papers.arxiv_2403_12324.exists_pmf_bool_optimalPrefixFreeCode_ne_pmfPragmaticInfo`, `Papers.arxiv_2403_12324.exists_ensemble_bool_optimalPrefixFreeCode_ne`), and optimal binary uniquely decodable codes (`Papers.arxiv_2403_12324.exists_pmf_bool_optimalUDCode_ne_pmfPragmaticInfo`). Exact equality holds for continuous ideal self-information code lengths, dyadic distributions, and asymptotic $n$-block coding rates, and general one-shot integer Shannon codes satisfy the strict unit-width interval $(D_\Delta - 1, D_\Delta + 1)$ (see [Formalization Notes](#formalization-notes)); all downstream theorems are formalized in full under these repaired formulations.

Minor editorial errata and implicit-quantifier / side-condition clarifications (including the
un-re-quantified outcome map $k(m)$ in Theorem 3.2.2 and the Section 4 union typo on lines
545–546) are documented separately in [Formalization Notes](#formalization-notes).

## Formalization Notes

All counterexamples, clarifications, and adjusted formulations below are proved in
`namespace Papers.arxiv_2403_12324` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) against `arXiv:2403.12324v8` (`082526_first_prag_info_paper.tex`).

### 1. Ideal Self-Information Lengths vs. Integer Binary Codeword Lengths in the Wrong Code Theorem

- **Source location (`arXiv:2403.12324v8`)**:
  - Section 2.3, Theorem 2.3.1 (*Wrong Code Theorem*, `082526_first_prag_info_paper.tex:144`,
    lines 144–163).
  - Section 3.2, Theorem 3.2.3 (*Wrong Code Theorem for Pragmatic Information*,
    `082526_first_prag_info_paper.tex:351`, lines 351–354).
- **Source statement and proof**:
  Theorem 2.3.1 states that if $L_{\mathbf{q}}(\omega)$ and $L_{\mathbf{p}_m}(\omega)$ are the
  lengths, in bits, of the shortest binary code required to communicate outcome $\omega$ under prior
  probabilities $\mathbf{q}$ and posterior probabilities $\mathbf{p}_m$, respectively, then
  $$\mathcal{E}\left[L_{\mathbf{q}}(\omega) - L_{\mathbf{p}_m}(\omega)\right] = D_\Delta(\mathbf{p}_m \parallel \mathbf{q}),$$
  where the expectation $\mathcal{E}[\cdot]$ is taken under $\mathbf{p}_m$. The proof in lines
  153–163 cites the Cover & Thomas Shannon code bounds
  $$\mathcal{H}(\mathbf{p}_m) + D(\mathbf{p}_m \parallel \mathbf{q}) \le \mathcal{E}\left[L_{\mathbf{q}}(\omega)\right] < \mathcal{H}(\mathbf{p}_m) + D_\Delta(\mathbf{p}_m \parallel \mathbf{q}) + 1$$
  and
  $$\mathcal{H}(\mathbf{p}_m) \le \mathcal{E}\left[L_{\mathbf{p}_m}(\omega)\right] < \mathcal{H}(\mathbf{p}_m) + 1,$$
  and concludes that equality follows upon subtracting the second set of inequalities from the
  first.
- **Note**:
  Subtracting the second unit-width interval $[\mathcal{H}(\mathbf{p}_m), \mathcal{H}(\mathbf{p}_m) + 1)$
  from the first unit-width interval
  $[\mathcal{H}(\mathbf{p}_m) + D_\Delta(\mathbf{p}_m \parallel \mathbf{q}), \mathcal{H}(\mathbf{p}_m) + D_\Delta(\mathbf{p}_m \parallel \mathbf{q}) + 1)$
  yields the strict interval bound
  $$D_\Delta(\mathbf{p}_m \parallel \mathbf{q}) - 1 < \mathcal{E}\left[L_{\mathbf{q}}(\omega) - L_{\mathbf{p}_m}(\omega)\right] < D_\Delta(\mathbf{p}_m \parallel \mathbf{q}) + 1$$
  rather than exact equality. Exact equality holds when $L_{\mathbf{q}}(\omega) = -\log_2 q(\omega)$
  and $L_{\mathbf{p}_m}(\omega) = -\log_2 p_m(\omega)$ denote continuous ideal Shannon
  self-information lengths, when $\mathbf{q}$ and $\mathbf{p}_m$ are dyadic distributions
  ($q_i = 2^{-\ell_q(i)}$, $p_{i|m} = 2^{-\ell_p(i)}$), or asymptotically per symbol as block length
  $n \to \infty$. For non-dyadic full-support distributions with one-shot integer codeword lengths
  (Shannon ceiling lengths $\lceil -\log_2 q_i \rceil$, optimal binary prefix-free codes, or optimal
  uniquely decodable codes), the expected codeword length difference does not equal
  $D_\Delta(\mathbf{p}_m \parallel \mathbf{q})$.
- **Counterexamples in Lean (`Papers/arxiv_2403_12324/WrongCode.lean`)**:
  - `Papers.arxiv_2403_12324.exists_pmf_bool_wrongCode_shannonCodeLength_ne_pmfPragmaticInfo`:
    on $\Omega = \mathrm{Bool}$ with full-support prior $\mathbf{q} = (1/2, 1/2)$ and posterior
    $\mathbf{p}_m = (1/3, 2/3)$, the Shannon ceiling codeword lengths satisfy
    $\mathcal{E}_{\mathbf{p}_m}[\lceil -\log_2 q \rceil - \lceil -\log_2 p_m \rceil] \ne D_\Delta(\mathbf{p}_m \parallel \mathbf{q})$.
  - `Papers.arxiv_2403_12324.exists_pmf_bool_optimalPrefixFreeCode_ne_pmfPragmaticInfo` and
    `Papers.arxiv_2403_12324.exists_pmf_bool_optimalUDCode_ne_pmfPragmaticInfo`: on $\Omega = \mathrm{Bool}$
    with the same distributions, optimal 1-bit prefix-free or uniquely decodable binary codes exist
    for both $\mathbf{q}$ and $\mathbf{p}_m$ and always have expected length difference
    $1 - 1 = 0 \ne D_\Delta(\mathbf{p}_m \parallel \mathbf{q}) > 0$.
  - `Papers.arxiv_2403_12324.exists_ensemble_bool_optimalPrefixFreeCode_ne`: ensemble counterexample
    on $\mathcal{M} = \Omega = \mathrm{Bool}$ showing the ensemble expected integer optimal code-length
    difference differs from $\Phi_\Delta(\mathcal{M}; \Omega)$.
- **Amended statements in Lean (`Papers/arxiv_2403_12324/WrongCode.lean`)**:
  - Ideal self-information code lengths (exact equality):
    `Papers.arxiv_2403_12324.expected_idealBinaryCodeLength_sub_eq_pragmaticInfo` and
    `Papers.arxiv_2403_12324.sum_expected_idealBinaryCodeLength_sub_eq_ensemblePragmaticInfo`.
  - Dyadic distributions (exact equality for integer codeword lengths and existence of attaining
    optimal prefix-free codes, including support-restricted posteriors):
    `Papers.arxiv_2403_12324.expectedCodeLength_sub_eq_pmfPragmaticInfo_of_dyadic`,
    `Papers.arxiv_2403_12324.exists_isOptimalBinaryPrefixFreeCode_sub_eq_of_dyadic`, and
    `Papers.arxiv_2403_12324.exists_dyadic_bool_optimalPrefixFreeCode_eq_pmfPragmaticInfo`.
  - General distributions with integer Shannon ceiling codeword lengths (full-support and
    support-restricted) and asymptotic $n$-block coding rates:
    `Papers.arxiv_2403_12324.pmfEntropyBase_two_add_pmfPragmaticInfo_le_expectedCodeLength_shannon`,
    `Papers.arxiv_2403_12324.expectedCodeLength_shannon_lt_pmfEntropyBase_two_add_pragmatic_add_one`,
    `Papers.arxiv_2403_12324.pmfPragmaticInfo_sub_one_lt_expectedCodeLength_sub_and_lt_add_one`,
    `Papers.arxiv_2403_12324.exists_isPrefixFreeCode_support_wrongCode_bounds`,
    `Papers.arxiv_2403_12324.ensemble_shannonCodeLength_sub_bounds`,
    `Papers.arxiv_2403_12324.exists_isPrefixFreeCode_block_wrongCode_bounds`,
    `Papers.arxiv_2403_12324.tendsto_block_wrongCode_rate`,
    `Papers.arxiv_2403_12324.exists_isPrefixFreeCode_support_block_wrongCode_bounds`,
    `Papers.arxiv_2403_12324.tendsto_block_support_wrongCode_rate`,
    `Papers.arxiv_2403_12324.exists_isPrefixFreeCode_ensemble_block_wrongCode_bounds`, and
    `Papers.arxiv_2403_12324.tendsto_ensemble_block_wrongCode_rate`.

### 2. Implicit Quantifier on $k(m)$ in the Intermediate Inequality of Theorem 3.2.2

- **Source location (`arXiv:2403.12324v8`)**:
  Section 3.2, Theorem 3.2.2 (*Upper Bound on Pragmatic Information*,
  `082526_first_prag_info_paper.tex:346`, lines 334–349).
- **Source statement**:
  Immediately following the definition of a pragmatically definitive ensemble (lines 334–336) and
  the derivation of $\Phi_\Delta(\mathcal{M}; \Omega) = -\sum_m \varphi_m \log_2 q_{k(m)}$ when
  $p_{i|m} = \delta_{i, k(m)}$ maps each message $m$ deterministically to outcome $k(m)$ (lines
  337–342), Theorem 3.2.2 states:
  $$\Phi_\Delta(\mathcal{M}; \Omega) \le -\sum_m \varphi_m \log q_{k(m)} \le \max_i (-\log q_i).$$
- **Note**:
  In the theorem display, the mapping $k : \mathcal{M} \to \Omega$ is carried over implicitly from
  the preceding pragmatically definitive discussion without being re-quantified for general
  ensembles. The outer bound $\Phi_\Delta(\mathcal{M}; \Omega) \le \max_i (-\log_2 q_i)$ holds
  unconditionally for every message ensemble, and the second inequality
  $-\sum_m \varphi_m \log_2 q_{k(m)} \le \max_i (-\log_2 q_i)$ holds for every mapping
  $k : \mathcal{M} \to \Omega$. For a general (non-definitive) ensemble, the first inequality
  $\Phi_\Delta(\mathcal{M}; \Omega) \le -\sum_m \varphi_m \log_2 q_{k(m)}$ holds when $k(m)$
  satisfies $q_{k(m)} \le q_i$ on the support of $\mathbf{p}_m$ (for example, choosing a
  support-minimizing $k(m)$ or $k(m) \in \arg\max_i (-\log_2 q_i)$), though it does not hold for an
  arbitrary uncoupled map $k : \mathcal{M} \to \Omega$.
- **Lean formalization (`Papers/arxiv_2403_12324/Ensemble.lean`)**:
  - Pragmatically definitive ensemble identity:
    `Papers.arxiv_2403_12324.ensemblePragmaticInfo_unitDist` and
    `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_neg_sum_of_isPragmaticallyDefinitiveEnsemble`.
  - Intermediate upper bound when $q_{k(m)} \le q_i$ on the support of $\mathbf{p}_m$:
    `Papers.arxiv_2403_12324.ensemblePragmaticInfo_le_neg_sum_mul_logb`.
  - Second inequality for any outcome mapping $k$:
    `Papers.arxiv_2403_12324.neg_sum_mul_logb_le_sup'_neg_logb`.
  - Joint existence of a support-minimizing $k$ witnessing both inequalities, and unconditional
    maximum upper bound:
    `Papers.arxiv_2403_12324.exists_map_ensemblePragmaticInfo_le_neg_sum_mul_logb_le_sup'` and
    `Papers.arxiv_2403_12324.ensemblePragmaticInfo_le_sup'_neg_logb`.
  - Witness that an uncoupled choice of $k$ can violate the first inequality:
    `Papers.arxiv_2403_12324.exists_bool_not_ensemblePragmaticInfo_le_neg_sum_mul_logb_arbitrary_map`
    (on $\Omega = \mathcal{M} = \mathrm{Bool}$ with prior $\mathbf{q} = (1/4, 3/4)$ and posterior
    concentrated on the outcome of prior mass $1/4$, choosing $k(m)$ to point to the outcome of
    prior mass $3/4$ yields $\Phi_\Delta(\mathcal{M}; \Omega) = 2 > \log_2(4/3) = -\sum_m \varphi_m \log_2 q_{k(m)}$).

### 3. Monotonicity and Endpoint Limits of Bandit Logarithm Arguments

- **Source location (`arXiv:2403.12324v8`)**:
  Section 3.1 (`082526_first_prag_info_paper.tex:317`, lines 317–318).
- **Source claim**:
  Following the closed-form expression for $\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$, the text asserts
  that the arguments of all logarithms approach $1$ monotonically as $T$ grows, so that the pragmatic
  information converges to $0$.
- **Note**:
  Along $w = \pi T$ with $\pi \in [0, 1]$ and $T \ge 0$, the shared ratio
  $\frac{T+2}{T+3}$ (`banditSharedLogArg`) is indeed strictly increasing to $1$ on $[0, \infty)$.
  However, the win ratio `banditWinLogArg π T = ((π * T + 2) * (T + 2)) / ((T + 3) * (π * T + 1))`
  and the loss ratio `banditLossLogArg π T = banditWinLogArg (1 - π) T` behave as follows:
  - `banditWinLogArg π` is globally strictly decreasing on $[0, \infty)$ iff $\pi \in [1/3, 1]$, and
    `banditLossLogArg π` is globally strictly decreasing on $[0, \infty)$ iff $\pi \in [0, 2/3]$.
  - For $\pi \in (0, 1/3)$, `banditWinLogArg π` initially increases near $T = 0$ before strictly
    decreasing on $[\max(0, 2/\pi - 6), \infty)$ toward $1$ (and symmetrically for
    `banditLossLogArg π` when $\pi \in (2/3, 1)$).
  - At the endpoints $\pi = 0$ and $\pi = 1$, `banditWinLogArg 0 T = 2(T + 2)/(T + 3)` and
    `banditLossLogArg 1 T = 2(T + 2)/(T + 3)` are strictly increasing on $[0, \infty)$ and converge to
    $2$ rather than $1$.
  Even so, $\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$ itself strictly decreases globally on $[0, \infty)$
  and converges to $0$ (both deterministically along $w = \pi T$ and a.s. under i.i.d. Bernoulli trials)
  for every $\pi \in [0, 1]$.
- **Counterexamples and exact regions in Lean (`Papers/arxiv_2403_12324/OneArmedBanditAsymptotics.lean`)**:
  - Small-$T$ non-monotonicity witnesses:
    `Papers.arxiv_2403_12324.banditWinLogArg_one_fourth_zero_lt_one`,
    `Papers.arxiv_2403_12324.banditWinLogArg_three_tenths_zero_lt_one_fifth`, and
    `Papers.arxiv_2403_12324.banditLossLogArg_three_fourths_zero_lt_one`.
  - Endpoint limit $2 \ne 1$ and strict increase:
    `Papers.arxiv_2403_12324.tendsto_banditWinLogArg_zero`,
    `Papers.arxiv_2403_12324.banditWinLogArg_zero_strictMonoOn`,
    `Papers.arxiv_2403_12324.tendsto_banditLossLogArg_one`, and
    `Papers.arxiv_2403_12324.banditLossLogArg_one_strictMonoOn`.
  - Global/eventual monotonicity and global decay of $\Phi_\Delta(\mathcal{M}_{T+1}; \Omega)$:
    `Papers.arxiv_2403_12324.strictAntiOn_banditWinLogArg_of_one_div_three_le`,
    `Papers.arxiv_2403_12324.strictAntiOn_banditLossLogArg_of_le_two_div_three`,
    `Papers.arxiv_2403_12324.strictAntiOn_banditWinLogArg_Ici`,
    `Papers.arxiv_2403_12324.strictAntiOn_banditLossLogArg_Ici`,
    `Papers.arxiv_2403_12324.strictAntiOn_ensemblePragmaticInfo_bandit_mul`, and
    `Papers.arxiv_2403_12324.tendsto_ensemblePragmaticInfo_bandit`.

### 4. Uninformative Right Ensemble Remark in Pragmatic Independence

- **Source location (`arXiv:2403.12324v8`)**:
  Section 3.3 (`082526_first_prag_info_paper.tex:486`, lines 486–487; prose cross-reference at
  `082526_first_prag_info_paper.tex:455`).
- **Source statement**:
  The text states that the product condition in Equation (3) (Section 3.3 Corollary) is not
  necessary for pragmatic independence because "any message $m$ is pragmatically independent of any
  other message $m' \in \mathcal{M}$ [for $\mathcal{M}'$] for which
  $D_{\Delta'}(\mathbf{p}_{m'} \parallel \mathbf{q}) = 0$ [for
  $D_{\Delta'}(\mathbf{p}'_{m'} \parallel \mathbf{q}') = 0$] for all $m' \in \mathcal{M}'$."
  (Line 455 also refers in prose to "Theorem 3.2.3" rather than Theorem 3.2.4, which appears in the
  Corollary on line 458.)
- **Note**:
  Since $\mathbf{p}'_{m'} = \mathbf{q}'$ for all $m'$ implies $\Phi_{\Delta'} = 0$, the chain rule
  $\Phi_{\Delta,\Delta'} = \Phi_\Delta + \Phi_{\Delta' \mid \Delta}$ shows that pragmatic
  independence ($\Phi_{\Delta,\Delta'} = \Phi_\Delta + \Phi_{\Delta'}$) holds if and only if
  $\Phi_{\Delta' \mid \Delta} = 0$, i.e., when the conditional posteriors also match the conditional
  prior ($p'_{i' \mid i, m, m'} = q'_{i' \mid i}$). Without conditional uninformativeness, marginal
  uninformativeness ($\mathbf{p}'_{m'} = \mathbf{q}'$ for all $m'$) is insufficient: an XOR
  one-time-pad coupling on `Bool` has independent uniform message distributions
  $\varphi_{m,m'} = \varphi_m \varphi'_{m'}$, product priors $q_{i,i'} = q_i q'_{i'}$, and
  $\mathbf{p}'_{m'} = \mathbf{q}'$ for every $m'$ (hence $\Phi_{\Delta'} = 0$), yet
  $\Phi_{\Delta,\Delta'} = 2 \ne 1 + 0 = \Phi_\Delta + \Phi_{\Delta'}$.
- **Formalization and counterexample in Lean (`Papers/arxiv_2403_12324/PragmaticIndependence.lean`)**:
  - Repaired sufficiency theorem (requiring conditional uninformativeness
    `∀ m m' i i', pCond m m' i i' = qCond i i'`):
    `Papers.arxiv_2403_12324.arePragmaticallyIndependent_of_uninformative_right` and
    `Papers.arxiv_2403_12324.exists_bool_arePragmaticallyIndependent_not_product_msgDist`.
  - Marginal-only counterexample:
    `Papers.arxiv_2403_12324.exists_bool_not_arePragmaticallyIndependent_of_uninformative_right_marginal`.

### 5. Editorial Erratum: Pragmatic Noise Union Formula in Section 4 (`v8`)

- **Source location (`arXiv:2403.12324v8`)**:
  Section 4 (`082526_first_prag_info_paper.tex:545`, lines 531–546).
- **Note**:
  After defining *pragmatic noise* as "the set of pragmatically irrelevant or disinformative messages
  with respect to a given $\Delta$" (lines 531–533, $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup
  \mathcal{D}_\Delta$, formalized via `Papers.arxiv_2403_12324.MessageUtilityPartition.ofValue`
  and `Papers.arxiv_2403_12324.MessageUtilityPartition.pragmaticNoise`), lines 545–546 contain a
  minor typographical slip, printing $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup \mathcal{U}_\Delta$
  instead of $\mathcal{I}_\Delta \cup \mathcal{D}_\Delta$. All downstream Section 4 results are
  formalized under the intended definition $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup \mathcal{D}_\Delta$.
- **Lean formalization (`Papers/arxiv_2403_12324/MutualInfoAndDisinformation.lean`)**:
  - `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_add_of_partition`,
    `Papers.arxiv_2403_12324.ensemblePragmaticInfo_eq_pragmaticNoise_add_useful`, and
    `Papers.arxiv_2403_12324.exists_fin3_ofValue_partition_and_pragmaticNoise` formalize the
    intended partition and noise decomposition.
  - `Papers.arxiv_2403_12324.irrelevant_union_useful_ne_pragmaticNoise` and
    `Papers.arxiv_2403_12324.exists_fin3_ofValue_irrelevant_union_useful_ne_pragmaticNoise`
    record that $\mathcal{I}_\Delta \cup \mathcal{U}_\Delta \ne \mathcal{N}_\Delta$ whenever
    $\mathcal{D}_\Delta$ or $\mathcal{U}_\Delta$ is nonempty.

### 6. Display Typography in Section 2.1 and Section 3.1

- **Source locations (`arXiv:2403.12324v8`)**:
  - Section 2.1, per-play and $T$-trial binary Shannon entropy displays
    (`082526_first_prag_info_paper.tex:85` and `082526_first_prag_info_paper.tex:88`).
  - Section 3.1, first line of the $\boldsymbol{\pi}_0$ display
    (`082526_first_prag_info_paper.tex:289`).
- **Lean witnesses (`Papers/arxiv_2403_12324/OneArmedBandit.lean`)**:
  1. **Lines 85 and 88 (binary Shannon entropy signs)**: In `v8`, line 85 fixed the earlier
     `(1 - p)` typo to `(1 - \pi)`, while both
     $\mathcal{H}(\mathbf{1}_t) = \pi \log_2 \pi + (1 - \pi)\log_2(1 - \pi)$ (line 85) and
     $T\mathcal{H}(\mathbf{1}_t) = T[\pi \log_2 \pi + (1 - \pi)\log_2(1 - \pi)]$ (line 88) omit the
     leading minus signs. The formalization defines the standard nonnegative binary entropy
     $-\pi \log_2 \pi - (1 - \pi)\log_2(1 - \pi)$ in
     `Papers.arxiv_2403_12324.binaryTrialShannonEntropy`, while
     `Papers.arxiv_2403_12324.binaryTrialShannonEntropy_literal_neg` and
     `Papers.arxiv_2403_12324.binaryTrialShannonEntropy_literal_total_neg` prove that the
     un-negated expressions are strictly negative on $(0, 1)$ (for $T \ge 1$).
  2. **Line 289 ($\boldsymbol{\pi}_0$ copy-paste argument typo)**: The first line of the display
     for the loss posterior $\boldsymbol{\pi}_0$ writes
     $\big(\hat{\pi}(w + 1, T + 1),\, 1 - \hat{\pi}(w + 1, T + 1)\big)$, whereas the immediately
     following fraction $\big(\frac{w + 1}{T + 3},\, \frac{T - w + 2}{T + 3}\big)$ on line 290 and
     the pragmatic information derivation on line 302 use $\hat{\pi}(w, T + 1)$. The formalization
     uses the mathematically consistent loss posterior
     `Papers.arxiv_2403_12324.banditLossPosterior`, while
     `Papers.arxiv_2403_12324.laplaceSuccession_succ_ne_loss_formula` proves
     $\hat{\pi}(w + 1, T + 1) \ne \frac{w + 1}{T + 3}$ for all $T \ge 0$.
