# OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions (`arXiv:2410.04328v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constrained entropy-maximization theorems,
Karush–Kuhn–Tucker optimality certificates, two-stage vocabulary-truncation divergence bounds, and
autoregressive coding and tokenization-consistency guarantees from *OD-Stega: LLM-Based Relatively
Secure Steganography via Optimized Distributions* (`arXiv:2410.04328v2`).

## Formalization Notes

**Paper**: *OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions*
**Authors**: Yu-Shin Huang, Peter Just, Hanyun Yin, Krishna Narayanan, Ruihong Huang, Chao Tian
**Source version**: `arXiv:2410.04328v2` (`ARR2025May_July.tex`)

The notes below record statement and proof-derivation discrepancies in the compiled source of
`arXiv:2410.04328v2`, together with the finite-vocabulary counterexamples and amended statements
proved under standard Lean axioms in `Papers.arxiv_2410_04328`.

---

### 1. Boundary Endpoints and Normalization Multiplier in KL-Constrained Optimization

- **Source location**: `ARR2025May_July.tex` (`arXiv:2410.04328v2`), Section 3.2, Theorem 1
  (`\label{thm:Pxvalue_KL}`, lines 200–218) and Lemma 1
  (`\label{lemma:ulargerthan0}`, lines 229–236); Appendix C (`\label{pf:KL_solution}`,
  `\label{eq:lagrangian}` at lines 514–517, `\label{eq:KKT-stationarity}` at lines 522–525, and KKT
  `Dual variables` display at lines 568–577, specifically line 575); and Appendix D
  (`\label{sec:pflemma_ulargerthan0}`, lines 599–606).
- **Note**:
  1. Theorem 1 and Lemma 1 state that for every $\delta$ in the closed interval
     $[0, \delta_{\max}]$, where $\delta_{\max} = \frac{1}{N_i} \sum_{j=1}^{N_i} \log
     \frac{1}{N_i P_j^i}$, there exists a finite temperature $T \ge 1$ such that the
     temperature-scaled distribution $Q_j^i(T) = {P_j^i}^{1/T} / \sum_{k=1}^{N_i} {P_k^i}^{1/T}$ satisfies $D_{\mathrm{KL}}(Q^i(T) \Vert P^i) = \delta$. When $P^i$
     is non-uniform on its support, every finite $T \ge 1$ has $1 / T > 0$, so $Q^i(T)$ remains
     strictly non-uniform and satisfies $D_{\mathrm{KL}}(Q^i(T) \Vert P^i) < \delta_{\max}$ and
     $H(Q^i(T)) < \log N_i$. The upper endpoint $\delta = \delta_{\max}$ is attained in the
     limit $T \to \infty$ by the uniform distribution on the support of $P^i$.
  2. Symmetrically, under the Appendix C–D substitution $1 / T = u / (1 + u)$, the lower endpoint
     $\delta = 0$ corresponds to $T = 1$ ($u \to \infty$), so for non-uniform $P^i$ no finite
     multiplier $u \ge 0$ achieves $D_{\mathrm{KL}}(Q^i(u) \Vert P^i) = 0$ (line 599). In addition,
     solving the natural-logarithm stationarity equation (`\label{eq:KKT-stationarity}`, lines
     522–525) derived from `\label{eq:lagrangian}` (lines 514–517) with $\lambda_j = 0$ gives
     normalization multiplier $\omega = (1 + u)(-1 + \log \sum_{j=1}^{N_i} {P_j^i}^{u/(1+u)})$
     rather than the reciprocal prefactor $(1 + u)^{-1}(-1 + \log \sum_{j=1}^{N_i}
     {P_j^i}^{u/(1+u)})$ written in the KKT `Dual variables` display at line 575.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2410_04328/KLOptimization.lean`):
  - Counterexamples on `P = (2/3, 1/3)` over `Fin 2`:
    `Papers.arxiv_2410_04328.erratum_kl_closed_endpoint_counterexample`,
    `Papers.arxiv_2410_04328.erratum_kl_lagrangian_omega_counterexample`, and
    `Papers.arxiv_2410_04328.not_exists_klTiltedOfU_klDiv_eq_zero`.
  - Amended statements: finite temperature $T \ge 1$ solves $D_{\mathrm{KL}}(Q^i(T) \Vert P^i) =
    \delta$ on $[0, \delta_{\max})$ (`exists_tempScale_klDiv_eq`,
    `existsUnique_tempScale_klDiv_eq`) with $\lim_{T \to \infty} D_{\mathrm{KL}}(Q^i(T) \Vert P^i)
    = \delta_{\max}$ (`tendsto_discreteKLDivPMF_tempScale_atTop`), the piecewise optimizer
    `klOptimalDist` transitions to `uniformOnSupport P` for $\delta \ge \delta_{\max}$ and is the
    unique global maximizer for all $\delta \ge 0$ (`pmfShannonEntropyReal_le_klOptimalDist`,
    `pmfShannonEntropyReal_eq_klOptimalDist_iff`), and the repaired KKT stationarity certificate
    holds on $(0, \delta_{\max})$ (`klOptimalDist_kkt_stationarity`).

---

### 2. Saturation Cap and KKT Dual Multipliers in Total-Variation Optimization

- **Source location**: `ARR2025May_July.tex` (`arXiv:2410.04328v2`), Appendix E
  (`\label{pf:TV_solution}`, sorted closed-form cases at lines 669–687, Lagrangian
  `\label{eq:lagrangianTV}` at lines 692–697, and KKT `Primal variables` / `Dual variables`
  displays on $S_L$ and $S_H$ at lines 749–846).
- **Note**:
  1. In the sorted piecewise water-filling formula on $S_L = \{j \in [1:N_i] \mid P_j^i < 1/N_i\}$
     (line 669 and line 749), when $N_i - K_L$ is the largest-mass index in $S_L$, the preceding
     index $N_i - K_L - 1$ belongs to $S_H$ and can strictly exceed $1 / N_i$. Consequently, the
     upper bracket $(K_L + 1) P_{N_i - K_L - 1}^i - \sum_{k=N_i-K_L}^{N_i} P_k^i$ can strictly
     exceed the saturation threshold $\sum_{k \in S_L} (1/N_i - P_k^i) = \frac{1}{2} D_{\mathrm{TV}}
     (\mathrm{unif}(P^i) \Vert P^i)$, causing the water-filling case and the uniform saturation
     case to overlap; evaluating the un-capped water-filling branch in that overlap raises the
     low-tail level above $1 / N_i$ and yields a strictly suboptimal distribution with negative
     low-tail multiplier in lines 764–783. (The symmetric phenomenon occurs at the boundary of
     $S_H$ in line 678 and line 800.)
  2. In the Lagrangian `\label{eq:lagrangianTV}` (lines 692–697), $u \ge 0$ is a single global
     multiplier for $\sum_{j=1}^{N_i} b_j \le \delta$ and $\omega$
     is a single normalization multiplier for $\sum_{j=1}^{N_i} Q_j^i = 1$. However, the $S_L$
     `Dual variables` display (lines 764–783) sets $u = -\log \bar{P}_{\mathrm{Low}}^i - \log N_i$
     while the $S_H$ `Dual variables` display (lines 815–834) sets
     $u = \log \bar{P}_{\mathrm{High}}^i + \log N_i$ (with $\omega = \log N_i - 1$ in both), which
     do not agree unless $\bar{P}_{\mathrm{Low}}^i \bar{P}_{\mathrm{High}}^i = 1 / N_i^2$. In
     addition, the $S_H$ `Primal Variables` display for $b_j$ (lines 806–811) writes the low-tail
     average $\frac{1}{K+1}(\frac{\delta}{2} + \sum_{k=N_i-K}^{N_i} P_k^i)$ on $[1:K+1] \subseteq
     S_H$ in place of $\bar{P}_{\mathrm{High}}^i$.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2410_04328/TVOptimization.lean`,
  `Papers/arxiv_2410_04328/TVClosedForm.lean`):
  - Counterexamples on `P = (7/10, 2/10, 1/10)` over `Fin 3`:
    `Papers.arxiv_2410_04328.erratum_tv_boundary_branch_overshoot` (at $\delta = 4/5$) and
    `Papers.arxiv_2410_04328.erratum_tv_dual_multiplier_mismatch` (at interior budget
    $\delta = 1/5$).
  - Amended statements: capping the sorted bracket upper endpoints by `halfTvMaxBudget P` yields
    the exact sorted closed form (`tvOptimalDist_eq_sorted_closed_form`), and setting the shared
    multipliers $u = (\log h - \log \ell) / 2$ and $\omega = -1 - (\log h + \log \ell) / 2$ with
    $b_j = |Q_j^i - P_j^i|$ satisfies all KKT stationarity, primal feasibility, dual feasibility,
    and complementary slackness conditions (`tvOptimalDist_kkt_certificate`), proving global
    optimality and uniqueness (`pmfShannonEntropyReal_le_tvOptimalDist`,
    `pmfShannonEntropyReal_eq_tvOptimalDist_iff`).

---

### 3. Discrete Renormalization Factor in Two-Stage Vocabulary Truncation

- **Source location**: `ARR2025May_July.tex` (`arXiv:2410.04328v2`), Section 4.2
  (`\label{sec:trunc}`, line 286), Theorem 3 (`\label{thm:KL_additive}`, lines 294–299), Appendix F
  (`\label{sec:pf_thm3}`, lines 866–870), and Appendix G
  (`\label{pf:choice_of_deltahat_TV}`, lines 900–905).
- **Note**: Section 4.2 defines the retained prefix length by the weak inequality
  $N_\epsilon = \min \{n \mid \sum_{j=1}^n P_j^i \ge 1 - \epsilon\}$ and writes the $\epsilon$-cutoff
  distribution as $\hat{P}_j^i(\epsilon) = \frac{1}{1-\epsilon} P_j^i$ on $[1:N_\epsilon]$, from
  which Appendix F (`\label{eq:cutoff_delta}`, lines 868–870) and Appendix G
  (`\label{eq:TV_cutoff_value}`, lines 902–904) evaluate
  $D_{\mathrm{KL}}(\hat{P}^i(\epsilon) \Vert P^i) = -\log(1 - \epsilon)$ and
  $D_{\mathrm{TV}}(\hat{P}^i(\epsilon) \Vert P^i) = 2\epsilon$ by substituting
  $\sum_{j=1}^{N_\epsilon} P_j^i = 1 - \epsilon$. On discrete finite vocabularies, the retained
  mass $M_\epsilon = \sum_{j=1}^{N_\epsilon} P_j^i$ can strictly exceed $1 - \epsilon$; scaling by
  $(1 - \epsilon)^{-1}$ instead of $M_\epsilon^{-1}$ produces weights summing to
  $M_\epsilon / (1 - \epsilon) > 1$, for which neither normalization nor two-stage KL additivity
  holds.
- **Lean counterexample and amended statements** (`Papers/arxiv_2410_04328/Truncation.lean`):
  - Counterexample on `P = (3/5, 3/10, 1/10)` over `Fin 3` at $\epsilon = 1/5$ ($N_\epsilon = 2$,
    $M_\epsilon = 9/10 > 4/5$):
    `Papers.arxiv_2410_04328.erratum_unnormalized_cutoff_counterexample`.
  - Amended statements: normalizing by the actual retained mass $M_\epsilon =
    \mathrm{truncMass}(P, \epsilon)$ defines a genuine probability mass function (`cutoffPMF`)
    satisfying exact two-stage KL additivity (`theorem_kl_additive_cutoff`,
    `theorem_kl_additive_twoStageKLOptimalDist`), $D_{\mathrm{KL}}(\hat{P}^i(\epsilon) \Vert P^i)
    = -\log M_\epsilon \le -\log(1 - \epsilon)$ (`discreteKLDivPMF_cutoffPMF`,
    `discreteKLDivPMF_cutoffPMF_le`), and $D_{\mathrm{TV}}(\hat{P}^i(\epsilon) \Vert P^i) =
    2(1 - M_\epsilon) \le 2\epsilon$ (`tvDistL1_cutoffPMF`, `tvDistL1_cutoffPMF_le`,
    `erratum_renormalized_cutoff_witness`), specializing to $(1 - \epsilon)^{-1}$,
    $-\log(1 - \epsilon)$, and $2\epsilon$ whenever $M_\epsilon = 1 - \epsilon$
    (`cutoffPMF_apply_toReal_of_truncMass_eq`, `discreteKLDivPMF_cutoffPMF_of_truncMass_eq`,
    `tvDistL1_cutoffPMF_of_truncMass_eq`).

## Source & Attribution

- **Title**: *OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions*
- **Author(s)**: Yu-Shin Huang, Peter Just, Hanyun Yin, Krishna Narayanan, Ruihong Huang, Chao Tian
- **Copyright**: Copyright © 2026 Yu-Shin Huang, Peter Just, Hanyun Yin, Krishna Narayanan, Ruihong Huang, Chao Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04328 (`arXiv:2410.04328v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2410_04328` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or unproved conjecture
hypotheses.

- **Formalized mathematical content**:
  - Finite-vocabulary probability mass functions (`PMF V`), discrete and measure-theoretic
    Kullback–Leibler divergence (`discreteKLDivPMF`, `InformationTheory.klDiv`), unnormalized
    $\ell^1$ and normalized total-variation distance (`tvDistL1`, `ProbabilityTheory.probTvDist`),
    exponential tilting, temperature scaling, arbitrary-base logarithm invariance, and the
    logit-scaling equivalence of Remark 1 and Appendix B (`Basic.lean`).
  - KL-constrained maximum-entropy optimization (Section 3.1–3.3, Theorem 1, Lemma 1, Appendix C,
    and Appendix D): derivative, strict monotonicity, asymptotic limits, intermediate-value
    existence and uniqueness of the optimal temperature $T \ge 1$ on $[0, \delta_{\max})$, global
    entropy optimality and uniqueness of `klOptimalDist`, KKT stationarity, and entropy-proportional
    adaptive budget selection $\delta_i = C H(P^i)$ (`KLOptimization.lean`).
  - Total-variation-constrained maximum-entropy optimization (Section 3.2, Theorem 2, Appendix E,
    and Appendix P): existence and uniqueness of coupled water-filling and reverse-water-filling
    thresholds, global entropy optimality and uniqueness of `tvOptimalDist`, sorted-support
    piecewise closed form, repaired KKT dual certificate, and strict suboptimality of temperature
    scaling under a fixed total-variation budget (`TVOptimization.lean`, `TVClosedForm.lean`).
  - Two-stage vocabulary truncation and distribution optimization (Section 4.2, Theorem 3,
    Appendix F, and Appendix G): general subset and prefix truncation (`restrictRenormPMF`,
    `truncCount`, `truncMass`, `cutoffPMF`), exact two-stage KL additivity and truncated-support
    global optimality for `twoStageKLOptimalDist`, triangle-inequality TV budget guarantees for
    `twoStageTVOptimalDist`, and strict non-additivity of total variation across the two stages
    (`Truncation.lean`).
  - Autoregressive sequence distributions, arithmetic coding intervals, and tokenization-error
    mitigation (Sections 2.1–2.2, 4.1, 4.3, 6, and Appendix L): multi-step `autoregressivePMF`
    chain rules for Shannon entropy and KL divergence, sequence-level KL and TV budget guarantees,
    history-dependent 2-step sequence-entropy suboptimality of greedy causal optimization,
    zero-budget baseline preservation, dyadic arithmetic coding intervals and cumulative token
    partitions (including the worked example of Figure 1), non-bijective tokenizer merge mismatch,
    $B$-bit prefix-prompted round-trip decoding, and the failure-probability prefix-length bounds of
    Appendix L (`SteganographyCoding.lean`).
- **Empirical sections outside theorem scope**: Section 5 and Appendices H–K, M–O, and Q report
  experimental evaluations on LLaMA2-7B, GPT2-XL, steganalysis classifiers (FCN, SESY, GS-LLaMA),
  and GPT-4 text ratings rather than mathematical theorems.
- **Statement discrepancies**: Boundary-endpoint, KKT-multiplier, and discrete cutoff-normalization
  refinements relative to `ARR2025May_July.tex` (`arXiv:2410.04328v2`) are documented with
  finite-vocabulary counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_04328/Basic.lean` | Discrete KL and $\ell^1$ TV divergences on `PMF V`, `uniformOnSupport`, `klMaxBudget`, `expTilted`, `tempScale`, `softmax`, Remark 1 logit-scaling equivalence, and base-$b$ entropy/KL scaling |
| `Papers/arxiv_2410_04328/KLOptimization.lean` | Theorem 1 & Lemma 1: KL feasibility, calculus/monotonicity/IVT solvability of `tempScale` and `klTiltedOfU`, `klOptimalTemp`, `klOptimalDist` global optimality & uniqueness, KKT stationarity, `adaptiveDelta`, and boundary/multiplier counterexamples |
| `Papers/arxiv_2410_04328/TVOptimization.lean` | Theorem 2: TV feasibility, `tvMaxBudget`, water-filling and reverse-water-filling thresholds `lowWaterFillLevel` & `highWaterFillLevel`, and global optimality & uniqueness of `tvOptimalDist` |
| `Papers/arxiv_2410_04328/TVClosedForm.lean` | Appendix E & Appendix P: `IsSortedSupport`, sorted piecewise closed form `tvOptimalDist_eq_sorted_closed_form`, repaired KKT dual certificate `tvOptimalDist_kkt_certificate`, Appendix E counterexamples, and strict TV suboptimality of `tempScale` |
| `Papers/arxiv_2410_04328/Truncation.lean` | Section 4.2, Theorem 3, Appendices F & G: `restrictRenormPMF`, `truncCount`, `truncMass`, `cutoffPMF`, exact two-stage KL additivity, coupled `twoStageKLOptimalDist` & `twoStageTVOptimalDist`, strict TV subadditivity, and unnormalized-cutoff counterexample |
| `Papers/arxiv_2410_04328/SteganographyCoding.lean` | Sections 2.1–2.2, 4.1, 6 & Appendix L: `autoregressivePMF` entropy/KL chain rules and sequence divergence bounds, dyadic arithmetic coding intervals, non-bijective tokenization mismatch, $B$-bit prefix-prompted decoding, and Appendix L prefix-length bounds |
| `Papers/arxiv_2410_04328.lean` | Top-level paper umbrella re-exporting all modules |
