# Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel (`arXiv:2409.01119v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, decision rules, likelihood-ratio identities, optimality results, and analytical
converse and achievability bounds from:

> Simon Obermüller, Jannis Clausius, Marvin Geiselhart (Rübenacke), and Stephan ten Brink,
> *"Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel"*,
> `arXiv:2409.01119v2` [cs.IT] (2024).

All definitions, lemmas, and theorems in this formalization are placed inside
`namespace Papers.arxiv_2409_01119` and are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical shared probability and information-theory
carriers (`InformationTheory.qFunc`, `InformationTheory.qInv`, `InformationTheory.awgnKernel`,
`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.cond`,
`MeasureTheory.Measure.pi`, and `EuclideanSpace`).

---

## Formalization Notes

This document records a domain condition omitted from the squared blocklength converse inequality in
Simon Obermüller, Jannis Clausius, Marvin Geiselhart (Rübenacke), and Stephan ten Brink,
*Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel* (`arXiv:2409.01119v2`,
2024).

---

### 1. Theorem 1 (`\label{thm:converse_blocklength}`, Equation (8) `\label{eq:general_converse_blocklength}`, `main.tex` lines 295–338)

### Source Statement (`arXiv:2409.01119v2`)

Theorem 1 states that for a system with noise variance $\sigma^2$ and required error rates
$P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$ and $P_{\mathrm{MD}} \le \epsilon_{\mathrm{MD}}$, the
blocklength $n$ is lower bounded by
$$n \ge \sigma^2 \cdot \left(Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}})\right)^2.$$

### Mathematical Analysis

From the genie-aided matched-filter relations
$$P_{\mathrm{FA}} = Q\!\left(\frac{\gamma}{\sqrt{n\sigma^2}}\right) \le \epsilon_{\mathrm{FA}},
\qquad
P_{\mathrm{MD}} = 1 - Q\!\left(\frac{\gamma - n}{\sqrt{n\sigma^2}}\right) \le \epsilon_{\mathrm{MD}}$$
for $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$, antitonicity of $Q$ yields the
unsquared linear inequality
$$Q^{-1}(\epsilon_{\mathrm{FA}}) \le \frac{\gamma}{\sqrt{n\sigma^2}},
\qquad
\frac{\gamma - n}{\sqrt{n\sigma^2}} \le Q^{-1}(1 - \epsilon_{\mathrm{MD}}),$$
and subtracting the two inequalities gives
$$Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \le \sqrt{\frac{n}{\sigma^2}}.$$
This linear inequality holds for all $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$.
However, squaring both sides to obtain Equation (8) preserves the inequality direction only when
the left-hand side is nonnegative (or does not exceed $\sqrt{n/\sigma^2}$ in absolute value), which
corresponds to the non-degenerate operating regime
$$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1
\quad\Longleftrightarrow\quad
Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \ge 0.$$
When $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$, the difference
$Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}})$ is strictly negative and can
have arbitrarily large magnitude while $n$ and $\sigma^2$ remain fixed. (In all practical operating
regimes considered in Section IV of `arXiv:2409.01119v2`, such as
$\epsilon_{\mathrm{FA}} = \epsilon_{\mathrm{MD}} = 10^{-4}$, the condition
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$ is satisfied with a wide margin.)

### Formal Counterexample in Lean 4 ($\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$)

In `Papers/arxiv_2409_01119/Converse.lean`, theorem
`Papers.arxiv_2409_01119.not_converse_blocklength_of_one_lt_add` exhibits a length-$1$, size-$1$
BPSK codebook $C = \{+1\} \subset \{-1, +1\}^1$ at unit noise variance $\sigma^2 = 1$ with the
decoder-aided detection (DAD) decision rule at threshold $\gamma = 1$ and error tolerances
$\epsilon_{\mathrm{FA}} = \epsilon_{\mathrm{MD}} = Q(-1) = 1 - Q(1) \in (1/2, 1)$ (so
$\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$):

- $P_{\mathrm{FA}} = Q(1) < Q(-1) = \epsilon_{\mathrm{FA}}$,
- $P_{\mathrm{MD}} = 1 - Q(0) = 1/2 < Q(-1) = \epsilon_{\mathrm{MD}}$,
- yet $\sigma^2 \cdot \left(Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}})\right)^2 = 1 \cdot (-1 - 1)^2 = 4 > 1 = n$.

### Amended Statements in Lean 4

In `Papers/arxiv_2409_01119/Converse.lean`:

- `Papers.arxiv_2409_01119.converse_sqrt_blocklength_of_corr_test` and
  `Papers.arxiv_2409_01119.converse_sqrt_blocklength` prove the unsquared linear converse
  $$Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \le \sqrt{\frac{n}{\sigma^2}}$$
  for all $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$ without requiring
  $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$.
- `Papers.arxiv_2409_01119.converse_blocklength_of_corr_test` and
  `Papers.arxiv_2409_01119.thm_converse_blocklength` (together with the SNR corollaries
  `Papers.arxiv_2409_01119.converse_snrLinear_of_corr_test` and
  `Papers.arxiv_2409_01119.converse_snrLinear`) prove the squared converse inequality Equation (8)
  under the explicit non-degenerate regime condition $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$.

## Source & Attribution

- **Title**: *Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel*
- **Author(s)**: Simon Obermüller, Jannis Clausius, Marvin Geiselhart, Stephan ten Brink
- **Copyright**: Copyright © 2024 Simon Obermüller, Jannis Clausius, Marvin Geiselhart, Stephan ten Brink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01119 (`arXiv:2409.01119v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Mathematical Overview

The formalization covers all analytical sections and numbered equations (Equations (1)–(12)) of
`arXiv:2409.01119v2`:

1. **Section I (Notation)**:
   - Standard Gaussian upper-tail function $Q(x) = \mathcal{N}(0, 1)((x, \infty))$ (`qFunc`,
     aliased to `InformationTheory.qFunc`) and its inverse $Q^{-1}(u) = \Phi^{-1}(1 - u)$
     (`qFuncInv`, aliased to `InformationTheory.qInv`) on $(0, 1)$, together with Gaussian tail
     standardization formulas for `gaussianReal m v` (`measureReal_Ioi_gaussianReal_eq_qFunc`,
     `measureReal_Ici_gaussianReal_eq_qFunc`, `measureReal_Iic_gaussianReal_eq_one_sub_qFunc`,
     `measureReal_Iio_gaussianReal_eq_one_sub_qFunc`) and the nonnegativity criterion
     `qFuncInv_sub_qFuncInv_one_sub_nonneg_iff`.
2. **Section II (Preliminaries — System Model, Performance Metrics, and JDD Decision Rules)**:
   - Slotted asynchronous BI-AWGN channel model: BPSK symbol and vector modulation (`bpskBit`,
     `bpskModulate`, `IsBPSKVector`), BPSK codebooks (`BPSKCodebook`), idle channel input
     $\mathbf{x}_{\O} = \mathbf{0}$ (`idleInput`), information rate $R = \log_2(M)/n$ (`infoRate`),
     linear signal-to-noise ratio $E_{\mathrm{S}}/N_0 = 1/(2\sigma^2)$ (`snrLinear`), and the
     $n$-dimensional memoryless AWGN channel output law and joint density (`awgnLaw`, aliased to
     `InformationTheory.awgnKernel`, and `awgnPDFReal`).
   - Detection and decoding performance metrics: false alarm rate $P_{\mathrm{FA}}$
     (`falseAlarmRate`), missed detection rate $P_{\mathrm{MD}}$ (`missedDetectionRate`),
     conditional codeword error rate $P_{\mathrm{CW}}$ (`condCodewordErrorRate`, linked to
     `ProbabilityTheory.cond` via `condCodewordErrorRate_eq_cond`, Equation (2) `\label{eq:pcw}`),
     synchronous codeword error rate (`syncCodewordErrorRate`), inclusive error rate
     $P_{\mathrm{IE}}$ (`inclusiveErrorRate`, Equation (3) `\label{eq:pie}`), and the general and
     factored two-sided sandwich bounds (`inclusiveErrorRate_condCodewordErrorRate_sandwich`,
     `inclusiveErrorRate_jddRuleOfPair_sandwich`).
   - Likelihood ratios and decision rules: single-codeword likelihood ratio `codewordLR` with exact
     BI-AWGN correlation formula $\exp((2\mathbf{x}^\mathrm{T}\mathbf{y} - n)/(2\sigma^2))$,
     codebook likelihood ratio `codebookLR` and its Neyman–Pearson optimality (Equation (1)
     `\label{eq:np_l_test}`, `neymanPearson_codebookLR_ge`,
     `neymanPearson_codebookLR_jddDecisionRule`), Weinberger–Merhav optimal JDD decision rule and
     Lagrangian/Pareto optimality (Equation (4) `\label{eq:optimal_det_dec}`, `optimalJDDStat`,
     `optimalJDDDecisionRule`, `optimalJDD_lagrangian_le`, `optimalJDD_pareto`), decoder-aided
     detection (DAD) likelihood-ratio and maximum-correlation statistics and their exact BI-AWGN
     equivalence (Equation (5) `\label{eq:dad_sub_optimal_JDD}`, `dadLRStat`, `dadCorrStat`,
     `dadDecisionRule`, `dadLRStat_ge_iff_dadCorrStat_ge`), Gaussian pushforward laws of BPSK
     correlation under idle and active transmissions (Equation (6) `\label{eq:dad_lrt_normal}`,
     `hasLaw_dotProduct_awgnLaw_idleInput`, `hasLaw_dotProduct_awgnLaw_self`), and Wang's heuristic
     hybrid preamble-energy statistic (Equation (7) `\label{eq:wang_heuristic_jdd_peramble_energy}`,
     `heuristicHyPEDStat`, `heuristicHyPEDStat_eq_euclideanNorm`).
3. **Section III.A (Converse Bound on the Required Blocklength — Theorem 1)**:
   - Neyman–Pearson optimality of genie-aided single-codeword likelihood-ratio tests
     (`neymanPearson_codewordLR_ge`, `neymanPearson_codewordLR_gt`, Equation (9)
     `\label{eq:conv_bound_llr_test}`).
   - **Theorem 1** (`converse_sqrt_blocklength_of_corr_test`, `converse_blocklength_of_corr_test`,
     `converse_sqrt_blocklength`, `thm_converse_blocklength`, Equation (8)
     `\label{eq:general_converse_blocklength}`), establishing both the unconditional unsquared
     bound $Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}) \le
     \sqrt{n/\sigma^2}$ for all $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$ and the
     squared blocklength converse
     $n \ge \sigma^2 \cdot (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2$
     in the non-degenerate regime $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$, together
     with the SNR converse corollaries (`converse_snrLinear_of_corr_test`, `converse_snrLinear`).
     See [Formalization Notes](#formalization-notes) for the counterexample
     `not_converse_blocklength_of_one_lt_add` when $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$.
4. **Section III.B (Achievability Bound for Decoder-Aided Detection — Theorem 2)**:
   - Explicit measurable maximum-correlation (ML) decoder construction (`maxCorrDecoder`,
     `isMaxCorrDecoder_maxCorrDecoder`, `measurableSet_maxCorrDecoder_eq`,
     `optimalJDD_lagrangian_le_maxCorrDecoder`).
   - **Theorem 2** (`dad_falseAlarmRate_le`, `dad_missedDetectionRate_le`,
     `dad_inclusiveErrorRate_le`, `thm_dad_ach_bound`, `thm_dad_ach_bound_maxCorrDecoder`),
     proving Equations (10)–(11) and the
     inclusive error rate union bound $P_{\mathrm{IE}} \le P_{\mathrm{MD}} + P_{\mathrm{CW}}$.
   - Threshold calibration $\gamma = \sqrt{n\sigma^2}\,Q^{-1}(\epsilon_{\mathrm{FA}}/M)$,
     residual synchronous decoding error budget $\tilde{p}_e$, detection-limited code-size bound
     (`dadCalibratedThreshold`, `dadResidualErrorBudget`, `dadMaxDetectableCodeSize`,
     `dad_falseAlarmRate_calibrated_le`, `dad_missedDetectionRate_calibrated_le`,
     `dad_codeSize_le_of_calibrated_missedDetection`,
     `dad_codeSize_le_floor_of_calibrated_missedDetection`), and full calibrated DAD achievability
     with subcodebook expurgation (`dad_achievable_of_calibrated_syncError`,
     `exists_subcodebook_syncCodewordErrorRate_le`,
     `exists_dad_achievable_of_codeSize_le_min`).
5. **Section III.C (Preamble-Energy Detection — HyPED)**:
   - Frame splitting into preamble of length $n_{\mathrm{p}}$ and codeword of length
     $n_{\mathrm{c}}$ (`preamblePart`, `codewordPart`, `joinFrame`, `prependPreamble`) and exact
     multiplicative/logarithmic factorization of the AWGN likelihood ratio and DAD statistic
     (`awgnPDFReal_joinFrame`, `codewordLR_joinFrame`, `dadLRStat_prependPreamble`,
     `log_dadLRStat_prependPreamble`).
   - All-ones preamble LLR $\ell(y_{\mathrm{p},i}) = (2y_{\mathrm{p},i} - 1)/(2\sigma^2)$
     (`onesPreamble`, `preambleSymbolLLR`, `preambleLLR`, `log_codewordLR_onesPreamble`),
     skewed-prior i.i.d. BPSK symbol and codeword LLRs (`iidSymbolMixturePDF`, `iidSymbolLR`,
     `iidSymbolLLR`, `skewedHyPEDLLR`), symmetric-prior ($p = 1/2$) HyPED LLR
     $\ell(\mathbf{y}) = \sum_{i=0}^{n_{\mathrm{c}}-1} \ln\cosh(y_{\mathrm{c},i}/\sigma^2) +
     \sum_{i=0}^{n_{\mathrm{p}}-1} y_{\mathrm{p},i}/\sigma^2 - n/(2\sigma^2)$ (`hypedLLR`,
     `skewedHyPEDLLR_half`), the HyPED JDD decision rule (`hypedDecisionRule`), Neyman–Pearson
     optimality of skewed and symmetric HyPED detection under the i.i.d. BPSK payload model and
     dominance over pure preamble-based detection (`skewedHyPEDPDF`,
     `neymanPearson_skewedHyPEDLLR_ge`, `codebookLR_fullBPSK_eq_exp_hypedLLR`,
     `neymanPearson_hypedDecisionRule`, `neymanPearson_hypedDecisionRule_le_preamble`), and the
     two-sided inclusive error rate sandwich bound
     $\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}} \le P_{\mathrm{MD}} +
     P_{\mathrm{CW}}$ (`inclusiveErrorRate_hypedDecisionRule_sandwich`,
     `inclusiveErrorRate_dadDecisionRule_sandwich`, Equation (12)
     `\label{eq:pie_bound_lower_upper}`).
6. **Section IV (Numerical Operating Points & Non-Vacuity)**:
   - Concrete BPSK codebooks for the Section IV parameters $(n, k) \in \{(58, 2), (70, 6),
     (84, 12)\}$ (`sectionIVCodebook58_2`, `sectionIVCodebook70_6`, `sectionIVCodebook84_12`,
     `sectionIVFramedCodebook`), the $\approx -3\,\mathrm{dB}$ operating-point specification
     (`sectionIVOperatingPoint_spec`), and the joint non-vacuity witnesses `sectionIV_nonvacuity`
     and `sectionIV_iterative_dad_nonvacuity`. Empirical Monte Carlo simulation curves plotted in
     Figures 2–3 are numerical experiments rather than analytical theorems.

---

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_01119/Defs.lean` | Section I ($Q$-function `qFunc`, inverse `qFuncInv`) & Section II (BI-AWGN channel model `awgnLaw`, `awgnPDFReal`, BPSK modulation `BPSKCodebook`, metrics $P_{\mathrm{FA}}, P_{\mathrm{MD}}, P_{\mathrm{CW}}, P_{\mathrm{IE}}$, sandwich bounds, likelihood ratios, optimal JDD, DAD, heuristic HyPED) |
| `Papers/arxiv_2409_01119/Converse.lean` | Section II.B & Section III.A (Gaussian correlation laws Eq. (6), Neyman–Pearson optimality Eqs. (1) & (9), Weinberger–Merhav optimal JDD Lagrangian/Pareto optimality Eq. (4), Theorem 1 Eq. (8) & counterexample for $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} > 1$, SNR converse) |
| `Papers/arxiv_2409_01119/DAD.lean` | Section III.B (canonical measurable ML decoder `maxCorrDecoder`, Theorem 2 Eqs. (10)–(11), threshold calibration, residual error budget $\tilde{p}_e$, code-size bounds, and subcodebook expurgation achievability) |
| `Papers/arxiv_2409_01119/HyPED.lean` | Section II.C & Section III.C (preamble-codeword frame splitting, DAD factorization, all-ones preamble LLR, skewed and symmetric $\ln\cosh$ HyPED LLRs, `hypedDecisionRule`, Neyman–Pearson optimality of HyPED and dominance over preamble-only detection, Eq. (12) $P_{\mathrm{IE}}$ sandwich specializations) |
| `Papers/arxiv_2409_01119/SectionIV.lean` | Section IV concrete benchmark codebooks $(58, 2)$, $(70, 6)$, $(84, 12)$, $\approx -3\,\mathrm{dB}$ operating point, and joint intended-domain non-vacuity witnesses (`sectionIV_nonvacuity`, `sectionIV_iterative_dad_nonvacuity`) |
| `Papers/arxiv_2409_01119.lean` | Top-level umbrella module re-exporting all modules of `Papers.arxiv_2409_01119` |

---

## Fidelity Table

| Paper Section / Theorem | Source Statement | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section I, Notation | Standard Gaussian upper-tail $Q(x)$ and inverse $Q^{-1}(u)$ | `Papers.arxiv_2409_01119.qFunc`, `Papers.arxiv_2409_01119.qFuncInv`, `Papers.arxiv_2409_01119.measureReal_Ioi_gaussianReal_eq_qFunc`, `Papers.arxiv_2409_01119.qFuncInv_sub_qFuncInv_one_sub_nonneg_iff` | `Papers/arxiv_2409_01119/Defs.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Aliased directly to canonical `InformationTheory.qFunc` and `InformationTheory.qInv` |
| Section II.A, System Model | Slotted asynchronous BI-AWGN channel $\mathbf{y} = \mathbf{x} + \mathbf{n}$, BPSK codebook $\mathcal{C} \subset \{-1, +1\}^n$, idle input $\mathbf{x}_{\O} = \mathbf{0}$, rate $R = \log_2(M)/n$, SNR $E_{\mathrm{S}}/N_0 = 1/(2\sigma^2)$ | `Papers.arxiv_2409_01119.BPSKCodebook`, `Papers.arxiv_2409_01119.idleInput`, `Papers.arxiv_2409_01119.infoRate`, `Papers.arxiv_2409_01119.snrLinear`, `Papers.arxiv_2409_01119.awgnLaw`, `Papers.arxiv_2409_01119.awgnPDFReal`, `Papers.arxiv_2409_01119.awgnLaw_eq_withDensity` | `Papers/arxiv_2409_01119/Defs.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | `awgnLaw` aliases canonical `InformationTheory.awgnKernel` (`Measure.pi` of `gaussianReal`) |
| Section II.A, Eqs. (1)–(3) | False alarm rate $P_{\mathrm{FA}}$, missed detection rate $P_{\mathrm{MD}}$, codebook Neyman–Pearson test (Eq. (1)), conditional and synchronous codeword error rates $P_{\mathrm{CW}}$ (Eq. (2)), and inclusive error rate $P_{\mathrm{IE}}$ (Eq. (3)) | `Papers.arxiv_2409_01119.falseAlarmRate`, `Papers.arxiv_2409_01119.missedDetectionRate`, `Papers.arxiv_2409_01119.condCodewordErrorRate`, `Papers.arxiv_2409_01119.condCodewordErrorRate_eq_cond`, `Papers.arxiv_2409_01119.syncCodewordErrorRate`, `Papers.arxiv_2409_01119.inclusiveErrorRate`, `Papers.arxiv_2409_01119.inclusiveErrorRate_condCodewordErrorRate_sandwich`, `Papers.arxiv_2409_01119.codebookLR`, `Papers.arxiv_2409_01119.neymanPearson_codebookLR_ge`, `Papers.arxiv_2409_01119.neymanPearson_codebookLR_jddDecisionRule` | `Papers/arxiv_2409_01119/Defs.lean`, `Papers/arxiv_2409_01119/Converse.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Links `condCodewordErrorRate` to `ProbabilityTheory.cond` and proves JDD Neyman–Pearson optimality |
| Section II.B, Eqs. (4)–(5) | Weinberger–Merhav optimal JDD decision rule (Eq. (4)), DAD likelihood-ratio and maximum-correlation rules, and BI-AWGN equivalence (Eq. (5)) | `Papers.arxiv_2409_01119.optimalJDDStat`, `Papers.arxiv_2409_01119.optimalJDDDecisionRule`, `Papers.arxiv_2409_01119.optimalJDD_lagrangian_le`, `Papers.arxiv_2409_01119.optimalJDD_pareto`, `Papers.arxiv_2409_01119.dadLRStat`, `Papers.arxiv_2409_01119.dadCorrStat`, `Papers.arxiv_2409_01119.optimalJDDStat_zero_eq_dadLRStat`, `Papers.arxiv_2409_01119.dadLRStat_eq_exp_dadCorrStat`, `Papers.arxiv_2409_01119.dadLRStat_ge_iff_dadCorrStat_ge`, `Papers.arxiv_2409_01119.dadDecisionRule` | `Papers/arxiv_2409_01119/Defs.lean`, `Papers/arxiv_2409_01119/Converse.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Proves both exact BI-AWGN DAD equivalence and Lagrangian/Pareto optimality of the Eq. (4) rule |
| Section II.B, Eq. (6) | Gaussian distribution of BPSK correlation $\mathbf{x}_{\hat{m}}^\mathrm{T}\mathbf{y} \sim \mathcal{N}(n, n\sigma^2)$ under active transmission $\hat{m} = m$ and $\mathcal{N}(0, n\sigma^2)$ under idle slot $m = \O$ | `Papers.arxiv_2409_01119.hasLaw_dotProduct_awgnLaw`, `Papers.arxiv_2409_01119.hasLaw_dotProduct_awgnLaw_idleInput`, `Papers.arxiv_2409_01119.hasLaw_dotProduct_awgnLaw_self`, `Papers.arxiv_2409_01119.measureReal_dotProduct_ge_idleInput`, `Papers.arxiv_2409_01119.measureReal_dotProduct_lt_self` | `Papers/arxiv_2409_01119/Converse.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Proved via coordinate independence `iIndepFun_pi` and Gaussian convolution |
| Section II.C, Eq. (7) | Wang's heuristic hybrid preamble and energy detection statistic $\gamma_a \mathbf{y}_{\mathrm{p}}^\mathrm{T}\mathbf{x}_{\mathrm{p}} + \Vert\mathbf{y}_{\mathrm{c}}\Vert$ | `Papers.arxiv_2409_01119.heuristicHyPEDStat`, `Papers.arxiv_2409_01119.heuristicHyPEDStat_eq_euclideanNorm`, `Papers.arxiv_2409_01119.heuristicHyPEDStat_zero_codeword`, `Papers.arxiv_2409_01119.heuristicHyPEDStat_zero_weight` | `Papers/arxiv_2409_01119/Defs.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Identified with canonical `EuclideanSpace` norm via `heuristicHyPEDStat_eq_euclideanNorm` |
| Section III.A, Theorem 1 (`\label{thm:converse_blocklength}`, Eqs. (8)–(9) `\label{eq:general_converse_blocklength}`) | Blocklength converse bound $n \ge \sigma^2 (Q^{-1}(\epsilon_{\mathrm{FA}}) - Q^{-1}(1 - \epsilon_{\mathrm{MD}}))^2$ and SNR converse corollary | `Papers.arxiv_2409_01119.neymanPearson_codewordLR_ge`, `Papers.arxiv_2409_01119.neymanPearson_codewordLR_gt`, `Papers.arxiv_2409_01119.converse_sqrt_blocklength_of_corr_test`, `Papers.arxiv_2409_01119.converse_blocklength_of_corr_test`, `Papers.arxiv_2409_01119.converse_sqrt_blocklength`, `Papers.arxiv_2409_01119.thm_converse_blocklength`, `Papers.arxiv_2409_01119.not_converse_blocklength_of_one_lt_add`, `Papers.arxiv_2409_01119.converse_snrLinear` | `Papers/arxiv_2409_01119/Converse.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Unsquared linear form holds for all $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}} \in (0, 1)$; squared form requires $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$ (see `## Formalization Notes`) |
| Section III.B, Theorem 2 (`\label{thm:dad_ach_bound}`, Eqs. (10)–(11) `\label{eq:pfa_dad_proof}`) | DAD achievability bounds $P_{\mathrm{FA}} \le M Q(\gamma/\sqrt{n\sigma^2})$, $P_{\mathrm{MD}} \le 1 - Q((\gamma - n)/\sqrt{n\sigma^2})$, $P_{\mathrm{IE}} \le P_{\mathrm{MD}} + P_{\mathrm{CW}}$, threshold calibration, iterative code-size bound $M \le \min\{\lfloor \epsilon_{\mathrm{FA}} / Q(\cdot) \rfloor, M^*(\tilde{p}_e)\}$ | `Papers.arxiv_2409_01119.maxCorrDecoder`, `Papers.arxiv_2409_01119.optimalJDD_lagrangian_le_maxCorrDecoder`, `Papers.arxiv_2409_01119.dad_falseAlarmRate_le`, `Papers.arxiv_2409_01119.dad_missedDetectionRate_le`, `Papers.arxiv_2409_01119.dad_inclusiveErrorRate_le`, `Papers.arxiv_2409_01119.thm_dad_ach_bound`, `Papers.arxiv_2409_01119.thm_dad_ach_bound_maxCorrDecoder`, `Papers.arxiv_2409_01119.dadCalibratedThreshold`, `Papers.arxiv_2409_01119.dadResidualErrorBudget`, `Papers.arxiv_2409_01119.dadMaxDetectableCodeSize`, `Papers.arxiv_2409_01119.dad_achievable_of_calibrated_syncError`, `Papers.arxiv_2409_01119.exists_subcodebook_syncCodewordErrorRate_le`, `Papers.arxiv_2409_01119.exists_dad_achievable_of_codeSize_le_min` | `Papers/arxiv_2409_01119/DAD.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Includes canonical measurable ML decoder `maxCorrDecoder` and subcodebook expurgation for the $\min$ bound |
| Section III.C, Eq. (12) | Preamble-codeword DAD factorization, all-ones preamble LLR, skewed and symmetric $\ln\cosh$ HyPED LLRs, `hypedDecisionRule`, Neyman–Pearson optimality, dominance over preamble-only detection, and two-sided inclusive error rate sandwich bound $\max\{P_{\mathrm{MD}}, P_{\mathrm{CW}}\} \le P_{\mathrm{IE}} \le P_{\mathrm{MD}} + P_{\mathrm{CW}}$ | `Papers.arxiv_2409_01119.dadLRStat_prependPreamble`, `Papers.arxiv_2409_01119.log_dadLRStat_prependPreamble`, `Papers.arxiv_2409_01119.log_codewordLR_onesPreamble`, `Papers.arxiv_2409_01119.log_iidSymbolLR_eq_iidSymbolLLR`, `Papers.arxiv_2409_01119.skewedHyPEDLLR`, `Papers.arxiv_2409_01119.hypedLLR`, `Papers.arxiv_2409_01119.skewedHyPEDLLR_half`, `Papers.arxiv_2409_01119.hypedDecisionRule`, `Papers.arxiv_2409_01119.neymanPearson_skewedHyPEDLLR_ge`, `Papers.arxiv_2409_01119.codebookLR_fullBPSK_eq_exp_hypedLLR`, `Papers.arxiv_2409_01119.neymanPearson_hypedDecisionRule`, `Papers.arxiv_2409_01119.neymanPearson_hypedDecisionRule_le_preamble`, `Papers.arxiv_2409_01119.inclusiveErrorRate_jddRuleOfPair_sandwich`, `Papers.arxiv_2409_01119.inclusiveErrorRate_hypedDecisionRule_sandwich` | `Papers/arxiv_2409_01119/Defs.lean`, `Papers/arxiv_2409_01119/HyPED.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Exact derivation of all Section III.C LLR identities, Neyman–Pearson optimality, preamble dominance, and Eq. (12) bounds |
| Section IV | Operating-point codebooks $(58, 2)$, $(70, 6)$, $(84, 12)$, $\approx -3\,\mathrm{dB}$ error-rate parameters $\epsilon_{\mathrm{FA}} = \epsilon_{\mathrm{MD}} = 10^{-4}$, $\epsilon_{\mathrm{IE}} = 10^{-3}$, and joint theorem instantiations | `Papers.arxiv_2409_01119.sectionIVCodebook58_2_spec`, `Papers.arxiv_2409_01119.sectionIVCodebook70_6_spec`, `Papers.arxiv_2409_01119.sectionIVCodebook84_12_spec`, `Papers.arxiv_2409_01119.sectionIVOperatingPoint_spec`, `Papers.arxiv_2409_01119.sectionIV_nonvacuity`, `Papers.arxiv_2409_01119.sectionIV_iterative_dad_nonvacuity` | `Papers/arxiv_2409_01119/SectionIV.lean` | Verified | Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) | Concrete non-degenerate BPSK codebooks and joint intended-domain non-vacuity witnesses for Theorem 1, SNR converse, Theorem 2, calibrated iterative DAD, optimal JDD, and HyPED |
