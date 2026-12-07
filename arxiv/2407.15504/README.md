# Formalization of *Fundamental Limits of Prompt Compression: A Rate-Distortion Framework for Black-Box Language Models* (`arXiv:2407.15504v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fundamental Limits of Prompt Compression: A Rate-Distortion Framework for Black-Box Language Models*
- **Author(s)**: Alliot Nagle, Adway Girish, Marco Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim
- **Copyright**: Copyright © 2024 Alliot Nagle, Adway Girish, Marco Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15504 (`arXiv:2407.15504v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, theorems, remarks, algorithms, combinatorial identities, and worked examples in `arXiv:2407.15504v2` (Sections 2, 3.1–3.3, 4.1–4.2, and Appendices A–B), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Empirical LLM training, fine-tuning, and experimental evaluation plots (Sections 4.1–4.2 and Appendices C–D beyond the mathematical formulas for empirical distributions, pruned-prompt counts, binary-mask trees, beam-search cost, and effective mask length) are empirical experiments outside formal mathematical proof scope.

Two candidate-set specification discrepancies in Propositions 1 and 2 of `arXiv:2407.15504v2` are documented with compiling counterexamples and proved repairs in [Formalization Notes](#formalization-notes). In Section 3.3, Propositions and Theorems stated in the paper specifically for log loss $\mathsf{d}_{\log}$ are formalized for arbitrary nonnegative distortion measures $d : Y \to \mathrm{PMF}\,Y \to \mathbb{R}$, strictly generalizing both log loss (on full-support outputs) and $0/1$ loss.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2407_15504.*`) |
| :--- | :--- | :--- |
| Section 2 (Notation), Section 3.1 Eq. (1) | [`Defs.lean`](Papers/arxiv_2407_15504/Defs.lean) | `TokenSeq`, `BoundedTokenSeq`, `activePrompts`, `logLoss`, `logLoss_eq_log_one_div`, `logLossEReal`, `toEReal_pmfCrossEntropy_pure`, `toReal_pmfCrossEntropy_eq_expected_logLoss`, `argmaxPMF`, `zeroOneLoss`, `expected_zeroOneLoss_eq`, `empiricalPMF`, `condQYGivenX`, `condYGivenXQ` |
| Section 3.2 Eqs. (2)–(3) | [`Defs.lean`](Papers/arxiv_2407_15504/Defs.lean) | `IsCompressor`, `jointAgnosticPMF`, `compressorRate`, `compressorDistortion`, `IsAchievablePair`, `achievableDistortionRate`, `distortionRate`, `distortionRateEReal`, `achievableDistortionRate_eq_distortionRate`, `distortionRate_le_noCompression`, `distortionRate_antitoneOn`, `distortionRate_convexOn` |
| Section 3.2 Proposition 1 (`(LP)`, Eq. (4)) & Theorem 1 (`(dual-LP)`), Appendix A.1 | [`PrimalDualLP.lean`](Papers/arxiv_2407_15504/PrimalDualLP.lean) | `IsSeparableLPFeasible`, `separableLPVal`, `separableDualVal`, `separableLPVal_eq_separableDualVal`, `separableLagrangian_minimax`, `separableLPValEReal_eq_separableDualValEReal`, `fullSeparableLagrangian`, `iSup_fullSeparableLagrangian_eq`, `iInf_nonneg_fullSeparableLagrangian_eq`, `iSup_iInf_fullSeparableLagrangian_eq`, `fullSeparableLagrangian_minimax`, `agnosticDistVec_eq_marginalX_mul_expected`, `card_image_agnosticRateVec_le_len`, `distortionRate_eq_agnosticPrimalLP`, `distortionRate_eq_agnosticDualLP`, `distortionRateEReal_eq_agnosticDualLPEReal` |
| Section 3.2 Fig. 3, Algorithm 1 lines 2–9, Appendix A.2 | [`ConvexEnvelope.lean`](Papers/arxiv_2407_15504/ConvexEnvelope.lean) | `lowerLeftHull`, `lowerLeftHull_length_le_card_image_rate`, `lowerLeftHull_strictMono_rate`, `lowerLeftHull_strictAnti_dist`, `hullSlopes`, `hullSlopes_strictAnti`, `hullLambdasEReal`, `lowerLeftHull_minimizes_on_interval`, `mergedFinSlopes`, `existsUnique_hull_interval_superset`, `intervalMinimizer`, `intervalMinimizer_minimizes` |
| Section 3.2 Algorithm 1, Appendix A.2 worked example (Fig. 8, Table 1) | [`DualAlgorithm.lean`](Papers/arxiv_2407_15504/DualAlgorithm.lean) | `dualLPSolver`, `dualLPSolverEReal`, `dualLPSolver_eq_separableDualVal`, `dualLPSolver_eq_separableLPVal`, `dualLPSolverEReal_eq_separableDualValEReal`, `agnosticDualLPSolver_eq_distortionRate`, `exampleHull_zero`, `exampleHull_one`, `exampleMergedFinSlopes`, `exampleTable1_minimizers`, `example_val_three_tenths`, `example_val_four_tenths`, `example_val_six_tenths`, `example_val_eight_tenths` |
| Section 3.3 Eqs. (5)–(8), `(avg-cond-LP)`, `(cond-LP)`, `(avg-cond-dual-LP)`, `(cond-dual-LP)`, Proposition 2, Remark 1, Theorem 2 | [`QueryAware.lean`](Papers/arxiv_2407_15504/QueryAware.lean) | `IsQueryAwareCompressor`, `jointAwarePMF`, `condXYGivenQ`, `condXGivenQ`, `avgQueryAwareDistortionRate`, `condQueryAwareDistortionRate`, `condQueryAwareDistortionRate_eq_slice_sInf`, `avgDistVec_eq_marginalXQ_mul_expected`, `condDistVec_eq_condXGivenQ_mul_expected`, `avgQueryAwareDistortionRate_eq_primalLP`, `condQueryAwareDistortionRate_eq_primalLP`, `avgQueryAwareDistortionRate_eq_dualLP`, `condQueryAwareDistortionRate_eq_dualLP`, `avgQueryAwareDistortionRate_le_distortionRate`, `avgQueryAwareDistortionRate_le_expected_condQueryAwareDistortionRate` |
| Sections 4.2.2–4.2.3 Eq. (9), Appendix B Eq. (10) | [`BeamSearch.lean`](Papers/arxiv_2407_15504/BeamSearch.lean) | `applyBinaryMask`, `prunedBoundedPrompts`, `card_prunedBoundedPrompts_le`, `card_prunedBoundedPrompts_eq_of_nodup`, `masksWithZeros`, `card_masksWithZeros`, `sum_card_masksWithZeros`, `card_masksWithZeros_le_middle`, `branchingFactor_eq_sub`, `beamSearchCost_eq`, `beamSearchCost_real_eq`, `effectiveMaskLength_spec`, `distortionRate_le_restrictedDistortionRate`, `distortionRate_le_prunedBoundedPrompts`, `ShannonBlockCode`, `shannonDistortionRate`, `fixedDecoder_1block_eq_compressorDistortion` |
| Section 3.3 Algorithm 1, Separation Benchmarks | [`Benchmarks.lean`](Papers/arxiv_2407_15504/Benchmarks.lean) | `avgQueryAwareDualLPSolver_eq_avgQueryAwareDistortionRate`, `condQueryAwareDualLPSolver_eq_condQueryAwareDistortionRate`, `intendedDomain_joint_witness`, `strict_queryAware_and_variableRate_separation`, `strict_queryAware_and_variableRate_separation_logLoss` |
| Propositions 1–2 Candidate-Set Counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2407_15504/ErrataCounterexamples.lean) | `strictShorterPrimalLPEReal`, `strictShorterPrimalLP`, `erratum_prop1_empty_len1`, `erratum_prop1_strictShorter_counterexample`, `leLenAvgPrimalLP`, `leLenCondPrimalLP`, `erratum_prop2_leLen_logLoss_counterexample`, `erratum_prop2_leLen_counterexample` |
| Umbrella re-export | [`../arxiv-2407.15504.lean`](Papers/arxiv_2407_15504/) | Re-exports all eight modules |

## Verification

Build and check the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_15504'
lake exe axioms --module 'Papers.arxiv_2407_15504'
```

## Formalization Notes

The following two discrepancies concern the definition of the candidate prompt set $\mathcal{M}_x$ in Propositions 1 and 2 of the compiled `arXiv:2407.15504v2` preprint (`sections/rate_dist.tex`).

### 1. Candidate prompt set $\mathcal{M}_x$ in Proposition 1

- **Compiled source location**: `arXiv:2407.15504v2`, Section 3.2, Proposition 1 (`sections/rate_dist.tex`, lines 81–95; see also Section 2 Notation, `sections/prompt_comp.tex`, line 65).
- **Discrepancy**: In Eq. (3) (`sections/rate_dist.tex`, line 63), a valid compressor $\mathsf{P}_{M|X}$ must satisfy (2) $\mathsf{P}_{M|X}(m \mid x) = 0$ if $\mathrm{len}(m) > \mathrm{len}(x)$ and (3) $\mathsf{P}_{M|X}(m \mid x) = 0$ if $\mathrm{len}(m) = \mathrm{len}(x)$ unless $m = x$, meaning the compressor either strictly reduces length or retains the original prompt $x$. However, Proposition 1 (line 89) defines $\mathcal{M}_x$ as "the set of all possible token sequences of length smaller than $\mathrm{len}(x)$," excluding $x$ itself.
  1. For any length-$1$ prompt $x \in \mathcal{V}^1 \subset \mathcal{V}^* = \bigcup_{n \ge 1} \mathcal{V}^n$, the strictly shorter set $\mathcal{M}_x = \{m : \mathrm{len}(m) < 1\}$ is empty, so the simplex constraint $\mathbf{1}^\top \boldsymbol{z}_x = 1$ in `(LP)` is infeasible (optimal extended-real value $+\infty$) at $R = 1$, whereas the operational distortion-rate function $D^*(1)$ is finite ($0$ when no compression achieves zero loss).
  2. Even when every prompt in the support has length $4$ (so every $\mathcal{M}_x$ is nonempty), excluding $x$ from $\mathcal{M}_x$ prevents `(LP)` from assigning positive mass to the uncompressed prompt $x$, causing the literal `(LP)` value to exceed $D^*(1)$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2407_15504.erratum_prop1_empty_len1` ([`ErrataCounterexamples.lean`](Papers/arxiv_2407_15504/ErrataCounterexamples.lean)): on `BoundedTokenSeq Bool 2` with $x_1 = [\mathrm{true}]$ ($\mathrm{len}(x_1) = 1$), `strictShorterPrompts BoundedTokenSeq.len x₁ = ∅`, `strictShorterPrimalLPEReal ... 1 = ⊤`, while `distortionRateEReal ... 1 = 0`.
  - `Papers.arxiv_2407_15504.erratum_prop1_strictShorter_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2407_15504/ErrataCounterexamples.lean)): on `BoundedTokenSeq Bool 4` with $x_0 = [\mathrm{true}, \mathrm{true}, \mathrm{true}, \mathrm{true}]$ ($\mathrm{len}(x_0) = 4$), `distortionRate ... 1 = 0` while `strictShorterPrimalLP ... 1 = 1`.
- **Repaired statement**: Defining the active candidate set as $\mathcal{M}_x = \{m \in \mathcal{X} : \mathrm{len}(m) < \mathrm{len}(x) \lor m = x\}$ (`activePrompts len x`) restores exact equivalence with Eq. (3), proved in `Papers.arxiv_2407_15504.distortionRate_eq_agnosticPrimalLP` and `Papers.arxiv_2407_15504.distortionRateEReal_eq_agnosticPrimalLPEReal` ([`PrimalDualLP.lean`](Papers/arxiv_2407_15504/PrimalDualLP.lean)).

### 2. Candidate prompt set $\mathcal{M}_x$ in Proposition 2

- **Compiled source location**: `arXiv:2407.15504v2`, Section 3.3, Proposition 2 (`sections/rate_dist.tex`, lines 213–239).
- **Discrepancy**: In Eqs. (5)–(6) (`sections/rate_dist.tex`, line 199), a valid query-aware compressor $\mathsf{P}_{M|XQ}$ again satisfies "(3) if $\mathrm{len}(m) = \mathrm{len}(x)$, then $\mathsf{P}_{M|XQ}(m \mid x, q) = 0$ unless $m = x$." However, Proposition 2 (line 231) defines $\mathcal{M}_x$ as "the set of all possible token sequences of length at most $\mathrm{len}(x)$," which admits equal-length prompts $m \neq x$. Because `(avg-cond-LP)` and `(cond-LP)` can then place mass on a distinct equal-length prompt $m_0 \neq x$ achieving lower distortion, both literal LPs can be strictly smaller than the operational values $\bar{D}^*(R)$ and $D^*_q(R)$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2407_15504.erratum_prop2_leLen_logLoss_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2407_15504/ErrataCounterexamples.lean)): under Proposition 2's literal logarithmic loss $\mathsf{d}_{\log}$ (`logLoss`) on `BoundedTokenSeq Bool 2` with $x_0 = [\mathrm{true}, \mathrm{true}]$, $m_0 = [\mathrm{false}, \mathrm{false}] \neq x_0$, $P_{XQY} = \delta_{(x_0, 0, 0)}$, and a strictly positive full-support LLM (`∀ m q y, 0 < llm m q y`, placing mass $4/5$ on $0$ when $m = m_0 \land q = 0$ and $1/5$ otherwise, so `logLossEReal y (llm m q) = (logLoss y (llm m q) : EReal)` everywhere), both `leLenAvgPrimalLP ... logLoss 1 = -Real.log (4 / 5)` and `leLenCondPrimalLP ... logLoss 0 hq₀ 1 = -Real.log (4 / 5)`, whereas `avgQueryAwareDistortionRate ... logLoss 1 = -Real.log (1 / 5)` and `condQueryAwareDistortionRate ... logLoss 0 hq₀ 1 = -Real.log (1 / 5)`, strictly larger than the literal length-at-most LP values.
  - `Papers.arxiv_2407_15504.erratum_prop2_leLen_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2407_15504/ErrataCounterexamples.lean)): companion counterexample under $0/1$ loss (`zeroOneLoss`), where both literal length-at-most LPs equal $0$ while $\bar{D}^*(1) = D^*_0(1) = 1$.
- **Repaired statement**: Restricting $\mathcal{M}_x$ to `activePrompts len x = {m | len m < len x ∨ m = x}` restores exact equivalence for both the average and conditional query-aware primal and dual LPs, proved in `avgQueryAwareDistortionRate_eq_primalLP`, `condQueryAwareDistortionRate_eq_primalLP`, `avgQueryAwareDistortionRate_eq_dualLP`, and `condQueryAwareDistortionRate_eq_dualLP` ([`QueryAware.lean`](Papers/arxiv_2407_15504/QueryAware.lean)).
