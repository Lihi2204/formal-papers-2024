# The SMART Approach to Instance-Optimal Online Learning (`arXiv:2402.17720v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siddhartha Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART
approach to instance-optimal online learning* (`arXiv:2402.17720v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five statement discrepancies encountered while formalizing Siddhartha
Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART approach to instance-optimal online
learning*, `arXiv:2402.17720v1` (https://arxiv.org/abs/2402.17720). None of these affect the
central qualitative conclusions of the paper; in each case we provide a compiling Lean 4
counterexample to the literal printed display on canonical carriers satisfying all standing
assumptions of the paper, followed by the amended statement proved under standard Lean axioms.

---

### 1. Randomized Binary-Prediction Corollary (`twoapprox_arxiv.tex:137-147`, `arXiv:2402.17720v1`)

- **Compiled statement**: Lines 142–146 of `arxiv/arxiv_body/twoapprox_arxiv.tex` (`arXiv:2402.17720v1`)
  state that for $\theta = \sqrt{\frac{n}{2\pi}}\ln(1 + (e - 1)U)$ with $U \sim \mathrm{Uniform}[0, 1]$,
  $$\mathrm{Reg}(\mathsf{SMART}, y^n) \le 1.58 \min\{\mathrm{Reg}(\mathsf{FTL}, y^n), \mathrm{Reg}(\mathsf{Cover}, y^n)\} + 1.$$
- **Note**:
  1. Unlike `\label{thm:SkiRentalRegret}` (`twoapprox_arxiv.tex:105`), the expectation operator
     $\mathbb{E}_\theta[\cdot]$ is omitted on the left-hand side; at realization $U = 1$
     ($\theta = \sqrt{n / (2\pi)}$), single-switch SMART on Feder–Merhav–Gutman sequences incurs
     regret $(2 - o(1))\sqrt{n / (2\pi)}$.
  2. Even after taking the expectation over $U \sim \mathrm{Uniform}[0, 1]$, the exact ski-rental
     competitive ratio is $\frac{e}{e - 1} \approx 1.5819767 > 1.58$, so replacing $\frac{e}{e - 1}$
     by the rounded decimal $1.58$ reverses the inequality for sufficiently large horizons $n$.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_17720.exists_counterexample_cor3_pointwise`
    (`Papers/arxiv_2402_17720/BinaryPrediction.lean`)
  - `Papers.arxiv_2402_17720.exists_counterexample_cor3_expected`
    (`Papers/arxiv_2402_17720/BinaryPrediction.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2402_17720.expected_binaryPredRegret_smartBinaryPredictor_rand_le`
    (expected regret over $U \sim \mathrm{Uniform}[0, 1]$ with exact factor $e / (e - 1)$)
  - `Papers.arxiv_2402_17720.binaryPredRegret_mixedSmartBinaryPredictor_le`
    (deterministic convex-mixture predictor achieving the same $e / (e - 1)$ bound pointwise)

---

### 2. Unknown Small-Loss Doubling Bound (`extensions_arxiv.tex:16-24`, `arXiv:2402.17720v1`)

- **Compiled statement**: Lines 16–24 of `arxiv/arxiv_body/extensions_arxiv.tex` (`arXiv:2402.17720v1`)
  state
  $$\mathrm{Reg}(\mathsf{SMART}, \ell^n) \le 2 \min\Bigl(\mathrm{Reg}(\mathsf{FTL}, \ell^n), \sum_{z=1}^{\log(1 + L^*/\log m) + 1} g(2^z \log m)\Bigr) + O(\log L^* / \log m).$$
  In addition, the pseudocode in `extensions_arxiv.tex:122` monitors
  cumulative epoch loss against $L_z^* + 2 \min\{\Sigma^{\mathsf{FTL}}_{t_z : t}, g(L_z^*)\} + 1$,
  whereas the appendix proof (`appendix_arxiv.tex:233-241`) monitors Phase-2 sub-interval regret
  $\mathrm{Reg}(\mathsf{ALG}_{\mathsf{WC}}, \ell_{\tau_z + 1}^{t - 1}) \le g(L_z^*)$ and writes the
  resulting bound (`appendix_arxiv.tex:261-263`) starting at $z = 0$ with additive term
  $2 \log(1 + L^* / \log m) + 2$.
- **Note**: In `extensions_arxiv.tex:22`, starting the sum at $z = 1$ omits the initial epoch
  $z = 0$ ($L_0^* = \log m$), and writing the additive remainder as $O(\log L^* / \log m)$ makes the
  remainder vanish at $L^* = 1$ ($\ln 1 = 0$), where epoch $z = 0$ still incurs both FTL and
  Phase-2 regret up to $g(\log m)$ plus switching step Slack.
- **Lean counterexample**:
  - `Papers.arxiv_2402_17720.counterexample_thm5_printed_remainder`
    (`Papers/arxiv_2402_17720/SmallLossRemainder.lean`), giving a counterexample to any universal constant $C \in \mathbb{R}$
    for both the regret-monitored policy `smallLossSmartRegretPolicy` and the loss-monitored policy
    `smallLossSmartLossPolicy` on $m = 4$ experts, horizon $n = 19$, and $L^* = 1$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartRegret_le`
    (`Papers/arxiv_2402_17720/SmallLoss.lean`)
  - `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartLoss_le`
    (`Papers/arxiv_2402_17720/SmallLoss.lean`), proving for both Algorithm 2 variants the sharp bound
    summing from $z = 0$ to $\lfloor \log_2(1 + L^* / \log m) \rfloor + 1$ with additive remainder
    $2 \log_2(1 + L^* / \log m) + 2$.

---

### 3. Expert-Advice Small-Loss Instantiation (`introduction_arxiv.tex:134-144`, `arXiv:2402.17720v1`)

- **Compiled statement**: Lines 134–144 of `arxiv/arxiv_body/introduction_arxiv.tex`
  (`arXiv:2402.17720v1`) state that on the $m$-simplex $\Delta^{m-1}$ ($m \ge 2$) with linear losses
  $\ell_t \in [0, 1]^m$ and $L^* = \min_j \sum_{t=1}^n \ell_{t j}$, an instantiation of SMART
  satisfies
  $$\mathrm{Reg}(\mathsf{SMART}, \ell^n) \le 2 \min\bigl\{\mathrm{Reg}(\mathsf{FTL}, \ell^n), 10\sqrt{2 L^* \log m}\bigr\} + O(\log L^* \log m).$$
- **Note**: As seen in the appendix calculation (`appendix_arxiv.tex:273`), summing
  $g(2^z \log m) = 2\sqrt{2 \cdot 2^z (\log m)^2} + \kappa \log m$ from $z = 0$ produces an additive
  $\Theta(\log(1 + L^* / \log m)\log m + \log m)$ term rather than $O(\log L^* \log m)$. At
  $L^* = 1$, $\ln L^* = 0$ annihilates $C |\log L^* \log m|$, while Phase 1 of epoch $z = 0$ has
  threshold $g(\log m) \ge 2\sqrt{2}\log m$, permitting FTL regret $\frac{1}{2}\log_2 m$ on binary
  halving expert losses, which exceeds $20\sqrt{2 \log m}$ for large $m$.
- **Lean counterexample**:
  - `Papers.arxiv_2402_17720.counterexample_cor1_printed_bigO`
    (`Papers/arxiv_2402_17720/SmallLossHedge.lean`), giving a counterexample to any universal constant $C \in \mathbb{R}$
    for every $\kappa \ge 0$ and for both `smallLossSmartRegretPolicy` and
    `smallLossSmartLossPolicy` at $m = 2^{2400}$, $n = 2401$, and $L^* = 1$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartRegret_timeVaryingHedge_le`
    (`Papers/arxiv_2402_17720/SmallLossHedge.lean`)
  - `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartLoss_timeVaryingHedge_le`
    (`Papers/arxiv_2402_17720/SmallLossHedge.lean`), establishing the explicit bound with remainder
    $21 \log_2(1 + L^* / \log m)\log m + 68 \log m + 2$.

---

### 4. Stirling Power-Ratio Quadratic Exponent (`appendix_arxiv.tex:382-387`, `arXiv:2402.17720v1`)

- **Compiled statement**: Lines 382–387 of `arxiv/arxiv_body/appendix_arxiv.tex` (`arXiv:2402.17720v1`)
  state for $T = \frac{(1 - k/n)^{n - k}}{(1 - 2k/n)^{n/2 - k}}$ that
  $$-\frac{k^2}{2 n^2} - c \frac{k^3}{n^2} \le \ln T \le -\frac{k^2}{2 n^2} + c \frac{k^3}{n^2}$$
  with $c \le 15$ (under the standing regime $k \le C \sqrt{n}$, even $n \ge 16 C^2$).
- **Note**: In line 402 of `appendix_arxiv.tex`, $-\frac{k^2}{2n} + \frac{k^2}{n} + \frac{k^2}{n} - \frac{2k^2}{n}$
  simplifies to $-\frac{k^2}{2n}$ rather than $-\frac{k^2}{2n^2}$ (and line 417 subsequently uses the
  intended $-\frac{k^2}{2n}$). With the printed denominator $2n^2$, the lower bound fails already at
  $C = 1$, $n = 100$, $k = 1$ for every $c \le 15$.
- **Lean counterexample**:
  - `Papers.arxiv_2402_17720.counterexample_prop2_printed_exponent`
    (`Papers/arxiv_2402_17720/Converse.lean`)
- **Amended Lean theorem**:
  - `Papers.arxiv_2402_17720.log_stirlingPowerRatio_bounds`
    (`Papers/arxiv_2402_17720/Converse.lean`), proving
    $-\frac{k^2}{2n} - \frac{4}{3}\frac{k^3}{n^2} \le \ln T \le -\frac{k^2}{2n}$.

---

### 5. Small-$C$ Threshold in Local Gaussian Bounds for Lead-Change Probabilities (`appendix_arxiv.tex:296-305`, `arXiv:2402.17720v1`)

- **Compiled statement**: Lines 296–305 of `arxiv/arxiv_body/appendix_arxiv.tex` (`arXiv:2402.17720v1`)
  state that if $k \le C\sqrt{n}$ for an absolute constant $C$ and $n \ge 32 C^2$ (for even $n$),
  $$e^{-\frac{16 C^3}{\sqrt{n}}} \le \frac{p_{n, k}}{\sqrt{\frac{2}{n\pi}} e^{-k^2 / (2n)}} \le \sqrt{\frac{1 - C/\sqrt{n}}{1 - 2C/\sqrt{n}}} e^{\frac{16 C^3}{\sqrt{n}}}.$$
- **Note**: Step `(a)` on line 421 bounds the $O(1/n)$ Robbins–Stirling remainder together
  with $\frac{15 k^3}{n^2}$ by $\frac{16 C^3}{\sqrt{n}}$, which requires $\frac{1}{n}$ to be
  dominated by $\frac{C^3}{\sqrt{n}}$. When $C > 0$ is arbitrarily small (for instance $C = 1/10$,
  even $n = 2 \ge 32 C^2 = 0.32$, $k = 0$), $\frac{p_{2, 0}}{\sqrt{1/\pi}} = \frac{\sqrt{\pi}}{2} < e^{-16(0.1)^3 / \sqrt{2}}$.
  In the proof of `\label{thm:LowerBdCR}`, the lemma is only invoked at $C = 2$.
- **Lean counterexample**:
  - `Papers.arxiv_2402_17720.counterexample_lemma5_small_C`
    (`Papers/arxiv_2402_17720/Converse.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2402_17720.leadChangeProb_ratio_bounds`
    (`Papers/arxiv_2402_17720/Converse.lean`, valid under $C \ge 1/4$ and even $n \ge 32 C^2$)
  - `Papers.arxiv_2402_17720.leadChangeProb_ratio_bounds_of_pos`
    (`Papers/arxiv_2402_17720/Converse.lean`, valid for all $C > 0$ under even
    $n \ge \max(32 C^2, 1 / (4 C^6))$)

## Source & Attribution

- **Title**: *The SMART approach to instance-optimal online learning*
- **Author(s)**: Siddhartha Banerjee, Alankrita Bhatt, Christina Lee Yu
- **Copyright**: Copyright © 2024 Siddhartha Banerjee, Alankrita Bhatt, Christina Lee Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17720 (`arXiv:2402.17720v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, algorithms, lemmas, propositions, theorems, and
corollaries of `arXiv:2402.17720v1` under standard Lean axioms, with zero external megatheorem
axioms and zero conditional conjecture hypotheses:

1. **Online learning regret and Follow-the-Leader traces** (`introduction_arxiv.tex`,
   `twoapprox_arxiv.tex`, `appendix_arxiv.tex`): general prefix loss, hindsight optimal loss,
   worst-case-bound and binary instance optimality, causal leader selectors (`IsLeaderRule`) with
   unconditional instantiations on compact topological action spaces, finite action spaces, binary
   prediction, and probability simplices, the exact FTL regret trace decomposition
   (`onlineRegret_ftlFromLeader_eq_ftlTrace`), and the general action-shift regret identity
   (`onlineRegret_eq_sum_prefixLoss_sub`).
2. **Achievability via SMART and reduction to ski-rental** (`twoapprox_arxiv.tex`): the
   single-switch meta-policy `smartPolicy`, causality (`isCausalSchedule_smartPolicy`),
   prefix/suffix regret split (`onlineRegret_smartPolicy_le_split`,
   `onlineRegret_smartPolicy_le_threshold_add_one`), deterministic $2$-competitive bound
   (`onlineRegret_smartPolicy_det_le`), randomized ski-rental threshold
   $\theta(U) = g(n)\ln(1 + (e - 1)U)$ achieving expected competitive ratio $\frac{e}{e - 1}$
   (`expected_onlineRegret_smartPolicy_rand_le`), monotone convex-mixture realization on the
   simplex (`mixedSmartSimplexPolicy`, `onlineRegret_mixedSmartSimplexPolicy_le`), and Yao's
   minimax lower bound $\gamma \ge \frac{e}{e - 1}$ for continuous ski-rental
   (`skiRental_competitive_ratio_ge_exp_div`).
3. **Binary prediction instantiation** (`introduction_arxiv.tex`, `twoapprox_arxiv.tex`): exact
   half-lead-change formula for binary FTL regret (`ftlTrace_binary_eq_half_leadChanges`,
   `binaryPredRegret_binaryFTL_eq_half_leadChanges`), linear regret on alternating sequences
   (`binaryPredRegret_binaryFTL_altBinarySeq`), deterministic and randomized SMART guarantees
   paired with Cover's minimax equalizer (`binaryPredRegret_smartBinaryPredictor_sqrt_le`,
   `expected_binaryPredRegret_smartBinaryPredictor_rand_le`,
   `binaryPredRegret_mixedSmartBinaryPredictor_le`), and instance optimality
   (`isBinaryInstanceOptimal_smartBinaryPredictor_det`,
   `isBinaryInstanceOptimal_mixedSmartBinaryPredictor`).
4. **Converse lower bound on competitive ratios** (`converse_arxiv.tex`, `appendix_arxiv.tex`):
   Cover's fair-Bernoulli balance and stability characterization (`cover_achievable_loss_iff`,
   `cover_realizing_predictor_of_balance_stability`), finite-horizon competitive ratio lower bound
   (`converse_competitive_ratio_ge`), exact even-horizon lead-change distribution
   (`leadChangeProb_even_eq`), Stirling power-ratio Taylor bounds (`log_stirlingPowerRatio_bounds`),
   local Gaussian density estimates (`leadChangeProb_ratio_bounds`,
   `leadChangeProb_ratio_bounds_of_pos`), numerical brackets
   $1.4335 < (1 - e^{-1/\pi} + 2 Q(\sqrt{2/\pi}))^{-1} < 1.4337$
   (`smartConverseConst_gt_14335`, `smartConverseConst_lt_14337`), asymptotic limit and
   $\liminf$ lower bounds (`tendsto_converseRatioLowerBound`,
   `liminf_competitive_ratio_ge_smartConverseConst`,
   `tendsto_competitive_ratio_ge_smartConverseConst`), and finite-horizon $1.43$ hardness
   (`exists_seq_regret_ge_143`).
5. **Small-loss instance optimality and time-varying Hedge instantiation**
   (`introduction_arxiv.tex`, `extensions_arxiv.tex`, `appendix_arxiv.tex`): epoch-alternating
   regret decomposition (`alternating_ftl_wc_regret_le`), known-$L^*$ randomized small-loss bound
   (`expected_onlineRegret_smartPolicy_known_small_loss_le`), both regret-monitored and
   loss-monitored doubling SMART policies (`smallLossSmartRegretPolicy`, `smallLossSmartLossPolicy`)
   with their unknown-$L^*$ bounds (`onlineRegret_smallLossSmartRegret_le`,
   `onlineRegret_smallLossSmartLoss_le`), and instantiation with self-confident time-varying Hedge
   for prediction with expert advice (`onlineRegret_smallLossSmartRegret_timeVaryingHedge_le`,
   `onlineRegret_smallLossSmartLoss_timeVaryingHedge_le`).

Five minor statement discrepancies in `arXiv:2402.17720v1` (together with compiling counterexamples
and amended theorems) are documented in `## Formalization Notes`.

## Shared Mathematical Foundations

Paper results are stated on shared upstream types from `Mathlib`, `TauCeti`, and `PaperLib`:

- Causal sequential schedules `ProbabilityTheory.IsCausalSchedule`
  (`PaperLib/Probability/Decision/OnlineRegret/OnlineToBatch.lean`).
- Expert prediction on `PMF E` (`ProbabilityTheory.cumExpertLoss`,
  `ProbabilityTheory.cumLearnerLoss`, `ProbabilityTheory.externalRegret`,
  `ProbabilityTheory.uniformPMF`, `ProbabilityTheory.hedgeForecaster` in
  `PaperLib/Probability/Decision/OnlineRegret/Hedge.lean`) and self-confident time-varying Hedge
  (`ProbabilityTheory.timeVaryingHedgeForecaster`,
  `ProbabilityTheory.externalRegret_timeVaryingHedgeForecaster_le_two_sqrt_two` in
  `PaperLib/Probability/Decision/OnlineRegret/TimeVaryingHedge.lean`).
- Cover's sequential binary prediction theory (`ProbabilityTheory.binaryPredLoss`,
  `ProbabilityTheory.binaryHindsightMinLoss`, `ProbabilityTheory.binaryPredRegret`,
  `ProbabilityTheory.IsAchievableBinaryLoss`, `ProbabilityTheory.coverMinimaxRegret`,
  `ProbabilityTheory.coverBinaryPredictor` in
  `PaperLib/Probability/Decision/OnlineRegret/CoverBinaryPrediction.lean`).
- Symmetric nearest-neighbor random-walk origin return and visit distributions
  (`ProbabilityTheory.originReturnCount`, `ProbabilityTheory.originVisitCount`,
  `ProbabilityTheory.measureReal_originVisitCount_even` in
  `PaperLib/Probability/RandomWalk/ReflectionPrinciple/OriginReturns.lean`), Robbins–Stirling
  bounds (`PaperLib/Probability/CentralLimitTheorem/BinomialLocal.lean`), Gaussian tail function
  `ProbabilityTheory.gaussianQ` (`PaperLib/Probability/GaussianTail/MillsRatio.lean`), and
  standard simplices `Convexity.StdSimplex` (`TauCeti.Analysis.Convex.StdSimplex`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2402.17720v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (`sec:intro`), §2 (`lem:FTLRegret`, `cor:BinPred`), App. A (`regret_decomp`) | `Papers/arxiv_2402_17720/Defs.lean` | `onlineRegret`, `IsWCInstanceOptimal`, `IsBinaryInstanceOptimal`, `IsLeaderRule`, `ftlTrace`, `onlineRegret_ftlFromLeader_eq_ftlTrace`, `onlineRegret_eq_sum_prefixLoss_sub`, `binaryFTL`, `binaryPredRegret_binaryFTL_eq_half_leadChanges`, `simplexUniformLeader` |
| §1 (`eq:2ApproxReg`), §2 (`alg:bob`, `thm:2ApproxRegret`, `thm:SkiRentalRegret`, `rem:SkiRentalLB`), §2.2 (`lemma:regret_skirental`) | `Papers/arxiv_2402_17720/SkiRentalAchievability.lean` | `smartSwitchTime`, `smartPolicy`, `isCausalSchedule_smartPolicy`, `onlineRegret_smartPolicy_le_split`, `onlineRegret_smartPolicy_det_le`, `skiRentalThreshold`, `expected_onlineRegret_smartPolicy_rand_le`, `mixedSmartSimplexPolicy`, `skiRental_competitive_ratio_ge_exp_div` |
| §1 (`eq:regdefn`), §2.1 (`ssec:binary`, `cor:binary_pred_guarantees`) | `Papers/arxiv_2402_17720/BinaryPrediction.lean` | `altBinarySeq`, `binaryPredRegret_binaryFTL_altBinarySeq`, `smartBinaryPredictor`, `binaryPredRegret_smartBinaryPredictor_sqrt_le`, `expected_binaryPredRegret_smartBinaryPredictor_rand_le`, `mixedSmartBinaryPredictor`, `exists_counterexample_cor3_pointwise`, `exists_counterexample_cor3_expected` |
| §1 (`thm:LowerBdCR` preview), §3 (`sec:converse`, `thm:LowerBdCR`, `thm:CoverAchievableFn`), App. B (`appendix:ConversePf`) | `Papers/arxiv_2402_17720/Converse.lean` | `cover_achievable_loss_iff`, `converse_competitive_ratio_ge`, `leadChangeProb_even_eq`, `log_stirlingPowerRatio_bounds`, `leadChangeProb_ratio_bounds`, `smartConverseConst`, `smartConverseConst_gt_14335`, `tendsto_converseRatioLowerBound`, `liminf_competitive_ratio_ge_smartConverseConst`, `exists_seq_regret_ge_143` |
| §4 (`alg:smallLossSMART`, known-$L^*$ remark), App. A (`small_loss_regret_lemma`) | `Papers/arxiv_2402_17720/EpochAlternation.lean` | `subIntervalRegret`, `IsAnytimePolicy`, `alternating_ftl_wc_regret_le`, `isWCInstanceOptimal_smartPolicy_det`, `expected_onlineRegret_smartPolicy_known_small_loss_le`, `smallLossSmartRegretPolicy`, `smallLossSmartLossPolicy` |
| §4 (`thm:Regret_small_loss`), App. A (`appendix:smallLossPf`) | `Papers/arxiv_2402_17720/SmallLoss.lean` | `onlineRegret_smallLossSmartRegret_le`, `onlineRegret_smallLossSmartLoss_le` |
| §1 (`cor:SqrtLStarInstantiation`), App. A.1 | `Papers/arxiv_2402_17720/SmallLossHedge.lean` | `timeVaryingHedgePolicy`, `onlineRegret_timeVaryingHedgePolicy_le`, `onlineRegret_smallLossSmartRegret_timeVaryingHedge_le`, `onlineRegret_smallLossSmartLoss_timeVaryingHedge_le`, `counterexample_cor1_printed_bigO` |
| §4 (`thm:Regret_small_loss` printed remainder) | `Papers/arxiv_2402_17720/SmallLossRemainder.lean` | `counterexample_thm5_printed_remainder` |
| Umbrella export | `Papers/arxiv_2402_17720.lean` | Re-exports all eight modules |
