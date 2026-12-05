# Integrated Sensing and Communication in the Finite Blocklength Regime

Lean 4 formalization of **Homa Nikbakht, Michèle Wigger, Shlomo Shamai (Shitz), and H. Vincent
Poor**, *"Integrated Sensing and Communication in the Finite Blocklength Regime"*,
`arXiv:2401.15752v1` (published in *2024 IEEE International Symposium on Information Theory
(ISIT)*, DOI: `https://doi.org/10.1109/ISIT57864.2024.10619685`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), including formal counterexamples refuting the
operational characterization in Proposition 1 and deterministic/causal-feedback generality in
Theorem 2 (`## Refuted Key Results` and `## Formalization Notes`).

## Scope

Every declaration in `Papers/arxiv_2401_15752/` is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorem dependencies.

- **Quantitative Berry–Esseen constant in Theorems 1 and 2**: Theorems 1 and 2 in the source paper
  state the Berry–Esseen remainders $\beta_u$ and $\beta_l$ with Van Beeck's sharpened constant
  $0.7975$. The formalization defines both the paper's exact $0.7975$ expressions (`betaUpper`,
  `betaLower`, `achievabilityRateBound`, `converseRateBound`, used in the Gaussian tail inversion
  equivalence `gaussianQ_achievability_add_betaUpper_le_iff`, the algebraic converse derivation
  `neg_logb_delta_div_gamma_sqrt_eq_converseRateBound`, and the second-order Taylor expansions of
  Proposition 1) and proves the non-asymptotic random-coding achievability and i.i.d.\
  random-codebook hypothesis-testing converse theorems
  (`exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen`,
  `isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`,
  `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`,
  `rate_le_converseRateBoundBerryEsseen`) under standard Lean axioms using the proved quantitative
  Berry–Esseen constant $27$ from `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`.
- **Operational refutation scope**: Proposition 1's operational coding characterization
  $\mathsf{R}_{\max}(\mathsf{D}, \epsilon, n)$ and Theorem 2's applicability to general
  deterministic non-feedback `ISACBlockCode`s (and hence causal-feedback `ISACFeedbackCode`s) are
  refuted for $\epsilon > 0$ under expected per-block distortion in
  `Papers/arxiv_2401_15752/Counterexamples.lean` (see `## Refuted Key Results` and `## Formalization
  Notes`).
- **Section V-C numerical illustrations**: Figures 2 and 3 in Section V-C plot numerical evaluations
  of the analytical formulas from Section V-A and Section V-B for $q = 0.4$ and $\epsilon = 0.05$;
  all underlying analytical formulas and inequalities are formalized in
  `Papers/arxiv_2401_15752/Examples.lean`.

## Refuted Key Results

- **Proposition 1 (Eq. (22), `ISAC-FBL-Homa-V15-long-arXiv.tex:556-563`, `arXiv:2401.15752v1`)**:
  The operational claim $\mathsf{R}_{\max}(\mathsf{D}, \epsilon, n) = \max_{P_X : \text{(18)}} [I(X; Y) - \sqrt{\mathsf{V}/n}\, \mathbb{Q}^{-1}(\epsilon) + O((\log n)/n)]$ is false for $\epsilon > 0$ under expected per-block distortion (via $\epsilon$-fraction message dropping on a 3-input noiseless ISAC channel with partial state feedback at $(\mathsf{D}, \epsilon) = (1/4, 1/3)$) and is refuted under standard Lean axioms by `Papers.arxiv_2401_15752.not_proposition1_operational_asymptotics_feedback`, `Papers.arxiv_2401_15752.not_proposition1_operational_asymptotics_block`, and `Papers.arxiv_2401_15752.not_proposition1_uniform_secondOrder_upper`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2401_15752.exists_feasible_inputPMF_threeInputNoiseless`.
  - Downstream dependent claims omitted (depend on refuted Proposition 1): None (the Remark at `ISAC-FBL-Homa-V15-long-arXiv.tex:573-574` is an informal comparison with Polyanskiy–Poor–Verdú (2010), Theorem 49; Proposition 1's formula-level Taylor/Big-$O$ identities `Papers.arxiv_2401_15752.isBigO_achievabilityRateBound_sub_secondOrderISACRate` and `Papers.arxiv_2401_15752.isBigO_converseRateBound_sub_secondOrderISACRate` remain sound and are formalized in `MainResults.lean`).
- **Theorem 2 (Eq. (20), `ISAC-FBL-Homa-V15-long-arXiv.tex:541-550`, `arXiv:2401.15752v1`)**:
  Both (a) the verbatim universal quantifier $\forall \delta > 0$ (`Papers.arxiv_2401_15752.not_forall_ge_converseRateBound` in `MainResults.lean`) and (b) under the repaired existential-$\delta$ form (`∃ δ > 0`, as in Appendix A / Eq. (41)), the converse bound Eq. (20) applied to arbitrary deterministic non-feedback `ISACBlockCode`s (and hence causal-feedback `ISACFeedbackCode`s / `IsAchievableISACBlock` / `IsAchievableISACFeedback`) at $\epsilon > 0$ are refuted under standard Lean axioms by `Papers.arxiv_2401_15752.not_theorem2_converse_messageDropping_empirical`, `Papers.arxiv_2401_15752.not_theorem2_converse_optPMF`, `Papers.arxiv_2401_15752.not_theorem2_converse_forall_nondegenerate_PMF`, and `Papers.arxiv_2401_15752.not_theorem2_converse_optPMF_128` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2401_15752.exists_feasible_inputPMF_threeInputNoiseless`). The sound i.i.d.\ random-codebook ensemble converse for non-feedback `ISACBlockCode`s is formalized in `Papers.arxiv_2401_15752.rate_le_converseRateBoundBerryEsseen`.
  - Downstream dependent claims omitted (depend on refuted deterministic/causal-feedback generality of Theorem 2): an operational converse over arbitrary deterministic `ISACBlockCode`s or causal-feedback `ISACFeedbackCode`s (and the operational characterization in Proposition 1, refuted above).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II (Problem Setup) | State-dependent DMC with generalized feedback $W(y, z \mid x, s)$, $n$-fold memoryless transition law, causal feedback encoders $X_i = f_i^{(n)}(M, Z^{i-1})$, block estimators $\hat{S}^n = h^{(n)}(Z^n, X^n)$, decoders $\hat{M} = g^{(n)}(Y^n)$, per-block distortion $\Delta^{(n)}$, error probability $\epsilon^{(n)}$, and Definition 1 achievability | `Papers/arxiv_2401_15752/Setup.lean` | `ISACTransition`, `isacStateOutputKernel`, `isacFeedbackKernel`, `isacForwardChannel`, `isacExtend`, `ISACCausalEncoder`, `causalTransmitSeq`, `ISACFeedbackCode`, `ISACBlockCode`, `blockDistortion`, `isacFeedbackDistortion`, `isacFeedbackErrorProb`, `IsAchievableISACFeedback`, `IsAchievableISACBlock` |
| Section III (Eq. (10)) | Posterior state law $P_{S \mid XZ}(s \mid x, z)$, optimal symbolwise Bayes estimator $\hat{s}^*(x, z)$, optimality of the symbolwise estimator over arbitrary block estimators for causal feedback codes, and single-letter expected distortion | `Papers/arxiv_2401_15752/Setup.lean` | `isacStatePosterior`, `symbolwiseJointRisk`, `symbolwisePosteriorRisk`, `optimalSymbolwiseEstimator`, `symbolwiseBlockEstimator`, `isacFeedbackDistortion_withSymbolwiseEstimator_le`, `isAchievableISACFeedback_iff_exists_withSymbolwiseEstimator`, `symbolDistortionCost`, `expectedSymbolwiseDistortion` |
| Section IV Preliminaries (Eqs. (15)–(17), (19)–(21)) | Information density $i(X; Y)$, mutual information $I(X; Y)$, channel dispersion $\mathsf{V}$, third absolute central moment $\mathsf{T}$, Gaussian tail $\mathbb{Q}$ and inverse $\mathbb{Q}^{-1}$, and finite-blocklength rate bounds | `Papers/arxiv_2401_15752/Setup.lean` | `isacInfoDensity`, `isacMutualInfo`, `isacInfoVariance`, `isacInfoThirdMoment`, `gaussianQ`, `gaussianQInv`, `hasStrictDerivAt_gaussianQInv`, `betaUpper`, `betaLower`, `achievabilityRateBound`, `converseRateBound` |
| Section IV Theorem 1 & Section VI (Proof of Theorem 1) | Block information density mean and variance, threshold $\gamma = \log_2 \mathsf{M} + \mathsf{K} \log_2 n$, change-of-measure false-alarm bound, random-codebook expected distortion and decoding error bounds, Berry–Esseen lower-tail bound, Gaussian tail inversion, finite-blocklength random-coding achievability (both integer-$\mathsf{M}$ and quantization-free $-1/n$ forms), and Markov slack counterexample | `Papers/arxiv_2401_15752/Achievability.lean` | `isacBlockInfoDensity`, `sum_isacBlockInfoDensity_eq`, `sum_isacBlockInfoDensity_sub_sq_eq`, `isacThresholdGamma`, `mul_two_rpow_neg_isacThresholdGamma`, `isacFalseAlarmProb_le`, `mul_isacFalseAlarmProb_le_inv_rpow`, `sum_randomCodebook_isacFeedbackDistortion_eq`, `isacThresholdBlockCode`, `sum_randomCodebook_isacThresholdBlockCode_errorProb_le`, `abs_isacBlockInfoDensity_le_prob_sub_gaussianQ_le`, `gaussianQ_achievability_add_betaUpper_le_iff`, `exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen`, `isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen`, `isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen`, `isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`, `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`, `exists_pmf_expectation_le_not_exists_joint_le` |
| Section IV Theorem 2 & Appendix A (Proof of Theorem 2) | Randomized binary hypothesis testing $\beta_\alpha(P, Q)$, Neyman–Pearson lower bound, empirical single-letter input PMFs and code distortion bounds, deterministic and random-codebook Polyanskiy–Poor–Verdú meta-converse, Berry–Esseen upper-tail bound, i.i.d.\ random-codebook non-feedback block-code converse bound, and quantifier analysis of $\delta > 0$ | `Papers/arxiv_2401_15752/MainResults.lean` | `IsRandomizedTest`, `hypothesisTestBeta`, `div_sub_tail_le_hypothesisTestBeta`, `isacBlockEmpiricalInputPMF`, `expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_le`, `isacFeedbackEmpiricalInputPMF`, `expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_le`, `hypothesisTestBeta_code_le_inv_card`, `logb_card_le_neg_logb_hypothesisTestBeta`, `hypothesisTestBeta_randomCodebook_le_inv_card`, `abs_isacBlockInfoDensity_ge_prob_sub_gaussianQ_le`, `neg_logb_delta_div_gamma_sqrt_eq_converseRateBound`, `rate_le_converseRateBoundBerryEsseen_of_hypothesisTestBeta`, `rate_le_converseRateBoundBerryEsseen`, `exists_blockCode_codeInputPMF_ne_pi_empiricalInputPMF`, `not_forall_ge_converseRateBound` |
| Section IV Proposition 1 (Eq. (22)) (formula-level expansions; operational claim refuted in `Counterexamples.lean`) | First-order Taylor expansion of $\mathbb{Q}^{-1}(\epsilon \mp \beta_{u/l})$ and second-order rate-formula expansion $I(X; Y) - \sqrt{\mathsf{V}/n}\, \mathbb{Q}^{-1}(\epsilon) + O(\frac{\log_2 n}{n})$ | `Papers/arxiv_2401_15752/MainResults.lean` | `isBigO_betaUpper_one_div_sqrt`, `isBigO_betaLower_one_div_sqrt`, `isBigO_gaussianQInv_sub_betaUpper`, `isBigO_gaussianQInv_add_betaLower`, `secondOrderISACRate`, `isBigO_achievabilityRateBound_sub_secondOrderISACRate`, `isBigO_converseRateBound_sub_secondOrderISACRate` |
| Section V-A & Section V-B (Eqs. (28), (34), (35)) | Basic and improved time-sharing schemes, binary multiplicative-state channel $Y = SX$ ($Z = Y$), Z-channel equivalence, closed-form $I(X; Y)$, $\mathsf{V}_\alpha > 0$, $\mathsf{T}_\alpha$, optimal estimator, distortion constraint, and Z-channel capacity $\mathsf{C}$ and optimizer $\alpha^\star$ | `Papers/arxiv_2401_15752/Examples.lean` | `basicTimeSharingRate`, `basicTimeSharingDistortion`, `optimalTrivialDistortion`, `expectedSymbolwiseDistortion_le_optimalTrivialDistortion`, `improvedTimeSharingRate`, `improvedTimeSharingDistortion`, `basicTimeSharingRate_le_improvedTimeSharingRate`, `improvedTimeSharingDistortion_le_basicTimeSharingDistortion`, `mulStateISACTransition`, `isacMutualInfo_mulStateISACTransition`, `isacInfoVariance_mulStateISACTransition`, `isacInfoVariance_mulStateISACTransition_pos`, `isacInfoThirdMoment_mulStateISACTransition`, `expectedSymbolwiseDistortion_mulStateISACTransition`, `mem_mulStateFeasibleAlphaSet_iff`, `zChannelCapacity`, `zChannelOptimalAlpha`, `isacMutualInfo_mulStateISACTransition_at_zChannelOptimalAlpha`, `isacMutualInfo_mulStateISACTransition_le_zChannelCapacity` |
| Section IV (Proposition 1, Theorem 2, Theorem 1) Operational refutations and quantization gaps | Three-input noiseless ISAC channel with partial state feedback, $\epsilon$-fraction message-dropping block code, operational refutations of Proposition 1, deterministic-code and causal-feedback refutations of Theorem 2, and integer-$\mathsf{M}$ quantization counterexamples for Theorem 1 | `Papers/arxiv_2401_15752/Counterexamples.lean` | `threeInputNoiselessStatePMF`, `threeInputNoiselessISACTransition`, `threeInputNoiselessOptPMF`, `isacMutualInfo_threeInputNoiseless_le`, `exists_feasible_inputPMF_threeInputNoiseless`, `messageDroppingCard`, `messageDroppingBlockCode`, `isAchievableISACBlock_messageDropping`, `isAchievableISACFeedback_messageDropping`, `maxAchievableISACFeedbackRate`, `maxAchievableISACBlockRate`, `not_proposition1_operational_asymptotics_feedback`, `not_proposition1_operational_asymptotics_block`, `not_proposition1_uniform_secondOrder_upper`, `not_theorem2_converse_messageDropping_empirical`, `not_theorem2_converse_optPMF`, `not_theorem2_converse_forall_nondegenerate_PMF`, `not_theorem2_converse_optPMF_128`, `not_exists_nat_rate_eq_two_fifths`, `not_exists_nat_rate_two_three_fifths_three_quarters` |

## Formalization Notes

The notes below record the formalization divergences, quantifier/typographical adjustments,
ensemble-scope distinctions, and operational refutations identified in the compiled LaTeX source
`ISAC-FBL-Homa-V15-long-arXiv.tex` of Homa Nikbakht, Michèle Wigger,
Shlomo Shamai (Shitz), and H. Vincent Poor, *"Integrated Sensing and Communication in the Finite
Blocklength Regime"* (`arXiv:2401.15752v1`), together with their formalized counterexamples and
repaired statements in `Papers/arxiv_2401_15752/`.

---

### 1. Theorem 2 (Section IV, lines 541–550): Universal vs. Existential Quantification over $\delta > 0$

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:541-550` (Theorem 2, Eqs. (20)–(21)), in `arXiv:2401.15752v1`:

> **Theorem 2 (Converse Bound):** Given the blocklength $n$, a rate-distortion-error triple
> $(\mathsf{R}, \mathsf{D}, \epsilon)$ is not achievable if for all $\delta > 0$ and pmfs $P_X$
> satisfying Eq. (18) the following lower bound holds:
> $$\mathsf{R} \ge I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}} \mathbb{Q}^{-1}(\epsilon + \beta_l) + \frac{\log(n)}{2n} - \frac{\log \delta}{n},$$
> where $\beta_l := \frac{0.7975\,\mathsf{T}}{\sqrt{n\mathsf{V}^3}} + \frac{\delta}{\sqrt{n}}$.

#### Description of Discrepancy
In the proof in Appendix A (lines 853–890), the parameter $\delta > 0$ is fixed at
line 861 ("for some $\delta > 0$"), and every code in the i.i.d.\ random-codebook ensemble is shown
to satisfy the upper bound Eq. (20) for each valid choice of $\delta > 0$. Consequently, the
converse threshold is non-vacuous only when there *exists* some $\delta > 0$ (or equivalently, as
written in Section V-B Eq. (41) on line 677, $\mathsf{R} \ge \max_{\alpha, \delta > 0}
[\cdots]$) for which the inequality holds. Under the universal quantifier "for all $\delta > 0$",
as $\delta \to 0^+$ we have $-\frac{\log_2 \delta}{n} \to +\infty$ while
$\mathbb{Q}^{-1}(\epsilon + \beta_l) \le \mathbb{Q}^{-1}(\epsilon)$ remains bounded above, so the
right-hand side of Eq. (20) tends to $+\infty$ and no finite real number $\mathsf{R} \in
\mathbb{R}$ can satisfy Eq. (20) for all $\delta > 0$. (See also Note 6 below for the
deterministic-code and causal-feedback refutations of the repaired existential-$\delta$ form
of Theorem 2.)

#### Lean Counterexample and Amended Statement
- **Counterexample (`Papers/arxiv_2401_15752/MainResults.lean`)**:
  `Papers.arxiv_2401_15752.not_forall_ge_converseRateBound` proves that for any blocklength
  $n \ge 1$, error parameter $\epsilon > 0$ with
  $\epsilon + \frac{0.7975\,\mathsf{T}}{\sqrt{n\mathsf{V}^3}} < 1$, and any finite $\mathsf{R} \in
  \mathbb{R}$, the universally quantified condition
  `∀ δ > 0, ε + betaLower n δ V T ∈ Ioo 0 1 → converseRateBound P_S W P_X n ε δ ≤ R` is false.
- **Amended Statement (`Papers/arxiv_2401_15752/MainResults.lean`)**:
  `Papers.arxiv_2401_15752.rate_le_converseRateBoundBerryEsseen` proves the upper bound on
  $\frac{1}{n}\log_2 \mathsf{M}$ for each valid choice of $\delta > 0$ with
  $\epsilon + \beta_{l,27} \in (0, 1)$ over i.i.d.\ random-codebook ensembles of non-feedback block
  codes.

---

### 2. Section V-A (Eq. (28), `ISAC-FBL-Homa-V15-long-arXiv.tex:602`, and Eq. (32) for $\mathsf{D}_{\textnormal{comm}}$, `ISAC-FBL-Homa-V15-long-arXiv.tex:619`): Omitted Distortion Function $d(s, \cdot)$

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:601-602` (Eq. (28))
and `ISAC-FBL-Homa-V15-long-arXiv.tex:618-620` (Eq. (32)), in `arXiv:2401.15752v1`:

> $$\mathsf{D}_{\min} := \min_{P_X} \sum_{x \in \mathcal{X}} \sum_{s \in \mathcal{S}} \sum_{z \in \mathcal{Z}} P_X(x) P_S(s) P_{Z \mid SX}(z \mid s, x)\, \hat{s}^*(x, z),$$
> $$\mathsf{D}_{\textnormal{comm}} := \sum_{x \in \mathcal{X}} P_X^\star(x) \sum_{s \in \mathcal{S}} \sum_{z \in \mathcal{Z}} P_S(s) P_{Z \mid SX}(z \mid s, x)\, \hat{s}^*(x, z).$$

#### Description of Discrepancy
In both displayed equations, the summand prints the estimator value $\hat{s}^*(x, z)$ directly in
place of the distortion $d(s, \hat{s}^*(x, z))$ (compare Eq. (18) at line 528 and Section VI-F
at line 819, which write $d(s, \hat{s}^*(x, z))$). Evaluating the printed sum computes the expected
value $\mathbb{E}[\hat{S}]$ of the state estimate rather than its expected distortion
$\mathbb{E}[d(S, \hat{S})]$.

#### Lean Counterexample and Amended Statement
- **Counterexample (`Papers/arxiv_2401_15752/Examples.lean`)**:
  `Papers.arxiv_2401_15752.verbatimExpectedEstimatorVal_ne_expectedSymbolwiseDistortion` evaluates
  both expressions on the paper's binary multiplicative channel $Y = SX$ ($Z = Y$) with Hamming
  distortion, Bernoulli-$1/2$ state ($q = 1/2$), and deterministic input $X = 1$ ($\alpha = 1$),
  showing that the true expected distortion is $0$ whereas the verbatim sum equals $1/2 \neq 0$.
- **Amended Statement (`Papers/arxiv_2401_15752/Setup.lean` and `Examples.lean`)**:
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion` and
  `Papers.arxiv_2401_15752.improvedTimeSharingDistortion_le_basicTimeSharingDistortion` use the
  per-symbol distortion $d(s, \hat{s}^*(x, z))$.

---

### 3. Section V-B (Eq. (35c), `ISAC-FBL-Homa-V15-long-arXiv.tex:652-655`): Omitted Factor $\alpha$ on the $(1 - q)$ Term of $\mathsf{T}_\alpha$

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:652-655` (Eq. (35c)),
in `arXiv:2401.15752v1`:

> $$\mathsf{T}_\alpha = \alpha q \left|\log \frac{1}{\alpha} - I(X; Y)\right|^3 + (1 - q)\left|\log \frac{1 - q}{1 - q\alpha} - I(X; Y)\right|^3 + (1 - \alpha)\left|\log \frac{1}{1 - q\alpha} - I(X; Y)\right|^3.$$

#### Description of Discrepancy
For the binary multiplicative channel $Y = SX$ with $P_X(1) = \alpha$ and $P_S(1) = q$, the joint
probability of $(X, Y) = (1, 0)$ is $P_X(1) P_{Y \mid X}(0 \mid 1) = \alpha (1 - q)$. In the
expression for $\mathsf{V}_\alpha$ (Eq. (35b), `ISAC-FBL-Homa-V15-long-arXiv.tex:650`), the $(1 - q)$ term is
placed inside $\alpha(\cdots)$, whereas in the expression for $\mathsf{T}_\alpha$ (`L652-655`) the
outer parenthesis is omitted, leaving $(1 - q)$ without the factor $\alpha$.

#### Lean Counterexample and Amended Statement
- **Counterexample (`Papers/arxiv_2401_15752/Examples.lean`)**:
  `Papers.arxiv_2401_15752.mulStateInfoThirdMomentVerbatim_sub_eq` proves that the verbatim
  expression exceeds the true third central moment `isacInfoThirdMoment` by
  $(1 - \alpha)(1 - q)\left|\log_2 \frac{1-q}{1-q\alpha} - I(X; Y)\right|^3$, and
  `Papers.arxiv_2401_15752.mulStateInfoThirdMomentVerbatim_ne_isacInfoThirdMoment` proves strict
  inequality at $q = 1/2, \alpha = 1/2$.
- **Amended Statement (`Papers/arxiv_2401_15752/Examples.lean`)**:
  `Papers.arxiv_2401_15752.mulStateInfoThirdMomentFormula` and
  `Papers.arxiv_2401_15752.isacInfoThirdMoment_mulStateISACTransition` include the factor
  $\alpha(1 - q)$ on the second term.

---

### 4. Section V-B (`ISAC-FBL-Homa-V15-long-arXiv.tex:679` below Eq. (41)): $\min$ vs. $\max$ in the Feasible Interval for $\alpha$

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:679`, in
`arXiv:2401.15752v1`:

> Here, the maximization is again over values
> $\alpha \in \left[\min\left\{0, 1 - \frac{\mathsf{D}}{\min\{q, 1 - q\}}\right\}, 1\right]$.

#### Description of Discrepancy
Combining the probability constraint $\alpha \in [0, 1]$ with the distortion constraint
$\alpha \ge 1 - \frac{\mathsf{D}}{\min\{q, 1 - q\}}$ from Eq. (39) (line 669) yields the lower endpoint
$\max\left\{0, 1 - \frac{\mathsf{D}}{\min\{q, 1 - q\}}\right\}$. Writing $\min$ instead of $\max$
includes values $\alpha \in \left[0, 1 - \frac{\mathsf{D}}{\min\{q, 1 - q\}}\right)$ that violate
the distortion constraint $(1 - \alpha)\min\{q, 1 - q\} \le \mathsf{D}$ whenever
$0 < \mathsf{D} < \min\{q, 1 - q\}$ (and negative values $\alpha < 0$ whenever
$\mathsf{D} > \min\{q, 1 - q\}$).

#### Lean Counterexample and Amended Statement
- **Counterexample (`Papers/arxiv_2401_15752/Examples.lean`)**:
  `Papers.arxiv_2401_15752.not_valid_prob_or_distortion_of_mem_verbatimAlphaInterval` proves that
  for any $q \in (0, 1)$ and $0 < \mathsf{D} < \min(q, 1 - q)$, the midpoint
  $\alpha = \frac{1}{2}\left(1 - \frac{\mathsf{D}}{\min(q, 1 - q)}\right) \in (0, 1)$ belongs to the
  printed interval $\left[\min\left\{0, 1 - \frac{\mathsf{D}}{\min(q, 1 - q)}\right\}, 1\right]$ but
  violates the distortion constraint.
- **Amended Statement (`Papers/arxiv_2401_15752/Examples.lean`)**:
  `Papers.arxiv_2401_15752.mem_mulStateFeasibleAlphaSet_iff` proves that $\alpha \in [0, 1]$
  satisfies $(1 - \alpha)\min(q, 1 - q) \le \mathsf{D}$ if and only if
  $\alpha \in \left[\max\left(0, 1 - \frac{\mathsf{D}}{\min(q, 1 - q)}\right), 1\right]$.

---

### 5. Theorem 1 (`ISAC-FBL-Homa-V15-long-arXiv.tex:524-535`) & Section VI-E–F (`ISAC-FBL-Homa-V15-long-arXiv.tex:763-822`): Simultaneous Deterministic Extraction Slack and Integer-$\mathsf{M}$ Quantization

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:524-535` (Theorem 1, Eqs. (17)–(19)),
`ISAC-FBL-Homa-V15-long-arXiv.tex:763-813` (Eqs. (45)–(53)), and
`ISAC-FBL-Homa-V15-long-arXiv.tex:815-822`, in `arXiv:2401.15752v1`:

> **Theorem 1 (Achievability Bound):** Given a blocklength $n$, the rate-distortion-error tradeoff
> $(\mathsf{R}, \mathsf{D}, \epsilon)$ is achievable if there exists a $P_X$ and a constant $\mathsf{K} > 0$
> such that Eq. (17) ($\mathsf{R} \le I(X;Y) - \sqrt{\mathsf{V}/n}\, \mathbb{Q}^{-1}(\epsilon - \beta_u) - \mathsf{K}\frac{\log(n)}{n}$) and Eq. (18) hold.

> Averaging over all random codebooks yields for the distortion as $n \to \infty$
> $$\Delta^{(n)} \le \sum_{x \in \mathcal{X}} \sum_{s \in \mathcal{S}} \sum_{z \in \mathcal{Z}} d(s, \hat{s}^*(x, z)) P_X(x) P_S(s) P_{Z \mid XS}(z \mid x, s) \le \mathsf{D}.$$

#### Description of Discrepancy
1. **Simultaneous deterministic extraction (Markov expurgation slack)**: In Section VI-E and VI-F,
   the expectations over the i.i.d.\ random-codebook ensemble $\mathcal{C} \sim
   (P_X^{\otimes n})^{\otimes \mathsf{M}}$ are bounded separately by
   $\mathbb{E}_{\mathcal{C}}[\epsilon^{(n)}(\mathcal{C})] \le \epsilon$ and
   $\mathbb{E}_{\mathcal{C}}[\Delta^{(n)}(\mathcal{C})] \le \mathsf{D}$. Two nonnegative random
   variables satisfying $\mathbb{E}[\mathrm{err}] \le \epsilon$ and $\mathbb{E}[\mathrm{dist}] \le
   \mathsf{D}$ need not admit any single deterministic realization simultaneously satisfying
   $\mathrm{err} \le \epsilon$ and $\mathrm{dist} \le \mathsf{D}$ without Markov expurgation slack
   (e.g.\ bounding the weighted sum $\mathbb{E}[\epsilon^{(n)}/\epsilon + \Delta^{(n)}/\mathsf{D}]
   \le (1 - \eta) + \eta = 1$ for $\eta \in (0, 1)$).
2. **Integer-$\mathsf{M}$ quantization**: Definition 1 (Eqs. (7)–(9)) requires an integer
   message-set size $\mathsf{M} \in \mathbb{N}$ ($\mathsf{M} \ge 1$) satisfying $\mathsf{R} \le
   \frac{1}{n}\log_2 \mathsf{M}$, whereas the random-coding error bound requires $\frac{1}{n}\log_2
   \mathsf{M} \le \mathrm{achievabilityRateBoundBerryEsseen}$. For finite $n$ and real $\mathsf{R}
   \le \mathsf{R}_u$, there need not exist any integer $\mathsf{M} \ge 1$ with $\mathsf{R} \le
   \frac{1}{n}\log_2 \mathsf{M} \le \mathsf{R}_u$ (e.g.\ at $n = 1$ with $\mathsf{R} = 2/5$,
   $\mathsf{R}_u < 1$, or at $n = 2$ with $\mathsf{R} = 3/5$, $\mathsf{R}_u = 3/4$). Accordingly,
   `isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen` and
   `isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen` include an explicit integer
   quantization witness `R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ≤ achievabilityRateBoundBerryEsseen ...`,
   while the quantization-free corollaries
   `isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div` and
   `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div` eliminate `M` at
   the cost of at most a $-1/n$ rounding loss (choosing $\mathsf{M} = 1$ when $n \mathsf{R}_u < 1$
   and $\mathsf{M} = \lfloor 2^{n \mathsf{R}_u} \rfloor$ when $0 \le \mathsf{R}_u$ and $1 \le n
   \mathsf{R}_u$).

#### Lean Counterexamples and Amended Statements
- **Counterexamples (`Papers/arxiv_2401_15752/Achievability.lean` and `Counterexamples.lean`)**:
  - `Papers.arxiv_2401_15752.exists_pmf_expectation_le_not_exists_joint_le` (`Achievability.lean`)
    constructs a 2-element distribution $\mu$ on `Bool` and nonnegative functions $\mathrm{err},
    \mathrm{dist}$ with $\mathbb{E}_\mu[\mathrm{err}] \le \epsilon$ and
    $\mathbb{E}_\mu[\mathrm{dist}] \le \mathsf{D}$ such that no realization $b \in \mathrm{Bool}$
    satisfies both $\mathrm{err}(b) \le \epsilon$ and $\mathrm{dist}(b) \le \mathsf{D}$.
  - `Papers.arxiv_2401_15752.not_exists_nat_rate_eq_two_fifths` ($n = 1$, $[2/5, 1)$) and
    `Papers.arxiv_2401_15752.not_exists_nat_rate_two_three_fifths_three_quarters` ($n = 2$,
    $[3/5, 3/4]$) in `Counterexamples.lean` witness the integer-$\mathsf{M}$ quantization gap.
- **Amended Statements (`Papers/arxiv_2401_15752/Achievability.lean`)**:
  - `Papers.arxiv_2401_15752.exists_isacBlockCode_of_achievabilityRateBoundBerryEsseen` proves the
    simultaneous random-codebook ensemble bounds $\mathbb{E}_{\mathcal{C}}[\epsilon^{(n)}(\mathcal{C})]
    \le \epsilon$ and $\mathbb{E}_{\mathcal{C}}[\Delta^{(n)}(\mathcal{C})] \le \mathsf{D}$ for
    `isacThresholdBlockCode`.
  - `Papers.arxiv_2401_15752.isAchievableISACBlock_of_achievabilityRateBoundBerryEsseen` and
    `isAchievableISACFeedback_of_achievabilityRateBoundBerryEsseen` extract a deterministic code
    achieving `isacFeedbackErrorProb ≤ ε` and `isacFeedbackDistortion ≤ D` under `(1 - η) * ε`,
    `η * D`, and `R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ≤ achievabilityRateBoundBerryEsseen ...`.
  - `Papers.arxiv_2401_15752.isAchievableISACBlock_of_le_achievabilityRateBoundBerryEsseen_sub_one_div`
    and `isAchievableISACFeedback_of_le_achievabilityRateBoundBerryEsseen_sub_one_div` drop the
    integer-$\mathsf{M}$ guard whenever $0 \le \mathsf{R}_u$ and $\mathsf{R} \le \mathsf{R}_u -
    1/n$.

---

### 6. Theorem 2 (`ISAC-FBL-Homa-V15-long-arXiv.tex:541-550`) & Appendix A (`ISAC-FBL-Homa-V15-long-arXiv.tex:847-890`): i.i.d.\ Random-Codebook Non-Feedback Scope vs. Deterministic-Code and Causal-Feedback Refutation

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:541-550` (Theorem 2) and
`ISAC-FBL-Homa-V15-long-arXiv.tex:847-886` (Appendix A, Eqs. (61), (62), (65)), in `arXiv:2401.15752v1`:

> Applying the Berry-Esseen theorem for the chosen $\gamma_n$, we observe that:
> $$\Pr\left[\sum_{i=1}^n \log \frac{P_{Y \mid X}(Y_i \mid X_i)}{P_Y(Y_i)} \ge \log \gamma_n\right] \le \mathbb{Q}\left(\frac{\log \gamma_n - n I(X; Y)}{\sqrt{n \mathsf{V}}}\right) + \frac{0.7975\,\mathsf{T}}{\sqrt{n \mathsf{V}^3}} = 1 - \epsilon - \frac{\delta}{\sqrt{n}}.$$

#### Description of Discrepancy
1. **Restriction to i.i.d.\ random-codebook ensembles of non-feedback `ISACBlockCode`s**:
   The Berry–Esseen step in Appendix A (`ISAC-FBL-Homa-V15-long-arXiv.tex:862-869`, Eq. (65))
   applies the i.i.d.\ Berry–Esseen theorem to $\sum_{i=1}^n i(X_i; Y_i)$ with single-letter
   dispersion $\mathsf{V} = \mathrm{Var}_{P_X \times P_{Y \mid X}}[i(X; Y)]$ from Eq. (15),
   which requires $(X_1, Y_1), \dots, (X_n, Y_n)$ to be i.i.d.\ under $P_{XY}^{\otimes n} =
   (P_X \times P_{Y \mid X})^{\otimes n}$. For a fixed deterministic non-feedback block code $C$,
   the meta-converse $\beta_{1-\epsilon} \le 1/\mathsf{M}$ (`ISAC-FBL-Homa-V15-long-arXiv.tex:881-884`,
   citing Polyanskiy–Poor–Verdú (2010), Theorem 27) holds for the code-induced message-output law
   $P_{M Y^n}(m, y^n) = \frac{1}{\mathsf{M}} P_{Y^n \mid X^n}(y^n \mid c(m))$, whose block input
   distribution `isacBlockCodeInputPMF` need not equal the i.i.d.\ product $P_X^{\otimes n}$ of its
   empirical single-letter input marginal `isacBlockEmpiricalInputPMF`.
   Furthermore, Definition 1 (`IsAchievableISACFeedback`) allows *causal feedback* encoders
   `ISACCausalEncoder` ($X_i = f_i^{(n)}(M, Z^{i-1})$), whereas
   `rate_le_converseRateBoundBerryEsseen` drops causal feedback and proves the converse bound only
   for i.i.d.\ random-codebook ensembles $\mathcal{C} \sim (P_X^{\otimes n})^{\otimes \mathsf{M}}$
   of non-adaptive `ISACBlockCode`s (`(C c).encoder = c`).
2. **Failure for deterministic `ISACBlockCode`s (and causal-feedback `ISACFeedbackCode`s) at $\epsilon > 0$**:
   Even without causal feedback, Theorem 2's converse bound Eq. (20) is false for general
   deterministic `ISACBlockCode`s (and therefore also `IsAchievableISACBlock` and
   `IsAchievableISACFeedback`) whenever $\epsilon > 0$ under expected per-block distortion. On the
   three-input noiseless ISAC channel `threeInputNoiselessISACTransition` ($Y = X$ on `Fin 3`,
   state $S \sim \mathrm{Bernoulli}(1/2)$, $Z = S$ if $X = 0$ and $Z = \mathrm{false}$ if $X \in
   \{1, 2\}$, Hamming distortion, $\mathsf{D} = 1/4$, $\epsilon = 1/3$), the explicit deterministic
   non-feedback block code `messageDroppingBlockCode` drops an $\epsilon = 1/3$ fraction of messages
   to `0^n` (distortion $0$, error $1$) and maps the remaining $3^n - 1$ messages bijectively onto
   all nonzero ternary sequences (distortion $1/2$, error $0$), achieving block rate $\frac{1}{n}
   \log_2 \mathsf{M}_n > \log_2 3 \approx 1.585$ with $\epsilon^{(n)} \le 1/3$ and $\Delta^{(n)}
   \le 1/4$ for all $n \ge 2$. Yet every feasible single-letter $P_X$ satisfying Eq. (18)
   has $I(X; Y) \le 3/2 < \log_2 3$, so for any fixed $\delta > 0$ and sufficiently large $n$ (and
   explicitly at $n = 128, \delta = 1$ for `threeInputNoiselessOptPMF`), Eq. (20) is
   strictly below the achieved block rate — both when evaluated at `messageDroppingBlockCode`'s own
   empirical input distribution `isacBlockEmpiricalInputPMF` and when evaluated at
   `threeInputNoiselessOptPMF` or any feasible $P_X$ satisfying $\epsilon + \beta_l \le 1/2$.

#### Lean Counterexamples and Sound Scope Statements
- **Counterexamples (`Papers/arxiv_2401_15752/MainResults.lean` and `Counterexamples.lean`)**:
  - `Papers.arxiv_2401_15752.exists_blockCode_codeInputPMF_ne_pi_empiricalInputPMF`
    (`MainResults.lean`) proves that for the deterministic binary repetition code of blocklength
    $n = 2$ and $\mathsf{M} = 2$, `isacBlockCodeInputPMF` disagrees with the i.i.d.\ product
    `PMF.pi (fun _ ↦ isacBlockEmpiricalInputPMF ...)`.
  - `Papers.arxiv_2401_15752.not_theorem2_converse_messageDropping_empirical`
    (`Counterexamples.lean`) proves that for every $\delta > 0$ and all sufficiently large $n$,
    `messageDroppingBlockCode` satisfies $\epsilon^{(n)} \le 1/3$, $\Delta^{(n)} \le 1/4$, and its
    empirical single-letter PMF `isacBlockEmpiricalInputPMF` satisfies Eq. (18), $V > 0$, and
    $\epsilon + \beta_l, \epsilon + \beta_{l,27} \in (0, 1)$, yet both `converseRateBound` and
    `converseRateBoundBerryEsseen` are strictly less than $\frac{1}{n}\log_2 \mathsf{M}_n$.
  - `Papers.arxiv_2401_15752.not_theorem2_converse_optPMF`,
    `Papers.arxiv_2401_15752.not_theorem2_converse_forall_nondegenerate_PMF`, and
    `Papers.arxiv_2401_15752.not_theorem2_converse_optPMF_128` (`Counterexamples.lean`) establish
    the same violation against `threeInputNoiselessOptPMF` (including explicitly at $n = 128,
    \delta = 1$) and uniformly over all feasible $P_X$ with $\epsilon + \beta_l \le 1/2$.
- **Sound Ensemble Statements (`Papers/arxiv_2401_15752/MainResults.lean`)**:
  `Papers.arxiv_2401_15752.expectedSymbolwiseDistortion_isacFeedbackEmpiricalInputPMF_le` (and
  `expectedSymbolwiseDistortion_isacBlockEmpiricalInputPMF_le`) proves Eq. (18) for arbitrary
  deterministic `ISACFeedbackCode`s (and `ISACBlockCode`s), `hypothesisTestBeta_code_le_inv_card`
  proves the single-code meta-converse (`ISAC-FBL-Homa-V15-long-arXiv.tex:881-884`) on
  `isacCodeJointPMF`,
  `hypothesisTestBeta_randomCodebook_le_inv_card` proves $\beta_{1-\epsilon}(P_{XY}^{\otimes n},
  P_X^{\otimes n} \times P_Y^{\otimes n}) \le 1/\mathsf{M}$ for i.i.d.\ random-codebook
  ensembles, and `rate_le_converseRateBoundBerryEsseen` proves both Eq. (18) and
  Eq. (20) for i.i.d.\ random-codebook ensembles of non-feedback block codes.

---

### 7. Proposition 1 (Eq. (22), Section IV, lines 556–563): Refutation of the Operational Second-Order Characterization

#### Source Location
`ISAC-FBL-Homa-V15-long-arXiv.tex:556-563` (Proposition 1, Eq. (22)),
in `arXiv:2401.15752v1`:

> **Proposition 1:** Given $\mathsf{D}$, $\epsilon$ and large blocklengths $n$, the largest rate $\mathsf R$
> such that the triple $(\mathsf R,\mathsf{D}, \epsilon)$ is achievable, is given by
> $$\mathsf R_{\max}(\mathsf{D}, \epsilon,n)= \max_{P_X} \left [I(X; Y) - \sqrt{\frac{\mathsf{V}}{n}} \mathbb Q^{-1} \left (\epsilon\right)  + O\left (\frac{\log n}{n}\right)\right ],$$
> where the maximum is over all pmfs $P_X$ satisfying Eq. (18).

#### Description of Discrepancy
The proof of Proposition 1 (`ISAC-FBL-Homa-V15-long-arXiv.tex:564-571`) establishes only the
first-order Taylor expansions of the *formula* remainders Eqs. (23)–(24) and
substitutes them into Eqs. (17) and (20). While those formula-level asymptotic
expansions hold for each fixed $P_X$ (formalized in `MainResults.lean`), the operational claim
about $\mathsf{R}_{\max}(\mathsf{D}, \epsilon, n)$ is omitted as a positive theorem and refuted
for $\epsilon > 0$ under expected per-block distortion: because the distortion constraint
$\Delta^{(n)} \le \mathsf{D}$ is evaluated in expectation across messages while an error fraction
$\epsilon > 0$ is permitted, a deterministic non-feedback block code can sacrifice an $\epsilon$
fraction of messages to transmit a low-distortion symbol (`0^n` on `threeInputNoiselessISACTransition`)
while coding the remaining $(1 - \epsilon)$ fraction of messages at unconstrained channel capacity
$\log_2 3 \approx 1.585 > 3/2 = \max_{P_X : \text{(18)}} I(X; Y)$. Consequently, for every $n \ge
2$ at $(\mathsf{D}, \epsilon) = (1/4, 1/3)$, $\mathsf{R}_{\max}(\mathsf{D}, \epsilon, n) \ge
\log_2 3$ exceeds $\sup_{P_X : \text{(18)}} [I(X; Y) - \sqrt{\mathsf{V}/n}\,
\mathbb{Q}^{-1}(\epsilon)] \le 3/2$ by a constant gap independent of $n$, contradicting the
$O((\log_2 n)/n)$ operational characterization for both causal-feedback and non-adaptive block
codes.

#### Lean Counterexamples and Sound Formula-Level Statements
- **Counterexamples (`Papers/arxiv_2401_15752/Counterexamples.lean`)**:
  - `Papers.arxiv_2401_15752.exists_feasible_inputPMF_threeInputNoiseless` witnesses standing
    non-vacuity (`hammingDistortion ≥ 0`, feasible optimizer `threeInputNoiselessOptPMF` with
    distortion $1/4$, mutual information $3/2$, and dispersion $V > 0$).
  - `Papers.arxiv_2401_15752.isAchievableISACBlock_messageDropping` and
    `isAchievableISACFeedback_messageDropping` prove `(Real.logb 2 3, 1 / 4, 1 / 3)` is
    achievable for all $n \ge 2$ (`logb_two_three_le_maxAchievableISACBlockRate`,
    `logb_two_three_le_maxAchievableISACFeedbackRate`), while
    `sSup_secondOrderISACRate_threeInputNoiseless_le` bounds the single-letter second-order rate
    supremum above by $3/2 < \log_2 3$.
  - `Papers.arxiv_2401_15752.not_proposition1_operational_asymptotics_feedback`,
    `Papers.arxiv_2401_15752.not_proposition1_operational_asymptotics_block`, and
    `Papers.arxiv_2401_15752.not_proposition1_uniform_secondOrder_upper` refute the $O((\log_2
    n)/n)$ operational characterization for both `maxAchievableISACFeedbackRate` and
    `maxAchievableISACBlockRate` and refute any uniform $O((\log_2 n)/n)$ upper-bound remainder.
- **Sound Formula-Level Statements (`Papers/arxiv_2401_15752/MainResults.lean`)**:
  `Papers.arxiv_2401_15752.isBigO_gaussianQInv_sub_betaUpper`,
  `Papers.arxiv_2401_15752.isBigO_gaussianQInv_add_betaLower`,
  `Papers.arxiv_2401_15752.isBigO_achievabilityRateBound_sub_secondOrderISACRate`, and
  `Papers.arxiv_2401_15752.isBigO_converseRateBound_sub_secondOrderISACRate` formalize the sound
  Taylor and Big-$O$ expansions of `achievabilityRateBound` and `converseRateBound` around
  `secondOrderISACRate` for fixed $P_X$.

## Source & Attribution

- **Title**: *Integrated Sensing and Communication in the Finite Blocklength Regime*
- **Author(s)**: Homa Nikbakht, Michèle Wigger, Shlomo Shamai, H. Vincent Poor
- **Copyright**: Copyright © 2024 Homa Nikbakht, Michèle Wigger, Shlomo Shamai, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15752 (`arXiv:2401.15752v1`); DOI: https://doi.org/10.1109/ISIT57864.2024.10619685; 2024 IEEE International Symposium on Information Theory (ISIT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
