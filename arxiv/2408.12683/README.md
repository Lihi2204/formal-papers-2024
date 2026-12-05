# Quantum Sample Complexity of Measurement Classes (`arXiv:2408.12683v1`)

## Formalization Notes

The notes below record four mathematical issues identified in the compiled source of Mohsen Heidari and Wojciech Szpankowski, *"New Bounds on Quantum Sample Complexity of Measurement Classes"*, `arXiv:2408.12683v1` (`main.tex`). Each issue is accompanied by a compiling single-qubit counterexample in `Papers/arxiv_2408_12683/Examples.lean` and the amended statement proved in the formalization.

---

### 1. Invertibility of the shadow channel $\Gamma$ requires tomographic completeness (`main.tex`, Section III.A, line 290)

- **Source statement**: After defining $\Gamma[O] := \mathbb{E}_U[\sum_j \langle j | U^\dagger O U | j \rangle\, U |j\rangle\langle j| U^\dagger]$ in Eq. (3) (`main.tex:285–287`), the text remarks at `main.tex:290`: *"Observe that $\Gamma$ is a linear mapping on $\mathcal{B}(\mathcal{H})$ and hence has an inverse denoted by $\Gamma^{-1}$."*
- **Issue**: Linearity of an endomorphism on $\mathcal{B}(\mathcal{H})$ does not imply invertibility; $\Gamma$ is invertible precisely when the unitary ensemble $\mathcal{U}$ is tomographically complete (which the paper itself assumes five lines later in Fact 2, `main.tex:304–306`).
- **Counterexample**: For a single qubit ($d = 2$) and the singleton unitary ensemble $S = \{I\}$, $\Gamma[\sigma_X] = 0$ while $\sigma_X \neq 0$, so $\Gamma$ is not injective and has no inverse on $\mathcal{B}(\mathbb{C}^2)$. Formalized in `Papers.arxiv_2408_12683.counterexample_shadowChannel_not_injective`.
- **Formalized statement**: We explicitly carry `IsTomographicallyComplete S` (injectivity of `shadowChannel S`, equivalently bijectivity on finite-dimensional $\mathcal{B}(\mathbb{C}^d)$) as a hypothesis for `shadowChannelInv`, `classicalShadow`, and all subsequent shadow results, and verify it for every unitary 2-design / 3-design (`isTomographicallyComplete_of_isUnitaryDesign_two`, `isTomographicallyComplete_of_isUnitaryDesign_three`).

---

### 2. Swapped conjugation order in Definition 2 (`main.tex`, Section III.B, Definition 2, lines 345–352)

- **Source statement**: Definition 2 (`main.tex:345–352`) defines the shadow norm as
  $$\|O\|_{\mathrm{shadow}} := \max_{\sigma \in \mathcal{D}[\mathcal{H}]} \Big(\mathbb{E}_U \sum_{j \in [\dim\mathcal{H}]} \langle j | U^\dagger \sigma U | j \rangle\, \langle j | U \Gamma^{-1}[O] U^\dagger | j \rangle^2\Big)^{1/2},$$
  omitting the outer $\mathbb{E}_U$ and conjugating $\Gamma^{-1}[O]$ by $U(\cdot)U^\dagger$ rather than $U^\dagger(\cdot)U$.
- **Issue**: With the rotated state $U^\dagger \rho U$ (`main.tex:276`) and classical shadow $\hat{\rho} = \Gamma^{-1}[U|j\rangle\langle j|U^\dagger]$ (`main.tex:300`), self-adjointness of $\Gamma^{-1}$ gives
  $$\operatorname{tr}(O\hat{\rho}) = \operatorname{tr}(\Gamma^{-1}[O]\, U|j\rangle\langle j|U^\dagger) = \langle j | U^\dagger \Gamma^{-1}[O] U | j \rangle.$$
  Replacing $U^\dagger \Gamma^{-1}[O] U$ by $U \Gamma^{-1}[O] U^\dagger$ reverses the rotation relative to $U^\dagger \sigma U$ and breaks the variance upper bound $\operatorname{Var}(\operatorname{tr}(O\hat{\rho})) \le \|O - \frac{\operatorname{tr}(O)}{d} I\|_{\mathrm{shadow}}^2$ of [Huang et al. 2020, Lemma 1] used at `main.tex:500–501`.
- **Counterexample**: On a single qubit with the 24-element Clifford 3-design $\mathrm{Cl}_1$ (`Matrix.singleQubitClifford`), $U = H S \in \mathrm{Cl}_1$ (where $H$ is Hadamard and $S = \operatorname{diag}(1, i)$ is the phase gate), and $O = \sigma_X$, `literalDef2ShadowNormSq` vanishes identically for every density matrix $\sigma$ (since $(H S) (3 \sigma_X) (H S)^\dagger$ has zero diagonal), whereas at $\rho = |0\rangle\langle 0|$ the true shadow variance $\operatorname{Var}(\operatorname{tr}(\sigma_X \hat{\rho}))$ is strictly positive (witnessed by $U = H$, $j = 0$, where $\langle 0 | H^\dagger (3\sigma_X) H | 0 \rangle = 3$; similarly $(H S)^\dagger (3 \sigma_X) (H S) = 3\sigma_Z$ has nonzero diagonal entries $\pm 3$). Formalized in `Papers.arxiv_2408_12683.counterexample_def2_swapped_conjugation`.
- **Formalized statement**: `shadowNormSq` (`Papers.arxiv_2408_12683.ClassicalShadow`) includes the expectation over $U \in S$ and uses the consistent conjugation $\langle j | U^\dagger \Gamma^{-1}[O] U | j \rangle^2$, matching `Matrix.empiricalShadowThirdMoment` and validating both the variance bound (`variance_re_trace_classicalShadow_le_shadowNormSq`) and the unitary 3-design Hilbert–Schmidt bound (`shadowNormSq_le_three_trace_sq_of_isUnitaryDesign_three`).

---

### 3. Missing small-deviation / range condition in Proposition 1 and Corollary 2 (`main.tex`, Section III.B lines 359–362 and Section IV.A lines 471–502)

- **Source statement**: Proposition 1 (`main.tex:359–362`) claims that for $n$ classical shadows $\hat{\rho}_i$ of $\rho$, $m$ observables $O_1, \dots, O_m$, and arbitrary $\varepsilon > 0$, $\delta \in (0, 1)$, the empirical average $\hat{o}_j = \frac{1}{n}\sum_{i=1}^n \operatorname{tr}(O_j \hat{\rho}_i)$ achieves additive error $\varepsilon$ with probability at least $1 - \delta$ whenever
  $$n \ge O\!\left(\frac{1}{\varepsilon^2}\log\!\left(\frac{m}{\delta}\right)\max_i \left\|O_i - \frac{\operatorname{tr}(O_i)}{\dim\mathcal{H}} I\right\|_{\mathrm{shadow}}^2\right).$$
  In Section IV.A (`main.tex:471–502`), the proof derives Corollary 2 from Lemma 1 (Method of Bounded Variances) with the caveat *"for small enough $\epsilon > 0$"* (corresponding to Lemma 1's explicit threshold $\varepsilon \le 2 V_n / \max_i c_i$ at `main.tex:468`), and then applies Corollary 2 unconditionally at `main.tex:489–502` without retaining the threshold or the linear Bernstein range term $(c / \varepsilon) \log(2m / \delta)$.
- **Issue**: Without either the small-deviation threshold $\varepsilon \le 2 V / c$ or the Bernstein linear term $(2 c / (3 \varepsilon)) \log(2m / \delta)$ (where $c$ bounds the centered single-shadow deviation $|\operatorname{tr}(O_j \hat{\rho}) - \operatorname{tr}(O_j \rho)|$), the purely sub-Gaussian bound $O((V / \varepsilon^2)\log(m / \delta))$ is false in general across tomographically complete ensembles: a heavy-tailed single-shadow estimator can have variance $V = m + 2$ while taking values $\pm(m + 2)$ with probability $1 / (m + 2)$.
- **Counterexample**: For every integer $m \ge 1$, the single-qubit tomographically complete ensemble `skewedQubitEnsemble m` of size $m + 2$ consisting of $H$, $S H$, and $m$ distinct diagonal phase gates has $\| \sigma_X \|_{\mathrm{shadow}}^2 = m + 2$ and satisfies $\mathbb{P}(|\operatorname{tr}(\sigma_X \hat{\rho}_1) - \operatorname{tr}(\sigma_X |0\rangle\langle 0|)| > m + 1) = (m + 2)^{-1}$.
  - For every universal constant $C \in \mathbb{R}$, choosing $m$ sufficiently large yields $1 \ge C \cdot \varepsilon^{-2} \log(1/\delta) \|\sigma_X\|_{\mathrm{shadow}}^2$ while the $n = 1$ tail probability strictly exceeds $\delta$ (`Papers.arxiv_2408_12683.counterexample_prop1_no_universal_subgaussian_constant`).
  - For $m = 20$, the shadow norm bound is $\|\sigma_X\|_{\mathrm{shadow}}^2 = 22$, and the $n = 1$ tail probability at $\varepsilon = 21$ is $1 / 22 \approx 0.04545$, which strictly exceeds $2 \exp(-21^2 / (4 \cdot 22)) = 2 e^{-441/88} < 2 e^{-5} < 1 / 22$, showing that Corollary 2 genuinely requires the small-deviation condition (`Papers.arxiv_2408_12683.counterexample_cor2_requires_small_epsilon`).
- **Amended statements**: In `Papers.arxiv_2408_12683.ShadowConcentration`, we prove both forms:
  - The unconditional Bernstein bound with the range term `shadowCenteredRange`: `shadowEmpiricalMean_abs_sub_gt_le_bernstein` and `shadow_empirical_estimator_bernstein` / `shadow_empirical_estimator_bernstein_forall_le`.
  - The exact $4 V$ sub-Gaussian bound under Lemma 1's small-deviation hypothesis $\varepsilon \le 2 V / c$: `shadowEmpiricalMean_abs_sub_gt_le_four_mul_var` and `shadow_empirical_estimator_small_deviation` / `shadow_empirical_estimator_small_deviation_forall_le`.

---

### 4. Missing label-variance term (and range term) in Theorem 1 (`main.tex`, Section III.C lines 408–416 and Section IV.B lines 545–586)

- **Source statement**: Theorem 1 (`main.tex:408–416`) claims that for a bounded loss function $\ell$ and a measurement class $\mathcal{C}$ with finite extreme points $\mathcal{C}^*$, QSRM achieves
  $$n_{\mathcal{C}}(\varepsilon, \delta) = O\!\left(\frac{V_{\mathcal{C}^*}}{\varepsilon^2}\log\frac{|\mathcal{C}^*|}{\delta}\right), \quad V_{\mathcal{C}^*} := \max_{\mathcal{M} \in \mathcal{C}^*} \max_y \left\|\mathcal{M}_\ell(y) - \frac{\operatorname{tr}(\mathcal{M}_\ell(y))}{\dim\mathcal{H}} I\right\|_{\mathrm{shadow}}^2.$$
  In Section IV.B (`main.tex:547–552`), the proof applies Proposition 1 to the fixed-label observables $\mathcal{M}_\ell(y)$.
- **Issue**: Each training sample $(\rho_i, Y_i)$ is drawn randomly from $D$ with a random label $Y_i$ and random state $\rho_i$. By the law of total variance, the unconditional variance of the single-sample shadow loss $\hat{L}_i(\mathcal{M}) = \operatorname{tr}(\mathcal{M}_\ell(Y_i) \hat{\rho}_i)$ decomposes as
  $$\operatorname{Var}(\hat{L}_i(\mathcal{M})) = \mathbb{E}[\operatorname{Var}(\hat{L}_i(\mathcal{M}) \mid \rho_i, Y_i)] + \operatorname{Var}(\mathbb{E}[\hat{L}_i(\mathcal{M}) \mid \rho_i, Y_i]) \le V_{\mathcal{C}^*} + B^2,$$
  where $0 \le \ell(y, \hat{y}) \le B$ bounds the conditional sample loss $L(\mathcal{M}; \rho_i, Y_i) \in [0, B]$ (more sharply, $\operatorname{Var}(L(\mathcal{M}; \rho_i, Y_i)) \le B^2 / 4$ by Popoviciu's inequality). The term $V_{\mathcal{C}^*}$ bounds only the conditional shadow variance given $(\rho_i, Y_i)$ and ignores the classical variance from the random pair $(\rho_i, Y_i)$ (as well as the Bernstein range term from Note 3). In particular, when every $\mathcal{M}_\ell(y)$ is a scalar multiple of the identity, $V_{\mathcal{C}^*} = 0$, so the literal formula predicts $n_{\mathcal{C}}(\varepsilon, \delta) \le 0$ for every constant $C$.
- **Counterexample**: Consider the two-element single-qubit concept class `constConceptClass = {constZeroObservable, constOneObservable}` consisting of the two constant predictors $\mathcal{M}_0 = (I, 0)$ and $\mathcal{M}_1 = (0, I)$ under $0$–$1$ loss (`zeroOneLoss`, $B = 1$) and the 24-element single-qubit Clifford ensemble (`Matrix.singleQubitClifford`).
  - Every conditional loss operator $\mathcal{M}_\ell(y)$ is either $0$ or $I$, so its traceless part is $0$ and $V_{\mathcal{C}^*} = 0$ (`extremeClassShadowNormSq_constConceptClass_eq_zero`).
  - Under the balanced distribution `biasedLabelMeasure (1 / 2)` fixed at $|0\rangle\langle 0|$, the single-shadow loss variance is $1/4 > 0 = V_{\mathcal{C}^*}$ (`variance_singleShadowLoss_constZero_balanced`).
  - Under Definition 1 (`main.tex:182–184`, `AgnoQPACLearnsAt`), threshold $N = 0$ would require succeeding with probability $\ge 3/4$ on every valid distribution already at $n = 1 > 0$; however, no $1$-sample learner can distinguish `biasedLabelMeasure (5 / 8)` from `biasedLabelMeasure (3 / 8)` at $\varepsilon = 1/8$, $\delta = 1/4$ with probability $\ge 3/4$ on both, so $1 \le n_{\mathcal{C}}(1/8, 1/4)$, giving a counterexample to $n_{\mathcal{C}}(\varepsilon, \delta) \le C \cdot (V_{\mathcal{C}^*} / \varepsilon^2)\log(|\mathcal{C}^*|/\delta)$ for every $C \in \mathbb{R}$ (`counterexample_theorem1_zero_shadowNorm_pos_sampleComplexity`).
- **Amended statements**: In `Papers.arxiv_2408_12683.ShadowRiskMinimization`, we prove the law-of-total-variance bound `qsrmTotalVarianceBound = extremeClassShadowNormSq + B ^ 2 / 4` (`variance_singleShadowLoss_le_qsrmTotalVarianceBound`) and range bound `qsrmRangeBound = extremeClassCenteredRange + B` (`ae_abs_singleShadowLoss_sub_genLoss_le_qsrmRangeBound`), and establish both:
  - The unconditional Bernstein QPAC sample complexity bound `quantumSampleComplexity_le_qsrm_bernstein` (and `agnoQPACLearnsAt_qsrmLearner_bernstein`), scaling as $O(((V_{\mathcal{C}^*} + B^2 / 4) / \varepsilon^2 + (R_{\mathcal{C}^*} + B) / \varepsilon)\log(|\mathcal{C}^*|/\delta))$.
  - The small-deviation $4 V$-type bound `quantumSampleComplexity_le_qsrm_small_deviation` (and `agnoQPACLearnsAt_qsrmLearner_small_deviation`) with $V_{\mathcal{C}^*} + B^2 / 4$ in place of $V_{\mathcal{C}^*}$.
  - The corresponding unitary 3-design Hilbert–Schmidt upper bounds (`quantumSampleComplexity_le_hs_bernstein_of_isUnitaryDesign_three`, `quantumSampleComplexity_le_hs_small_deviation_of_isUnitaryDesign_three`, `quantumSampleComplexity_le_hs_bernstein_singleQubitClifford`) and the matching $\Omega(\log |\mathcal{C}^*|)$ lower bound via Fano's inequality (`walsh_quantumSampleComplexity_ge_log_extreme`).

## Source & Attribution

- **Title**: *New Bounds on Quantum Sample Complexity of Measurement Classes*
- **Author(s)**: Mohsen Heidari, Wojciech Szpankowski
- **Copyright**: Copyright © 2024 Mohsen Heidari, Wojciech Szpankowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12683 (`arXiv:2408.12683v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, constructions, algorithms, and theorems of `arXiv:2408.12683v1` (Mohsen Heidari and Wojciech Szpankowski, *New Bounds on Quantum Sample Complexity of Measurement Classes*) inside `namespace Papers.arxiv_2408_12683`, exported by `Papers/arxiv_2408_12683.lean`.

- **Axioms**: Every theorem in `Papers/arxiv_2408_12683/` and its supporting `PaperLib/InformationTheory/UnitaryDesign/` leaves is proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero open-conjecture hypotheses.
- **Carriers**: Quantum measurements (POVMs) are modeled using `QuantumInformation.QuantumObservable` over `CStarMatrix`, density matrices via `Matrix.IsDensityMatrix` and `CStarMatrix.IsDensityMatrix`, multi-copy product states via `Matrix.piKronecker`, and minimax lower bounds via `ProbabilityTheory.fano_minimaxRisk_lower_bound`.
- **Formalization notes**: Four mathematical issues identified in `arXiv:2408.12683v1` (tomographic completeness for $\Gamma^{-1}$, conjugation order in Definition 2, missing small-deviation/range term in Proposition 1 & Corollary 2, and missing label-variance term in Theorem 1) are documented with compiling single-qubit counterexamples and amended statements in `## Formalization Notes` and `Papers/arxiv_2408_12683/Examples.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2408_12683/`)

- [`Papers/arxiv_2408_12683.lean`](Papers/arxiv_2408_12683/) — Public umbrella re-exporting all modules below.
- [`BoundedVariances.lean`](Papers/arxiv_2408_12683/BoundedVariances.lean) — Lemma 1 (Method of Bounded Variances, Dubhashi–Panconesi Theorem 8.2) via Doob martingale differences, together with Bernstein, small-deviation $4 V$, Hoeffding, and union-bound empirical-mean concentration theorems.
- [`Defs.lean`](Papers/arxiv_2408_12683/Defs.lean) — Born probabilities (`bornProb`), quantum sample distributions (`IsQuantumSampleDistribution`), bounded loss functions (`IsBoundedLoss`, `IsUnitBoundedLoss`), conditional loss operators (`condLossOp`), sample loss (`sampleLoss`), generalization loss (`genLoss`), optimal loss (`optLoss`), and loss observables (`lossObservable`).
- [`LearningModel.lean`](Papers/arxiv_2408_12683/LearningModel.lean) — Definition 1 (`QuantumLearner`, `SingleCopyQuantumLearner`, `AgnoQPACLearnsAt`, `AgnoQPACLearnsWith`, `IsAgnoQPACLearnable`, `quantumSampleComplexity`), Definition 3 (`convexClosure`, `extremeConceptClass`), and Lemma 2 (`optLoss_convexClosure_eq`, `optLoss_extremeConceptClass_eq`, `exists_mem_extremeConceptClass_genLoss_eq_optLoss`).
- [`CompatibilityBound.lean`](Papers/arxiv_2408_12683/CompatibilityBound.lean) — Joint measurement compatibility (`IsJointlyCompatibleFamily`), projective commuting families, compatibility partitions (`CompatibilityPartition`), and Fact 1 (`agnoQPACLearnsAt_compatibilityQERMLearner`, `quantumSampleComplexity_le_compatibilityPartitionBound`, `quantumSampleComplexity_le_sInf_compatibilityPartition`).
- [`ClassicalShadow.lean`](Papers/arxiv_2408_12683/ClassicalShadow.lean) — Shadow channel (`shadowChannel`), tomographic completeness (`IsTomographicallyComplete`), inverse shadow channel (`shadowChannelInv`), classical shadow estimator (`classicalShadow`), Fact 2 (`integral_classicalShadow_eq`), shadow empirical loss (`shadowEmpiricalLoss`), Remark 1 (`shadowEmpiricalLoss_unbiased`), Definition 2 (`shadowNormSq`, `shadowNorm`), and the unitary 3-design Hilbert–Schmidt shadow-norm bound (`shadowNormSq_le_three_trace_sq_of_isUnitaryDesign_three`).
- [`ShadowConcentration.lean`](Papers/arxiv_2408_12683/ShadowConcentration.lean) — Variance bound by squared shadow norm (`variance_re_trace_classicalShadow_le_shadowNormSq`), Corollary 2 (`shadowEmpiricalMean_abs_sub_gt_le_four_mul_var`, `shadowEmpiricalMean_abs_sub_gt_le_bernstein`), and Proposition 1 (`shadow_empirical_estimator_bernstein`, `shadow_empirical_estimator_small_deviation`).
- [`ShadowRiskMinimization.lean`](Papers/arxiv_2408_12683/ShadowRiskMinimization.lean) — Algorithm 1 (`qsrmSingleLearner`, `qsrmLearner`), Theorem 1 (`agnoQPACLearnsAt_qsrmLearner_bernstein`, `agnoQPACLearnsAt_qsrmLearner_small_deviation`, `quantumSampleComplexity_le_qsrm_bernstein`, `quantumSampleComplexity_le_qsrm_small_deviation`, `isAgnoQPACLearnable_qubit_of_finite_extremeConceptClass`), and Corollary 1 (3-design Hilbert–Schmidt upper bounds `quantumSampleComplexity_le_hs_bernstein_of_isUnitaryDesign_three`, classical-to-quantum PAC embedding `classicalToQuantumSampleComplexity_le`, Fano minimax lower bound `fano_qpac_sample_complexity_lower_bound`, and tight $\Omega(\log |\mathcal{C}^*|)$ Walsh–Hadamard lower bound `walsh_quantumSampleComplexity_ge_log_extreme`).
- [`Examples.lean`](Papers/arxiv_2408_12683/Examples.lean) — Joint non-vacuity witness (`qubitSegmentClass_joint_witness`: an infinite non-commuting single-qubit measurement class with two extreme points instantiating Theorem 1 and Corollary 1 on the 24-element single-qubit Clifford 3-design) and the four single-qubit counterexamples for `## Formalization Notes`.

### Reusable Prerequisites (`PaperLib/InformationTheory/UnitaryDesign/`)

- `PaperLib/InformationTheory/UnitaryDesign/ThreeDesignTwirl.lean` — Unitary $t$-design 2-copy and 3-copy Schur–Weyl twirl identities on $\mathbb{C}^d$ (`Matrix.isUnitaryDesign_two_twirl`, `Matrix.isUnitaryDesign_three_twirl`).
- `PaperLib/InformationTheory/UnitaryDesign/ClassicalShadow.lean` — Empirical shadow channel (`Matrix.empiricalShadowChannel`), 2-design depolarizing inverse (`Matrix.twoDesignShadowInverse`), and 3-design shadow third-moment bound (`Matrix.empiricalShadowThirdMoment_le_three_trace_sq`).
- `PaperLib/InformationTheory/UnitaryDesign/SingleQubitClifford.lean` — Explicit 24-element single-qubit Clifford group (`Matrix.singleQubitClifford`) verified as a unitary 3-design (`Matrix.isUnitaryDesign_three_singleQubitClifford`).
