# Lean 4 Formalization of `arXiv:2405.11883v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions*
(`arXiv:2405.11883v2`) in Lean 4 under `namespace Papers.arxiv_2405_11883`.

## Source & Attribution

- **Title**: *Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions*
- **Author(s)**: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao
- **Copyright**: Copyright © 2024 Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11883 (`arXiv:2405.11883v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all formalizable mathematical definitions, constructions,
  factorizations, algorithms, propositions, remarks, mathematical figures (`pic-1`–`pic-6`),
  Bayesian Cramér–Rao bounds, error-probability derivations, computational complexity scaling
  claims, and performance metrics in Sections 2–6 and Appendices A–B of
  `main.tex` (`arXiv:2405.11883v2`), across 13 submodules under
  `namespace Papers.arxiv_2405_11883` with zero `sorry`s.
- **Source discrepancies & empirical simulations**: Four local statement discrepancies identified
  during formalization (Appendix B threshold at `main.tex:687`, the false-alarm pairwise independence and
  expectation claim at `main.tex:486`, the missed-detection Binomial parameter at `main.tex:491`, and
  the Table 1 FSF `L_tot` digit transposition at `main.tex:538`) are formally refuted by
  counterexample theorems under standard Lean axioms and replaced with sharp repaired results; see
  [Formalization Notes](#formalization-notes). Monte Carlo numerical plots (`pic-7`–`pic-14` in Section 6) report
  experimental simulation curves and are outside formal theorem scope (the corresponding analytical
  metrics, Table 1 settings, and Schemes 1–2 evaluations are formalized).

## Module Map

| Module | Paper Coverage | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2405_11883.lean`](Papers/arxiv_2405_11883/) | Umbrella export | Re-exports all 13 leaf modules below |
| [`Papers/arxiv_2405_11883/SystemModel.lean`](Papers/arxiv_2405_11883/SystemModel.lean) | Sec. 2 (`equ-1`–`equ-6`, Table 1) | `OfdmSystemParams`, `dftMatrix`, `partialDftMatrix`, `tdReceivedSignal`, `fdDemodSignal`, `fdChannel`, `cfoTimeDiag`, `iciKernel`, `partialDftMatrix_cfo_to_factorization` |
| [`Papers/arxiv_2405_11883/EncodingScheme.lean`](Papers/arxiv_2405_11883/EncodingScheme.lean) | Sec. 3.1–3.2 (`equ-7`–`equ-9`, Figs. 1, 2) | `TreeCodeParams`, `table1TreeParams`, `treeEncode`, `IsValidTreePath`, `sparcEncodedSignal`, `equivalentSensingMatrix`, `equivChannelMatrix`, `equ8_receivedSignal_eq`, `equ9_fdUserChannel_eq` |
| [`Papers/arxiv_2405_11883/ChiSquaredBounds.lean`](Papers/arxiv_2405_11883/ChiSquaredBounds.lean) | Sec. 3.3 Proposition 1, Remark 1, Sec. 5.2 Eq. (53), App. A | `hasLaw_frobenius_norm_sq_properComplexGaussian`, `prop1_valid_path_false_rejection_lt`, `strictMonoOn_chiSquaredQuantile_ratio_Ioo`, `remark1_sigmaSq_lt_max`, `equ53_invalid_path_false_alarm_lt`, `prop1_nonvacuity`, `equ53_nonvacuity` |
| [`Papers/arxiv_2405_11883/NeymanPearsonDetection.lean`](Papers/arxiv_2405_11883/NeymanPearsonDetection.lean) | Sec. 3.3 Eq. (38), App. B | `npCriticalThreshold`, `likelihoodRatio_eq_formula`, `equ_app_2_3_literal_counterexample`, `equ_app_2_3_repaired`, `falseAlarmProb_npCriticalThreshold_Ioi`, `isMostPowerfulTest_npLikelihoodRatioTest`, `npDetection_nonvacuity` |
| [`Papers/arxiv_2405_11883/MpSblAlgorithm.lean`](Papers/arxiv_2405_11883/MpSblAlgorithm.lean) | Sec. 3.2 (`equ-10`–`equ-29`, Alg. 1, Fig. 3) | `factorGraphProduct_eq_jointPosteriorUnnorm`, `hasLaw_mpForward_residual`, `cnPdf_mul_prod_eq_vnBelief`, `mpUpdateGamma`, `mpUpdateEpsilon`, `cnPdf_div_cnPdf_eq_cavity`, `mpUpdateLambda`, `mpSblStep`, `mpSblRun`, `mpSbl_joint_nonvacuity` |
| [`Papers/arxiv_2405_11883/GbCr2Algorithm.lean`](Papers/arxiv_2405_11883/GbCr2Algorithm.lean) | Sec. 3.3 (`equ-30`–`equ-33`, Eq. (37), Eq. (39), Remark 2, Alg. 2) | `reconstructFdChannelOneBased`, `CollisionGraph`, `cfoGridPhase`, `gbcFindMinWeightPath`, `gbcValidPath`, `gbcNonCollidedSlots`, `gbcSicUpdate`, `gbCr2FsfRun`, `gbCr2FsfRunPrune`, `remark2_cfoSearch_card_linear`, `remark2_fsfGbCr2_isLittleO_quadratic_Q`, `remark2_relativeThreshold_vs_absolute` |
| [`Papers/arxiv_2405_11883/GbCr2Witnesses.lean`](Papers/arxiv_2405_11883/GbCr2Witnesses.lean) | Sec. 3.3 `pic-3` (`node_graph.pdf`), `pic-5` (`SIC_3.pdf`) | `pic3Graph`, `pic3_witness`, `sic3Chan`, `sic3Graph`, `sic3_p5_invalid`, `sic3_gbCr2FsfRun_eq`, `sic3_gbCr2FsfRunPrune_eq` |
| [`Papers/arxiv_2405_11883/OracleBcrb.lean`](Papers/arxiv_2405_11883/OracleBcrb.lean) | Sec. 5.1 (`equ-50`–`equ-51`), Eq. (38) | `oracleSensingMatrix`, `bayesianFim`, `oracleMmseMatrix`, `woodbury_oracleMmseMatrix_eq`, `equ38_diagonal_bayesianFim_eq`, `oracleBcrb_pythagorean`, `oracleBcrb_le_mse`, `oracleBcrb_eq_iff`, `oracleBcrb_nonvacuity` |
| [`Papers/arxiv_2405_11883/ComplexityAndMetrics.lean`](Papers/arxiv_2405_11883/ComplexityAndMetrics.lean) | Sec. 5.3 (`O(NLSM)` etc.), Sec. 6 (`equ-56`, Table 1) | `alg1TotalMults`, `flatLmmseMults`, `fsfGbCr2Mults`, `flatGbCr2Mults`, `nmseDb`, `missedDetectionRate`, `falseAlarmRate`, `bler`, `systemSnrDb`, `ebNo`, `table1_fsf_totalChannelUses`, `table1_fsf_typo_ne`, `scheme1TreeParams`, `scheme2TreeParams` |
| [`Papers/arxiv_2405_11883/FlatFadingExtension.lean`](Papers/arxiv_2405_11883/FlatFadingExtension.lean) | Sec. 4 (`equ-41`–`equ-49`, `pic-6`, Remark 3, Alg. 2 flat) | `flatReceivedSignal`, `lmmseChannelEstimator`, `equ42_esop_lmmse_eq`, `remark3_fsf_vs_flat_subcarriers`, `FlatCollisionGraph`, `gbCr2FlatRun`, `flatSicRecovery_of_partiallyCollided`, `equ46_codingLmmse_eq_woodbury`, `bpskRotationMetric`, `constellationOffsetRefine`, `table1_flat_fading_joint_witness` |
| [`Papers/arxiv_2405_11883/TreeDecodingAnalysis.lean`](Papers/arxiv_2405_11883/TreeDecodingAnalysis.lean) | Sec. 5.2 (Eq. (52)), Sec. 5.3 (`l. 503`), Table 1 | `expectedTreeErrPaths`, `treeComplexityOf`, `treeDecodeMeasure`, `treeDecodeMeasure_expected_errPaths`, `l503_expected_treeComplexity_eq`, `expectedTreeErrPaths_scheme1`, `expectedTreeErrPaths_scheme2` |
| [`Papers/arxiv_2405_11883/FalseAlarmAnalysis.lean`](Papers/arxiv_2405_11883/FalseAlarmAnalysis.lean) | Sec. 5.2 (`l. 486`, Eqs. (53), (55)), `l. 486` discrepancy | `expectedFaAfterGbCr2`, `iidStagePair_not_indep`, `erratum_l486_tp2_strict_lt`, `erratum_l486_gaussian_tp4_disproof`, `erratum_l486_gaussian_large_tp_expectation_disproof`, `equ53_fa_disjointPairs_repair`, `equ55_fa_disjointPairs_repair`, `equ53_fa_singlePair_repair`, `expected_fa_le_of_independent_pairwise_equ53` |
| [`Papers/arxiv_2405_11883/ErrorProbabilityAnalysis.lean`](Papers/arxiv_2405_11883/ErrorProbabilityAnalysis.lean) | Sec. 5.2 (Eq. (54), `l. 493`), `l. 491` MD discrepancy | `erratum_l491_gaussian_disproof`, `erratum_l491_independent_pair_disproof`, `validPath_falseRejection_union_lt_of_prop1`, `equ54_expected_missedDetection_union_repair`, `equ54_missedDetectionProb_union_repair`, `equ54_missedDetectionProb_eq_binomial_tail`, `sec5_2_joint_nonvacuity` |

## Formalization Notes

- **Verified discrepancies & repairs**: Detailed below (Appendix B threshold at
  `main.tex:687`, Sec. 5.2 false-alarm independence and expectation at `main.tex:486`, Sec. 5.2
  missed-detection Binomial parameter at `main.tex:491`, and Table 1 FSF `L_tot = 6874` vs `6784`
  at `main.tex:538`).
- **Source notation & indexing notes**:
  - `equ-4` (`main.tex:128`) omits the `1 / √N_c` factor of `F_{[s, 1:L]}`, which cancels with
    `√N_c` from the circular convolution identity (`fdChannel_eq_sqrt_mul_partialDftLMatrix`).
  - `equ-2` (`main.tex:122–123`) equates the general ICI channel operator with a diagonal product in
    the scalar-ICI regime (`fdDemodSignal_eq_diag_of_scalar`).
  - `main.tex:173` prints `G_{s, t-1} ∈ {0,1}^{p_t × b_t}`, whereas Eq. (7) (`equ-7`) requires
    `b_s` columns (`TreeParityMatrices`).
  - `main.tex:201` writes both `ω_{s,m}` and `w_{s,m}` for the auxiliary linear-constraint
    variables in `equ-11` and `pic-2`.
  - `main.tex:240` (`equ-18`) prints `|μ_{n,m}²|^x` in place of `|μ_{n,m}^x|²` (consistent with
    `equ-17` at `main.tex:235`).
  - `main.tex:303` (`equ-30`) indexes channel taps 1-based via `⌈I / N⌉`, matching
    `reconstructFdChannelOneBased_eq_toDelayDiag_mul`, whereas `equ-4` and `equ-8` use 0-based taps.
  - `main.tex:367` (`equ-39`) writes a transpose on `X̂_i`, whereas Algorithm 2 line 13 (`main.tex:400`)
    subtracts `q^i(ε̂_k) Ĥ_k` directly as an `S × M` matrix (`gbcSicUpdate`).
  - `main.tex:421, 425` write `I_S` in `equ-42` (reducing to `I_N` for `A = I_N`) and `z ∈ ℂ^{N × 1}`
    representing a `1 × M` row error vector on each row `x̂_n^t`.
  - `main.tex:444` swaps `mod` and `⌈·⌉` in the prose indexing of the coding-symbol compensation
    phase `P_k` (`main.tex:439`), formalized faithfully via `l / S` and `l % S` in
    `compensateCodingSymbols`.

The subsections below record verified statement discrepancies in the compiled source preprint
(`main.tex`, `arXiv:2405.11883v2`: Tianya Li et al.,
*Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions*), together with
Lean 4 counterexample/disproof theorems under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and sharp repaired statements in `namespace Papers.arxiv_2405_11883`.

---

### 1. Appendix B Neyman–Pearson Log-Likelihood Threshold (Appendix B, `main.tex:687`)

- **Compiled claim (`main.tex:685-687`, `arXiv:2405.11883v2`)**:
  Appendix B derives the likelihood ratio
  `L(X) = (σ₀ / σ₁)^{2KM} exp(‖X‖_F² / σ²)` (`main.tex:674`) and writes
  that `L(X) ≥ γ₀` is equivalent to `‖X‖_F² ≥ γ` with
  `γ = 2KM σ² ln(γ₀ σ₁ / σ₀)`.
- **Discrepancy**:
  Taking logarithms of `(σ₀ / σ₁)^{2KM} exp(‖X‖_F² / σ²) ≥ γ₀` gives
  `‖X‖_F² / σ² ≥ ln γ₀ + 2KM ln(σ₁ / σ₀)`, i.e.,
  `‖X‖_F² ≥ σ² ln γ₀ + 2KM σ² ln(σ₁ / σ₀) = σ² ln γ₀ + KM σ² ln(σ₁² / σ₀²)`.
  The printed expression `2KM σ² ln(γ₀ σ₁ / σ₀)` erroneously scales `ln γ₀` by `2KM`, so it does
  not match `L(X) ≥ γ₀` whenever `γ₀ ≠ 1` and `2KM ≠ 1`. (Note that Eq. (38) itself,
  `γ_c = σ̂_e² Γ_{2KM}^{-1}(1 - ζ)` at `main.tex:363` and `main.tex:693`, is determined directly from
  the null chi-squared distribution and is unaffected.)
- **Formal disproof & non-vacuity (`Papers/arxiv_2405_11883/NeymanPearsonDetection.lean`)**:
  - Disproof: `Papers.arxiv_2405_11883.equ_app_2_3_literal_counterexample` exhibits `K = 1,
    M = 1, σ₀² = 1, σ₁² = 2, γ₀ = exp 1` (realized by `σ̂_e² = 1/2, σ_h² = 1, n = 1`), where the
    literal threshold `npLiteralThreshold 1 1 1 2 (Real.exp 1)` evaluates to `4 + 2 ln 2`, whereas
    the true equivalent threshold is `2 + 2 ln 2`.
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2405_11883.npDetection_nonvacuity`.
- **Sharp repair (`Papers/arxiv_2405_11883/NeymanPearsonDetection.lean`)**:
  - `Papers.arxiv_2405_11883.npRepairedThreshold` defines the exact threshold
    `σ² ln γ₀ + KM σ² ln(σ₁² / σ₀²)`.
  - `Papers.arxiv_2405_11883.equ_app_2_3_repaired` proves `γ₀ ≤ L(z) ↔ npRepairedThreshold ≤ ‖z‖_F²`
    for all `0 < σ₀² < σ₁²` and `γ₀ > 0`, and
    `Papers.arxiv_2405_11883.isMostPowerfulTest_npLikelihoodRatioTest` proves Neyman–Pearson
    optimality (`ProbabilityTheory.IsMostPowerfulTest`) of the repaired likelihood-ratio test at
    critical level `ζ ∈ (0, 1)`.

---

### 2. Section 5.2 False-Alarm Pairwise Independence & Expectation (`main.tex:486`, Section 5.2)

- **Compiled claim (`main.tex:485-487`, `arXiv:2405.11883v2`)**:
  Section 5.2 claims that because pairwise GB-CR² validity checks Eq. (34) (`main.tex:335`)
  satisfy `P(‖H_i - H_j‖_F² < max(‖H_i‖_F², ‖H_j‖_F²)) < δ'` (Eq. (53), `main.tex:489`) and
  "different pairs are independent of each other", the expected number of
  surviving false-alarm paths after GB-CR² is
  `E[L_fa] = (δ')^{T_p(T_p-1)/2} E[L^{(T_p)}]`, which is combined with Markov's inequality
  `P(L_fa ≥ 1) ≤ E[L_fa]` (Eq. (55), `main.tex:494`).
- **Discrepancies**:
  1. *Failure of pairwise independence across overlapping pairs*: For `T_p ≥ 3`, the events
     `E_{01} = {‖H_0 - H_1‖_F² < max(‖H_0‖_F², ‖H_1‖_F²)}` and
     `E_{02} = {‖H_0 - H_2‖_F² < max(‖H_0‖_F², ‖H_2‖_F²)}` share `H_0` and are strictly positively
     correlated (`P(E_{01} ∩ E_{02}) > P(E_{01}) P(E_{02})`), even when `H_0, …, H_{T_p-1}` are
     i.i.d. standard proper complex Gaussian matrices `CN(0, I)`.
  2. *Strict inequality in Eq. (53)*: Because Eq. (53) is a strict bound `< δ'`, even at `T_p = 2`
     (or when mutual independence is explicitly assumed) one has `E[L_fa] < (δ')^{C(T_p,2)} E[L^{(T_p)}]`
     whenever `E[L^{(T_p)}] > 0`, rather than exact equality.
  3. *Failure of `(δ')^{C(T_p,2)}` as an upper bound on `E[L_fa]`*: Because common-mode channel
     realizations `H_0, …, H_{T_p-1}` with small pairwise differences and non-tiny norm pass all
     `C(T_p, 2)` checks simultaneously with probability at least `c^{T_p}` (exponential in `T_p`
     rather than `T_p²`), for large `T_p` (e.g., `T_p = 15000`, `S = 128, M = 1, δ' = 4/5`) one has
     `P(⋂_{i < j} E_{ij}) > (δ')^{C(T_p, 2)}` and hence `E[L_fa] > (δ')^{C(T_p, 2)} E[L^{(T_p)}]`.
- **Formal disproofs (`Papers/arxiv_2405_11883/FalseAlarmAnalysis.lean`)**:
  - Pairwise dependence: `Papers.arxiv_2405_11883.iidStagePair_not_indep` proves `¬ IndepSet E_{01} E_{02}`
    for all `T_p ≥ 3` on i.i.d. `128 × 1` standard proper complex Gaussian stage channels.
  - Strict `<` at `T_p = 2`: `Papers.arxiv_2405_11883.erratum_l486_tp2_strict_lt` proves
    `E[L_fa] < expectedFaAfterGbCr2 K p 2 δ'` whenever `0 < E[L^{(2)}]`.
  - Scheme 1 (`T_p = 4`) joint-independence & expectation counterexample:
    `Papers.arxiv_2405_11883.erratum_l486_gaussian_tp4_disproof` exhibits a joint product space
    with `K = 10, T_p = 4, S = 128, M = 1, δ' = 4/5` satisfying all Eq. (53) and tree-channel
    independence hypotheses where `¬ iIndepSet` holds across pairs and
    `E[L_fa] < expectedFaAfterGbCr2 10 p₁ 4 (4/5)`.
  - Large-`T_p` upper-bound reversal (`T_p = 15000`):
    `Papers.arxiv_2405_11883.erratum_l486_gaussian_large_tp_upper_disproof` and
    `Papers.arxiv_2405_11883.erratum_l486_gaussian_large_tp_expectation_disproof` construct a
    joint Gaussian probability space satisfying Eq. (53) for every pair `(i, j)` where
    `expectedFaAfterGbCr2 2 (fun _ ↦ 2) 15000 (4/5) < E[L_fa]`.
- **Sharp repairs (`Papers/arxiv_2405_11883/FalseAlarmAnalysis.lean`)**:
  - Disjoint-pairs sound upper bound (`⌊T_p / 2⌋` independent consecutive pairs `(2k, 2k+1)`):
    `Papers.arxiv_2405_11883.equ53_fa_disjointPairs_repair` proves
    `E[L_fa] ≤ (δ')^{T_p / 2} E[L^{(T_p)}]` and
    `Papers.arxiv_2405_11883.equ55_fa_disjointPairs_repair` proves
    `P(L_fa ≥ 1) ≤ (δ')^{T_p / 2} E[L^{(T_p)}]` under independent stage channels `H_t` (no false
    independence assumption across overlapping pairs).
  - Single-pair sound upper bound:
    `Papers.arxiv_2405_11883.equ53_fa_singlePair_repair` and
    `Papers.arxiv_2405_11883.equ55_fa_singlePair_repair` prove `E[L_fa] ≤ δ' E[L^{(T_p)}]` and
    `P(L_fa ≥ 1) ≤ δ' E[L^{(T_p)}]`.
  - Conditional bound under explicit mutual independence:
    `Papers.arxiv_2405_11883.expected_fa_le_of_independent_pairwise_equ53`.

---

### 3. Section 5.2 Missed-Detection Binomial Parameter (`main.tex:491`, Section 5.2)

- **Compiled claim (`main.tex:491-494`, `arXiv:2405.11883v2`)**:
  Assuming no errors in activity detection, Section 5.2 states that the number of missed-detection
  paths `L̃_md` satisfies `L̃_md ~ Binomial(K_a, δ^{T_p(T_p-1)/2})` and
  `E[L̃_md] = δ^{T_p(T_p-1)/2} K_a`, where `δ` satisfies Eq. (35) (`main.tex:340`),
  and applies Markov's inequality `P(L̃_md ≥ 1) ≤ E[L̃_md]` (Eq. (54), `main.tex:493`).
- **Discrepancy**:
  By the path validity criterion Eq. (34) (`main.tex:335`), a valid `T_p`-stage
  path is declared valid only if *all* `C(T_p, 2) = T_p(T_p - 1)/2` unordered pairs `(i, j)` pass;
  equivalently, it suffers missed detection if *at least one* pair fails (`‖H_i - H_j‖_F² ≥
  max(‖H_i‖_F², ‖H_j‖_F²)`). Taking the product `δ^{T_p(T_p-1)/2}` treats a disjunction over
  `C(T_p, 2)` failure events as a conjunction (which holds for false-alarm conjunction across pairs
  at `main.tex:486`, not for missed-detection disjunction). Consequently, `δ^{T_p(T_p-1)/2}` strictly
  underestimates the true per-user missed-detection probability even when pairs are independent with
  failure probability `p ∈ (δ^{C(T_p,2)}, δ)` (where `p_user = 1 - (1 - p)^{C(T_p,2)} > δ^{C(T_p,2)}`)
  and can also be exceeded in the general correlated Gaussian regime of Proposition 1.
- **Formal disproofs & non-vacuity (`Papers/arxiv_2405_11883/ErrorProbabilityAnalysis.lean`)**:
  - Proper complex Gaussian disproof: `Papers.arxiv_2405_11883.erratum_l491_gaussian_disproof`
    constructs an explicit joint complex Gaussian space `(GaussianMdSpace, gaussianMdMeasure)` for
    `T_p = 4, S = 1, M = 1, δ = 1/1000, σ₁² = 10^7, σ² = 2` satisfying all hypotheses of
    Proposition 1 (Eqs. (35) and (36)), on which `δ^{C(4,2)} * 1 < E[gaussianMdCount]` and
    `¬ HasLaw gaussianMdCount (binomial 1 δ^6) gaussianMdMeasure`.
  - Independent-pair disproof: `Papers.arxiv_2405_11883.erratum_l491_independent_pair_disproof`
    refutes both the expectation equality and the `Bin(K, δ^m)` law for all `K ≥ 1, m ≥ 2` and
    `p ∈ (δ^m, δ)`.
  - Joint non-vacuity: `Papers.arxiv_2405_11883.sec5_2_joint_nonvacuity` simultaneously instantiates
    Eq. (52), `l. 503`, Proposition 1, the Gaussian counterexample, and the sharp repairs on a single
    probability space.
- **Sharp repairs (`Papers/arxiv_2405_11883/ErrorProbabilityAnalysis.lean`)**:
  - Correlated union-bound repair: `Papers.arxiv_2405_11883.validPath_falseRejection_union_le`,
    `Papers.arxiv_2405_11883.validPath_falseRejection_union_lt_of_prop1` (bounding a single valid
    path's rejection probability strictly below `C(T_p, 2) * δ`), and
    `Papers.arxiv_2405_11883.equ54_expected_missedDetection_union_repair`
    (`E[L̃_md] ≤ K_a * C(T_p, 2) * δ`).
  - Independent-pair Binomial repair: under `L̃_md ~ Bin(K_a, p_user)` with
    `p_user = 1 - (1 - p)^{C(T_p,2)} ≤ C(T_p,2) * δ`,
    `Papers.arxiv_2405_11883.equ54_expected_of_hasLaw_binomial`,
    `Papers.arxiv_2405_11883.equ54_missedDetectionProb_union_repair`
    (`P(L̃_md ≥ 1) ≤ K_a * C(T_p, 2) * δ`), and
    `Papers.arxiv_2405_11883.equ54_missedDetectionProb_eq_binomial_tail`
    (`P(L̃_md ≥ 1) = 1 - (1 - p_user)^{K_a}`).

---

### 4. Table 1 FSF Total Channel Uses (Table 1, `main.tex:538`, Section 6)

- **Compiled claim (`main.tex:534-538`, `arXiv:2405.11883v2`)**:
  For the frequency-selective fading (FSF) configuration in Table 1 (`L_p = 1024`, `T_p = 4`,
  `L_c = 2688`), the printed total channel-use count is `L_tot = 6874`.
- **Discrepancy**:
  Under `L_tot = L_p * T_p + L_c`, substituting `L_p = 1024, T_p = 4, L_c = 2688` evaluates to
  `1024 * 4 + 2688 = 6784`, rather than `6874` (a transposition of the middle two digits).
- **Formal disproof & repair (`Papers/arxiv_2405_11883/ComplexityAndMetrics.lean`)**:
  - Disproof: `Papers.arxiv_2405_11883.table1_fsf_typo_ne` proves
    `idmaTotalChannelUses 1024 table1TreeParams.Tp 2688 ≠ 6874`.
  - Repair: `Papers.arxiv_2405_11883.table1_fsf_totalChannelUses` proves
    `idmaTotalChannelUses 1024 table1TreeParams.Tp 2688 = 6784` (alongside the flat-fading identity
    `table1_flat_totalChannelUses` = `3200`).
