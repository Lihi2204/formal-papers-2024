# Primal-Dual Proximal Bundle and Conditional Gradient Methods for Convex Problems

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.00585v4` (`arXiv:2412.00585`, September 24, 2025 revision;
*Primal-dual proximal bundle and conditional gradient methods for convex problems*, Jiaming Liang;
*Mathematical Programming*, DOI: `10.1007/s10107-025-02307-z`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms and zero assumed open
conjectures.

## Formalization Notes

Read against the staged source `main.tex` (`arXiv:2412.00585v4` /
`arXiv:2412.00585`, September 24, 2025 revision; DOI: `10.1007/s10107-025-02307-z`). Each item
below notes a minor constant, domain, or boundary discrepancy in the compiled TeX (`v4`), explains
the faithful adjustment used in `Papers/arxiv_2412_00585/`, and cites the corresponding compiling
counterexample in `Papers/arxiv_2412_00585/Errata.lean` under standard Lean axioms.

### 1. Factor of `2` in Proposition 4.7 (`main.tex:1251–1258`, `1705–1712`)

- **Source statement**: Proposition 4.7 states that PB-SPP is an instance of the Inexact Proximal
  Point Framework (IPPF, `main.tex:1005–1021`) with `\sigma = 0` and `\delta_k = \lambda_k
  \bar\varepsilon / 2` (and IPPF writes `\varepsilon_k > 0`). In the proof (`main.tex:1705`), the
  left-hand side `\|x_k - \tilde x_k\|^2 + \|y_k - \tilde y_k\|^2 + 2 \lambda_k \varepsilon_k` is
  equated to `\lambda_k (p_k^\lambda(\tilde x_k) - m_k^x + d_k^\lambda(\tilde y_k) - m_k^y)`
  instead of `2 \lambda_k (t_k^x + t_k^y)` (additionally, the definition of `t_k^y` on line 1103
  writes `t_k^y = d_k^\lambda(\tilde y_k) - m_k^x` with typo `m_k^x` for `m_k^y`).
- **Formalization adjustment**: `pbSpp_ippf_identity` proves the exact identity
  `\|x_k - \tilde x_k\|^2 + \|y_k - \tilde y_k\|^2 + 2 \lambda_k (\varepsilon_k^x +
  \varepsilon_k^y) = 2 \lambda_k (t_k^x + t_k^y)`, and `pbSppStep_isIppfStep` establishes IPPF
  membership with `\delta_k = \lambda_k \bar\varepsilon` (and `0 \le \varepsilon_k` in
  `IsIppfStep`, covering zero linearization error on affine `f`).
- **Counterexample**: `errata_pbSpp_ippf_delta_half_counterexample` (`Errata.lean`) exhibits an
  `IsSppOracle` instance with `t_1^x = t_1^y = \bar\varepsilon / 4 = 1/4` and `\lambda_1 =
  \bar\varepsilon = 1` where `\|x_1 - \tilde x_1\|^2 + \|y_1 - \tilde y_1\|^2 + 2 \lambda_1
  \varepsilon_1 = 1 > 1/2 = \lambda_1 \bar\varepsilon / 2`.

### 2. Domain-Restricted Partial Conjugates and Dual Slice Index in Lemma C.3 (`main.tex:1935–1976`)

- **Source statement**: Lemma C.3 writes the unrestricted partial Fenchel conjugates
  `f(\cdot, y_k)^*(s_k^x)` and `[-f(x_{k-1}, \cdot)]^*(s_k^y)`. Two issues arise:
  1. Assumption (B2) bounds `\|f_x'\|` and `\|f_y'\|` only on `\mathrm{dom}\,h_1 \times
     \mathrm{dom}\,h_2`; for bilinear `f(x, y) = y^\top A x` with `h_1 = I_{\Delta_n}`,
     `h_2 = I_{\Delta_m}` (Section 5), `f(\cdot, y_k)` is unbounded linear on `\mathbb{R}^n`, so
     `f(\cdot, y_k)^*(s_k^x) = +\infty` whenever `A^\top y_k \ne A^\top y_{k-1}`.
  2. The displayed inequality in Lemma C.3 prints `[-f(x_{k-1}, \cdot)]^*(s_k^y)` rather than
     `[-f(x_k, \cdot)]^*(s_k^y)`, whereas line 1962 shifts `x_{k-1}` to `x_k` and Proposition C.5
     requires `x_k` to apply Lemma C.4(a).
- **Formalization adjustment**: `CompositeSubgradientSpp.lean` defines `sppDomSliceX` (`f(\cdot, y)
  + I_{\mathrm{dom}\,h_1}`) and `sppDomSliceY` (`-f(x, \cdot) + I_{\mathrm{dom}\,h_2}`), states
  `csSpp_tech_h_le` with `sppDomSliceY f h₂ (x k)`, and proves Lemma C.4, Proposition C.5, and
  Theorem C.1 in full generality on `IsSppOracle`.
- **Counterexample**: `errata_unrestricted_partial_conjugate_top` (`Errata.lean`) proves on the
  Section 5 Matching Pennies game over `\Delta_2 \times \Delta_2` that `f(\cdot, y_1)^*(s_1^x) =
  \top` while the `sppDomSliceX` conjugate is finite.

### 3. Non-Integer Outer Horizon `2 d_0^2 / (\lambda \bar\varepsilon)` in Proposition 2.7 (`main.tex:541–557`)

- **Source statement**: Proposition 2.7 claims that whenever `\lambda \le 2 d_0^2 /
  \bar\varepsilon`, PDPB finds `(\bar x_k, \bar s_k)` with constrained primal-dual gap `\le 10
  \bar\varepsilon` in at most `2 d_0^2 / (\lambda \bar\varepsilon)` outer iterations, substituting
  `k = 2 d_0^2 / (\lambda \bar\varepsilon)` into `\bar\varepsilon + 18 d_0^2 / (\lambda k)`. When
  `2 d_0^2 / (\lambda \bar\varepsilon) \in (1, 2)` is not an integer, the only positive integer
  `k \le 2 d_0^2 / (\lambda \bar\varepsilon)` is `k = 1`, where `\bar\varepsilon + 18 d_0^2 /
  \lambda` approaches `19 \bar\varepsilon`. (In the proof of Proposition 2.5, lines 471–475 also
  invoke infimal-convolution conjugacy on `-\hat\eta_k`, which is concave rather than convex on
  `Q`; `pdpb_primalDualGap_le` proves the primal-dual gap inequality of Proposition 2.5 directly
  via Fenchel–Young and completion of squares on `Q`.)
- **Formalization adjustment**: `pdpb_outer_complexity_exact` proves the `10 \bar\varepsilon` bound
  whenever `2 d_0^2 / (\lambda \bar\varepsilon)` is a positive integer, and
  `pdpb_outer_complexity_floor` proves the unconditional `19 \bar\varepsilon` bound at `k = \lfloor
  2 d_0^2 / (\lambda \bar\varepsilon) \rfloor \ge 1` for all `\lambda \le 2 d_0^2 /
  \bar\varepsilon`.
- **Counterexample**: `errata_pdpb_noninteger_horizon_exceeds_ten_eps` (`Errata.lean`) constructs
  an `IsCncoOracle` instance (`f(x) = \max(8 x, -10 x)`, `h = 0`, `M = 10`) with `\hat x_0 = 1`,
  `x_0^* = 0` (`d_0 = 1`), `\bar\varepsilon = 1`, `\lambda = 1001/1000 \le 2`, and a genuine 3-step
  one-cut `IsPdcpRun` with `\tau_j = j / (j + 2)` (`pdcpWeight`, stopping at `l_1 = 3` with
  `t_3 = 1025001 / 2002000 \le 1`), coupled via `IsPdpbRun.of_pdcpCycles` into a valid `IsPdpbRun`
  whose constrained primal-dual gap at every integer `1 \le k \le 2 d_0^2 / (\lambda
  \bar\varepsilon)` (`k = 1`) is at least `1001/100 > 10 \bar\varepsilon`.

### 4. Sub-Unit Iteration Counts in Theorems B.1, B.2, and C.1 and Lemma B.3 (`main.tex:1793–1850`, `2041–2051`)

- **Source statement**: Theorems B.1 and B.2 state an iteration bound of at most
  `256 M^2 d_0^2 / \bar\varepsilon^2`, and Theorem C.1 states at most
  `128 M^2 D^2 / \bar\varepsilon^2` (with display typo `64 D^2 / (\bar\varepsilon k)` for
  `16 M^2 D^2 / (\bar\varepsilon k)` on line 2048). Because ergodic averages `\bar x_k` require
  `k \ge 1`, when `d_0 = 0` (`\hat x_0 \in X_*`) the quantity `256 M^2 d_0^2 / \bar\varepsilon^2`
  equals `0`, and `\hat x_1` in PDS need not remain in the Lemma B.3 ball `Q = B(\hat x_0, 4 d_0)
  = \{\hat x_0\}` when `f'(\hat x_0) \ne 0` (`0 \in \partial(f + h)(\hat x_0)` does not force
  `f'(\hat x_0) = 0`).
- **Formalization adjustment**: `pds_complexity_exact` (requiring `1 \le 256 M^2 d_0^2 /
  \bar\varepsilon^2`) and `csSpp_complexity_exact` establish the literal bounds in their valid
  non-trivial regimes, while `mpds_complexity_exists`, `pds_complexity_general`, and
  `csSpp_complexity_general` use `\max(1, \lceil \cdot \rceil)` (and the exact ball radius `2 d_0 +
  2 \lambda M \sqrt{k}` for PDS when `d_0` is tiny) unconditionally.
- **Counterexample**: `errata_pds_zero_d0_leaves_ball` (`Errata.lean`) shows on `f(x) = |x|`,
  `h = 0`, `\hat x_0 = 0` (`d_0 = 0`) with subgradient selection `f'(0) = -1` that `\hat x_1 =
  \lambda \notin B(0, 4 d_0)`.

### 5. Set-Valued `\mathrm{Argmin}` and Subgradient Norm Bound in Section 3 (Theorems 3.1, 3.2, and 3.3, `main.tex:653`, `670–698`, `759–820`)

- **Source statement**: The linear minimization step of CG writes `\bar z_j = \operatorname{argmin}_{z}
  \{\langle -\nabla (h^\lambda)^*(-z_j), z \rangle + f^*(z)\}` and Theorem 3.1 asserts
  `f'(x_j) = \bar z_j`. For nonsmooth `f`, the minimizer set of `z \mapsto -\langle x_j, z \rangle
  + f^*(z)` equals `\partial f(x_j)`, which is set-valued at points of nondifferentiability.
  Furthermore, Assumption (A2) bounds only the oracle selection `\|f'(x)\| \le M` on `\mathrm{dom}\,h`
  (not every element of `\partial f(x)` at boundary points of `\mathrm{dom}\,h`), whereas the proofs
  of Theorem 3.2 and Section 3.2 (Theorem 3.3) invoke `\|\bar z_j\| \le M` via `\bar z_j = f'(x_j)`.
- **Formalization adjustment**: `f_subgrad_isMin_cgSubproblem` proves unconditionally that `f'(x_j)`
  minimizes the CG linear-composite subproblem and that every minimizer lies in `\partial f(x_j)`,
  while `pdcp_oneCut_cg_duality` proves the full trajectory correspondence `s_j = z_j`, `x_j =
  \nabla (h^\lambda)^*(-z_j)`, `f'(x_j) = \bar z_j` when CG selects the matching oracle subgradient
  `\bar z_j = f'(x_j)`. For convergence, `cg_converge_rate` and
  `cg_adaptive_or_lineSearch_converge` take the exact bound `\|\bar z_j\| \le M`, and
  `cg_converge_rate_of_oracle` / `cg_adaptive_or_lineSearch_converge_of_oracle` discharge it
  automatically under the oracle selection `\bar z_j = f'(\nabla (h^\lambda)^*(-z_j))` (also note
  in Section 4.3, `main.tex:1348–1375`, lines 1348 and 1369 write `t_2` where `\hat t_2 =
  \phi^\lambda(x_2) - m_2` is intended; the statement of Proposition 4.10 holds unaltered).
- **Counterexamples**:
  - `errata_cg_subproblem_nonunique_argmin` (`Errata.lean`): shows for `f(x) = |x|`, `h = 0`,
    `x_0 = 1`, `\lambda = 1` that `x_1 = 0` and `\bar z_1 = 1` forms a valid constant `IsCgRun`
    with `f'(x_1) = -1 \ne 1 = \bar z_1`.
  - `errata_cg_converge_fails_without_zbar_bound` (`Errata.lean`): shows on `f(x) = \max(-x, 10 x -
    11)`, `h = I_{[-1, 1]}` (`M = 1`, `x_0 = x^* = 1`, `\lambda = 1`) that dropping `\|\bar z_j\|
    \le M` allows a valid `IsCgRun` with `\tau_j = j / (j + 2)` whose primal-dual gap at `j = 2` is
    `32 / 3 > 4`, violating the convergence bound of Theorem 3.2.
  - `errata_cg_adaptive_fails_without_zbar_bound` (`Errata.lean`): shows on `f(x) = \max(-x, \max(0,
    1000 (x - 1/2)))`, `h = I_{[-1, 1/2]}` (`M = 1`, `x_0 = x^* = 0`, `\lambda = 1`) that even with
    adaptive step sizes `\tau_j = \alpha_j`, dropping `\|\bar z_j\| \le M` allows a valid `IsCgRun`
    whose primal-dual gap at `j = 40` is `\ge 1/4 > 1/5`, violating the convergence bound of
    Theorem 3.3.

### 6. Sign Factors in `\partial \|x\|_\infty` Off the Nonnegative Orthant (Section 5, `main.tex:1431–1435`)

- **Source statement**: The infinity-norm subdifferential display in Section 5 writes
  `\partial \|x\|_\infty = \{\sum_{j \in \mathcal{I}(x)} \lambda_j e_j: \lambda \in \Delta^n\}`
  with `\mathcal{I}(x) = \{j: |x_j| = \|x\|_\infty\}`, omitting `\operatorname{sgn}(x_j)` (and
  `[-1, 1]^n \cap \{\|g\|_1 \le 1\}` at `x = 0`). On the unit simplex `\Delta_n` where Section 5
  evaluates `f_x'` and `f_y'`, every coordinate satisfies `x_j \ge 0` and `\|x\|_\infty \ge 1/n > 0`,
  so `\operatorname{sgn}(x_j) = +1` on `\mathcal{I}(x)` and the formula is exact on `\Delta_n`.
- **Formalization adjustment**: `linfUniformSubgrad_subgrad_on_nonneg` proves the exact subgradient
  inequality for `linfUniformSubgrad` on the nonnegative orthant (hence on `\Delta_n`).
- **Counterexample**: `errata_linf_subdiff_needs_sign_off_nonneg` (`Errata.lean`) verifies at `x =
  (-1, 0) \notin \Delta_2` that the unsigned vector `g_x = (1, 0)` violates `\|x\|_\infty + \langle
  g_x, 0 - x \rangle \le \|0\|_\infty`.

## Source & Attribution

- **Title**: *Primal-dual proximal bundle and conditional gradient methods for convex problems*
- **Author(s)**: Jiaming Liang
- **Copyright**: Copyright © 2025 Jiaming Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00585v4 (`arXiv:2412.00585v4` / `arXiv:2412.00585`, September 24, 2025 revision); DOI: https://doi.org/10.1007/s10107-025-02307-z; Mathematical Programming
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, propositions, and theorems in Sections 2–5 and Appendices A–D
of `main.tex` are formalized inside
`namespace Papers.arxiv_2412_00585` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with reusable paper-independent composite conditional gradient and strongly convex
minimizer perturbation theory placed in
`PaperLib/Optimization/FirstOrder/CompositeConditionalGradient.lean`. Six minor statement and
proof adjustments documented in `## Formalization Notes` are accompanied by compiling counterexamples
in `Papers/arxiv_2412_00585/Errata.lean`.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_00585/Basic.lean` | Section 1.1 and Section 2 setup (CNCO problem, proximal subproblem, and regularizer) | `IsClosedConvex`, `IsCncoOracle`, `proxRegularizer`, `proxObjective`, `ballConstrainedRegularizer`, `ballConstrainedObjective`, `triWeight`, `pdcpWeight`, `avgIcc`, `mem_subdifferential_proxRegularizer_iff`, `toReal_add_proxRegularizer_quad_growth` |
| `Papers/arxiv_2412_00585/ProxConjugate.lean` | Section 3 Moreau–Yosida smoothness of `(h^\lambda)^*` | `fenchelConjugate_proxRegularizer_eq`, `hasGradientAt_toReal_fenchelConjugate_proxRegularizer_neg`, `hasLipschitzGrad_toReal_fenchelConjugate_proxRegularizer_neg`, `eq_proximalOp_iff_isMinOn_inner_add_proxRegularizer`, `toReal_fenchelConjugate_proxRegularizer_neg_add` |
| `Papers/arxiv_2412_00585/CuttingPlane.lean` | Section 2.1 (GBM, PDCP, Lemmas 2.1–2.2, Proposition 2.3) | `IsGbmStep`, `IsPdcpRun`, `pdcpModelVal`, `pdcpGap`, `pdcp_primalDualGap_le`, `gbm_quad_growth`, `pdcp_gap_le`, `pdcp_iteration_complexity`, `exists_pdcp_iteration_complexity` |
| `Papers/arxiv_2412_00585/PrimalDualProxBundle.lean` | Section 2.2 (PDPB, Lemmas 2.4, 2.6, 2.8, Propositions 2.5, 2.7, Theorem 2.1) | `IsPdpbRun`, `pdpb_model_le_and_conjugate_ge`, `pdpb_subdiff_dual`, `pdpb_proxObjective_tx_le`, `pdpb_primalDualGap_le`, `pdpb_iterates_mem_closedBall`, `pdpb_outer_complexity_exact`, `pdpb_outer_complexity_floor`, `pdpb_first_gap_le`, `pdpb_total_complexity` |
| `Papers/arxiv_2412_00585/ConditionalGradientDuality.lean` | Sections 3–3.2 (CG, Theorems 3.1–3.3, Lemmas 3.1–3.2) and Appendix A (Lemma A.1) | `beck_fw_basic_le`, `dualObjective`, `dualGradNeg`, `dualWolfeGap`, `IsCgRun`, `f_subgrad_isMin_cgSubproblem`, `pdcp_oneCut_cg_duality`, `dualWolfeGap_eq_proxObjective_add_dualObjective`, `cg_fundamental_step_le`, `cg_converge_rate`, `cg_converge_rate_of_oracle`, `cg_adaptive_or_lineSearch_converge`, `cg_adaptive_or_lineSearch_converge_of_oracle` |
| `Papers/arxiv_2412_00585/ConditionalGradientVariants.lean` | Section 3.3 (two-cuts and multi-cuts CG variants, Theorem 3.4) | `twoCutModel`, `multiCutModel`, `twoCut_dual_opt_implies_cs`, `multiCut_dual_opt_implies_cs`, `IsTwoCutCgRun`, `IsMultiCutCgRun`, `twoCut_cg_duality`, `multiCut_cg_duality`, `twoCut_cg_duality_isPdcpRun`, `multiCut_cg_duality_isPdcpRun`, `cg_gbmVariant_converge`, `twoCut_cg_converge`, `multiCut_cg_converge` |
| `Papers/arxiv_2412_00585/SaddlePointBasic.lean` | Section 4.1 (IPPF, Lemma 4.1, Propositions 4.2 and 4.7) and Appendix A (Lemmas A.2–A.3) | `sppObj`, `sppPrimalVal`, `sppDualVal`, `IsEpsSaddlePoint`, `IsSppOracle`, `isEpsSaddlePoint_iff`, `abs_sppObj_sub_saddle_le_of_isEpsSaddlePoint`, `IsIppfStep`, `mem_approxSubdifferential_sppGapFun_iff`, `IsCsSppStep`, `csSppStep_isIppfStep`, `pbSpp_ippf_identity`, `pbSppStep_isIppfStep` |
| `Papers/arxiv_2412_00585/ProxBundleSpp.lean` | Section 4.2 (PB-SPP, Propositions 4.3 and 4.6, Lemmas 4.4–4.5, Theorem 4.1) | `IsPbSppRun`, `IsPbSppRun.of_pdcpCycles`, `exists_pbSpp_cycles`, `pbSppRun_isIppfStep`, `pbSpp_inner_gap_x_le`, `pbSpp_inner_gap_y_le`, `pbSpp_outer_x_le`, `pbSpp_outer_y_le`, `pbSpp_outer_comb_le`, `pbSpp_primalDual_gap_le`, `pbSpp_total_complexity` |
| `Papers/arxiv_2412_00585/OptimalSpp.lean` | Section 4.3 (Lemmas 4.8–4.9, Proposition 4.10, Theorem 4.2) | `IsStrongGbmStep`, `twoCut_isStrongGbmStep`, `multiCut_isStrongGbmStep`, `IsPbSppRun.of_strongGbm_pdcpCycles`, `exists_pbSpp_strongGbm_cycles`, `strongConvex_minimizer_dist_le`, `strongGbm_iterates_dist_le`, `improvedAuxIterate`, `improvedPdcpGap_le`, `pbSpp_improved_inner_gap_x_le`, `pbSpp_improved_inner_gap_y_le`, `pbSpp_optimal_total_complexity` |
| `Papers/arxiv_2412_00585/PrimalDualSubgradient.lean` | Appendix B (PDS and MPDS, Lemmas B.1–B.3, Theorems B.1–B.2) | `IsPdsStep`, `IsPdsSequence`, `pds_step_le`, `mpds_step_le`, `mpds_primalDualGap_le`, `mpds_complexity`, `pds_mem_closedBall`, `pds_complexity_exact`, `pds_complexity_general` |
| `Papers/arxiv_2412_00585/CompositeSubgradientSpp.lean` | Appendix C (CS-SPP, Lemmas C.1–C.4, Proposition C.5, Theorem C.1) | `IsCsSppSequence`, `sppDomSliceX`, `sppDomSliceY`, `csSpp_step_x_le`, `csSpp_step_y_le`, `csSpp_dual_step_le`, `csSpp_tech_h_le`, `csSpp_avg_conjugate_x_le`, `csSpp_avg_conjugate_y_le`, `csSpp_gap_le`, `csSpp_complexity_exact`, `csSpp_complexity_general` |
| `Papers/arxiv_2412_00585/MatrixGameExactSolver.lean` | Section 5 (regularized matrix game), Appendix D (exact simplex solver), and joint non-vacuity witnesses | `linfNorm`, `simplexLinfObj`, `sortedPrefixAvg`, `exactStopIdx`, `exactSimplexSol`, `isMinOn_exactSimplexSol`, `regMatrixGameF`, `isSppOracle_regMatrixGame`, `sppPrimalVal_regMatrixGame`, `sppDualVal_regMatrixGame`, `matchingPenniesRegWitness`, `cncoAbsIntervalWitness` |
| `Papers/arxiv_2412_00585/Errata.lean` | Compiling counterexamples for `## Formalization Notes` | `errata_pbSpp_ippf_delta_half_counterexample`, `errata_unrestricted_partial_conjugate_top`, `errata_pdpb_noninteger_horizon_exceeds_ten_eps`, `errata_pds_zero_d0_leaves_ball`, `errata_cg_subproblem_nonunique_argmin`, `errata_cg_converge_fails_without_zbar_bound`, `errata_cg_adaptive_fails_without_zbar_bound`, `errata_linf_subdiff_needs_sign_off_nonneg` |
| `Papers/arxiv_2412_00585.lean` | Top-level paper entry point | Re-exports all modules of `Papers.arxiv_2412_00585` |
