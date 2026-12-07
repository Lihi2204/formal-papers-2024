# Replica Analysis for Ensemble Techniques in Variable Selection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takashi Takahashi, *Replica Analysis for Ensemble Techniques in Variable
Selection* (`arXiv:2408.16799v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All entries below refer to compiled equations in `arXiv:2408.16799v1` (Takashi Takahashi,
*Replica Analysis for Ensemble Techniques in Variable Selection*).

### 1. Bootstrap Sample Summation Upper Limit in the Stability Selection Objective

- **Source location**: Section 2.2, Eq. (5) (`arXiv:2408.16799v1`).
- **Note**: Immediately above Eq. (4), the bootstrap dataset
  $D_{\mathrm{SS}}^\ast = \{(\bm{x}_\mu^\ast, y_\mu^\ast)\}_{\mu=1}^{M_B}$ is defined to have
  size $M_B$, whereas Eq. (5) writes the empirical loss sum over $\mu = 1, \dots, M$ (the original
  sample size) rather than $\mu = 1, \dots, M_B$. When $M < M_B$, summing only up to $M$ drops the
  last $M_B - M$ bootstrap observations and shifts the $\ell_1$-regularized minimizer.
- **Counterexample & repair ([`Setup.lean`](Papers/arxiv_2408_16799/Setup.lean))**:
  - `ssCostSource` formalizes the verbatim $M$-term sum and `ssCost` formalizes the $M_B$-term
    bootstrap objective.
  - `Papers.arxiv_2408_16799.erratum_ssCost_sum_limit_ne` constructs an explicit linear regression
    instance with $N = 1$, $M = 1$, $M_B = 2$, and $\lambda = 1$ where the $M$-term objective has
    unique global minimizer $w_1 = 3$, whereas the $M_B$-term objective has unique global minimizer
    $w_2 = 7/2$.

### 2. Missing Partition-Function Normalization in Finite-Integer $K$-Point Correlations

- **Source location**: Section 3.2, Eq. (15) (`arXiv:2408.16799v1`).
- **Note**: By Eq. (13), expectations $\langle \cdots \rangle_{\mathbf{n}}$ over the replicated
  density include the normalization factor $1 / \mathcal{Z}_{\mathbf{n}}^{(\beta)}$, where
  $\mathcal{Z}_{\mathbf{n}}^{(\beta)} = \mathbb{E}_D[\mathbb{E}_{D^\ast}[Z^{(\beta)}(D, D^\ast)^{n_2}]^{n_1}]$.
  Both branches of Eq. (15) omit this prefactor $1 / \mathcal{Z}_{\mathbf{n}}^{(\beta)}$ (which
  approaches $1$ in the $(n_1, n_2) \to (0, 0)$ limit of Eq. (16), but is generally not $1$ at
  positive integers $n_1, n_2 \ge 1$).
- **Counterexample & repair ([`ReplicaSystem.lean`](Papers/arxiv_2408_16799/ReplicaSystem.lean))**:
  - `Papers.arxiv_2408_16799.erratum_kPoint_missing_partition_norm` evaluates both sides on the
    finite Boltzmann system $\Theta = \mathrm{Bool}$ with counting measure, $L = 0$, $\beta = 1$,
    $n_1 = n_2 = K = 1$, and $\psi = 1$, where the left-hand side equals $1$ while the
    unnormalized right-hand side equals $2$.
  - `Papers.arxiv_2408_16799.replicatedExpect_kPoint_sameOuter` and
    `Papers.arxiv_2408_16799.replicatedExpect_kPoint_diffOuter` prove the exact identities with
    the $1 / \mathcal{Z}_{\mathbf{n}}^{(\beta)}$ factor restored.

### 3. Omitted Self-Consistent Equation for $\hat{m}_{\mathrm{dKO}}$

- **Source location**: Section 4.2, Eq. (47) (`arXiv:2408.16799v1`).
- **Note**: The sentence introducing Eqs. (47)–(56) states that they determine the six conjugate
  order parameters $\hat{Q}_{\mathrm{dKO}}, \hat{\tilde{Q}}_{\mathrm{dKO}}, \hat{m}_{\mathrm{dKO}},
  \hat{\chi}_{\mathrm{dKO}}, \hat{v}_{\mathrm{dKO}}, \hat{\tilde{v}}_{\mathrm{dKO}}$, yet Eq. (47)
  writes only $\hat{Q}_{\mathrm{dKO}} = \hat{\tilde{Q}}_{\mathrm{dKO}} =
  \alpha / (1 + \chi_{\mathrm{dKO}} + \tilde{\chi}_{\mathrm{dKO}})$, omitting $\hat{m}_{\mathrm{dKO}}$
  (compare Eq. (26), $\hat{Q}_{\mathrm{SS}} = \hat{m}_{\mathrm{SS}} = \alpha f_1$, for stability
  selection). Without $\hat{m}_{\mathrm{dKO}} = \alpha / (1 + \chi_{\mathrm{dKO}} +
  \tilde{\chi}_{\mathrm{dKO}})$, the system leaves $\hat{m}_{\mathrm{dKO}}$ free.
- **Counterexample & repair ([`MeanFieldDKO.lean`](Papers/arxiv_2408_16799/MeanFieldDKO.lean))**:
  - `SatisfiesDKOSelfConsistentEqsSource` encodes the verbatim system of Eqs. (47)–(56), and
    `SatisfiesDKOSelfConsistentEqs` includes $\hat{m}_{\mathrm{dKO}} =
    \alpha / (1 + \chi_{\mathrm{dKO}} + \tilde{\chi}_{\mathrm{dKO}})$.
  - `Papers.arxiv_2408_16799.erratum_dko_mHat_underdetermined` proves that for every $\alpha > 2$,
    $\rho \in [0, 1]$, and $\Delta \ge 0$ at $\lambda = 0$, both $\hat{m}_{\mathrm{dKO}} = \alpha - 2$
    and $\hat{m}_{\mathrm{dKO}} = 0$ solve `SatisfiesDKOSelfConsistentEqsSource`, whereas
    `Papers.arxiv_2408_16799.exists_satisfiesDKOSelfConsistentEqs_lam_zero` establishes the
    repaired solution with $\hat{m}_{\mathrm{dKO}} = \hat{Q}_{\mathrm{dKO}} = \alpha - 2$.

### 4. Sign of $\tilde{\rho}$ in the Noiseless Reconstruction Limit

- **Source location**: Section 5, Eq. (66) (`arXiv:2408.16799v1`).
- **Note**: For the noiseless ($\Delta = 0$) Donoho–Tanner / Kabashima–Wadayama–Tanaka
  (KWT) perfect-reconstruction phase boundary, Eq. (66) is printed as
  $\tilde{\alpha} > 2(1 - \tilde{\rho}) H(1/\sqrt{V}) - \tilde{\rho}$ with a minus sign before
  $\tilde{\rho}$ instead of $+\tilde{\rho}$ (compare Eq. (67), where the $+\tilde{\rho}(1 + V)$
  term carries a plus sign). With $-\tilde{\rho}$, the right-hand side is strictly negative
  whenever $\tilde{\rho} \in [1/2, 1]$ and $V > 0$, making the inequality hold for every
  $\tilde{\alpha} > 0$.
- **Counterexample & repair ([`PhaseBoundary.lean`](Papers/arxiv_2408_16799/PhaseBoundary.lean))**:
  - `Papers.arxiv_2408_16799.erratum_eq768_rhs_neg`,
    `Papers.arxiv_2408_16799.erratum_eq768_vacuous`,
    `Papers.arxiv_2408_16799.erratum_eq768_vacuous_at_half`, and
    `Papers.arxiv_2408_16799.erratum_eq768_holds_on_boundary` prove that for all
    $\tilde{\rho} \in [1/2, 1]$ and $V > 0$, $2(1 - \tilde{\rho}) H(1/\sqrt{V}) - \tilde{\rho} < 0$,
    so the printed inequality holds for every $\tilde{\alpha} > 0$ and holds strictly along the
    critical boundary $\tilde{\alpha} = \alpha_{\mathrm{crit}}(\tilde{\rho})$.
  - `Papers.arxiv_2408_16799.dtCriticalAlpha_eq_kwt` and
    `Papers.arxiv_2408_16799.gt_dtCriticalAlpha_iff_exists_kwt` prove that replacing
    $-\tilde{\rho}$ by $+\tilde{\rho}$ yields exact equivalence with
    $\tilde{\alpha} > \alpha_{\mathrm{crit}}(\tilde{\rho})$.

### 5. Legendre-Inversion Formula for the Large-Deviation Rate Function

- **Source location**: Appendix A, Eq. (A.6) (`arXiv:2408.16799v1`).
- **Note**: From the saddle-point relation in Eq. (A.5),
  $g^{(\beta)}(\gamma; D) = s^{(\beta)}(f; D) - \beta \gamma f$, with stationarity
  $\partial_\gamma g^{(\beta)}(\gamma; D) = -\beta f$, eliminating $f$ gives
  $$s^{(\beta)}(f; D) = g^{(\beta)}(\gamma; D) - \gamma\,\frac{\partial}{\partial \gamma}
  g^{(\beta)}(\gamma; D) = -\gamma^2\,\frac{\partial}{\partial \gamma}
  \left(\frac{g^{(\beta)}(\gamma; D)}{\gamma}\right),$$
  whereas Eq. (A.6) prints $s^{(\beta)}(f; D) = -(\gamma^2 / \beta)\,\partial_\gamma
  g^{(\beta)}(\gamma; D)$.
- **Counterexample & repair ([`GeneratingFunction.lean`](Papers/arxiv_2408_16799/GeneratingFunction.lean))**:
  - `Papers.arxiv_2408_16799.erratum_rateFunction_legendre_ne` evaluates both expressions on the
    convex quadratic Legendre pair $s(f) = -f^2 / 2$, $g(\gamma) = \gamma^2 / 2$ at $\beta = 1$,
    $\gamma = 1$, and $f = -1$, where $s(-1) = -1/2$ whereas
    $-(\gamma^2 / \beta)\,g'(\gamma) = -1 \neq -1/2$.
  - `Papers.arxiv_2408_16799.saddlePoint_rate_eq`,
    `Papers.arxiv_2408_16799.saddlePoint_rate_eq_neg_sq_mul_deriv_div`, and
    `Papers.arxiv_2408_16799.saddlePoint_legendre_of_envelope` prove the exact Legendre-inversion
    identities.

## Source & Attribution

- **Title**: *Replica Analysis for Ensemble Techniques in Variable Selection*
- **Author(s)**: Takashi Takahashi
- **Copyright**: Copyright © 2024 Takashi Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16799 (`arXiv:2408.16799`, `arXiv:2408.16799v1`); DOI: https://doi.org/10.7566/JPSJ.94.031011; J. Phys. Soc. Jpn. 94, 031011 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

All formalized theorems and counterexamples are proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_16799`.

- **Formalized results**:
  - Every mathematical definition, finite-system variational property, knockoff symmetry,
    two-level replica correlation identity, analytic continuation `(n_1, n_2) → (0, 0)`,
    compact-interval moment-method convergence theorem, single-body effective estimator,
    asymptotic TPR/FPR/FDR inequality, self-consistent equation system, noiseless Donoho–Tanner /
    Kabashima–Wadayama–Tanaka (KWT) reconstruction phase boundary, qualitative and quantitative
    SS vs. dKO phase-boundary comparison, and Appendix A generating-function / Legendre-duality
    derivation in `arXiv:2408.16799v1`.
  - Concrete intended-domain non-vacuity theorems (`exists_nontrivial_empiricalFDR_fin_two`,
    `exists_nontrivial_empiricalTPR_fin_two`, `exists_replicatedExpect_mul_ne`,
    `exists_nontrivial_ssSelfConsistent_witness`, `exists_satisfiesDKOSelfConsistentEqs_lam_zero`,
    `twoState_hasDerivAt_log_tildePartition_zero`) verifying that the main hypothesis bundles are
    jointly satisfiable on non-degenerate models.
  - Five compiled-source formula discrepancies documented with compiling Lean counterexamples
    and amended statements in `## Formalization Notes`.
- **Scope boundaries (non-formalized heuristic or empirical parts)**:
  - In Sections 3–4, the paper uses the statistical-physics replica trick and proportional
    thermodynamic limit (`N, M → ∞`, `M / N → α`) heuristically to pass from the finite-dimensional
    replicated system to the effective single-body saddle-point equations. Rather than asserting an
    unproved thermodynamic-limit saddle-point interchange, this formalization proves the exact
    finite-integer `K`-point correlation formulas and their `(n_1, n_2) → (0, 0)` limits
    (`ReplicaSystem.lean`), the compact-interval Weierstrass moment-method bridge
    (`tendsto_integral_comp_of_tendsto_moments_Icc`), and all properties of the resulting
    single-body descriptions, self-consistent equations, and phase boundaries directly on their
    canonical measure-theoretic carriers.
  - Section 4.3 (Fig. 2) and the finite-noise Monte Carlo power plots in Fig. 4 report numerical
    Glmnet simulations (`N = 128`) rather than analytical theorems, and are omitted.

## Module Map

| Source Section (`arXiv:2408.16799v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(11) | [`Setup.lean`](Papers/arxiv_2408_16799/Setup.lean) | `gaussBernoulliMeasure`, `linearResponse`, `trueSupport`, `selectedSupport`, `ssCost`, `convexOn_ssCost`, `exists_isMinOn_ssCost`, `tendsto_one_sub_one_sub_inv_pow`, `dkoCost`, `dkoCost_neg_knockoff`, `dkoCost_swap_coord`, `lcdStat`, `empiricalTPR`, `empiricalFDR`, `erratum_ssCost_sum_limit_ne` |
| Section 3, Eqs. (12)–(16) & Section 4 moment method, Eq. (17) | [`ReplicaSystem.lean`](Papers/arxiv_2408_16799/ReplicaSystem.lean) | `boltzmannWeight`, `partitionFunc`, `boltzmannDensity`, `tendsto_boltzmannMass_excess_zero`, `replicatedPartition`, `replicatedDensity`, `replicatedExpect_kPoint_sameOuter`, `replicatedExpect_kPoint_diffOuter`, `tendsto_replicatedPartitionReal`, `tendsto_replicaContSameOuter`, `tendsto_replicaContDiffOuter`, `tendsto_integral_comp_of_tendsto_moments_Icc`, `exists_replicatedExpect_mul_ne`, `erratum_kPoint_missing_partition_norm` |
| Section 4.1, Eqs. (18)–(24) | [`SingleBodySS.lean`](Papers/arxiv_2408_16799/SingleBodySS.lean) | `singleBodyCost`, `singleBodyEstimator`, `isMinOn_singleBodyCost_iff`, `ssLocalField`, `ssEffectiveEstimator`, `ssSelectionProb`, `ssSelectionProb_eq_gaussianQ_add`, `ssSelectionProb_strictMono_abs_mu`, `ssTPR`, `ssFPR`, `ssFDR`, `ssFPR_le_ssTPR`, `ssFDR_le_one_sub_rho`, `ssPoissonF1`, `ssPoissonF2`, `sq_ssPoissonF1_lt_ssPoissonF2` |
| Section 4.1, Eqs. (25)–(36) | [`MeanFieldSS.lean`](Papers/arxiv_2408_16799/MeanFieldSS.lean) | `SatisfiesSSSelfConsistentEqs`, `ssSelfConsistent_qHat_eq_mHat`, `ssSelfConsistent_mse_eq`, `ssSelfConsistent_qHat_mul_chi_eq`, `ssSelfConsistent_chi_mem_Icc`, `exists_ssSelfConsistent_lam_zero`, `exists_nontrivial_ssSelfConsistent_witness` |
| Section 4.2, Eqs. (37)–(46) & Section 5, Eqs. (63)–(65) | [`SingleBodyDKO.lean`](Papers/arxiv_2408_16799/SingleBodyDKO.lean) | `dkoLocalField`, `dkoKnockoffField`, `dkoEffectiveW`, `dkoEffectiveWtilde`, `integral_dkoEffectiveWtilde_eq_zero`, `map_dkoLocalField_null_eq_map_dkoKnockoffField`, `map_abs_dkoEffectiveW_pair_null_swap`, `measureReal_dkoNullLCD_gt_le_half`, `dkoSelectionProb`, `dkoTPR`, `dkoFPR`, `dkoFDR`, `vanillaKOTPR`, `vanillaKOFPR`, `vanillaKOFDR`, `vanillaKOFPR_le_half` |
| Section 4.2, Eqs. (47)–(62) | [`MeanFieldDKO.lean`](Papers/arxiv_2408_16799/MeanFieldDKO.lean) | `SatisfiesDKOSelfConsistentEqsSource`, `SatisfiesDKOSelfConsistentEqs`, `qHat_eq_of_satisfiesDKO`, `mse_nonneg_of_satisfiesDKO`, `qHat_mul_chi_eq_measureReal_of_satisfiesDKO`, `qTildeHat_mul_chiTilde_eq_two_mul_gaussianQ_of_satisfiesDKO`, `exists_satisfiesDKOSelfConsistentEqs_lam_zero`, `erratum_dko_mHat_underdetermined` |
| Section 5, Eqs. (66)–(68) & Fig. 3 | [`PhaseBoundary.lean`](Papers/arxiv_2408_16799/PhaseBoundary.lean) | `dtPhi`, `dtPhiDeriv`, `strictConvexOn_dtPhi`, `existsUnique_dtThreshold`, `dtThreshold`, `dtCriticalAlpha`, `dtCriticalAlpha_eq_kwt`, `gt_dtCriticalAlpha_iff_exists_kwt`, `dtCriticalAlpha_strictMono`, `dtCriticalAlpha_lt_two_mul_half`, `ssReconLimit`, `dkoReconLimit`, `ssReconLimit_strictAnti_muB`, `tendsto_ssReconLimit_atTop`, `exists_muB_ssReconLimit_lt_dkoReconLimit`, `ssReconLimit_two_lt_dkoReconLimit_half`, `dkoReconLimit_lt_ssReconLimit_one_half`, `erratum_eq768_rhs_neg` |
| Appendix A, Eqs. (A.1)–(A.10) | [`GeneratingFunction.lean`](Papers/arxiv_2408_16799/GeneratingFunction.lean) | `freeEnergyDensity`, `freeEnergyGenFunc`, `convexOn_freeEnergyGenFunc`, `hasDerivAt_freeEnergyGenFunc_zero`, `rateLegendreDual`, `saddlePoint_rate_eq`, `saddlePoint_rate_eq_neg_sq_mul_deriv_div`, `saddlePoint_legendre_of_envelope`, `freeEnergyGenFunc_eq_rpow`, `tildePartition`, `integral_freeEnergyGenFunc_eq_div_mul_deriv_log_tildePartition`, `erratum_rateFunction_legendre_ne` |
