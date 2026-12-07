# Application of Haldane's Statistical Correlation Theory in Classical Systems (`arXiv:2406.14327v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, and equilibrium relations in
Projesh Kumar Roy, *Application of Haldane's statistical correlation theory in classical systems*
(`arXiv:2406.14327v3`, compiled from `CFES_part2.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`CFES_part2.tex` of Projesh Kumar Roy, *Application of Haldane's
statistical correlation theory in classical systems* (`arXiv:2406.14327v3`), together with their
compiling Lean 4 counterexamples on canonical carriers in
`Papers/arxiv_2406_14327/ErrataCounterexamples.lean` and adjusted formulations across the formalization.

### 1. Deviation Functional $\sigma_m$ vs. Higher-Order Statistical Central Moments (`CFES_part2.tex`, `eqn:std_dev`, lines 94–99)

- **Compiled source statement**: Section 2 (`sect:zero_moment_theorem`, lines 94–99) refers to
  $$\sigma_m = \frac{\sum_k n_{jk}^m}{g_j} - \left(\frac{\sum_k n_{jk}}{g_j}\right)^m$$
  as the higher-order central moments ($m \ge 2$) of the degenerate-state occupation distribution.
- **Note**: For $m = 2$, $\mathbb{E}[X^2] - (\mathbb{E}[X])^2$ equals the statistical variance
  $\mathbb{E}[(X - \mathbb{E}[X])^2]$, and under uniform equal-a-priori occupation $n_{jk} = n_j / g_j$
  both $\sigma_m$ and $\mathbb{E}[(X - \mathbb{E}[X])^m]$ vanish for all $m \ge 1$. For general
  non-uniform state occupations at $m \ge 3$, however, $\mathbb{E}[X^m] - (\mathbb{E}[X])^m$ differs
  from the statistical $m$-th central moment $\mathbb{E}[(X - \mathbb{E}[X])^m]$.
- **Counterexample and formalization**: `erratum_centralMoment_vs_probCentralMoment` (`ErrataCounterexamples.lean`)
  evaluates `nState = ![0, 2]` under the uniform probability measure $\mu$ on `Fin 2`, where
  `ProbabilityTheory.centralMoment nState 3 μ = 0` while `centralMoment nState 3 = 3 ≠ 0`.
  `erratum_centralMoment_two_eq_probCentralMoment` proves exact agreement at $m = 2$, and
  `equalAPriori_centralMoment_eq_zero` / `centralMoment_eq_zero_iff` (`NonlinearHaldane.lean`) prove
  the zero-moment and power-sum equivalence properties used in Section 2 directly for $\sigma_m$.

### 2. Non-Integer Exponents in `eqn:std_dev_summand` (`CFES_part2.tex`, lines 108 and 175)

- **Compiled source statement**: Line 108 (repeated at line 175) states that $m$ has to be an
  integer in order to satisfy the equal-a-priori power-sum identity
  $$\sum_k n_{jk}^m = \frac{n_j^m}{g_j^{m-1}}.$$
- **Note**: When $n_{jk} = n_j / g_j$ with $g_j > 0$ and $n_j > 0$ (or $m > 0$ and
  $n_j \ge 0$), summing $g_j$ identical terms $(n_j / g_j)^m$ yields $g_j (n_j / g_j)^m = n_j^m / g_j^{m-1}$
  for every real exponent $m \in \mathbb{R}$, not solely integers (integrality of $m$ enters instead
  when indexing discrete power-series expansions).
- **Counterexample and formalization**: `erratum_noninteger_exponent_satisfies_summand` (`ErrataCounterexamples.lean`)
  verifies at $r = 1/2 \notin \mathbb{Z}$, $g_0 = 4$, $n_0 = 9$ ($n_{0k} = 9/4$) that both sides
  equal $6$, and `equalAPriori_sum_rpow_eq` (`NonlinearHaldane.lean`) proves the identity for general
  real exponents $r \in \mathbb{R}$.

### 3. Regime Conditions for Maximal Linear Correlation at $m = 1$ (`CFES_part2.tex`, line 115)

- **Compiled source statement**: Line 115 states without qualification that the linear correlation
  case ($m = 1$) exerts a maximum correlation effect on $g_i$.
- **Note**: Comparing $\tilde{g}_i(m) = g_i - \sum_j \gamma_{ij} n_j (n_j / g_j)^{m-1}$ with
  $\tilde{g}_i(1) = g_i - \sum_j \gamma_{ij} n_j$, the inequality $\tilde{g}_i(1) \le \tilde{g}_i(m)$
  ($m \ge 1$) holds when $0 \le n_j \le g_j$ and $\gamma_{ij} \ge 0$, but reverses if either
  $n_j > g_j$ with $\gamma_{ij} > 0$ or $0 < n_j < g_j$ with attractive coupling $\gamma_{ij} < 0$.
- **Counterexample and formalization**: `erratum_linear_not_maximal_overpopulated` ($g = 2, n = 4, \gamma = 1$,
  giving $\tilde{g}(2) = -6 < -2 = \tilde{g}(1)$) and `erratum_linear_not_maximal_attractive`
  ($g = 4, n = 1, \gamma = -1$, giving $\tilde{g}(2) = 17/4 < 5 = \tilde{g}(1)$) witness both
  reversals, and `nonlinearHaldaneDegeneracy_le_linear` (`NonlinearHaldane.lean`) proves the sharp
  inequality under $1 \le m$, $0 < g_j$, $0 \le n_j \le g_j$, and $0 \le \gamma_{ij}$.

### 4. Omitted Off-Diagonal Cross-Derivative Terms in `eqn:maxent` (`CFES_part2.tex`, lines 134–138)

- **Compiled source statement**: Differentiating $\ln W_{\mathrm{MB}}$ with respect to $\nu_i$
  for general correlation couplings $\gamma_{ij}$ is written in `eqn:maxent` as
  $$\frac{\partial \ln W_{\mathrm{MB}}}{\partial \nu_i} = \frac{\partial \ln W_{\mathrm{MB}}^{\mathrm{id}}}{\partial \nu_i} + \ln\left\{1 - \frac{1}{g_i}\sum_j \gamma_{ij}\frac{\nu_j^m}{g_j^{m-1}}\right\} - \frac{m \gamma_{ii} \nu_i^m / g_i^{m-1}}{g_i - \sum_j \gamma_{ij}(\nu_j^m / g_j^{m-1})}.$$
- **Note**: In $\ln W_{\mathrm{MB}} = \ln W_{\mathrm{MB}}^{\mathrm{id}} + \sum_k \nu_k \ln(\tilde{g}_k / g_k)$,
  every summand $k$ with $\gamma_{ki} \neq 0$ depends on $\nu_i$, so the exact partial derivative
  contains the full column sum $-\sum_k \nu_k \frac{m \gamma_{ki} \nu_i^{m-1} / g_i^{m-1}}{\tilde{g}_k}$
  rather than only the diagonal $k = i$ term.
- **Counterexample and formalization**: `erratum_maxent_counterexample` (`ErrataCounterexamples.lean`)
  constructs a dilute two-level system ($g_0 = g_1 = 10$, $\nu_0 = \nu_1 = 1$, $m = 1$,
  $\gamma_{10} = 1$, and $\gamma_{00} = \gamma_{01} = \gamma_{11} = 0$) where the exact derivative
  of `stirlingLogModifiedMB` at $i = 0$ differs from `claimedMaxEntLogDeriv` by $-1/9 \neq 0$.
  `hasDerivAt_stirlingLogModifiedMB_general`, `hasDerivAt_stirlingLogModifiedMB_diag`
  (`SelfCorrelatingCFES.lean`), and `erratum_maxent_repair` prove the exact general formula and show
  that `eqn:maxent` holds verbatim whenever $\gamma_{ki} = 0$ for all $k \neq i$ (in particular for
  diagonal self-correlation $\gamma_{ij} = \gamma \delta_{ij}$).

### 5. Divergence Sign at $m = -1$ as $n_i \to 0^+$ (`CFES_part2.tex`, line 175)

- **Compiled source statement**: In Section 3 (`sect:self_corr`, line 175), following the repulsive
  coupling discussion ($\gamma > 0$) in `eqn:max_occupancy`, the text states that for $m = -1$,
  $\tilde{g}_i \to \infty$ as $n_i \to 0$.
- **Note**: At $m = -1$, `eqn:nonlinear_haldane_modified` evaluates to
  $\tilde{g}_i = g_i - \gamma g_i^2 / n_i$. In the repulsive regime $\gamma > 0$ with $g_i > 0$,
  $\tilde{g}_i \to -\infty$ as $n_i \to 0^+$, whereas $\tilde{g}_i \to +\infty$ holds in the
  attractive regime $\gamma < 0$.
- **Counterexample and formalization**: `erratum_m_neg_one_neg_witness` and `erratum_m_neg_one_tendsto_atBot`
  (`ErrataCounterexamples.lean`) prove for $g_i = 1, \gamma = 1$ that $\tilde{g}_i(x) = 1 - 1/x < -100$
  for $0 < x < 1/101$ and $\tilde{g}_i(x) \to -\infty$ (`Filter.atBot`) as $x \to 0^+$, while
  `erratum_m_neg_one_attractive_tendsto_atTop` (and `unphysical_m_neg_one_tendsto_atTop` in
  `SelfCorrelatingCFES.lean`) prove $\tilde{g}_i(x) \to +\infty$ (`Filter.atTop`) when $\gamma < 0$.

### 6. Coupling Normalization for Dilute FD/BE Recovery at $m = 1$ and $m = 0$ MB Shift (`CFES_part2.tex`, line 175)

- **Compiled source statement**: Line 175 identifies the Fermi-Dirac and Bose-Einstein specializations
  of `eqn:CFES` ($n_i = g_i e^{-(\alpha+\beta\epsilon_i)}\{1 - (m+1)\gamma (n_i^m / g_i^m)\}$) as
  $(m = 1, \gamma = 1)$ and $(m = 1, \gamma = -1)$, and states that $m = 0$ in `eqn:CFES` produces
  traditional MB statistics.
- **Note**: Because of the factor $(m + 1) = 2$ at $m = 1$, setting $\gamma = \pm 1$ produces
  $1 \mp 2(n_i / g_i)$ (with maximum occupancy $n_c = 1/2$ at $\gamma = 1$), whereas the standard
  first-order dilute FD/BE expansions $1 \mp n_i / g_i$ (and Pauli bound $n_c = 1$) correspond to
  $\gamma = \pm 1/2$. Likewise, at $m = 0$, `eqn:CFES` gives $n_i = g_i (1 - \gamma) e^{-(\alpha+\beta\epsilon_i)}$,
  which recovers positive MB statistics for $\gamma < 1$ via the chemical-potential shift
  $\alpha' = \alpha - \ln(1 - \gamma)$.
- **Counterexample and formalization**: `erratum_fd_be_factor_of_two` (`ErrataCounterexamples.lean`) verifies
  `maxOccupancy 1 1 = 1/2` vs. `maxOccupancy (1/2) 1 = 1`, while `specialCases_mb_fd_be` and
  `mb_recovery_m_zero` (`SelfCorrelatingCFES.lean`) record both the $\gamma = \pm 1$ and
  $\gamma = \pm 1/2$ branches and the $\gamma < 1$ MB shift at $m = 0$.

### 7. Free-Index Collision in `eqn:power_series_corr` and `eqn:power_series_corr_modified` (`CFES_part2.tex`, lines 186 and 193)

- **Compiled source statement**: Equations `eqn:power_series_corr` and `eqn:power_series_corr_modified`
  write $\tilde{g}_j = g_j$ on the left-hand side while summing over $j$ with coupling $\gamma_{ij}$
  on the right-hand side:
  $$\tilde{g}_j = g_j - \sum_j \gamma_{ij} \left(\sum_{l=0}^{\infty} b_l \frac{n_j^l}{g_j^{l-1}}\right).$$
- **Discrepancy & Repair**: Matching the free row index $i$ on $\gamma_{ij}$ (as in `eqn:haldane` and
  `eqn:nonlinear_haldane_modified`), the left-hand side is $\tilde{g}_i = g_i - \sum_j \dots \gamma_{ij} \dots$.
  `erratum_powerSeries_index_distinction` and `erratum_powerSeries_index_repair`
  (`ErrataCounterexamples.lean`) exhibit a two-level separation witness ($1 \neq 2$) and the index
  repair.

### 8. Negative-Exponent Elimination (`CFES_part2.tex`, line 198) and $b_l \to 0$ Condition (`CFES_part2.tex`, line 212)

- **Compiled source statements**:
  1. Line 198 states that elimination of the $k$-summand via equal-a-priori occupation is not
     possible for power-series expansions with $l < 0$.
  2. Line 212 states that for $\gamma > 0$ obeying `eqn:max_occupancy_power_series`
     ($0 \le \sum_{l=0}^\infty (l+1) b_l n_c^l \le 1/\gamma^+$), the coefficients must satisfy
     $b_l \to 0$ as $l \to \infty$.
- **Discrepancies**:
  1. For strictly positive level populations $n_j \neq 0$ and $g_j > 0$, equal-a-priori occupation
     $n_{jk} = n_j / g_j$ eliminates the $k$-summand term-by-term for $l < 0$ just as for $l \ge 0$;
     the obstruction for $l < 0$ is instead the pole singularity at zero occupancy $n_j \to 0^+$.
  2. When $0 < n_c < 1$, convergence of $\sum_{l=0}^\infty (l+1) b_l n_c^l \le 1/\gamma^+$ does not
     force $b_l \to 0$ (for instance, in the paper's exponential model with $e^{-1} < \gamma < 1$,
     $n_c = \ln(1/\gamma) < 1$); $b_l \to 0$ is guaranteed when $n_c \ge 1$.
- **Counterexample and formalization**: `erratum_neg_exponent_eliminates_when_pos`
  (`ErrataCounterexamples.lean`), `powerSeriesNegStateDegeneracy_eq_modified`, and
  `powerSeriesNegDegeneracy_singular_at_zero` (`ExtendedModels.lean`) prove both the $n_j \neq 0$
  algebraic reduction and the $n_j \to 0^+$ divergence to $-\infty$.
  `erratum_coeff_not_tendsto_zero_lt_one` (`ErrataCounterexamples.lean`) proves that $b_l = 1$,
  $n_c = 1/2$, $\gamma = 1/4 > 0$ satisfies $\sum_{l=0}^\infty (l+1) b_l n_c^l = 4 = 1/\gamma$ while
  $b_l \not\to 0$, and `powerSeries_coeff_tendsto_zero` (`ExtendedModels.lean`) proves $b_l \to 0$
  under the sharp condition $n_c \ge 1$.

## Source & Attribution

- **Title**: *Application of Haldane's statistical correlation theory in classical systems*
- **Author(s)**: Projesh Kumar Roy
- **Copyright**: Copyright © 2025 Projesh Kumar Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14327 (`arXiv:2406.14327v3`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Coverage**: Covers the equations (`eqn:haldane` through
  `eqn:exponential_distribution`) and analytical derivations in Sections 1–4 of
  `CFES_part2.tex`:
  - Section 1 (Introduction): linear Haldane statistical correlation (`eqn:haldane`), CFES
    constraint functional $S_a$ with $S_0 = \sum_i g_i$ (`eqn:constraint`), original dilute CFES
    distribution (`eqn:orig_CFES`), and the algebraic Bose–Einstein to Maxwell–Boltzmann entropy
    bridge expression cited from `Roy_PhysRevE_2022`.
  - Section 2 (`sect:zero_moment_theorem`): state-resolved non-linear Haldane degeneracy
    (`eqn:nonlinear_haldane`), vanishing of $\sigma_m$ under equal-a-priori uniform state
    occupation (`eqn:std_dev`), elimination of degenerate-state sums for natural, integer, and
    real exponents (`eqn:std_dev_summand`, `eqn:nonlinear_haldane_modified`), recovery of linear
    Haldane correlation at $m = 1$, and maximal linear correlation bounds under repulsive
    couplings and $0 \le n_j \le g_j$.
  - Section 3 (`sect:self_corr`): correlation-modified Maxwell–Boltzmann microstate counting
    (`eqn:microstates_modified`), Stirling log-factorial asymptotics and continuous ideal entropy
    derivatives, variational MaxEnt Lagrangian derivatives (`eqn:maxent`), exact stationarity and
    quantitative first-order dilute CFES Taylor bounds (`eqn:CFES_modified`, `eqn:CFES`),
    retrospective MaxEnt derivation from $S_m$ (`eqn:constraint_new`), maximum single-state
    occupancy (`eqn:max_occupancy`), physicality limits at $m = -1$ and $m = 0$, Maxwell–Boltzmann
    recovery at $m = -1$, $m = 0$ ($\gamma < 1$), and $m \to \infty$, and MB/FD/BE specializations.
  - Section 4 (`sect:extended`): power-series non-linear Haldane models (`eqn:power_series_corr`,
    `eqn:power_series_corr_modified`) for general coefficient sequences including $b_0 \neq 0$,
    negative-exponent Laurent reduction and zero-occupancy singularity, term-by-term series
    differentiation and MaxEnt derivation of `eqn:power_series_corr_distribution`, maximum
    occupancy bounds (`eqn:max_occupancy_power_series`), coefficient decay $b_l \to 0$ for
    $n_c \ge 1$, and the exponential specialization $b_l = 1/(l+1)!$ with dilute error bounds and
    $\gamma (1 + n_i / g_i) < 1 \Rightarrow \gamma < 1$ (`eqn:exponential_distribution`).
- **Source Discrepancies**: Statement discrepancies in `CFES_part2.tex` (the $\sigma_m$ vs.
  central-moment name for $m \ge 3$, real-exponent validity of `eqn:std_dev_summand`, dilute /
  repulsive conditions in line 115, off-diagonal cross-derivatives in `eqn:maxent`, $m = -1$
  divergence sign and $m = 1$ FD/BE coupling factor of 2 in line 175, free-index collision in
  `eqn:power_series_corr*`, negative-power reduction vs. zero-occupancy singularity in line 198,
  and the $n_c \ge 1$ condition for $b_l \to 0$ in line 212) are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes` and
  `Papers/arxiv_2406_14327/ErrataCounterexamples.lean`.

## Module Map

- `Papers/arxiv_2406_14327.lean`: root re-export module for `Papers.arxiv_2406_14327`.
- `Papers/arxiv_2406_14327/Defs.lean`: core definitions and `@[simp]` evaluation lemmas for all
  models in Sections 1–4.
- `Papers/arxiv_2406_14327/NonlinearHaldane.lean`: Section 1 bridge identities and Section 2
  equal-a-priori moment and degeneracy reduction theorems.
- `Papers/arxiv_2406_14327/SelfCorrelatingCFES.lean`: Section 3 microstate counting, Stirling and
  MaxEnt Lagrangian derivatives, dilute CFES limits, maximum occupancy bounds, and exponent limits.
- `Papers/arxiv_2406_14327/ExtendedModels.lean`: Section 4 power-series correlation models,
  negative-exponent analysis, term-by-term differentiation, occupancy bounds, and exponential
  specialization.
- `Papers/arxiv_2406_14327/ErrataCounterexamples.lean`: compiling counterexamples and sharp
  repairs for the compiled-source discrepancies listed in `## Formalization Notes`.
