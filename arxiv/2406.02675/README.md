# On Perturbation Around Closed Exclusion Processes (`arXiv:2406.02675v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masataka Watanabe, *On perturbation around closed exclusion processes*,
`arXiv:2406.02675v3` (SciPost Phys. 17, 092 (2024)).

## Formalization Notes

Paper: Masataka Watanabe, *On perturbation around closed exclusion processes*, `arXiv:2406.02675v3`
(SciPost Phys. 17, 092 (2024), DOI: `10.21468/SciPostPhys.17.3.092`).

### 1. Note

#### Item 1: Boundary factors at $i = 1$ and $N = L$ in the $q = 0$ open ASEP-LK Pochhammer formula (Section 4.2, eq. (4.24))

- **Location in `arXiv:2406.02675v3`**: Section 4.2 (*Phase diagram of the open ASEP-LK*), p. 11,
  display equation (4.24) (`scipost.tex`, line 1457).
- **Source statement**: For the open ASEP-LK with adsorption rates
  $(\alpha_1, \dots, \alpha_L) = (\alpha, a, \dots, a, 0)$ and desorption rates
  $(\beta_1, \dots, \beta_L) = (0, b, \dots, b, \beta)$ at $q = 0$, display equation (4.24) writes
  the $N$-particle sector weight $p_N = \prod_{i=1}^N \frac{A_L - A_{i-1}}{B_i}$ in terms of the
  rising Pochhammer symbol $(x)_n = \prod_{k=0}^{n-1} (x + k)$ as
  $$p_N = \left(-\frac{a}{b}\right)^N \frac{\left(-L - \frac{\alpha}{a} + 1\right)_N}{\left(\frac{\beta}{b}\right)_N}.$$
- **Mathematical note**: From equations (4.22)–(4.23),
  $$A_k = \frac{a(k - 1) + a q^k + (\alpha - a) q^{L - k} + (a - \alpha - a k) q^L}{1 - q^L}, \qquad B_k = \frac{b(k - 1) + \beta + (b - \beta) q^k - b q^{L - k} + (b - b k) q^L}{1 - q^L}.$$
  At $q = 0$ and $L \ge 2$, the term $a q^k$ vanishes for interior indices $1 \le k \le L - 1$,
  giving $A_k = a(k - 1)$ and hence
  $A_L - A_{i-1} = \alpha + a(L - 2) - a(i - 2) = \alpha + a(L - i) = (-a)\left(-L - \frac{\alpha}{a} + 1 + (i - 1)\right)$
  for all $2 \le i \le L$, while $B_i = \beta + b(i - 1)$ for $1 \le i \le L - 1$. At the boundary
  index $i = 1$ ($k = i - 1 = 0$), however, $q^0 = 1$ gives $A_0 = 0$ (consistent with equation
  (3.5)), so the $i = 1$ numerator factor is $A_L - A_0 = \alpha + a(L - 2)$ rather than
  $\alpha + a(L - 1)$. Likewise, at the top boundary $i = L$, $q^{L - L} = q^0 = 1$ gives
  $B_L = \beta + b(L - 2)$ rather than $\beta + b(L - 1)$. Consequently, at $q = 0$, $p_N$ carries
  the constant $i = 1$ boundary prefactor $\frac{\alpha + a(L - 2)}{\alpha + a(L - 1)}$ for
  $1 \le N \le L - 1$:
  $$p_N = \frac{\alpha + a(L - 2)}{\alpha + a(L - 1)} \left(-\frac{a}{b}\right)^N \frac{\left(-L - \frac{\alpha}{a} + 1\right)_N}{\left(\frac{\beta}{b}\right)_N},$$
  and at $N = L$ it carries the additional top-boundary factor
  $\frac{\beta + b(L - 1)}{\beta + b(L - 2)}$:
  $$p_L = \frac{\alpha + a(L - 2)}{\alpha + a(L - 1)} \frac{\beta + b(L - 1)}{\beta + b(L - 2)} \left(-\frac{a}{b}\right)^L \frac{\left(-L - \frac{\alpha}{a} + 1\right)_L}{\left(\frac{\beta}{b}\right)_L}.$$
  Because the $i = 1$ prefactor is independent of $N$ for $1 \le N \le L - 1$, it cancels
  identically in every interior consecutive ratio
  $\frac{p_{N+1}}{p_N} = \frac{\alpha + a(L - N - 1)}{\beta + b N}$ ($1 \le N \le L - 2$), leaving
  the asymptotic ratio in equation (4.26), the domain-wall position $x_d$ in equation (4.27), and
  the resulting phase diagram completely unchanged.
- **Lean counterexample and amended statements**:
  - Counterexample at $L = 3, N = 1, q = 0, \alpha = a = b = \beta = 1$ (where
    $p_1 = (A_3 - A_0) / B_1 = 2$ while the unadjusted Pochhammer formula gives $3$):
    `Papers.arxiv_2406_02675.openASEPLK_sectorWeight_zero_counterexample` in
    `Papers/arxiv_2406_02675/PhaseDiagram.lean`.
  - Repaired Pochhammer representations (using Mathlib's `ascPochhammer`) for $1 \le N \le L - 1$
    and $N = L$:
    `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_eq_mul_prod`,
    `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_eq_ascPochhammer`, and
    `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_top_eq_ascPochhammer` in
    `Papers/arxiv_2406_02675/PhaseDiagram.lean`.
  - Cancellation of the boundary prefactor in the interior step relation ($1 \le N \le L - 2$):
    `Papers.arxiv_2406_02675.sectorWeight_openASEPLK_zero_succ` in
    `Papers/arxiv_2406_02675/PhaseDiagram.lean`.

### 2. Minor Typographical Conventions Handled in Formalization

- **Section 3, Proof of Theorem 1, eq. (3.21) (`arXiv:2406.02675v3`, p. 6, `scipost.tex` line 888)**:
  In the $i = N + 1$ paragraph following $H\lvert S_{N+1}\rangle\big|_{W_N}$ in equation (3.20),
  the left-hand side of equation (3.21) is printed as $\langle L_N \vert H \vert S_N \rangle = B_{N+1}$
  before being substituted as $\langle L_N \vert H \vert S_{N+1} \rangle = B_{N+1}$ into the
  recursion relation (3.22). This is formalized with the intended index $N + 1$ in
  `Papers.arxiv_2406_02675.stateInner_leftSectorVec_adDesorpGenerator_succ`.
- **Section 4.1, eq. (4.15) (`arXiv:2406.02675v3`, p. 9, `scipost.tex` line 1336)**:
  On the right-hand side of $\sum_{N=0}^L (\alpha / \beta)^N \binom{L}{N}_q =
  {}_2\phi_0(q^{-L}, 0; \emptyset; q, (\alpha / \beta) q^L)$, the summation index symbol $N$ is
  printed in place of the lattice length $L$ in $q^{-L}$ and $q^L$. This is formalized with $L$ in
  `Papers.arxiv_2406_02675.sum_pow_mul_qBinom_eq_basicHypergeom`.

## Source & Attribution

- **Title**: *On perturbation around closed exclusion processes*
- **Author(s)**: Masataka Watanabe
- **Copyright**: Copyright © 2024 Masataka Watanabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02675 (`arXiv:2406.02675v3`); DOI: https://doi.org/10.21468/SciPostPhys.17.3.092; SciPost Phys. 17, 092 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero
unproved conjecture hypotheses. Every mathematical section of `arXiv:2406.02675v3` (Sections 2, 3,
4.1, 4.2, and Appendix A) is formalized. Figures 1 and 3 are illustrative numerical $L = 100$
plots, while Figures 2 and 4 are phase-diagram schematics whose phase regions and bulk-density
limits are proved analytically.

## Section-to-Module Mapping

| Paper section (`arXiv:2406.02675v3`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2: Configurations, state space $V = \bigoplus_{N=0}^L W_N$, particle-number conserving Markov operators $M_0$, adsorption/desorption perturbation $H = \sum_{i=1}^L h_i$, closed ASEP and open ASEP(-LK) operators | `Papers/arxiv_2406_02675/Defs.lean` | `Config`, `configEquivFinset`, `StateSpace`, `basisKet`, `stateInner`, `totalProb`, `siteOccupation`, `sectorFinset`, `projSector`, `sectorSubmodule`, `leftSectorVec`, `IsParticleConservingMarkov`, `IsSectorStationaryFamily`, `siteAdDesorpOp`, `adDesorpGenerator`, `perturbedMarkov`, `sectorAdsorptionRate`, `sectorDesorptionRate`, `sectorWeight`, `leadingStationaryState`, `asepBondOp`, `closedASEPGenerator`, `asepExponent`, `asepUnnormWeight`, `closedASEPStationary`, `openASEPLKAlpha`, `openASEPLKBeta` |
| Section 2.2 (eqs. (2.6)–(2.9)): Closed ASEP particle-number conservation, Bethe-ansatz stationarity $M_0 \lvert S_N \rangle = 0$, $q$-binomial normalization, and Sato–Nishinari homogeneous Langmuir kinetics formula | `Papers/arxiv_2406_02675/ClosedASEP.lean` | `closedASEPGenerator_isParticleConservingMarkov`, `asepBondOp_closedASEPStationary`, `closedASEPGenerator_closedASEPStationary`, `sum_asepUnnormWeight_eq_qBinom`, `closedASEPStationary_isSectorStationaryFamily`, `closedASEPStationary_isSectorStationaryFamily_of_nonneg`, `closedASEP_sectorWeight_homogeneous`, `closedASEP_leadingStationaryState_homogeneous` |
| Section 3 (Theorem 1, Corollary 1, eqs. (3.1)–(3.24)): Degenerate perturbation theory, sector projections $H \lvert S_M \rangle\big|_{W_N}$, left overlaps $\langle L_N \vert H \vert S_M \rangle$, three-term and two-term recursions, uniqueness and first-order correction, and homogeneous specialization | `Papers/arxiv_2406_02675/PerturbationTheory.lean` | `sum_projSector_eq_self`, `totalProb_adDesorpGenerator_eq_zero`, `IsParticleConservingMarkov.totalProb_perturbedMarkov_eq_zero`, `sectorAdsorptionRate_zero`, `sectorDesorptionRate_zero`, `sectorAdsorptionRate_top`, `sectorDesorptionRate_top`, `projSector_adDesorpGenerator_pred`, `stateInner_leftSectorVec_adDesorpGenerator_pred`, `projSector_adDesorpGenerator_self`, `stateInner_leftSectorVec_adDesorpGenerator_self`, `projSector_adDesorpGenerator_succ`, `stateInner_leftSectorVec_adDesorpGenerator_succ`, `stateInner_leftSectorVec_adDesorpGenerator_sum_interior`, `forall_stateInner_adDesorpGenerator_eq_zero_iff_recursion`, `stationary_leadingStationaryState`, `totalProb_leadingStationaryState`, `stateInner_leftSectorVec_adDesorpGenerator_leadingStationaryState`, `eq_leadingStationaryState_of_secular`, `exists_firstOrderCorrection_leadingStationaryState`, `sectorWeight_homogeneous`, `sum_sectorWeight_homogeneous`, `leadingStationaryState_homogeneous` |
| Section 3 (Theorem 1 full $\epsilon \to 0$ expansion, eq. (3.1)) & Section 4 (eq. (4.10)): Exact stationary state $\lvert S(\epsilon) \rangle = \lvert S \rangle + O(\epsilon)$ for small $\epsilon \ne 0$, closed ASEP kernel characterization, instantiations for homogeneous LK, open ASEP, and open ASEP-LK, and four-sector $B_N$ decomposition | `Papers/arxiv_2406_02675/PerturbationExpansion.lean` | `existsUnique_stationary_perturbedMarkov_isBigO`, `ker_closedASEPGenerator_eq_span`, `closedASEP_homogeneous_perturbed_stationary`, `openASEP_perturbed_stationary`, `openASEPLK_sectorDesorptionRate_pos`, `openASEPLK_sectorWeight_nonneg`, `openASEPLK_sum_sectorWeight_pos`, `openASEPLK_perturbed_stationary`, `sectorDesorptionRate_eq_sum_boundarySectorRate`, `boundarySectorRate_closedASEP_openASEPLKBeta` |
| Section 4 & 4.1 (eqs. (4.1)–(4.16), (4.22)–(4.23)): Four-sector boundary decomposition $A_N = A_N^{0,0} + A_N^{0,1} + A_N^{1,0} + A_N^{1,1}$, general-$q$ open ASEP(-LK) rates $A_N, B_N$, open ASEP weights $p_N = (\alpha/\beta)^N \binom{L}{N}_q$, leading-order stationary state, and ${}_2\phi_0$ partition function | `Papers/arxiv_2406_02675/ClosedASEP.lean` | `siteOccupation_zero_closedASEPStationary`, `siteOccupation_last_closedASEPStationary`, `boundarySectorRate`, `sectorAdsorptionRate_four_sector_split`, `boundarySectorRate_closedASEP_openASEPLKAlpha`, `openASEPLKFull_sectorAdsorptionRate`, `openASEPLKFull_sectorDesorptionRate`, `openASEPLK_sectorAdsorptionRate`, `openASEPLK_sectorDesorptionRate`, `openASEP_sectorAdsorptionRate`, `openASEP_sectorDesorptionRate`, `openASEP_sectorWeight`, `openASEP_leadingStationaryState`, `openASEP_leadingStationaryState_apply`, `sum_pow_mul_qBinom_eq_basicHypergeom` |
| Section 4.1–4.2 (eqs. (4.17)–(4.24), (4.26)–(4.27)): TASEP ($q = 0$) step configuration, finite-lattice open ASEP density, open ASEP-LK `ascPochhammer` formulas at $q = 0$ (with boundary factors and counterexample), asymptotic rate ratio, domain-wall position $x_d$, and phase boundaries | `Papers/arxiv_2406_02675/PhaseDiagram.lean` | `rightStepConfig`, `asepExponent_eq_zero_iff`, `closedASEPStationary_zero_eq_basisKet`, `siteOccupation_closedASEPStationary_zero`, `siteOccupation_openASEP_zero_eq_div_sum`, `siteOccupation_openASEP_zero`, `siteOccupation_openASEP_zero_of_eq`, `openASEPDensityZero`, `tendsto_openASEPDensityZero_*`, `sectorWeight_openASEPLK_zero_eq_mul_prod`, `sectorWeight_openASEPLK_zero_eq_ascPochhammer`, `sectorWeight_openASEPLK_zero_top_eq_ascPochhammer`, `sectorWeight_openASEPLK_zero_succ`, `openASEPLK_sectorWeight_zero_counterexample`, `openASEPLKAsymptoticRatio`, `domainWallPos`, `tendsto_openASEPLK_sectorRate_stepRatio`, `openASEPLKAsymptoticRatio_lt_one_iff`, `openASEPLKAsymptoticRatio_eq_one_iff`, `one_lt_openASEPLKAsymptoticRatio_iff`, `one_lt_domainWallPos_iff`, `domainWallPos_mem_Ioo_iff`, `domainWallPos_lt_zero_iff` |
| Section 4.1 (eqs. (4.19)–(4.21), Figures 1–2) & Section 4.2 (eq. (4.26)): Direct `siteOccupation` limits on `leadingStationaryState` for the $q = 0$ open ASEP, general-$q$ ($0 \le q < 1$) closed ASEP kink-localization and reflection symmetry, and consecutive weight-ratio $O(L^{-1})$ expansion | `Papers/arxiv_2406_02675/KinkLocalization.lean` | `tendsto_siteOccupation_openASEP_zero_lowDensity_boundary`, `tendsto_siteOccupation_openASEP_zero_lowDensity_bulk`, `tendsto_siteOccupation_openASEP_zero_coexistence`, `tendsto_siteOccupation_openASEP_zero_highDensity_boundary`, `tendsto_siteOccupation_openASEP_zero_highDensity_bulk`, `siteOccupation_closedASEPStationary_le`, `one_sub_siteOccupation_closedASEPStationary`, `one_sub_siteOccupation_closedASEPStationary_le`, `siteOccupation_leadingStationaryState_eq_sum_div`, `openASEPLK_sectorWeight_pos`, `openASEPLK_sectorWeight_pos_of_pos`, `tendsto_openASEPLK_weight_stepRatio`, `openASEPLK_weight_stepRatio_sub_isBigO` |
| Section 4.2 (eqs. (4.25)–(4.27), Figures 3–4): Cumulative sector-weight tail ratio limits and genuine bulk `siteOccupation` thermodynamic limits of `leadingStationaryState` for all $0 \le q < 1$ across the low-density, domain-wall, and high-density phases | `Papers/arxiv_2406_02675/ThermodynamicLimit.lean` | `tendsto_openASEPLK_tailRatio_of_lt_domainWallPos`, `tendsto_openASEPLK_tailRatio_of_domainWallPos_lt`, `tendsto_siteOccupation_openASEPLK_of_lt_domainWallPos`, `tendsto_siteOccupation_openASEPLK_of_domainWallPos_lt`, `tendsto_siteOccupation_openASEPLK_lowDensity`, `tendsto_siteOccupation_openASEPLK_highDensity` |
| Appendix A (eq. (A.1)): Effective birth-death Markov matrix on particle-number sectors $0, \dots, L$ | `Papers/arxiv_2406_02675/PerturbationTheory.lean` | `effectiveSectorMatrix`, `effectiveSectorMatrix_subDiagonal`, `effectiveSectorMatrix_diag`, `effectiveSectorMatrix_superDiagonal`, `effectiveSectorMatrix_eq_zero_of_ne`, `sum_col_effectiveSectorMatrix_eq_zero`, `mulVec_effectiveSectorMatrix_comp_eq_zero_iff`, `mulVec_effectiveSectorMatrix_eq_zero_iff` |
