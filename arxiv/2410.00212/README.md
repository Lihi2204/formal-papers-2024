# Transient subtraction: A control variate method for computing transport coefficients

Lean 4 formalization of Pierre Monmarché, Renato Spacek, and Gabriel Stoltz, *Transient subtraction: A control variate method for computing transport coefficients* (`arXiv:2410.00212`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Pierre Monmarché, Renato Spacek, and Gabriel Stoltz, *Transient subtraction: A control variate method for computing transport coefficients* (`arXiv:2410.00212`, `main.tex`), three minor sign and absolute-value discrepancies were identified in intermediate and final display formulas where $\eta$ is permitted to take negative values ($|\eta| \le \eta_*$ or $\eta \in [-\eta_*, \eta_*] \setminus \{0\}$) or where a subtraction order was reversed.

1. **Unsigned $\eta^{\alpha+1}$ in Proposition 3.4 (`prop:gen_subtraction`, `eq:prop_eta_bias_bound`, `main.tex:615-619`)**
   - **Compiled statement**: For $\eta_* > 0$, $f \in \mathscr{S}$, $\alpha \in \{1, 2\}$, and any $|\eta| \le \eta_*$,
     $$\left|\int_{\mathcal{X}} f \circ \Phi^\alpha_\eta \, d\mu - \int_{\mathcal{X}} f \, d\mu - \eta \int_{\mathcal{X}} f S \, d\mu\right| \le \eta^{\alpha+1} \mathcal{C}_{f,\eta_*}.$$
   - **Note**: When $\alpha = 2$ and $\eta < 0$, $\eta^{\alpha+1} = \eta^3 < 0$, so for $\mathcal{C}_{f,\eta_*} \ge 0$ the right-hand side is nonpositive while the left-hand side is an absolute value.
   - **Counterexample and formalization**: `counterexample_prop_gen_subtraction_signed_rhs` (`Papers/arxiv-2410.00212/Errata.lean`) verifies that at $\eta = -1/2$ in the one-dimensional standard Gaussian cubic-observable setting ($f(x) = x^3$, $S(x) = x$, $\varphi_1(x) = 1$, $\varphi_2(x) = -x/2$), the bias residual has magnitude $29/128 > 0$ whereas $\eta^3 C \le 0$ for all $C \ge 0$. Replacing $\eta^{\alpha+1}$ by $|\eta|^{\alpha+1}$ restores validity, as proved in `finite_eta_bias_secondOrder` and `finite_eta_bias_firstOrder` (`Papers/arxiv-2410.00212/BiasAnalysis.lean`).

2. **Unsigned $\eta^\alpha + \mathrm{e}^{-\lambda T}/\eta$ in Corollary 3.7 (`cor:gk_equiv`, `main.tex:712-717`)**
   - **Compiled statement**: For any $T > 0$ and $\eta \in [-\eta_*, \eta_*] \setminus \{0\}$,
     $$\left|\mathbb{E}\left(\widehat{\rho}^{T,K,\eta,\alpha}_{\mathrm{sub}}\right) - \rho\right| \le C\left(\eta^\alpha + \frac{\mathrm{e}^{-\lambda T}}{\eta}\right).$$
   - **Note**: For $\eta < 0$ with $\alpha = 1$ (or $\alpha = 2$ and $-\mathrm{e}^{-\lambda T/3} < \eta < 0$), the factor $\eta^\alpha + \mathrm{e}^{-\lambda T}/\eta$ is strictly negative, so for $C > 0$ the right-hand side is strictly negative while the left-hand side is nonnegative.
   - **Counterexample and formalization**: `counterexample_cor_gk_equiv_signed_rhs` (`Papers/arxiv-2410.00212/Errata.lean`) establishes $C(\eta^1 + \mathrm{e}^{-\lambda T}/\eta) < |\mathrm{bias}|$ for all $\eta < 0$, $T > 0$, $\lambda > 0$, and $C > 0$. Replacing $\eta$ by $|\eta|$ in the right-hand side yields the valid bound $C(|\eta|^\alpha + \mathrm{e}^{-\lambda T}/|\eta|)$, proved in `transient_subtraction_total_bias`, `transient_subtraction_total_bias_firstOrder` (`Papers/arxiv-2410.00212/BiasAnalysis.lean`), and `expectation_transientSubtractionEstimator_bias` (`Papers/arxiv-2410.00212/Errata.lean`).

3. **Sign of the tail integral in the TTCF truncation bias identity (`eq:bias_TTCF`, `main.tex:831-834`)**
   - **Compiled statement**:
     $$\mathbb{E}\left(\widehat{\rho}^{T,K,\eta}_{\mathrm{TTCF}}\right) - \frac{\mathbb{E}_\eta(R) - \mathbb{E}_0(R)}{\eta} = \int_T^{+\infty} \int_{\mathcal{X}} (\mathrm{e}^{t\mathcal{G}_\eta} R) S \, d\mu \, dt.$$
   - **Note**: Since $\mathbb{E}(\widehat{\rho}^{T,K,\eta}_{\mathrm{TTCF}}) = \int_0^T \int_{\mathcal{X}} (\mathrm{e}^{t\mathcal{G}_\eta} R) S \, d\mu \, dt$ and $(\mathbb{E}_\eta(R) - \mathbb{E}_0(R))/\eta = \int_0^{+\infty} \int_{\mathcal{X}} (\mathrm{e}^{t\mathcal{G}_\eta} R) S \, d\mu \, dt$ (`eq:NL_response`, `main.tex:345`), subtracting the two yields $-\int_T^{+\infty} \int_{\mathcal{X}} (\mathrm{e}^{t\mathcal{G}_\eta} R) S \, d\mu \, dt$ (minus sign omitted on the right-hand side).
   - **Counterexample and formalization**: `counterexample_ttcf_truncation_bias_sign` (`Papers/arxiv-2410.00212/Errata.lean`) constructs a concrete exponential-decay instance on $\mathbb{R}^1$ ($\mu = \delta_0$, $Q_t(x) = \mathrm{e}^{-t}$, $R = S = 1$, $\eta = -1$, $T = 0$) where the left-hand side equals $-1$ while the unsigned integral equals $+1$. The signed identity is proved in `ttcf_truncation_bias_identity` (`Papers/arxiv-2410.00212/BiasAnalysis.lean`).

## Source & Attribution

- **Title**: *Transient subtraction: A control variate method for computing transport coefficients*
- **Author(s)**: Pierre Monmarché, Renato Spacek, Gabriel Stoltz
- **Copyright**: Copyright © 2024 Pierre Monmarché, Renato Spacek, Gabriel Stoltz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00212v2 (`arXiv:2410.00212v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All theoretical definitions, structural assumptions, lemmas, propositions, corollaries, TTCF/NEMD comparison formulas, and analytical Langevin and Lennard–Jones derivations in `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical Monte Carlo simulation plots and numerical tables in Section 4 (`Figures 2–4`, `Tables 1–3`) are non-theorem experimental outputs and are outside formal proof scope, while every analytical formula, forcing profile, potential, and observable in Section 4 is formalized.

Three minor sign and absolute-value discrepancies in the source preprint (`eq:prop_eta_bias_bound` at line 617, `cor:gk_equiv` at line 715, and `eq:bias_TTCF` at line 833) are documented with formal counterexamples in `Papers/arxiv-2410.00212/Errata.lean` and repaired in `Papers/arxiv-2410.00212/BiasAnalysis.lean` (see `## Formalization Notes`).

## Module Map

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2410.00212.lean` | Barrel export | Re-exports all modules of the formalization. |
| `Papers/arxiv-2410.00212/Defs.lean` | Sections 2, 3.1–3.3 | `IsZeroMean`, `IsOneSidedLipschitz` (`Assumption 1`), `IsLyapunovFamily` (`Assumption 2`), `weightedSupNorm`, `InWeightedBInfty`, `InWeightedSchwartz`, `firstOrderMap`, `secondOrderMap`, `SolvesFirstOrderAdjointPDE`, `SolvesSecondOrderAdjointPDE`, `HasSemigroupDecay` (`Assumption 3`), `IsGeneratorInvertible` (`Assumption 4`), `gkEstimator`, `transientEstimator`, `ttcfEstimator`, `ttcfCenteredEstimator`, `transientSubtractionEstimator`. |
| `Papers/arxiv-2410.00212/CouplingVariance.lean` | Sections 3.1, 3.2.3, 3.3 | `isOneSidedLipschitz_of_lipschitzWith`, `isOneSidedLipschitz_neg_stronglyMonotone`, `decoupling_time_bound_pathwise` and `decoupling_time_bound_ae` (`Lemma 3.2`), `single_trajectory_ts_sq_bound` and `variance_transient_subtraction` (`Proposition 3.9`), `initial_sq_dist_firstOrder`, `initial_sq_dist_secondOrder`, `initial_sq_dist_secondOrder_uniform`, `integral_exp_mul_Ioc`, `dissipative_time_factor_le`, `ttcfEstimator_eq_centered_add`, `nemd_ttcf_snr_threshold` (`Remark 3.11`). |
| `Papers/arxiv-2410.00212/BiasAnalysis.lean` | Sections 2.4, 3.2.1–3.2.2, 3.3 | `weightedSupNorm_nonneg`, `weighted_composition_bound`, `polyLyapunov`, `isLyapunovFamily_polyLyapunov`, `isLyapunovFamily_polyLyapunov_dirac_zero`, `solvesFirstOrderAdjointPDE_add_ker` (`Remark 3.6`), `finite_eta_bias_secondOrder` and `finite_eta_bias_firstOrder` (`Proposition 3.4`), `nonlinear_response_ttcf_identity`, `ttcf_truncation_bias_identity`, `transient_subtraction_total_bias` and `transient_subtraction_total_bias_firstOrder` (`Corollary 3.7`). |
| `Papers/arxiv-2410.00212/Langevin.lean` | Sections 4.1–4.3 | `langevinConjugateResponse`, `partialQStar`, `partialPStar`, `langevinDivergenceStar`, `langevin_firstOrder_solves_pde`, `langevin_secondOrder_solves_pde`, `langevin_secondOrder_divergenceStar_eq`, `langevin1DObservable`, `langevin1D_observable_zeroMean`, `langevin1D_maps_formula`, `lennardJonesPotential`, `lennardJonesPotential_deriv_eq_zero_at_min`, `lennardJonesShiftedForce`, `lennardJonesShiftedForce_self`, `mobilityColoredForce_norm_sq`, `shearViscosityObservable_eq`. |
| `Papers/arxiv-2410.00212/Errata.lean` | Sections 3.2.2, 3.3 | `expectation_transientSubtractionEstimator_bias`, `counterexample_prop_gen_subtraction_signed_rhs`, `counterexample_cor_gk_equiv_signed_rhs`, `counterexample_ttcf_truncation_bias_sign`. |
