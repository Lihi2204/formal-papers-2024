# `arXiv:2401.01745` — Explicit Stabilized Multirate Methods for the Monodomain Model

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Explicit stabilized multirate methods for the monodomain model in cardiac
electrophysiology* (`arXiv:2401.01745`, submitted `2024-01-03`, `math.NA`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2401_01745`.

## Source & Attribution

- **Title**: *Explicit stabilized multirate methods for the monodomain model in cardiac
  electrophysiology*
- **Author(s)**: Giacomo Rosilho de Souza, Marcus J. Grote, Simone Pezzuto, Rolf Krause
- **Copyright**: Copyright © 2024 Giacomo Rosilho de Souza, Marcus J. Grote, Simone Pezzuto, Rolf
  Krause (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01745 (`arXiv:2401.01745v3`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical model, splitting, algorithm, lemma, theorem, and remark compiled in
  `exponential_explicit_stabilized.tex` (`src/abstract.tex`, `src/intro.tex`, `src/monodomain.tex`,
  `src/mES.tex`, `src/exp_mES.tex`, `src/app_power_it.tex`, and the mathematical formulations in
  `src/num_exp.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with non-degenerate non-vacuity witnesses in each section module.
- Three minor discrepancies in the compiled preprint (`src/monodomain.tex:74`, `src/mES.tex:81`,
  and `src/exp_mES.tex:137` fn. 1) are disproved by explicit Lean 4 counterexamples under standard
  Lean axioms and sharply repaired; see [Formalization Notes](#formalization-notes).
- The empirical FEniCSx/PETSc/Piz Daint computational simulations, CPU timing/profiling plots, and
  16–1024 core scaling charts in `src/num_exp.tex` (`§§5.1–5.6`) and the summary prose in
  `src/conclusion.tex` are numerical experiments and prose conclusions rather than formal theorems;
  the formal IMEX-RL/EXEX-RL step definitions, relative $L^2$ error metric, and fibrotic
  conductivity tensor from Section 5 are formalized. The commented-out `\import{src/}{app_ES}` in
  `exponential_explicit_stabilized.tex:74` is excluded from compilation and not formalized.

## Module Overview

- `Papers/arxiv_2401_01745.lean`: Root export module importing all eight submodules below.
- `Papers/arxiv_2401_01745/Monodomain.lean`: Three-way `F + S + E` splitting (`eq:FSEeq`,
  `eq:def_fE`), Hodgkin–Huxley ionic current and gating relaxation identity (`src/monodomain.tex:37`,
  `70–74`, Erratum 1 disproof + repair), anisotropic and fibrotic myocardial conductivity tensors
  (`eq:def_D`, `tab:monopar`, `sec:fastl_LA_fibrosis`), continuous weak monodomain energy form
  (`eq:monodomain`, `IsWeakMonodomainSolution`), semi-discrete finite-element Galerkin ODE
  (`eq:sd_sys`, `eq:mono_in_FSE`, `galerkin_projection_semidiscrete_potential`,
  `lumpedMassInner_monodomainSplitF_galerkinStiffness_nonpos`).
- `Papers/arxiv_2401_01745/ModifiedEquation.lean`: Modified equation (`eq:modeq`), exact auxiliary
  ODE flow (`eq:auxp`), averaged force (`eq:defavgf`), integral representation (`eq:feta_avg`),
  $O(\eta)$ consistency, contractivity stability (`eq:stab_mod_eq` via
  `isOneSidedLipschitzOn_averagedForce_of_isDissipativeOn` and
  `norm_sub_modifiedFlow_le_of_dissipative`), and linear stiffness reduction
  (`eq:stiffness_condition_eta`, `antitone_abs_modifiedLinearEigenvalue`,
  `abs_modifiedLinearEigenvalue_le_of_inv_add_inv_le`).
- `Papers/arxiv_2401_01745/MultirateRKC.lean`: Damped first-order RKC step (`algo:rkc`), trough
  and oscillation-band bounds (`abs_rkcStabilityPoly_le_inv_one_add_of_le_neg_eps`, Erratum 2
  refutation `rkc_damping_one_minus_eps_refuted`), multirate RKC step (`algo:mRKC`), stage
  evaluation estimates (`eq:s_approx`, `eq:sm_approx`), monodomain gating split
  (`eq:mono_in_FS`, `rem:splitting`), and Appendix A nonlinear power iteration (`algo:powiter`,
  `inner_div_sq_norm_le_norm_div`, `tendsto_powerIter_rayleigh`, `rayleigh_le_eigenvaluesInc_last`).
- `Papers/arxiv_2401_01745/ExponentialMultirate.lean`: Exponential Euler and $\varphi_1$-function
  API (`eq:exp_E`, `algo:emRKC_expE_id`, diagonal evaluation), split auxiliary problem
  (`eq:auxp_exp`), emRKC algorithm (`algo:emRKC`), $O(\eta^2)$ and $O(\eta)$ consistency bounds,
  progressive splitting variant (`rem:auxp_exp_progr`), and Section 5 IMEX-RL / EXEX-RL baselines
  and relative $L^2$ error (`algo:imexexp`, `posDef_imexRLMatrix`, `isUnit_imexRLMatrix_galerkin`,
  `relL2Error`).
- `Papers/arxiv_2401_01745/Stability.lean`: Linear scalar test problems (`eq:test_eq_mRKC`,
  `eq:test_eq_emRKC`), exact linear averaged multipliers, `lemma:stab_mRKC`
  (`eq:cond_stab_mRKC_raw`, `eq:cond_stab_mRKC_raw_equiv`), `lemma:stab_cond` (`item:cond_A`, sharp
  `item:cond_B`), Erratum 3 counterexample (`mrkc_cond_B_four_ratio_refuted`), `thm:stab_mRKC`,
  `thm:stab_emRKC`, and unconditional step-size stage selection (`exists_unconditional_emrkc_stages`).
- `Papers/arxiv_2401_01745/ConvergenceBounds.lean`: Autonomous emRKC step family, $\eta = O(\Delta t)$
  scaling (`emrkcEta_le_two_div_beta_mul`), telescoping matrix-polynomial and $\varphi_1$ Lipschitz
  estimate (`norm_phiSeries_one_sub_phiSeries_one_mulVec_le`), uniform flow-to-Euler bounds, and
  uniform ball bounds, Lipschitz regularity, and $O(\eta)$ consistency (`eq:acc_1`, `eq:acc_tfe`)
  of `emrkcAveragedForce`.
- `Papers/arxiv_2401_01745/Convergence.lean`: Uniform $O(\Delta t^2)$ local truncation error
  (`eq:acc_2`–`eq:acc_3`, `thm_emrkc_local_error`) and global first-order convergence `thm:convergence`
  for constant $\Lambda_0$ (`thm_emrkc_global_convergence_of_const_lambda`) and general
  state-dependent $\Lambda(y)$ on bounded trajectory tubes (`thm_emrkc_global_convergence`).
- `Papers/arxiv_2401_01745/ConvergenceWitness.lean`: Coupled non-diagonal `Fin 3` joint non-vacuity
  witness (`exists_emrkc_convergence_witness`) instantiating all three convergence theorems with
  state-dependent $\Lambda(y)$ and nonlinear steady state $y_\infty(y)$.

## Formalization Notes

- `src/monodomain.tex:74` (`monodomain_gating_steady_state_sign_refuted`): refutes the displayed
  minus sign in $\bm{z}_{E,\infty}(V_m) = -\bm{\alpha}(V_m)(\bm{\alpha}(V_m) + \bm{\beta}(V_m))^{-1}$
  and repairs to $+\bm{\alpha}(V_m)(\bm{\alpha}(V_m) + \bm{\beta}(V_m))^{-1}$ (`gatingSteadyState`,
  `monodomain_gating_steady_state_identity`).
- `src/mES.tex:81` (`rkc_damping_one_minus_eps_refuted`): refutes the oscillation-band bound
  $|R_s(z)| \le 1 - \varepsilon$ and proves the sharp bound $(1 + \varepsilon)^{-1}$
  (`abs_rkcStabilityPoly_le_inv_one_add_of_le_neg_eps`).
- `src/exp_mES.tex:137` fn. 1 (`mrkc_cond_B_four_ratio_refuted`): refutes the informal threshold
  $\lambda_F \le 4\lambda_S$ for `(H2)` stability at $\varepsilon = 1/20$, $\lambda_S = -1$,
  $\lambda_F = -4$, $\Delta t = 63423/67220$, and establishes the sharp threshold
  $(2 + \varepsilon)|\lambda_S| \le \varepsilon|\lambda_F|$ (`mrkc_stab_cond_H2`,
  `thm_stab_mRKC_H2`, `thm_stab_emRKC_H2`).

Each item below records a discrepancy in the compiled TeX of `arXiv:2401.01745` (*Explicit
stabilized multirate methods for the monodomain model in cardiac electrophysiology*, Giacomo
Rosilho de Souza, Marcus J. Grote, Simone Pezzuto, Rolf Krause, 2024-01-03), together with its
formal Lean 4 counterexample under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and its sharp repair in `Papers.arxiv_2401_01745`.

1. **Hodgkin–Huxley gating steady-state sign (`src/monodomain.tex:74`, `arXiv:2401.01745`)**
   - **Source text**: Defines $\bm{\Lambda}_E(V_m) = -(\bm{\alpha}(V_m) + \bm{\beta}(V_m))$ and writes
     $\bm{z}_{E,\infty}(V_m) = -\bm{\alpha}(V_m)(\bm{\alpha}(V_m) + \bm{\beta}(V_m))^{-1}$ while
     identifying $\bm{\Lambda}_E(V_m)(\bm{z}_E - \bm{z}_{E,\infty}(V_m))$ with
     $\bm{g}_E(V_m, \bm{z}_E) = \bm{\alpha}(V_m)(1 - \bm{z}_E) - \bm{\beta}(V_m)\bm{z}_E$.
   - **Discrepancy and counterexample**: Because of the leading minus sign in the displayed formula
     for $\bm{z}_{E,\infty}(V_m)$, whenever $\alpha_i(V_m) \neq 0$ and
     $\alpha_i(V_m) + \beta_i(V_m) \neq 0$, the product
     $\Lambda_{E,i}(V_m)(z_{E,i} - (-\alpha_i(V_m)/(\alpha_i(V_m)+\beta_i(V_m))))$ equals
     $-\alpha_i(V_m)(1 + z_{E,i}) - \beta_i(V_m) z_{E,i}$ rather than $\bm{g}_E$. In Lean 4:
     - `Papers.arxiv_2401_01745.monodomain_gating_steady_state_sign_refuted`
     - `Papers.arxiv_2401_01745.exists_gating_steady_state_sign_counterexample` (concrete
       positive-rate witness $\alpha = \beta = 1$, $z = 1/2$, giving $-1/2 < 0$).
   - **Sharp repair**: Replacing the minus sign with
     $\bm{z}_{E,\infty}(V_m) = +\bm{\alpha}(V_m)(\bm{\alpha}(V_m) + \bm{\beta}(V_m))^{-1}$
     (`Papers.arxiv_2401_01745.gatingSteadyState`) restores the exact relaxation identity
     `Papers.arxiv_2401_01745.monodomain_gating_steady_state_identity` and keeps
     $\bm{z}_{E,\infty}(V_m) \in [0, 1]$ for $\alpha, \beta \ge 0$, $\alpha + \beta > 0$
     (`Papers.arxiv_2401_01745.gatingSteadyState_mem_unitInterval`).

2. **Damped RKC oscillation-band bound (`src/mES.tex:81`, `arXiv:2401.01745`)**
   - **Source text**: States that damping $\varepsilon > 0$ guarantees $|R_s(z)| \le 1 - \varepsilon$
     along the negative real axis for $z \in [-\beta s^2, -\delta]$ and small $\delta > 0$.
   - **Discrepancy and counterexample**: For the classical damped first-order RKC polynomial
     $R_s^\varepsilon(z) = T_s(\omega_0 + \omega_1 z) / T_s(\omega_0)$ with
     $\omega_0 = 1 + \varepsilon / s^2$, the interior extrema have magnitude
     $1 / T_s(\omega_0) \le (1 + \varepsilon)^{-1}$, and for every $\varepsilon > 0$ one has
     $1 - \varepsilon < (1 + \varepsilon)^{-1}$. At $s = 2$ and default damping
     $\varepsilon = 1/20$, $z_0 = -\omega_0 / \omega_1 = -13122/3361$ lies in
     $[-\beta(1/20) \cdot 2^2, -\delta]$ for every $\delta \in (0, 3]$ and satisfies
     $|R_2^{1/20}(z_0)| = 3200 / 3361 > 19 / 20 = 1 - \varepsilon$. In Lean 4:
     - `Papers.arxiv_2401_01745.rkc_damping_one_minus_eps_refuted`
   - **Sharp repair**: On $[-\beta(\varepsilon)s^2, -\varepsilon]$ (more generally on
     $[-\beta(\varepsilon)s^2, (1 - \omega_0(s,\varepsilon))/\omega_1(s,\varepsilon)]$),
     $|R_s^\varepsilon(z)| \le (1 + \varepsilon)^{-1}$, formalized in
     `Papers.arxiv_2401_01745.abs_rkcStabilityPoly_le_inv_one_add_of_le_neg_eps` and
     `Papers.arxiv_2401_01745.abs_rkcStabilityPoly_le_inv_one_add_of_le`.

3. **mRKC Hypothesis `(H2)` stiffness-ratio threshold (`src/exp_mES.tex:137` fn. 1, `arXiv:2401.01745`)**
   - **Source text**: In `lemma:stab_cond` (`item:cond_B`, `eq:stab_cond_B`), writes
     $\lambda_F \ll \lambda_S \le 0$ and explains in footnote 1: *"Essentially we need
     $\lambda_F \le 4\lambda_S$"* (a condition also cited from earlier work on mRKC).
   - **Discrepancy and counterexample**: The threshold $\lambda_F \le 4\lambda_S$ together with
     `eq:stab_cond_B` ($\Delta t\,\rho_S \le \ell_s$, $\eta\,\rho_F \le \ell_m$,
     $\eta = 2\Delta t / \ell_s$) does not suffice to guarantee the raw stability condition
     `eq:cond_stab_mRKC_raw` ($-\ell_s \le \Delta t\,\Phi_m(\eta\lambda_F)(\lambda_F + \lambda_S)
     \le 0$) or stability of `algo:mRKC` when $\varepsilon > 0$. At default damping
     $\varepsilon = 1/20$, $\lambda_S = -1$, $\lambda_F = -4$, and $\Delta t = 63423/67220$,
     `mrkcGetStages` selects $s = 1$, $\eta = 6561/6722$, and $m = 2$, satisfying $\lambda_F \le
     4\lambda_S$ and all three inequalities of `eq:stab_cond_B`, yet produces
     $\Delta t\,\Phi_2^\varepsilon(\eta\lambda_F)(\lambda_F + \lambda_S) = -63423/26888 < -29/15
     = -\ell_1$ and amplification factor $|R_1^\varepsilon(\dots)| = 36535/26888 > 1$. In Lean 4:
     - `Papers.arxiv_2401_01745.mrkc_cond_B_four_ratio_refuted`
   - **Sharp repair**: Because the damped inner trough satisfies
     $1 - R_m^\varepsilon(\eta\lambda_F) \le (2 + \varepsilon)/(1 + \varepsilon)$ on
     $[-\beta(\varepsilon)m^2, 0]$, the sharp sufficient condition on $\lambda_F, \lambda_S \le 0$
     is $(2 + \varepsilon)|\lambda_S| \le \varepsilon |\lambda_F|$ (which is stronger than
     $4|\lambda_S| \le |\lambda_F|$ for $\varepsilon < 2/3$, reducing to $41|\lambda_S| \le
     |\lambda_F|$ at $\varepsilon = 1/20$). Formalized in
     `Papers.arxiv_2401_01745.mrkc_stab_cond_H2`, `Papers.arxiv_2401_01745.thm_stab_mRKC_H2`,
     and `Papers.arxiv_2401_01745.thm_stab_emRKC_H2`.

## Main Results Correspondence

| Paper Reference | Formalization (`Papers.arxiv_2401_01745`) |
| :--- | :--- |
| `eq:FSEeq`, `eq:def_fE` (`src/intro.tex`) | `fseRHS`, `fseTimeRHS`, `diagonalRelaxationForce` |
| `eq:monodomain`, `eq:def_D`, `tab:monopar` (`src/monodomain.tex`) | `monodomainEnergyForm`, `IsWeakMonodomainSolution`, `monodomainConductivityTensor`, `posDef_monodomainConductivityTensor`, `table1*` |
| Hodgkin–Huxley & gating (`src/monodomain.tex:37,70–74`) | `hhIonicCurrent`, `gatingForce`, `gatingLambda`, `gatingSteadyState`, `monodomain_gating_steady_state_identity`, `monodomain_gating_steady_state_sign_refuted` |
| `eq:sd_sys`, `eq:mono_in_FSE` (`src/monodomain.tex`) | `MonodomainState`, `semidiscreteMonodomainRHS`, `monodomainSplitF`/`S`/`E`, `galerkin_projection_semidiscrete_potential`, `lumpedMassInner_monodomainSplitF_galerkinStiffness_nonpos` |
| `algo:rkc` & oscillation bound (`src/mES.tex`) | `rkcGetStages`, `rkcStabilityDomain`, `rkcStep`, `abs_rkcStabilityPoly_le_inv_one_add_of_le_neg_eps`, `rkc_damping_one_minus_eps_refuted` |
| `eq:modeq`–`eq:stiffness_condition_eta` (`src/mES.tex`) | `auxFlow`, `averagedForce`, `averagedForce_eq_integral_avg`, `modifiedFlow`, `norm_sub_modifiedFlow_le_of_dissipative`, `antitone_abs_modifiedLinearEigenvalue`, `abs_modifiedLinearEigenvalue_le_of_inv_add_inv_le` |
| `algo:mRKC`, `eq:s_approx`, `eq:sm_approx`, `eq:mono_in_FS`, `rem:splitting` (`src/mES.tex`) | `mrkcAveragedForce`, `mrkcStep`, `sqrt_le_mrkcSlowEvals`, `sqrt_two_mul_div_beta_sq_le_mrkcFastEvals`, `monodomainSplitE1`/`E2`, `mrkcMonodomain_sum_eq_rhs` |
| `eq:exp_E`, `eq:auxp_exp`, `rem:auxp_exp_progr`, `algo:emRKC` (`src/exp_mES.tex`) | `expPhi`, `expEuler_roundoff_id`, `expEulerStep`, `emrkcExpPoint`, `emrkcAuxFlow`, `emrkcAveragedForce`, `emrkcStep`, `emrkcProgressiveAuxFlow`, `emrkcProgressiveAveragedForce` |
| `eq:test_eq_emRKC`, `eq:test_eq_mRKC`, `lemma:stab_mRKC`, `lemma:stab_cond`, `thm:stab_mRKC`, `thm:stab_emRKC` (`src/exp_mES.tex`) | `mrkcLinearAveragedEigenvalue`, `emrkcLinearAveragedEigenvalue`, `mrkc_stab_cond_H1`, `mrkc_stab_cond_H2`, `mrkc_cond_B_four_ratio_refuted`, `thm_stab_mRKC_H1`/`H2`, `thm_stab_emRKC_H1`/`H2`, `exists_unconditional_emrkc_stages` |
| `thm:convergence`, `eq:acc_1`–`eq:acc_3` (`src/exp_mES.tex`) | `emrkcAutonomousStep`, `emrkcAveragedForce_sub_rhs_on_ball`, `thm_emrkc_local_error`, `thm_emrkc_global_convergence_of_const_lambda`, `thm_emrkc_global_convergence`, `exists_emrkc_convergence_witness` |
| `algo:imexexp`, `sec:fastl_LA_fibrosis`, `rel. L²-err.` (`src/num_exp.tex`) | `imexRLMatrix`, `posDef_imexRLMatrix`, `isUnit_imexRLMatrix_galerkin`, `imexRLStep`, `exexRLStep`, `relL2Error`, `fibroticConductivityTensor` |
| `algo:powiter` (`src/app_power_it.tex`) | `powerIterStep`, `powerIter`, `inner_div_sq_norm_le_norm_div`, `tendsto_powerIter_rayleigh`, `rayleigh_le_eigenvaluesInc_last` |
