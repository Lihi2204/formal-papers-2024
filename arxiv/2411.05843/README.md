# Formalization of *Optimal Control of Microcephaly Under Vertical Transmission of Zika*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `axioms-3048241.tex` of `arXiv:2411.05843v1` (*Axioms* 13 (2024), no. 11, Art. 772). Every counterexample below is mechanically verified in `Papers/arxiv_2411_05843/Errata.lean` on the paper's own Section 4 / Table 2 Brazil parameter set (`brazilRates`, `brazilInit`, `w₁ = w₂ = 10`, `w₃ = w₄ = 100`, `t_f = 160`, `u_max = 0.5`), which satisfies all standing assumptions of the paper (including `\beta_{mh} = \beta_{hm}` and positive rates/populations).

### 1. Sign of the Adult Mosquito Mortality Term in Eq. (3) and Eq. (9)

- **Source location**: Section 3, `axioms-3048241.tex` line 335 (Eq. (3)) and line 505 (Eq. (9)).
- **Note**: In the uncontrolled model (Eq. (2), lines 206–207), the susceptible mosquito equation is
  `S_m'(t) = \eta_A A_m(t) - (B \beta_{hm} (I(t)/N) + \mu_m) S_m(t)`.
  When expanding the parentheses in the controlled system (Eq. (3), line 335) and copying it into the Hamiltonian (Eq. (9), line 505), the term `+\mu_m S_m(t)` appears with a plus sign rather than `-\mu_m S_m(t)`. By contrast, the adjoint equation for `\lambda_6'(t)` in Theorem 1 (Eq. (6), line 445) contains `+\lambda_6(t)(\mu_m + u_2^*(t))`, which corresponds to `-\mu_m S_m(t)` in `S_m'(t)`.
- **Counterexample**: `Papers.arxiv_2411_05843.printedControlledField5_zero_ne_uncontrolledField_brazil` verifies that with zero controls `(u_1, u_2) = (0, 0)` on `(brazilRates, brazilInit)`, the printed right-hand side disagrees with the uncontrolled Eq. (2).
- **Formalized statement**: `controlledField` and `zikaHamiltonian` use `-r.μm * x 5`, so setting `(u_1, u_2) = (0, 0)` recovers `uncontrolledField` identically (`controlledField_zero_eq_uncontrolledField`) and `-\partial \mathcal{H}/\partial S_m` matches `\lambda_6'` in Eq. (6).

### 2. Spurious Derivative Primes in the `\lambda_1'` Equation of Theorem 1 (Eq. (6))

- **Source location**: Section 3, Theorem 1, Eq. (6) (`axioms-3048241.tex` lines 411–417; also missing asterisk on `I` in lines 417 and 438).
- **Note**: On the right-hand side of the `\lambda_1'(t)` equation in Eq. (6) (lines 411–415), derivative primes appear on `(\lambda_1'(t) - \lambda_2'(t))`, `I_m^{*\prime}(t)`, `(N^{*\prime}(t))^2`, `(I^{*\prime}(t) + W^{*\prime}(t) + M^{*\prime}(t))`, and `(\lambda_1'(t) - \lambda_3(t))` in place of the undifferentiated state and costate variables `\lambda_1, \lambda_2, I_m^*, N^*, I^*, W^*, M^*`. In particular, along any constant-population trajectory (`N' = 0`, Assumption (A.2)), the printed denominator `(N^{*\prime})^2` vanishes, and at `brazilInit` with terminal costate `\lambda = 0` and true derivatives `\lambda' = -\nabla_x \mathcal{H}`, the printed right-hand side is nonzero while `\lambda_1' = 0`.
- **Counterexamples**: `Papers.arxiv_2411_05843.totalWomen_controlledField_eq_zero_at_equilibrium` and `Papers.arxiv_2411_05843.printed_lambda1_prime_discrepancy_brazil`.
- **Formalized statement**: The first component of `adjointField` removes the spurious primes and matches `-\partial \mathcal{H}/\partial S` (`hasFDerivAt_zikaHamiltonian_state`, `pontryagin_necessary_conditions`).

### 3. Sign of `\lambda_5` in `\lambda_5'` and Index `\lambda_7` vs. `\lambda_8` in `\lambda_7'` (Theorem 1, Eq. (6))

- **Source location**: Section 3, Theorem 1, Eq. (6) (`axioms-3048241.tex` line 439 for `\lambda_5'` and line 448 for `\lambda_7'`).
- **Note**:
  - In `\lambda_5'(t)` (line 439), differentiating `\lambda_5 (\mu_b (1 - A_m/K)(S_m + E_m + I_m) - (\mu_A + \eta_A) A_m)` with respect to `A_m` and negating gives `+\lambda_5 (\mu_b (1/K)(S_m^* + E_m^* + I_m^*) + \mu_A + \eta_A) - \lambda_6 \eta_A`, whereas the printed equation has a leading minus sign `-\lambda_5(...)`.
  - In `\lambda_7'(t)` (line 448), differentiating `\lambda_8 \eta_m E_m` in `\mathcal{H}` with respect to `E_m` and negating gives `-\lambda_8(t) \eta_m`, whereas the printed equation writes `-\lambda_7(t) \eta_m`.
- **Counterexamples**: `Papers.arxiv_2411_05843.printedAdjointField4_ne_neg_partial_Am_brazil` and `Papers.arxiv_2411_05843.printedAdjointField6_ne_neg_partial_Em_brazil` verify that both printed expressions disagree with `-\nabla_x \mathcal{H}` (Eq. (11)) on `(brazilRates, brazilInit)`.
- **Formalized statement**: Components `4` and `6` of `adjointField` use `+lam 4 * (...)` and `-lam 7 * r.ηm`, matching `-\nabla_x \mathcal{H}` (`hasFDerivAt_zikaHamiltonian_state`, `pontryagin_necessary_conditions`).

### 4. Signs, Factors of 2, and Swapped `(I_m^*, E_m^*)` in the Optimal Control Characterization (Theorem 1, Eq. (8))

- **Source location**: Section 3, Theorem 1, Eq. (8) (`axioms-3048241.tex` lines 465–474).
- **Note**: Minimizing the quadratic-in-control Hamiltonian (Eq. (9) and Eq. (12)),
  `\mathcal{H} = w_3 u_1^2 + (\lambda_1 - \lambda_2) \phi B \beta_{mh} (I_m / N) S \, u_1 + w_4 u_2^2 - (\lambda_6 S_m + \lambda_7 E_m + \lambda_8 I_m) u_2 + \text{const}`,
  over `[0, u_max]^2` with `w_3, w_4 > 0` gives stationary points
  `u_1 = ((\lambda_2 - \lambda_1) \phi B \beta_{mh} (I_m^* / N^*) S^*) / (2 w_3)` and
  `u_2 = (\lambda_6 S_m^* + \lambda_7 E_m^* + \lambda_8 I_m^*) / (2 w_4)`.
  The printed formulas in Eq. (8) have opposite signs (`\lambda_1 - \lambda_2` in `u_1^*` and a leading minus sign in `u_2^*`), omit the factors of `2` in the denominators (`w_3, w_4` instead of `2 w_3, 2 w_4`), and swap `E_m^*` and `I_m^*` in `u_2^*` (`\lambda_7 I_m^* + \lambda_8 E_m^*`).
- **Counterexamples**:
  - `Papers.arxiv_2411_05843.printedOptimalControl_not_isMinOn_hamiltonian_brazil` shows that the printed formulas fail to minimize `\mathcal{H}` on `[0, 0.5]^2` at `(brazilRates, brazilInit)`.
  - `Papers.arxiv_2411_05843.printed_theorem1_refuted_on_brazil_optimal_control` proves a full dynamical refutation on the Brazil optimal control problem (`t_f = 160`, `u_max = 0.5`, `w_1 = w_2 = 10`, `w_3 = w_4 = 100`): for any optimal pair `(u^*, X^*)`, no continuous costate `\lambda` with `\lambda(160) = 0` can simultaneously satisfy the printed adult-mosquito adjoint equations (Eq. (6), lines 442–454) and the printed `u_2^*` formula (Eq. (8), lines 470–473) a.e. on `[0, 160]`, because both the true and printed mosquito costates are strictly positive on a left-neighborhood `(160 - \eta, 160)` of positive measure, forcing the true `u_2^*(t) > 0` while the printed formula yields `0`.
- **Formalized statement**: `optimalControl₁` and `optimalControl₂`, proved necessary in `isMinOn_zikaHamiltonian_iff`, `pontryagin_necessary_conditions`, and `pontryagin_classical_regularity`.

## Source & Attribution

- **Title**: *Optimal Control of Microcephaly Under Vertical Transmission of Zika*
- **Author(s)**: Dilara Yapışkan, Cristiana J. Silva, Delfim F. M. Torres
- **Copyright**: Copyright © 2024 the author(s) (`\copyrightyear{2024}`), retained under the license below.
- **Source**: https://arxiv.org/abs/2411.05843 (`arXiv:2411.05843v1`); DOI: https://doi.org/10.3390/axioms13110772; *Axioms* 13 (2024), no. 11, Art. 772, 14pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical model and optimal control theory in Sections 2–3 of `arXiv:2411.05843v1`, verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Controlled eight-compartment Zika ODE system** on `EuclideanSpace ℝ (Fin 8)` (`S, I, W, M, A_m, S_m, E_m, I_m`) with two box-constrained `L∞` controls (`u₁` personal protection and `u₂` insecticide spraying), positive invariance in a compact biological box, strict positivity preservation, and global existence and uniqueness of Carathéodory state trajectories.
- **Existence of an optimal control pair** (Section 3, Eq. (5), lines 390–397) minimizing the Lagrange objective functional over `(L∞(0, t_f))²` controls in `[0, u_max]²`, proved via epigraph lifting and control-affine trajectory compactness.
- **Theorem 1 — Pontryagin necessary optimality conditions** (Section 3, Eq. (6)–Eq. (8) and proof Eq. (9)–Eq. (12), lines 399–564, repaired), proved from scratch via Mayer augmentation, smooth bump localization, and the fixed-horizon nonlinear Pontryagin maximum principle, together with a classical `C¹` regularity bootstrap for the continuous optimal feedback control and uniqueness of the backward adjoint trajectory.
- **Intended-domain instantiation and statement discrepancies**: the Section 4 / Table 2 Brazil parameters and initial conditions are instantiated end-to-end (`brazil_optimal_control_and_optimality_system`), and compiling counterexamples on the Brazil parameter set document the typographical sign, prime, index, and factor-of-2 discrepancies in the printed Eq. (3), Eq. (6), Eq. (8), and Eq. (9) of `arXiv:2411.05843v1` (see `## Formalization Notes`).

The MATLAB fourth-order Runge–Kutta numerical simulations and trajectory plots in Section 4 (Figures 1–11) are computational experiments and are not formalized.

## Section-to-Module Mapping

| Paper Section (`axioms-3048241.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eq. (1), Eq. (2), Table 1) & Section 3 definitions (Eq. (3), Eq. (4), Eq. (9)) | `Papers/arxiv_2411_05843/Defs.lean` | `ZikaRates`, `PositiveRates`, `BiologicalDomain`, `InvariantBox`, `uncontrolledField`, `controlledField`, `IsAdmissibleControl`, `IsStateTrajectory`, `objectiveFunctional`, `zikaHamiltonian`, `adjointField`, `optimalControl₁`, `optimalControl₂`, `brazilRates`, `brazilInit` |
| Section 3, proof of Theorem 1 (Eq. (10)–Eq. (12)) | `Papers/arxiv_2411_05843/Hamiltonian.lean` | `hasFDerivAt_zikaHamiltonian_costate`, `hasFDerivAt_zikaHamiltonian_state`, `adjoint_fderiv_controlledField_add_grad`, `isMinOn_zikaHamiltonian_iff` |
| Section 3, ODE well-posedness & invariance for Eq. (3) | `Papers/arxiv_2411_05843/WellPosedness.lean` | `isStateTrajectory_mem_invariantBox`, `stateTrajectory_coord_pos_of_init_pos`, `exists_isRegularControlField_augmentedCutoffField`, `exists_stateTrajectory`, `eqOn_stateTrajectory` |
| Section 3, existence of optimal controls (Eq. (5), lines 390–397) | `Papers/arxiv_2411_05843/Existence.lean` | `exists_optimal_control`, `exists_optimal_control_brazil` |
| Section 3, Theorem 1 (Eq. (6)–Eq. (8), lines 399–564, repaired) | `Papers/arxiv_2411_05843/Pontryagin.lean` | `pontryagin_necessary_conditions`, `pontryagin_classical_regularity`, `eqOn_adjoint_of_terminal_zero` |
| Section 4 / Table 2 instantiation & compiled-source discrepancies | `Papers/arxiv_2411_05843/Errata.lean` | `brazil_optimal_control_and_optimality_system`, `printedControlledField5_zero_ne_uncontrolledField_brazil`, `printed_lambda1_prime_discrepancy_brazil`, `printedAdjointField4_ne_neg_partial_Am_brazil`, `printedAdjointField6_ne_neg_partial_Em_brazil`, `printedOptimalControl_not_isMinOn_hamiltonian_brazil`, `printed_theorem1_refuted_on_brazil_optimal_control` |
| Umbrella export | `Papers/arxiv_2411_05843.lean` | Re-exports all modules above |
