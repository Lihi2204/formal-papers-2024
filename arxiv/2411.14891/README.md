# Formalization of *The non-equilibrium Marshak wave problem in non-homogeneous media* (`arXiv:2411.14891v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical derivations and benchmark analyses in:

> Nitay Derei, Shmuel Balberg, Shay I. Heizler, Elad Steinberg, Ryan G. McClarren, and Menahem Krief,  
> *The non-equilibrium Marshak wave problem in non-homogeneous media*,  
> [arXiv:2411.14891v1](https://arxiv.org/abs/2411.14891) (2024).

All declarations are packaged in `namespace Papers.arxiv_2411_14891` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, no imported megatheorems, and no open-conjecture axioms. Dimensional reduction reuses [`PaperLib.LinearAlgebra.Matrix.BuckinghamPi`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/BuckinghamPi.lean) alongside Mathlib differential, special-function, measure-theoretic, and topological libraries.

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing compiled source file `manuscript.tex` (`arXiv:2411.14891v1`) in `namespace Papers.arxiv_2411_14891` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each item includes a verified counterexample theorem and the repaired expression used in downstream proofs.

### 1. Material Energy Exponent in the Closed-Form PDE (`eq:Uform` and `eq:ueq`)

- **Source location**: `manuscript.tex:299` (`\label{eq:Uform}`, Eq. `(13)`) and `manuscript.tex:760` (`\label{eq:ueq}`, Eq. `(43)`).
- **Note**: Substituting $u(T, \rho) = \mathcal{F} T^\beta \rho^{1-\mu}$, $U = a T^4$, and $k_a = (\mathcal{G}')^{-1} T^{-\alpha'} \rho^{1+\lambda'}$ into $\partial u / \partial t = c k_a (E - U)$ yields
  $$\frac{\partial U}{\partial t} = P x^{-\omega(\lambda' + \mu)} U^{1 - \frac{\alpha' + \beta}{4}} (E - U),$$
  since $\partial u / \partial t = \frac{\beta}{4} \mathcal{F} a^{-\beta/4} \rho_0^{1-\mu} x^{-\omega(1-\mu)} U^{\beta/4 - 1} \frac{\partial U}{\partial t}$. Eqs. `\label{eq:Uform}` (`manuscript.tex:299`) and `\label{eq:ueq}` (`manuscript.tex:760`) print the $U$ exponent as $-\alpha'/4$ rather than $1 - (\alpha' + \beta)/4$. (The paper's own similarity ODE `\label{eq:g_ode}` at `manuscript.tex:489`, Eq. `(28)`, uses the consistent exponent $1 - (\alpha' + \beta)/4$.)
- **Formalized repair and counterexamples** (`ClosedFormPDE.lean`):
  - Repair: `SatisfiesClosedPDEAt`, `satisfiesPhysicalPDEAt_of_closed`, `satisfiesClosedPDEAt_of_physical`, `satisfiesPhysicalPDEAt_iff_closed`.
  - Exact coincidence characterization: `literalEqUform_rhs_eq_closed_iff` shows the printed $-\alpha'/4$ RHS equals the exact RHS iff $\beta = 4$ or $U(x, t) = 1$.
  - Explicit counterexample and ratio mismatch: `erratum1_eq_Uform_counterexample` constructs a physical `MaterialModel` (`samplePhysicalModel`, with $\beta = 3 \ne 4$) and profiles $(E, U)$ at $(x, t) = (1, 1)$ satisfying both `SatisfiesPhysicalPDEAt` and `SatisfiesClosedPDEAt` while violating `SatisfiesLiteralEqUformAt`; `erratum1_eq_ueq_exponent_mismatch` exhibits the $U^{1 - \beta/4}$ ratio discrepancy.

### 2. Omitted $\rho_0^{1-\mu}$ Factor in the $\beta = 4$ Relation (`manuscript.tex:499-500`)

- **Source location**: `manuscript.tex:499-500`, Section 3.
- **Note**: For $\beta = 4$, the text writes $\mathcal{B} = \epsilon \mathcal{A}$ with $\epsilon = a / \mathcal{F}$. From the definitions of $M, P, \mathcal{A}, \mathcal{B}$ in Eqs. `(15)`–`(16)` and `(19)`–`(20)` (`manuscript.tex:306-309, 446-447`), at $\beta = 4$ we have $P = \frac{a}{\mathcal{F} \rho_0^{1-\mu}} M$ and identical exponents on $E_0$ and $K$, giving
  $$\mathcal{B} = \frac{a}{\mathcal{F} \rho_0^{1-\mu}} \mathcal{A}.$$
  The printed factor $a / \mathcal{F}$ omits $\rho_0^{1-\mu}$ in the denominator, matching only when $\rho_0 = 1$ or $\mu = 1$.
- **Formalized repair and counterexamples** (`DimensionalAnalysis.lean`):
  - Repair: `dimB_eq_of_beta_four` and `beta_four_tau_omega` establish $\omega = 0$, $\tau = 1 / \alpha'$, and $\mathcal{B} = \frac{a}{\mathcal{F} \rho_0^{1-\mu}} \mathcal{A}$.
  - Sharpness and refutation: `beta_four_dimB_eq_printed_iff` proves equality with $(a / \mathcal{F}) \mathcal{A}$ holds iff $\rho_0 = 1 \lor \mu = 1$; `erratum2_beta_four_dimB_ne` refutes the printed relation for every physical model with $\beta = 4$, $\rho_0 \ne 1$, and $\mu < 1$; `erratum2_beta_four_dimB_counterexample` exhibits an explicit physical witness with $\rho_0 = 2, \mu = 0, \beta = 4$.

### 3. Intermediate Material ODE Substitution in Appendix A (`manuscript.tex:1997`)

- **Source location**: `manuscript.tex:1997`, Appendix A.
- **Note**: In the intermediate equation substituting the self-similar ansatz into Eq. `(13)`:
  1. The left-hand side prints $E_0 t^{4\tau - 1} (4\tau f - \delta \xi f')$ instead of $E_0 t^{4\tau - 1} (4\tau g - \delta \xi g')$.
  2. The scaling factor carries the negated exponent $-\frac{\omega(\mu + \lambda')}{2 - \omega(1 + \lambda)}$ instead of $+\frac{\omega(\mu + \lambda')}{2 - \omega(1 + \lambda)}$ (which appears with the correct sign in the next displayed line, `manuscript.tex:2004`, leading to the correct ODE on `manuscript.tex:2008` and Eq. `(28)`).
- **Formalized repair and counterexamples** (`SimilarityReduction.lean`):
  - Repair: `selfSimilar_closedPDE_iff_simODE` and `selfSimilar_physicalPDE_iff_simODE` establish the exact PDE-to-ODE equivalence with `(4\tau g - \delta \xi g')` and the positive scaling exponent.
  - Refutations: `erratum3_appendixA_lhs_mismatch` and `erratum3_appendixA_lhs_counterexample` refute the printed $f$-expression on `samplePhysicalModel`; `erratum3_appendixA_exponent_mismatch` and `erratum3_appendixA_exponent_counterexample` prove the sign flip on the scaling exponent changes the RHS strictly on `samplePhysicalModel` (where the exponent is $-5/19 \ne 0$).

### 4. Sub-Critical Range $\beta < \beta_c$ for Equal Opacities (`manuscript.tex:587-589, 671-673`)

- **Source location**: `manuscript.tex:587-589` (Section 3.1) and `manuscript.tex:671-673` (caption of Fig. `\ref{fig:tau_omega_profiles}`).
- **Note**: For equal opacity exponents ($\alpha = \alpha'$, $\lambda = \lambda'$, and $\mu < 1$), the text states that $\omega > 1$ and the similarity solution is invalid for all $\beta < \beta_c$ across the material models of Table I (`tab:materialparams`). While all six Table I materials indeed satisfy $\beta_m < \beta_c$ and $\omega(\beta_m) > 1$ at their actual $\beta_m$ (`table1_models_invalid`), examining $\omega(\beta)$ as a function of $\beta$ with $\lambda > 0$ gives
  $$\omega(\beta) < 1 \iff \beta < \beta^* := 4 - \frac{\alpha(1-\mu)}{\lambda}.$$
  Whenever $\lambda > 0$ and $\beta^* > 0$, the interval $0 \le \beta < \beta^* < \beta_c$ yields $0 < \omega(\beta) < 1$, $\tau(\beta) < 0$, $\delta = 1$, and valid self-similar solutions. (The statement $\omega(\beta) > 1$ for all $\beta < \beta_c$ holds universally only when $\lambda = \lambda' = 0$ with $\alpha = \alpha' > 0$.)
- **Formalized sharp threshold and counterexamples** (`RangeOfValidity.lean`):
  - Sharp classification: `equal_opacities_omega_lt_one_iff` (for $\lambda > 0$) and `equal_opacities_one_lt_omega_of_lam_zero` (boundary case $\lambda = 0$).
  - Material verification: `table1_models_invalid` confirms $\beta_m < \beta_c$, $\omega(\beta_m) > 1$, and invalidity for all six Table I materials at their own $\beta_m$.
  - Explicit counterexamples: `erratum4_omega_lt_one_idealGas` shows the `Ideal Gas` parameters give $\omega < 1$ and valid solutions for all $0 \le \beta < 1/2$ (e.g. $\omega(0) = 8/9$); `erratum4_omega_lt_one_sio2` shows `SiO_2` gives $\omega < 1$ and valid solutions for all $0 \le \beta < 64/61$ (e.g. $\omega(1) = 100/101$); and `erratum4_not_forall_omega_gt_one` refutes the universal claim under physical hypotheses.

## Source & Attribution

- **Title**: *The non-equilibrium Marshak wave problem in non-homogeneous media*
- **Author(s)**: Nitay Derei, Shmuel Balberg, Shay I. Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief
- **Copyright**: Copyright © 2024 Nitay Derei, Shmuel Balberg, Shay I. Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14891 (`arXiv:2411.14891v1`); arXiv astro-ph.HE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Formalized in full under standard Lean axioms**:
  - **Problem formulation & closed-form PDEs (Section 2, Eqs. `(1)`–`(16)`)**: equivalence between the physical two-temperature radiative-diffusion system `(E, u)` and the repaired closed-form `(E, U)` PDE system, local/global energy balance, and the finite-mass density integrability criterion $\omega < 1$.
  - **Buckingham $\Pi$ dimensional analysis & compatibility system (Section 3 & Appendix A, Eqs. `(17)`–`(24)`, `(A1)`–`(A9)`, Table IV `tab:The-dimensional-quantities`)**: invertible reference dimension matrix, uniqueness of the self-similar reduction via `Matrix.existsUnique_buckingham_pi_rel` and `Matrix.existsUnique_buckingham_pi_map`, unique compatibility roots $(\tau, \omega)$, the $\delta$ identities, the $\mu = 1, \beta = 4$ degenerate family, and the $\beta = 4$ specialization.
  - **Self-similar PDE-to-ODE reduction (Section 3 & Appendix A, Eqs. `(21)`–`(30)`, `(A10)`–`(A11)`)**: chain-rule equivalence between both PDE formulations and the similarity ODE system `(27)`–`(28)`, surface temperature/energy boundary condition `f(0) = 1`, temperature profiles, and heat-front propagation $x_F(t) \propto t^\delta$.
  - **Range of validity & material table (Section 3.1, Eqs. `(31)`–`(39)`, Table I `tab:materialparams`)**: critical exponents $\beta_c, \beta_c'$, complete sign and validity classification for $\mu < 1$ and $\mu = 1$, invalidation of the six Table I materials at their respective $\beta_m$, and the sharp equal-opacity threshold $\omega < 1 \iff \beta < 4 - \alpha(1-\mu)/\lambda$.
  - **Near-origin asymptotics & LTE limit (Sections 3.2–3.3, Eqs. `(40)`–`(43)`)**: unique solvability, monotonicity, and limits of the $\omega = 0$ boundary equation $g_0(1 + k g_0^p) = 1$, the $\omega$-sign trichotomy for $g_0 = \lim_{\xi \to 0^+} g(\xi)$ (including the $\lambda' + \mu = 0$ boundary nuance), and explicit $O(1/\mathcal{B})$ pointwise and uniform LTE convergence bounds as $\mathcal{B} \to +\infty$.
  - **Marshak boundary condition & gray radiative transport (Sections 3.4 & 4.1, Eqs. `(44)`–`(55)`)**: equivalence between the Marshak incoming-flux boundary condition and bath temperature $T_{\mathrm{bath}}(t)$, self-similar Fick flux $\mathcal{S}(\xi)$, transport zeroth angular moment energy balance, $P_1$ blackbody Marshak equivalence, and necessary and sufficient non-negativity/failure thresholds for the effective elastic scattering opacity $k_s = k_t - k_a$.
  - **Section 4.2 benchmarks (Tests 1–6)**: exact radiation-constant cancellation in $\mathcal{A}, \mathcal{B}, x_{\mathrm{scale}}$, exact rational exponents $(\tau, \omega, \delta, \beta_c, \beta_c')$, validity/finite-mass proofs, scattering opacity admissibility thresholds (including $T \le 1\,\text{keV}$ for Test 5), and rigorous interval enclosures for $\mathcal{A}, \mathcal{B}, x_F(1), B, T_{\mathrm{bath}}(1)$.
- **Out of closed-form analytical scope**:
  - Numerical ODE shooting integration, global ODE existence/uniqueness proofs, the tabulated numerical temperature profiles (`tab:tests_table`), the fitted analytic profile approximations (`tab:test_fits`), and the implicit Monte-Carlo (IMC) / discrete-ordinates ($S_N$) transport simulation plots (Figs. 1–24) are empirical/numerical artifacts outside the closed-form analytical derivations. For the Section 4.2 parameter enclosures (`TestCasesAndMaterials.lean`), the reported shooting numbers $(\xi_0, \mathcal{S}(0))$ are taken directly as numerical inputs.

## Module Map

- [`Papers/arxiv_2411_14891.lean`](Papers/arxiv_2411_14891/): root module exporting all eight submodules.
- [`Defs.lean`](Papers/arxiv_2411_14891/Defs.lean): `MaterialModel`, `IsPhysical`, similarity parameters, physical/closed-form/ODE/Marshak/transport predicates, and the non-vacuity witness `samplePhysicalModel`.
- [`ClosedFormPDE.lean`](Papers/arxiv_2411_14891/ClosedFormPDE.lean): Section 2 PDE reformulations, total energy balance, $\omega < 1$ integrability criterion, and Note 1 disproof/repair.
- [`DimensionalAnalysis.lean`](Papers/arxiv_2411_14891/DimensionalAnalysis.lean): Buckingham $\Pi$ dimensional reduction, compatibility roots, $\delta$ identities, $\beta = 4$ specialization, and Note 2 disproof/repair.
- [`SimilarityReduction.lean`](Papers/arxiv_2411_14891/SimilarityReduction.lean): chain-rule PDE-to-ODE equivalence, boundary and front-locus relations, and Note 3 disproof/repair.
- [`RangeOfValidity.lean`](Papers/arxiv_2411_14891/RangeOfValidity.lean): $\beta_c, \beta_c'$ analysis, validity regimes for $\mu < 1$ and $\mu = 1$, Table I models, and Note 4 disproof/repair.
- [`AsymptoticsAndLTE.lean`](Papers/arxiv_2411_14891/AsymptoticsAndLTE.lean): exact boundary root $g_0$ analysis, near-origin trichotomy, and $O(1/\mathcal{B})$ LTE convergence theorems.
- [`MarshakAndTransport.lean`](Papers/arxiv_2411_14891/MarshakAndTransport.lean): Marshak bath temperature, self-similar flux, gray transport moment equations, $P_1$ correspondence, and scattering opacity bounds.
- [`TestCasesAndMaterials.lean`](Papers/arxiv_2411_14891/TestCasesAndMaterials.lean): radiation-constant cancellation and Section 4.2 Tests 1–6 parameters, admissibility, and numerical enclosures.
- `## Formalization Notes`: four statement discrepancies verified against `manuscript.tex` (`arXiv:2411.14891v1`), together with their Lean 4 counterexample theorems and repairs.
