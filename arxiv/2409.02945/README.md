# A Mathematical Model of The Effects of Strike On Nigerian Universities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Abednego Orobosa Isere's preprint *A Mathematical Model of The Effects of Strike On Nigerian Universities* (`arXiv:2409.02945v1`).

## Formalization Notes

The notes below record typographical and algebraic discrepancies identified in the compiled LaTeX source `main.tex` of Abednego Orobosa Isere, *A Mathematical Model of The Effects of Strike On Nigerian Universities* (`arXiv:2409.02945v1`).

All main theorems of the preprint—specifically the equilibrium equations (Equations (4)–(6)), the local asymptotic stability theorems for the three industrial-strike regimes (Theorems 2.1, 2.2, and 2.3), and the closed-form solution and asymptotic limit of the movement-restricted equation (Equations (9)–(11))—remain mathematically valid under the standing compartmental assumptions ($d > 0$ and nonnegative admission, transfer, and graduation rates). Each discrepancy below occurs in an intermediate displayed matrix, characteristic polynomial, or prose expression and is accompanied by a compiling counterexample on genuine compartmental carriers and a formal proof of the amended identity in `Papers/arxiv_2409_02945/MovementRestrictedAndErrata.lean` and `Papers/arxiv_2409_02945/StabilityAnalysis.lean`.

### 1. Off-Diagonal Signs in the General Jacobian Matrix (Section 2.2)

- **Source location**: `arXiv:2409.02945v1`, Section 2.2, displayed matrix $J$ (`main.tex`, lines 233–239).
- **Note**: In Equations (1)–(2) (`main.tex`, lines 144 and 147), the private-to-federal and private-to-state transfer inflows appear with positive signs ($+\alpha_{pf} U_p$ and $+\alpha_{ps} U_p$). Differentiating the right-hand side with respect to $(U_f, U_s, U_p)$ therefore yields $+\alpha_{pf}$ in entry $(1, 3)$ and $+\alpha_{ps}$ in entry $(2, 3)$ of the Jacobian, whereas the displayed matrix $J$ prints $-\alpha_{pf}$ and $-\alpha_{ps}$ in those entries. (In the subsequent strike subcase matrices of Theorems 2.1–2.3, $\alpha_{pf} = \alpha_{ps} = 0$ is imposed in the text, though Theorem 2.1's displayed matrix retains $-\alpha_{ps}$ in entries $(2, 3)$ and $(3, 3)$, and the subcase displays omit $-\alpha_{fp}$ in $(1, 1)$ and $\alpha_{sp}$ in $(3, 2)$.)
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2409_02945.erratum_displayedJacobian_counterexample` exhibits `erratumJacobianRates` ($d = 1 > 0$, $\alpha_{pf} = 1 > 0$, $\alpha_{ps} = 1 > 0$, all other rates $0$), where `fderiv ℝ erratumJacobianRates.vectorField 0` maps $(0, 0, 1)$ to $(1, 1, -3)$, differing from `displayedJacobianMatrix` at entries `(0, 2)` ($1 \neq -1$) and `(1, 2)` ($1 \neq -1$).
  - Amended statement: `Papers.arxiv_2409_02945.CompartmentRates.hasFDerivAt_vectorField` proves that `r.jacobianMatrix` (with $+\alpha_{pf}$ and $+\alpha_{ps}$) is the exact Fréchet derivative everywhere, and `isHurwitzStable_jacobianMatrix` proves Hurwitz stability for all $d > 0$ and nonnegative rates.

### 2. Characteristic Polynomial and $a_2$ Coefficient in Theorem 2.2 (Section 2.2, Equation (7))

- **Source location**: `arXiv:2409.02945v1`, Section 2.2, Proof of Theorem 2.2, Equation (7) (`main.tex`, lines 272–278).
- **Note**: For the lower-triangular matrix
  $$J_0 = \begin{bmatrix} -d - \alpha_{fs} & 0 & 0 \\ \alpha_{fs} & -d - \alpha_{sp} - \lambda_s & 0 \\ \alpha_{fp} & 0 & -d - \lambda_p \end{bmatrix},$$
  Equation (7) prints the characteristic equation as $\lambda^3 - a_1 \lambda^2 - a_1 \lambda + a_3 = 0$, repeating $-a_1$ on the linear $\lambda$ term instead of $-a_2$, and the accompanying formula for $a_2$ prints $-\alpha_{fs} \lambda_p - \alpha_{fs} \lambda_p$ in place of $-2 d \alpha_{fs} - \alpha_{fs} \lambda_p$. The stated eigenvalues $\lambda_1 = -d - \lambda_p$, $\lambda_2 = -d - \alpha_{sp} - \lambda_s$, and $\lambda_3 = -d - \alpha_{fs}$ (`main.tex`, line 280) are exact.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2409_02945.erratum_eq7_charpoly_counterexample` exhibits `erratumEq7Rates` ($d = 1 > 0$, $\alpha_{fs} = 1 > 0$, $\lambda_p = 1 > 0$, other rates $0$) and eigenvalue $\mu = -2$, which is a root of `(regime2MatrixJ0 r).charpoly` while both $\mu^3 - a_1 \mu^2 - a_1 \mu + a_3$ and $\mu^3 - a_1 \mu^2 - a_{2,\mathrm{printed}} \mu + a_3$ are nonzero.
  - Amended statement: `Papers.arxiv_2409_02945.charpoly_regime2MatrixJ0_repaired` establishes
    $$\det(\lambda I - J_0) = \lambda^3 - a_1 \lambda^2 - a_2 \lambda + a_3$$
    with $a_1 = -3d - \lambda_p - \alpha_{sp} - \lambda_s - \alpha_{fs}$, $a_2 = -(3d^2 + 2d\alpha_{fs} + 2d\alpha_{sp} + 2d\lambda_s + 2d\lambda_p + \alpha_{fs}\alpha_{sp} + \alpha_{fs}\lambda_s + \alpha_{fs}\lambda_p + \alpha_{sp}\lambda_p + \lambda_p\lambda_s)$, and $a_3 = (d + \lambda_p)(d + \alpha_{sp} + \lambda_s)(d + \alpha_{fs})$.

### 3. Sign of $3d$ in $a_1$ in Theorem 2.3 (Section 2.2, Equation (8))

- **Source location**: `arXiv:2409.02945v1`, Section 2.2, Proof of Theorem 2.3, Equation (8) (`main.tex`, lines 298–302).
- **Note**: For the lower-triangular matrix
  $$J(p) = \begin{bmatrix} -d & 0 & 0 \\ 0 & -d - \alpha_{sp} & 0 \\ \alpha_{fp} & 0 & -d - \lambda_p \end{bmatrix},$$
  Equation (8) writes $\lambda^3 - a_1 \lambda^2 - a_2 \lambda + a_3 d = 0$ with $a_1 = 3d - \lambda_p - \alpha_{sp}$ (`main.tex`, line 301), omitting the minus sign on $3d$ (whereas $\operatorname{tr}(J(p)) = -3d - \lambda_p - \alpha_{sp}$). The stated eigenvalues $\lambda_1 = -d$, $\lambda_2 = -d - \lambda_p$, and $\lambda_3 = -d - \alpha_{sp}$ (`main.tex`, line 302) are exact.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2409_02945.erratum_eq8_charpoly_counterexample` exhibits `erratumEq8Rates` ($d = 1 > 0$, $\lambda_p = 1 > 0$, $\alpha_{sp} = 1 > 0$, other rates $0$) and eigenvalue $\mu = -1$, which is a root of `(regime3MatrixJp r).charpoly` while $\mu^3 - (3d - \lambda_p - \alpha_{sp})\mu^2 - a_2 \mu + a_3 d \neq 0$.
  - Amended statement: `Papers.arxiv_2409_02945.charpoly_regime3MatrixJp_repaired` establishes
    $$\det(\lambda I - J(p)) = \lambda^3 - a_1 \lambda^2 - a_2 \lambda + a_3 d$$
    with $a_1 = -3d - \lambda_p - \alpha_{sp}$, $a_2 = -3d^2 - 2d\alpha_{sp} - 2d\lambda_p - \alpha_{sp}\lambda_p$, and $a_3 = (d + \lambda_p)(d + \alpha_{sp})$.

### 4. Movement-Restricted State Equilibrium Coordinate (Section 2.3)

- **Source location**: `arXiv:2409.02945v1`, Section 2.3 (`main.tex`, line 307).
- **Note**: In the movement-restricted regime ($\frac{dU_f}{dt} = \Lambda_f - d U_f$ with $U_s = U_p = 0$), line 307 writes the equilibrium point in prose as $(\frac{U_f}{d}, 0, 0)$ rather than $(\frac{\Lambda_f}{d}, 0, 0)$ (which matches the asymptotic steady state $\Lambda / d$ derived in Equation (11) and line 324).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2409_02945.erratum_movementRestrictedEq_counterexample` shows that for $\Lambda_f = 2 > 0$, $d = 1 > 0$, and $U_f = 1 > 0$, the point $(U_f / d, 0, 0) = (1, 0, 0)$ does not vanish under the model vector field, whereas $(\Lambda_f / d, 0, 0) = (2, 0, 0)$ does.
  - Amended statement: `Papers.arxiv_2409_02945.movementRestricted_equilibrium_iff` proves that `(Λ_f / d, 0, 0)` is the unique equilibrium of the movement-restricted system, and `movementRestricted_locallyAsymptoticallyStable` proves its local asymptotic stability.

## Source & Attribution

- **Title**: *A Mathematical Model of The Effects of Strike On Nigerian Universities*
- **Author(s)**: Abednego Orobosa Isere
- **Copyright**: Copyright © 2024 Abednego Orobosa Isere (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02945 (`arXiv:2409.02945v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

The paper models student enrollment dynamics across three university compartments—Federal ($U_f$), State ($U_s$), and Private ($U_p$)—via the linear compartmental ODE system

$$\begin{aligned}
\frac{dU_f}{dt} &= \Lambda_f + \alpha_{sf} U_s + \alpha_{pf} U_p - (d + \alpha_{fs} + \alpha_{fp} + \lambda_f) U_f, \\
\frac{dU_s}{dt} &= \Lambda_s + \alpha_{ps} U_p + \alpha_{fs} U_f - (d + \alpha_{sf} + \alpha_{sp} + \lambda_s) U_s, \\
\frac{dU_p}{dt} &= \Lambda_p + \alpha_{sp} U_s + \alpha_{fp} U_f - (d + \alpha_{ps} + \alpha_{pf} + \lambda_p) U_p,
\end{aligned}$$

with initial condition $(U_f(0), U_s(0), U_p(0)) = (N, 0, 0)$.

This formalization establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no external axioms:

1. **Global well-posedness and orthant invariance**: Global Lipschitz continuity, existence and uniqueness of solutions on arbitrary compact intervals $[a, b]$, forward invariance of the nonnegative orthant $\mathbb{R}_{\ge 0}^3$, and the total student population differential equation.
2. **Equilibrium state and general Hurwitz stability**: Exact algebraic equivalence between rest points and the rational equilibrium equations (Equations (4)–(6)), Hurwitz stability of the general Jacobian via column Gershgorin sums whenever $d > 0$ and all admission, transfer, and graduation rates are nonnegative, existence and uniqueness of the equilibrium $(U_f^*, U_s^*, U_p^*) \in \mathbb{R}_{\ge 0}^3$, and global exponential convergence to the equilibrium.
3. **Local asymptotic stability across strike regimes (Theorems 2.1–2.3)**: Eigenvalue factorizations, Hurwitz stability, and Poincaré–Lyapunov local asymptotic stability when (i) all State and Private universities are in session, (ii) some State universities are partially in session, and (iii) both Federal and State universities are on strike with only Private universities in session, together with closed-form strike-regime equilibrium coordinates.
4. **Movement-restricted single-system reduction (Section 2.3)**: Characterization and local asymptotic stability of the movement-restricted equilibrium $(\Lambda_f / d, 0, 0)$, the closed-form exponential solution $U(t) = \Lambda / d + (U_i - \Lambda / d) e^{-dt}$ (Equations (9)–(11)), global uniqueness, asymptotic convergence $U(t) \to \Lambda / d$ as $t \to \infty$, and three-compartment embedding.

Four typographical formula discrepancies in intermediate displays of `arXiv:2409.02945v1` are documented with compiling counterexamples and amended identities in `## Formalization Notes`. All main stability and convergence theorems of the preprint hold under the standing compartmental assumptions ($d > 0$ and nonnegative rates).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2409_02945` (`Papers/arxiv_2409_02945.lean`) | Root umbrella re-exporting all formalization modules |
| `Papers.arxiv_2409_02945.Defs` (`Papers/arxiv_2409_02945/Defs.lean`) | `CompartmentRates`, ODE vector fields, exact and displayed Jacobians, Fréchet derivatives, active transfer graph, strike-regime predicates, and stability predicates |
| `Papers.arxiv_2409_02945.WellPosednessAndEquilibrium` (`Papers/arxiv_2409_02945/WellPosednessAndEquilibrium.lean`) | Section 1 Malthusian baseline, global well-posedness, orthant invariance, total population ODE, Equations (4)–(6), general Jacobian Hurwitz stability, and global asymptotic stability |
| `Papers.arxiv_2409_02945.StabilityAnalysis` (`Papers/arxiv_2409_02945/StabilityAnalysis.lean`) | Section 2.2 Theorems 2.1–2.3, lower-triangular spectral factorizations, repaired characteristic polynomials (Equations (7)–(8)), and strike-regime equilibrium coordinates |
| `Papers.arxiv_2409_02945.MovementRestrictedAndErrata` (`Papers/arxiv_2409_02945/MovementRestrictedAndErrata.lean`) | Section 2.3 movement-restricted equilibrium and exponential solution (Equations (9)–(11)), formal formalization notes counterexamples, and non-degenerate intended-domain witnesses |
