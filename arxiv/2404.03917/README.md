# Recovery of Differential Operators from a Noisy Fourier Transform

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of K. Yu. Osipenko, *Recovery of differential operators from a noisy
Fourier transform* (`arXiv:2404.03917v1`, `main.tex`).

## Formalization Notes

Mathematical discrepancies identified in `main.tex`
(K. Yu. Osipenko, *Recovery of differential operators from a noisy Fourier transform*,
`arXiv:2404.03917v1`), together with machine-checked counterexamples in
[`Errata.lean`](Papers/arxiv_2404_03917/Errata.lean) and corrected statements in
[`FractionalDerivativeL2.lean`](Papers/arxiv_2404_03917/FractionalDerivativeL2.lean).

### 1. Printed Weight $\psi_\theta^\eta(\xi)$ in Eq. (20) (`main.tex` lines 534 and 697)

- **Location**: Section 4, Theorem 3 (`main.tex` line 534) and Corollary 4 (`main.tex` line 697),
  Eq. (20).
- **Printed statement**: The admissibility condition on measurable multipliers $a(\cdot)$ for
  optimal recovery of $D^\alpha$ is printed as
  $$\psi_\theta^\eta(\xi)\left(\frac{|1-a(\xi)|^2}{\lambda_2\psi_\mu^\nu(\xi)} +
  \frac{|a(\xi)|^2}{(2\pi)^d\lambda_1}\right) \le 1,$$
  carrying over the weight $\psi_\theta^\eta(\xi)$ from Theorem 2 in Section 3 (even though
  $\theta$ and $\eta$ are not parameters of Section 4).
- **Counterexample**: At $d = 2$, $\alpha = (1, 1)$, $\mu = \theta = 2$, $\eta = 2$, $\nu = 3$,
  $\delta = 1$ (satisfying all hypotheses $2\nu = 6 \ge \mu = 2 > 0$ and
  $0 < |\alpha| = 2 < \nu = 3$), at $\xi = (1, 1)$ we have $\psi_2^2(1, 1) = 4$ and, setting
  $L_1 = (2\pi)^2 \lambda_1$ and $L_2 = \lambda_2 \psi_2^3(1, 1)$, we have
  $L_1 + L_2 = (2\pi)^2 \lambda_1 + \lambda_2 \psi_2^3(1, 1) < 8/3 < 4$, so for **every**
  $z = a(1, 1) \in \mathbb{C}$,
  $$\psi_2^2(1, 1)\left(\frac{|1 - z|^2}{\lambda_2 \psi_2^3(1, 1)} +
  \frac{|z|^2}{(2\pi)^2 \lambda_1}\right) \ge \frac{4}{L_1 + L_2} > 1.$$
  Thus the set of multipliers satisfying the printed inequality at $\xi = (1, 1)$ is empty. This
  is proved in `errata_theorem_3_printed_condition_no_multiplier` and
  `errata_theorem_3_printed_condition_counterexample` ([`Errata.lean`](Papers/arxiv_2404_03917/Errata.lean)).
- **Mathematical repair**: Replace $\psi_\theta^\eta(\xi)$ by the squared modulus of the symbol of
  $D^\alpha$, namely $|\xi_1|^{2\alpha_1}\cdots|\xi_d|^{2\alpha_d} = \|(i\xi)^\alpha\|^2$, which
  matches the definition of $S(\xi)$ on `main.tex` line 646 (`IsOptimalFracDiffMultiplier` in
  [`FractionalDerivativeL2.lean`](Papers/arxiv_2404_03917/FractionalDerivativeL2.lean)).

### 2. Normalizing Factor of $x_\varepsilon$ in Proof of Theorem 3 (`main.tex` lines 580–604)

- **Location**: Section 4, proof of Theorem 3 (`main.tex` lines 580–604).
- **Printed statement**: On lines 580–582, the extremal test function $x_\varepsilon$ is defined
  on $B_\varepsilon = \{\xi \in \mathbb{R}^d : |\xi - \widehat{\xi}_\varepsilon| < \varepsilon\}$ by
  $$F x_\varepsilon(\xi) = \frac{\delta}{\sqrt{\operatorname{mes} B_\varepsilon}}
  \left(1 + d\varepsilon^\nu \left(\frac{\delta^2}{(2\pi)^d}\right)^{\mu/(2\nu)}\right)^{-1/2},$$
  and lines 587–595 claim that $\|\Lambda_\mu^{\nu/2} x_\varepsilon\|_{L^2(\mathbb{R}^d)}^2 \le 1$.
- **Counterexamples**:
  1. At $d = 2$, $\alpha = (1, 0)$, $\mu = 1/4$, $\nu = 4$, $\delta = 2\pi$, and
     $\varepsilon = 1/64$ (satisfying $2\nu = 8 \ge \mu = 1/4 > 0$, $0 < |\alpha| = 1 < \nu = 4$,
     and $0 < \varepsilon < 1$ as required on line 568), the printed $x_\varepsilon$ violates
     admissibility: $\|\Lambda_{1/4}^{4/2} x_\varepsilon\|_{L^2(\mathbb{R}^2)}^2 > 4 > 1$, so
     $x_\varepsilon \notin W_2$. Proved in
     `errata_theorem_3_printed_xEps_fails_admissibility` ([`Errata.lean`](Papers/arxiv_2404_03917/Errata.lean)).
  2. At $d = 2$, $\alpha = (1, 0)$, $\mu = 1$, $\nu = 2$, $\delta = 2\pi$, and
     $\varepsilon = 1/4$, the printed expression on line 594 evaluates to $9/2 \ne 1$. Proved in
     `errata_theorem_3_printed_line_594_identity_false` ([`Errata.lean`](Papers/arxiv_2404_03917/Errata.lean)).
- **Mathematical repair**: Use the normalizing factor
  $\bigl(1 + d\varepsilon^\mu (\delta^2 / (2\pi)^d)^{\mu/(2\nu)}\bigr)^{-\nu/\mu}$ on $B_\varepsilon$
  (`extremalNormFactor` in [`FractionalDerivativeL2.lean`](Papers/arxiv_2404_03917/FractionalDerivativeL2.lean)), which
  cancels the $(2\nu/\mu)$-th power of $1 + d\varepsilon^\mu (\delta^2 / (2\pi)^d)^{\mu/(2\nu)}$
  uniformly for all $\mu > 0$ and yields $\|\Lambda_\mu^{\nu/2} x_\varepsilon\|_{L^2}^2 \le 1$
  while converging to $1$ as $\varepsilon \to 0^+$.

### 3. Extraneous Factor $|\alpha|$ in $\lambda_2$ of Corollary 4 (`main.tex` line 705)

- **Location**: Section 4, Corollary 4 (`main.tex` line 705).
- **Printed statement**: Specializing Theorem 3 to $\mu = 2\nu$ yields
  $\lambda_1 = \frac{1}{(2\pi)^d}\left(1 - \frac{|\alpha|}{\nu}\right)\left(\frac{(2\pi)^d}{|\alpha|\delta^2}\right)^{|\alpha|/\nu}\prod_{\alpha_j\ne 0}\alpha_j^{\alpha_j/\nu}$,
  whereas $\lambda_2$ on `main.tex` line 705 is printed as
  $$\lambda_2^{\text{printed}} = \frac{|\alpha|}{\nu}\left(\frac{(2\pi)^d}{|\alpha|\delta^2}\right)^{|\alpha|/\nu - 1}\prod_{\substack{j=1\\\alpha_j\ne 0}}^d \alpha_j^{\alpha_j/\nu},$$
  carrying an extraneous factor of $|\alpha|$ in the numerator compared to Theorem 3's
  $\lambda_2$ at $\mu = 2\nu$:
  $\frac{|\alpha|^{-2|\alpha|/(2\nu)+1}}{\nu}\bigl(\frac{(2\pi)^d}{\delta^2}\bigr)^{|\alpha|/\nu - 1} = \frac{1}{\nu}\bigl(\frac{(2\pi)^d}{|\alpha|\delta^2}\bigr)^{|\alpha|/\nu - 1}$.
- **Counterexample**: At $d = 2$, $\alpha = (1/2, 0)$, $\nu = 1$, $\delta = 2\pi$ (satisfying
  $0 < |\alpha| = 1/2 < \nu$), we have $\lambda_2^{\text{printed}} = 1/4$ whereas the true
  specialization is $\lambda_2 = 1/2$ (`errata_corollary_4_printed_lambda2_ne` in
  [`Errata.lean`](Papers/arxiv_2404_03917/Errata.lean)). Moreover, at $\xi = (1, 0)$, even with
  the repaired symbol weight $\prod_{j=1}^d |\xi_j|^{2\alpha_j}$, we have
  $(2\pi)^2 \lambda_1 + \lambda_2^{\text{printed}} \psi_2^1(1, 0) = 1/2 + 1/4 = 3/4 < 1$, so for
  **every** $z = a(1, 0) \in \mathbb{C}$, the printed $\lambda_2$ inequality exceeds $4/3 > 1$ and
  admits no multiplier (`errata_corollary_4_printed_lambda2_no_multiplier`).
- **Mathematical repair**: Evaluate `lambda2FracDiff` at $\mu = 2\nu$, giving
  $\frac{1}{\nu}\bigl(\frac{(2\pi)^d}{|\alpha|\delta^2}\bigr)^{|\alpha|/\nu - 1}\prod_{\alpha_j\ne 0}\alpha_j^{\alpha_j/\nu}$
  (`lambda2FracDiff_two_mul_eq` and `corollary_4_fracDiff_L2_even` in
  [`FractionalDerivativeL2.lean`](Papers/arxiv_2404_03917/FractionalDerivativeL2.lean)).

### 4. Parameter Scope and Explicit Domain Hypotheses

- **Theorem 3 (`main.tex` line 523)**: `main.tex` states $2\nu \ge \mu > 0$, but the proof does
  not use $2\nu \ge \mu$. `theorem_3_fracDiff_L2`
  ([`FractionalDerivativeL2.lean`](Papers/arxiv_2404_03917/FractionalDerivativeL2.lean)) proves the
  full theorem for all $\mu > 0$.
- **Explicit domain guards (Theorem 1 and Corollaries 1 & 3)**: The spherical coordinate
  parameterization $\Pi^{d-1} = [0,\pi]^{d-2} \times [0,2\pi]$ (`main.tex` line 161), positive
  noise level $\delta > 0$, and $L^p$/integral evaluations require $d \ge 2$, $\delta > 0$, and
  Borel measurability of $\varphi, \psi$, which are stated explicitly in
  `theorem_1_optimalRecovery_homogeneous`, `corollary_1_genLaplace_Lp`, and
  `corollary_3_fracDiff_Lp`.

## Source & Attribution

- **Title**: *Recovery of differential operators from a noisy Fourier transform*
- **Author(s)**: Konstantin Yu. Osipenko
- **Copyright**: Copyright © 2024 Konstantin Yu. Osipenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03917 (`arXiv:2404.03917v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every definition, proposition, theorem, corollary, and intermediate proof step in
`main.tex` is formalized in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Section 2 (General Framework)**: Non-unitary Fourier transform
  $(Fx)(\xi) = \int_{\mathbb{R}^d} x(t) e^{-i\langle t,\xi\rangle}\,dt$ on $L^2(\mathbb{R}^d)$
  and tempered distributions $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ with Plancherel scaling
  $\|Ff\|_{L^2}^2 = (2\pi)^d \|f\|_{L^2}^2$, admissible space $X_p$, multiplier operators $D$
  and $\Lambda$ (Eq. (1)), unit ball class $W_p$, worst-case error $e_p(\Lambda, D, m)$, optimal
  recovery error $E_p(\Lambda, D)$ (Eq. (2)), symmetry lower bound (Eq. (3)), and equivalence with
  `NumericalAnalysis.OptimalRecovery`.
- **Section 3 (Homogeneous Weights & Generalized Laplace Operators $\Lambda_\theta^{\eta/2}$)**:
  Spherical coordinates on $\Pi^{d-1} = [0,\pi]^{d-2} \times [0,2\pi]$, radial Beta-function
  integrals, Theorem 1 ($2 < p \le \infty$, spherical weight Eq. (4)), spherical weight Eq. (5)
  and coordinate power bounds (Eqs. (6)–(7)), Corollary 1 ($2 < p \le \infty$), Theorem 2 ($p = 2$,
  Eqs. (8)–(11)), Corollary 2 ($\mu = 2\nu$, sharp inequality Eq. (16)), distributional identity
  $\Lambda_2 = -\Delta$, and integer-order rewrite (`main.tex` lines 476–479).
- **Section 4 (Multi-Index Fractional Derivatives $D^\alpha$)**: Spherical weight integral
  (Eq. (17)), Corollary 3 ($2 < p \le \infty$), Theorem 3 ($p = 2$, Eqs. (18)–(21), proved for all
  $\mu > 0$, generalizing $2\nu \ge \mu > 0$), Corollary 4 ($\mu = 2\nu$, sharp inequality Eq. (25)),
  distributional identification $D^{k e_j} = \partial^k / \partial t_j^k$, and integer-order rewrite
  (`main.tex` lines 720–726).

Three typographical/algebraic discrepancies in Section 4 of `arXiv:2404.03917v1` are documented with
machine-checked counterexamples and amended statements in `## Formalization Notes` and
[`Errata.lean`](Papers/arxiv_2404_03917/Errata.lean).

## Module Map

- [`PaperLib/MeasureTheory/Integral/SphericalCoordinates.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/SphericalCoordinates.lean):
  Reusable $d$-dimensional spherical coordinates on $\Pi^{d-1} = [0,\pi]^{d-2} \times [0,2\pi]$
  ($d \ge 2$), Jacobian nonnegativity, spherical change of variables for `lintegral` and Bochner
  `integral`, and the 1D radial Euler Beta-function identity.
- [`Papers/arxiv_2404_03917/Defs.lean`](Papers/arxiv_2404_03917/Defs.lean): Non-unitary Fourier transforms
  `nonUnitaryFourierL2` and `nonUnitaryFourierTD`, Plancherel identities, `IsHomogeneousDeg`,
  `AdmissiblePoint` ($X_p$), `opD`, `opLambda`, `recoveryClass` ($W_p$), `methodError` ($e_p$),
  `optimalRecoveryError` ($E_p$), symmetry lower bound (Eq. (3)), bridge to
  `NumericalAnalysis.OptimalRecovery`, and symbols `psiTheta`, `genLaplaceSymbol`, and
  `fracDiffSymbol`.
- [`Papers/arxiv_2404_03917/GeneralHomogeneous.lean`](Papers/arxiv_2404_03917/GeneralHomogeneous.lean): Parameters
  $\gamma, q^*, C_p(\nu, \eta), \beta$, truncated frequency-multiplier recovery method
  `optimalMethodHomog`, radial Beta-integral evaluations, and spherical non-vanishing lemmas.
- [`Papers/arxiv_2404_03917/GeneralHomogeneousUpper.lean`](Papers/arxiv_2404_03917/GeneralHomogeneousUpper.lean):
  Pointwise duality inequality and $L^p$ Hölder upper bound on $e_p(\Lambda, D, \widehat{m})$ for
  $2 < p \le \infty$.
- [`Papers/arxiv_2404_03917/GeneralHomogeneousMain.lean`](Papers/arxiv_2404_03917/GeneralHomogeneousMain.lean):
  Extremal construction matching the upper bound and **Theorem 1**
  (`theorem_1_optimalRecovery_homogeneous`).
- [`Papers/arxiv_2404_03917/GeneralizedLaplaceLp.lean`](Papers/arxiv_2404_03917/GeneralizedLaplaceLp.lean): Spherical
  weight (Eq. (5)), coordinate power bounds (Eqs. (6)–(7)), domain equivalence
  `admissiblePoint_genLaplace_iff`, and **Corollary 1** (`corollary_1_genLaplace_Lp`).
- [`Papers/arxiv_2404_03917/GeneralizedLaplaceL2.lean`](Papers/arxiv_2404_03917/GeneralizedLaplaceL2.lean): **Theorem 2**
  (`theorem_2_generalizedLaplace_L2`) and **Corollary 2** (`corollary_2_generalizedLaplace_L2_even`).
- [`Papers/arxiv_2404_03917/FractionalDerivativeLp.lean`](Papers/arxiv_2404_03917/FractionalDerivativeLp.lean): Spherical
  weight (Eq. (17)), domain equivalence `admissiblePoint_fracDiff_iff`, and **Corollary 3**
  (`corollary_3_fracDiff_Lp`).
- [`Papers/arxiv_2404_03917/FractionalDerivativeL2.lean`](Papers/arxiv_2404_03917/FractionalDerivativeL2.lean): **Theorem 3**
  (`theorem_3_fracDiff_L2`), $\mu = 2\nu$ parameter specializations (`lambda1FracDiff_two_mul_eq`,
  `lambda2FracDiff_two_mul_eq`), and **Corollary 4** (`corollary_4_fracDiff_L2_even`).
- [`Papers/arxiv_2404_03917/DistributionDerivatives.lean`](Papers/arxiv_2404_03917/DistributionDerivatives.lean): Explicit
  supremum bound `iSup_norm_opLambda_le_optimalRecoveryError`, distributional identities
  `opLambda_two_two_eq_neg_laplacian` ($\Lambda_2 = -\Delta$) and
  `opLambda_nat_coord_eq_iteratedCoordDeriv` ($D^{k e_j} = \partial^k / \partial t_j^k$), and
  integer-order rewrites `corollary_2_integer_order_rewrite` and
  `corollary_4_integer_order_rewrite`.
- [`Papers/arxiv_2404_03917/Errata.lean`](Papers/arxiv_2404_03917/Errata.lean): Machine-checked counterexamples to the
  three printed discrepancies in Section 4 (`main.tex` lines 534, 697, 580–604, and 705).

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1–2, Eqs. (1)–(2) (lines 71–110) | Abstract optimal recovery bridge, $X_p$, $D$, $\Lambda$, $W_p$, $e_p(\Lambda,D,m)$, $E_p(\Lambda,D)$ | `AdmissiblePoint`, `opD`, `opLambda`, `recoveryClass`, `methodError`, `optimalRecoveryError`, `methodError_eq_recoveryError_prod`, `optimalRecoveryError_eq_intrinsicRecoveryError_prod` |
| Sec. 2, Eq. (3) (lines 113–122) | Symmetry lower bound $E_p(\Lambda, D) \ge \sup_{x \in W_p,\ \|Fx\|_{L^p} \le \delta} \|\Lambda x\|_{L^2}$ | `norm_opLambda_le_methodError`, `norm_opLambda_le_optimalRecoveryError`, `iSup_norm_opLambda_le_optimalRecoveryError` |
| Sec. 3, Theorem 1, Eq. (4) (lines 157–185) | Optimal recovery error, optimal truncated multiplier $\widehat{m}$, and sharp inequality for homogeneous weights ($2 < p \le \infty$) | `optimalRecoveryError_homogeneous`, `methodError_optimalMethodHomog_eq`, `norm_opLambda_homogeneous_le`, `sharpConstHomog_optimal`, `theorem_1_optimalRecovery_homogeneous` |
| Sec. 3, line 191 | Generalized Laplace operator $\Lambda_\theta^{\eta/2}$ and $\Lambda_2 = -\Delta$ | `psiTheta`, `genLaplaceSymbol`, `nonUnitaryFourierTD_neg_laplacian`, `opLambda_two_two_eq_neg_laplacian` |
| Sec. 3, Eqs. (5)–(7) (lines 194–231) | Spherical weight $I$, coordinate power bounds for $\mu \le 2$ and $\mu > 2$, and finiteness $I < \infty$ | `sphericalWeightIntegralGenLaplace`, `one_le_sum_abs_sphericalDir_rpow_of_le_two`, `rpow_le_sum_abs_sphericalDir_rpow_of_two_lt`, `integrableOn_sphericalWeightIntegrandGenLaplace` |
| Sec. 3, Corollary 1 (lines 233–258) | Optimal recovery of $\Lambda_\theta^{\eta/2}$ from $\Lambda_\mu^{\nu/2}$ for $2 < p \le \infty$ | `optimalMethodGenLaplace`, `corollary_1_genLaplace_Lp` |
| Sec. 3, Theorem 2, Eqs. (8)–(11) (lines 262–427) | Exact $L^2$ recovery error (Eq. (8)), characterization of all optimal multipliers (Eq. (10)), canonical existence, and sharp inequality (Eq. (11)) | `IsOptimalGenLaplaceMultiplier`, `canonicalGenLaplaceMultiplier`, `theorem_2_generalizedLaplace_L2` |
| Sec. 3, Corollary 2, Eq. (16) & lines 476–479 | Specialization $\mu = 2\nu$ via coordinate derivatives $D^{\nu e_j}$ and integer-order rewrite $\partial^\nu x / \partial t_j^\nu$ | `norm_opD_genLaplace_two_mul_sq_eq_sum`, `corollary_2_generalizedLaplace_L2_even`, `corollary_2_integer_order_rewrite` |
| Sec. 4, Eq. (17) & Corollary 3 (lines 483–518) | Spherical weight finiteness and optimal recovery of $D^\alpha$ from $\Lambda_\mu^{\nu/2}$ for $2 < p \le \infty$ | `sphericalWeightIntegralFracDiff`, `integrableOn_sphericalWeightIntegrandFracDiff`, `optimalMethodFracDiff`, `corollary_3_fracDiff_Lp` |
| Sec. 4, Theorem 3, Eqs. (18)–(21) (lines 522–682) | Exact $L^2$ recovery error (Eq. (18)), characterization of all optimal multipliers (repaired Eq. (20)), canonical existence, and sharp inequality (Eq. (21)) | `IsOptimalFracDiffMultiplier`, `canonicalFracDiffMultiplier`, `theorem_3_fracDiff_L2` |
| Sec. 4, Corollary 4, Eq. (25) & lines 684–726 | Specialization $\mu = 2\nu$ (repaired Eq. (20) & $\lambda_2$), via $D^{\nu e_j}$ and integer-order rewrite $\partial^\nu x / \partial t_j^\nu$ | `norm_opLambda_genLaplace_two_mul_sq_eq_sum`, `lambda1FracDiff_two_mul_eq`, `lambda2FracDiff_two_mul_eq`, `corollary_4_fracDiff_L2_even`, `corollary_4_integer_order_rewrite` |
