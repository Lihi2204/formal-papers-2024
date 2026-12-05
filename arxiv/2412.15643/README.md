# Universal Inequalities for Eigenvalues of the Dirichlet Laplacian on Conformally Flat Riemannian Manifolds

Formalization in Lean 4 (under standard Lean axioms, with zero `sorry`s and zero custom axioms) of:

> Yong Luo, Xianjing Zheng, *"Universal inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian manifolds"*, `arXiv:2412.15643` (`arXiv:2412.15643v1`, 20 December 2024).

## Formalization Notes

The following discrepancies were identified while formalizing Yong Luo and Xianjing Zheng, *"Universal inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian manifolds"*, `arXiv:2412.15643v1` (`main.tex`, compiled lines 1–659):

### 1. Unadjusted Weight Exponents in Section 6 Radial Power Inequality

- **Source location**: `main.tex` (`arXiv:2412.15643v1`), Section 6, Equation `(6.3)` (lines 564–568) and lines 572–575.
- **Note**: For the radial conformal factor $f(r) = \ln\frac{2}{(1 - r^2)^{t/2}}$ ($e^{2f} = \frac{4}{(1 - r^2)^t}$), one has $e^{-4f} = \frac{(1 - r^2)^{2t}}{16}$, while $(f'(r))^2 = \frac{t^2 r^2}{(1 - r^2)^2}$ and $f''(r) + \frac{n-1}{r} f'(r) = \frac{t(n + (2 - n)r^2)}{(1 - r^2)^2}$. Substituting these into Proposition 1.4 (Eq. `(1.9)`) therefore produces the prefactor
  $$e^{-4f} (1 - r^2)^{-2} = \frac{(1 - r^2)^{2t - 2}}{16},$$
  whereas `main.tex` writes $(1 - |x|^2)^t$ in the $-\frac{t n^2}{2}$ integral on line 566, $(1 - |x|^2)^2 |x|^2$ in the $|x|^2$ integral on line 567, and $(1 - |x|^2)^t$ in the combined term on line 574. These exponents coincide with $2t - 2$ only when $t = 2$ (the Poincaré ball case of Section 5) or at $r = 0$.
- **Lean counterexample**: `Papers.arxiv_2412_15643.erratum_radial_weight_discrepancy` (`Papers/arxiv_2412_15643/RadialAndPoincareBall.lean`) exhibits a point $y \in \mathbb{B}^2$ with $\|y\| = 1/2$ at parameter $t = 0$, proving
  $$\frac{e^{-4 f(y)}}{(1 - \|y\|^2)^2} = \frac{1}{9} \ne \frac{1}{16} = \frac{(1 - \|y\|^2)^0}{16}.$$
- **Amended formalization**: `Papers.arxiv_2412_15643.radial_power_inequality` and `Papers.arxiv_2412_15643.proposition_6_2_repaired` retain the exact weight $(1 - \|x\|^2)^{2t - 2}$ on both terms.

### 2. Missing Factor of $n$ in the Section 6 Parameter Threshold

- **Source location**: `main.tex` (`arXiv:2412.15643v1`), Section 6, lines 569–570 and Proposition 6.2(i)–(ii) (lines 587–589).
- **Note**: In Equation `(6.3)` (line 567), the coefficient of $|x|^2$ is
  $$C(n, t) = -\frac{n^2 - 4n - 4}{4} t^2 + \frac{t(n - 2)n}{2} = \frac{t}{4}\bigl(2n(n - 2) - (n^2 - 4n - 4)t\bigr),$$
  whose nonzero root is $t = \frac{2n(n - 2)}{n^2 - 4n - 4}$. On lines 569, 587, and 589, `main.tex` drops the factor of $n$ in the numerator and writes $\frac{2(n - 2)}{n^2 - 4n - 4}$, asserting that $C(n, t) \ge 0$ whenever $t \le \frac{2(n - 2)}{n^2 - 4n - 4}$ for $2 \le n \le 4$ (or $0 \le t \le \frac{2(n - 2)}{n^2 - 4n - 4}$ for $n \ge 5$).
- **Lean counterexample**: `Papers.arxiv_2412_15643.erratum_radial_coeff_sign_counterexample` (`Papers/arxiv_2412_15643/RadialAndPoincareBall.lean`) proves that at $n = 3$ and $t = -1/2$, the stated condition $t = -\frac{1}{2} \le -\frac{2}{7} = \frac{2(n - 2)}{n^2 - 4n - 4}$ holds, while the actual coefficient is $C(3, -1/2) = -\frac{5}{16} < 0$.
- **Amended formalization**: `Papers.arxiv_2412_15643.radial_coeff_nonneg` and `Papers.arxiv_2412_15643.proposition_6_2_repaired` establish $C(n, t) \ge 0$ and the resulting eigenvalue bound using the exact threshold $\frac{2n(n - 2)}{n^2 - 4n - 4}$.

## Source & Attribution

- **Title**: *Universal inequalities for eigenvalues of the Dirichlet Laplacian on conformally flat Riemannian manifolds*
- **Author(s)**: Yong Luo, Xianjing Zheng
- **Copyright**: Copyright © 2024 Yong Luo, Xianjing Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15643 (`arXiv:2412.15643`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Carrier Architecture

Let $(U, g)$ be an open domain in Euclidean space $(\mathbb{R}^n, g)$ equipped with a smooth conformal metric $\widetilde{g} = e^{2f} g$ (`ConformalOpen hf`, constructed via `Bundle.ContMDiffRiemannianMetric.rescale` and `TauCeti.WithMetric`), and let $\Omega \Subset (U, \widetilde{g})$ be a bounded open domain (`IsCompact (closure Ω)`) supporting the divergence theorem on $C^1$ functions vanishing on $\partial\Omega$, with Dirichlet Laplacian eigenvalues $\lambda_0 \le \lambda_1 \le \dots \le \lambda_k$ and $L^2(\Omega, dV_{\widetilde{g}})$-orthonormal smooth eigenfunctions $u_0, \dots, u_{k-1}$ (`Δ̃ u_i = -λ_i u_i`, $u_i|_{\partial\Omega} = 0$).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General conformal Yang-type inequality (Sections 2–5)**:
  - **Proposition 1.1** (`proposition_1_1`, `proposition_1_1_sum`): directional universal inequality for any Euclidean coordinate function $x_p$ ($p \in \{0, \dots, n - 1\}$).
  - **Coordinate-summed inequality** (`proposition_1_1_general_conformal`): summing Proposition 1.1 over $p = 0, \dots, n - 1$ and integrating by parts yields
    $$\sum_{i=0}^{k-1} (\lambda_k - \lambda_i)^2 \left(n \int_\Omega e^{-2f} u_i^2\right) \le \sum_{i=0}^{k-1} (\lambda_k - \lambda_i)\left(4\lambda_i \int_\Omega e^{-2f} u_i^2 - (n^2 - 4n - 4) \int_\Omega e^{-4f} \|\nabla f\|_g^2 u_i^2 - 2n \int_\Omega e^{-4f} (\Delta_g f) u_i^2\right).$$
- **Upper half-space family $(\mathbb{R}_+^n, x_n^{-t} g)$ (Sections 4 & 6)**:
  - **Proposition 1.2** (`proposition_1_2`, Eq. `(1.7)`): general eigenvalue inequality for $f(x) = -\frac{t}{2}\ln x_n$ ($n \ge 1, t \in \mathbb{R}$).
  - **Theorem 1.3** (`theorem_1_3`, Eq. `(1.8)`): first eigenvalue gap bound $\lambda_1 - \lambda_0 \le \frac{4}{n}\left(\lambda_0 - \frac{n^2 - 2n - 4}{4}\right)$ on hyperbolic space $\mathbb{H}^n(-1) = (\mathbb{R}_+^n, x_n^{-2}g)$ ($t = 2$).
  - **Theorem 1.6** (`theorem_1_6`, Eq. `(1.11)`) & **Corollary 1.8** (`corollary_1_7`, Eq. `(1.12)`): higher-order Cheng–Yang-type bounds on $\mathbb{H}^n(-1)$ under density bounds $0 < \rho_{\min} \le x_n^{-2} \le \rho_{\max}$ and $0 < a \le x_n^2 \le b$.
  - **Proposition 6.1** (`proposition_6_1`, Eq. `(6.1)`): Payne–Pólya–Weinberger-type bound $\lambda_1 - \lambda_0 \le \frac{4}{n}\lambda_0$ across all three parameter regimes (i) $n \ge 5, t \ge 0$, (ii) $2 \le n \le 4, 0 \le t \le \frac{n}{-n^2/4 + n + 1}$, and (iii) $n \ge 5, t \le \frac{n}{-n^2/4 + n + 1}$.
- **Radial conformal factors and Poincaré ball family $(\mathbb{B}^n, 4(1 - \|x\|^2)^{-t}g)$ (Sections 5 & 6)**:
  - **Proposition 1.4** (`proposition_1_4`, Eq. `(1.9)`): Yang-type universal inequality for radial conformal factors $f(r)$ with coordinate-free origin handling (`radialLaplacian`).
  - **Radial power inequality** (`radial_power_inequality`): exact weighted inequality for $f(x) = \ln\frac{2}{(1 - \|x\|^2)^{t/2}}$ ($n \ge 1, t \in \mathbb{R}$).
  - **Corollary 1.5** (`corollary_1_5`, Eq. `(1.10)`) & **second proof of Theorem 1.3** (`theorem_1_3_of_poincareBall`): specialization to the Poincaré unit ball $\mathbb{H}^n(-1) = (\mathbb{B}^n, 4(1 - \|x\|^2)^{-2}g)$ ($t = 2$).
  - **Amended Proposition 6.2** (`proposition_6_2_repaired`): exact weighted gap inequality on $(\mathbb{B}^n, 4(1 - \|x\|^2)^{-t}g)$ with the exact $(1 - \|x\|^2)^{2t - 2}$ weight and sharp threshold $\frac{2n(n - 2)}{n^2 - 4n - 4}$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section (`main.tex`, `arXiv:2412.15643v1`) | Lean 4 Module (`namespace Papers.arxiv_2412_15643`) | Main Declarations |
|---|---|---|
| Section 2 (Preliminaries & Rayleigh–Ritz) | `Papers/arxiv_2412_15643/ConformalCalculus.lean` | `Eucl`, `flatMetricOpen`, `conformalMetricOpen`, `ConformalOpen`, `inner_mgradient_conformal`, `laplaceBeltrami_conformal`, `divergence_exp_smul_mgradient_conformal`, `rayleigh_quotient_le_of_dirichletEigenvalue`, `isLocalRiemannianIsometry_subtypeVal`, `inner_mgradient_flat_comp_val`, `laplaceBeltrami_flat_comp_val` |
| Section 3 (Proof of Proposition 1.1) | `Papers/arxiv_2412_15643/GeneralInequality.lean` | `coordGradTerm`, `laplaceBeltrami_coordFun`, `coordGradTerm_eq_laplaceBeltrami_add`, `green_identity_on_domain`, `green_symm_on_domain`, `proposition_1_1`, `proposition_1_1_sum` |
| Sections 4 & 5 (Coordinate-summed inequality) | `Papers/arxiv_2412_15643/ConformalSum.lean` | `flatNormSqGrad`, `flatLaplacian`, `proposition_1_1_general_conformal` |
| Sections 4 & 6 (Upper half-space $(\mathbb{R}_+^n, x_n^{-t}g)$) | `Papers/arxiv_2412_15643/UpperHalfSpace.lean` | `upperHalfSpace`, `upperHalfSpaceFactor`, `flatNormSqGrad_upperHalfSpaceFactor`, `flatLaplacian_upperHalfSpaceFactor`, `proposition_1_2`, `theorem_1_3`, `theorem_1_6`, `corollary_1_7`, `upperHalfSpace_coeff_nonpos`, `proposition_6_1` |
| Sections 5 & 6 (Radial factors, Poincaré ball $\mathbb{B}^n$, formalization notes & non-vacuity) | `Papers/arxiv_2412_15643/RadialAndPoincareBall.lean` | `unitBall`, `radialPowerFactor`, `poincareBallFactor`, `flatNormSqGrad_radialPowerFactor`, `flatLaplacian_radialPowerFactor`, `radialLaplacian`, `proposition_1_4`, `radial_power_inequality`, `corollary_1_5`, `theorem_1_3_of_poincareBall`, `radial_coeff_nonneg`, `proposition_6_2_repaired`, `erratum_radial_weight_discrepancy`, `erratum_radial_coeff_sign_counterexample`, `joint_nonvacuity_square_2d` |
| Root umbrella | `Papers/arxiv_2412_15643.lean` | Re-exports all five modules above |
