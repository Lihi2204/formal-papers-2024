# Formalization of `arXiv:2410.01271v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`; compiled TeX title: *"$T_\alpha$-harmonic functions in higher dimensions"*).

## Scope & Verification

All definitions, constructions, claims, lemmas, propositions, and theorems from the compiled source (`main.tex`) are formalized in `namespace Papers.arxiv_2410_01271` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven hypotheses. Several minor sign, normalization, exponent, and hypothesis discrepancies in `arXiv:2410.01271v1` are documented in [Formalization Notes](#formalization-notes), each paired with a formal counterexample and a proof of the sharp repaired statement (and all downstream theorems).

## Module Map

| Module | Contents & Source Correspondence |
|---|---|
| `OperatorsAndGreenIdentity.lean` | Differential operators $\Delta_\gamma$ (Equation `(1.1)`), $T_\alpha$ (Equation `(1.2)`), $\Delta_h$, radial derivative $R$, weighted Green's second identity (Theorem 1 / Equation `(1.11)`), annular Green identity (Equation `(1.13)` + sign counterexample), and spherical-mean Wronskian identity. |
| `MobiusTransformations.lean` | Ahlfors bracket $[x, y]$, Möbius involution $\varphi_a$, conformality, operator norm, Jacobian determinant, and ball change of variables. |
| `MobiusCovariance.lean` | Sphere pushforward under $\varphi_a$ and Möbius covariance of $T_\alpha$ and $\Delta_\gamma$ (Equation `(1.15)`). |
| `HypergeometricGreen.lean` | Euler hypergeometric ODE $H_{abc}$, Frobenius branches around $z = 1$ (`Claim 1`), radial $T_\alpha$-ODE, Euler transform (Equation `(1.12)`), fundamental solution $G_\alpha$, normalization constants $c_{\alpha,n}, d_{\alpha,n}$, and origin singularity asymptotics. |
| `OriginRepresentation.lean` | Subball representation on $r\mathbb{B}^n$ (Equation `(1.19)`), weighted Green integrability, origin representation (Equation `(1.14)`), and normalization/coefficient counterexamples. |
| `DirichletRepresentation.lean` | Two-point Green kernel $G_\alpha(x, y)$, scalar and vector potentials $P_\alpha[\phi], G_\alpha[\psi]$, general Dirichlet representation (Equation `(1.16)`, Theorem 2, Equation `(1.18)`), conformal-weight counterexample, and non-vacuity witness. |
| `HyperbolicGreen.lean` | Hyperbolic Green profile $g(r, t)$ and kernel $G_h(x, y)$, boundary/origin asymptotics, and Stoll's subball formula (Theorem 2 / Equation `(1.10)` + sign counterexample). |
| `HyperbolicPoisson.lean` | Hyperbolic Poisson–Szegő kernel $P_h$, potentials $P_h[\phi]$ and $G_h[\psi]$, Möbius invariance, and hyperbolic Dirichlet representation (Theorem 1). |
| `HyperbolicLipschitz.lean` | Global Lipschitz estimates for $P_h[\phi]$ `(A)`, $G_h[\psi]$ `(B)`, and solutions of the hyperbolic Poisson equation (Theorem 3), plus a non-vacuity witness. |
| `SphericalIntegrals.lean` | Spherical kernel estimates (Proposition 1.1, reverse-Dini Proposition 1.2, Proposition 1.3), Forelli–Rudin / Stoll bracket trichotomy (Lemma 1 / Equation `(1.24)`), and counterexamples for printed discrepancies. |
| `PlanarAlphaIntegral.lean` | Planar integral $I_\alpha(r)$ boundedness ($\alpha > 0$), logarithmic divergence ($\alpha = 0$), and blow-up regimes ($\alpha < 0$, $\alpha \le -1$). |
| `BoundaryGradientEstimates.lean` | Euclidean Poisson tangential (`S1`) and $K$-quasiregular (`S2`) derivative bounds, $T_\alpha$-Poisson radial derivative bounds (`S3`, `S4`), and global Lipschitz continuity on $\mathbb{B}^n$. |
| `BoundaryRegularity.lean` | Non-existence of constant-$1$ Dirichlet solutions for $\alpha \le -1$, Liu–Peng spherical-harmonic mode profiles, uniqueness on $\mathbb{B}^n$, and counterexample to printed `(H2)`. |
| `SphericalHarmonicDecay.lean` | Finite spherical-harmonic expansions `HasFiniteHarmonicExpansionLe`, spherical Laplacian integration by parts, rapid decay of smooth mode projections, and $C^j$ derivative bounds for harmonic polynomials. |
| `LiuPengBoundaryRegularity.lean` | Sharp Liu–Peng $C^\infty(\overline{\mathbb{B}^n})$ boundary-regularity characterization (Introduction, Theorem 1.1) and non-vacuity witnesses for both branches. |

## Source & Attribution

- **Title**: *Green function for $T_\alpha$-Laplacian in higher dimensions*
- **Author(s)**: M. Mateljević, N. Mutavdžić, B. Purtić
- **Copyright**: Copyright © 2024 M. Mateljević, N. Mutavdžić, B. Purtić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01271 (`arXiv:2410.01271v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records genuine mathematical discrepancies identified in the compiled LaTeX source `main.tex` of M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`), together with the corresponding Lean 4 counterexamples and repaired statements proved under standard Lean axioms.

### 1. Introduction, Theorem 1.1 (`main.tex:267-275`, condition `(H2)`)

- **Printed statement**: Condition `(H2)` states only that the nonzero boundary datum $f \in C^\infty(\mathbb{S}^{n-1})$ has a finite spherical-harmonic expansion, omitting the parameter quantization and degree bound from Liu–Peng (2004).
- **Counterexample**: `Papers.arxiv_2410_01271.liu_peng_printed_H2_counterexample` (`BoundaryRegularity.lean`) shows that for $n = 3$, $\gamma = 1/2 > -1/2$, and $f(x) = x_0$ (a single degree-$1$ spherical harmonic), the unique $\Delta_\gamma$-harmonic Dirichlet solution fails to lie in $C^2(\overline{\mathbb{B}^3})$ and hence fails to lie in $C^\infty(\overline{\mathbb{B}^3})$.
- **Repaired statement**: `Papers.arxiv_2410_01271.liu_peng_smooth_dirichlet_iff` (`LiuPengBoundaryRegularity.lean`) proves the sharp two-way characterization for $n \ge 2$ and $\gamma > -1/2$: the Dirichlet solution lies in $C^\infty(\overline{\mathbb{B}^n})$ if and only if either $\gamma \in \mathbb{N}$ `(H1)` or $\gamma = m + n/2 - 1$ for some $m \in \mathbb{N}$ and $f$ has spherical-harmonic expansion of degree at most $m$ `(H2_sharp)`.

### 2. Stoll's Hyperbolic Subball Formula (`main.tex:423-429`, Theorem 2 / Equation `(1.10)`)

- **Printed statement**: Equation `(1.10)` (Theorem 2) prints a `+` sign before the volume integral $\int_{r\mathbb{B}^n} g(|x|, r)\,\Delta_h u(x)\,(1 - |x|^2)^{-n}\,dV(x)$.
- **Counterexample**: `Papers.arxiv_2410_01271.stoll_hyperbolic_subball_sign_counterexample` (`HyperbolicGreen.lean`) shows that for $n = 3$, $u(x) = \|x\|^2 \in C^2(\mathbb{B}^3)$, and $r = 1/2$, the `+` sign gives a strictly positive right-hand side whereas $u(0) = 0$.
- **Repaired statement**: `Papers.arxiv_2410_01271.stoll_hyperbolic_subball_formula` (`HyperbolicGreen.lean`) proves the formula with the `-` sign (matching Stoll, Lemma 3.2, and the `-` sign in Theorem 1 on `main.tex:416`).

### 3. Annular Weighted Green Formula (`main.tex:702-708`, Equation `(1.13)`)

- **Printed statement**: Specializing the weighted Green identity (Equation `(1.11)`, Theorem 1) with $v = G_\alpha$ satisfying $T_\alpha G_\alpha = 0$ on $r\mathbb{B}^n \setminus \varepsilon\mathbb{B}^n$ prints $+\int_{r\mathbb{B}^n \setminus \varepsilon\mathbb{B}^n} (T_\alpha u) G_\alpha (1 - |x|^2)^{-\alpha - 1}\,dV(x)$ on the right-hand side instead of $-\int_{r\mathbb{B}^n \setminus \varepsilon\mathbb{B}^n} (T_\alpha u) G_\alpha (1 - |x|^2)^{-\alpha - 1}\,dV(x)$.
- **Counterexample**: `Papers.arxiv_2410_01271.weighted_green_annulus_sign_counterexample` (`OperatorsAndGreenIdentity.lean`) refutes the printed positive sign for $n = 3$, $\alpha = 0$, $u(x) = \|x\|^2$, $v(x) = 1$, $r = 1/2$, $\varepsilon = 1/4$.
- **Repaired statement**: `Papers.arxiv_2410_01271.weighted_green_annulus_of_tAlphaOp_right_eq_zero` (`OperatorsAndGreenIdentity.lean`) proves the formula with the `-` sign.

### 4. Normalization Constants $d_\alpha, c_\alpha$ and Origin Representation (`main.tex:710, 716-718`, Equation `(1.14)`)

- **Printed statement**: `main.tex:710` prints $d_\alpha = -\frac{1}{2}\frac{\Gamma((\alpha+n)/2)\Gamma((\alpha+2)/2)}{\Gamma(\alpha+1)\Gamma(n/2)}$ (missing the factor $(\alpha + 1)$ in the denominator, i.e., $\Gamma(\alpha+2)$ vs. $\Gamma(\alpha+1)$, and spherical-area normalization relative to unnormalized surface measure) and $c_\alpha = -2\frac{\Gamma(\alpha+1)\Gamma(n/2)}{\Gamma((\alpha+n)/2)\Gamma((\alpha+2)/2)}$ (wrong sign and inverted Gamma ratio).
- **Counterexample**: `Papers.arxiv_2410_01271.printed_cAlpha_dirRes0_counterexample` (`OriginRepresentation.lean`) shows that for $n = 3$, $\alpha = 0$, and $u \equiv 1$, the printed negative constant $c_\alpha$ fails Equation `(1.14)`.
- **Repaired statement**: `Papers.arxiv_2410_01271.tAlphaGreenConst`, `Papers.arxiv_2410_01271.tAlphaPoissonConst` (`HypergeometricGreen.lean`), and `Papers.arxiv_2410_01271.tAlpha_origin_representation` (`OriginRepresentation.lean`) establish the exact constants $d_{\alpha,n} = -\frac{\Gamma((\alpha+n)/2)\Gamma((\alpha+2)/2)}{2\,\omega_{n-1}\Gamma(\alpha+2)\Gamma(n/2)} < 0$ and $c_{\alpha,n} = \frac{\Gamma((\alpha+n)/2)\Gamma((\alpha+2)/2)}{\omega_{n-1}\Gamma(\alpha+1)\Gamma(n/2)} > 0$ (where $\omega_{n-1}$ is the area of $\mathbb{S}^{n-1}$).

### 5. Two-Point $T_\alpha$ Green Kernel (`main.tex:796`)

- **Printed statement**: `main.tex:796` writes $G_\alpha(x, y) = |\varphi_x'(y)|^{(n - 2 - \alpha)/2} G_\alpha(\varphi_x(y))$. Since $|\varphi_x'(y)| = (1 - |x|^2)/[x, y]^2$, this introduces an extraneous factor $(1 - |x|^2)^{(n - 2 - \alpha)/2}$ relative to the Möbius pullback in Equation `(1.15)`.
- **Counterexample**: `Papers.arxiv_2410_01271.printed_tAlphaGreenKernel_counterexample` (`DirichletRepresentation.lean`) shows that for $n = 3$, $\alpha = 0$, $u(y) = \|y\|^2$, and $x = \frac{1}{2} e_0$, the printed kernel fails Equation `(1.16)`.
- **Repaired statement**: `Papers.arxiv_2410_01271.tAlphaGreenKernel`, `Papers.arxiv_2410_01271.tAlpha_dirichlet_representation_scalar`, and `Papers.arxiv_2410_01271.tAlpha_dirichlet_representation` (`DirichletRepresentation.lean`) prove Equation `(1.16)` and Theorem 2 / Equation `(1.18)` with $G_\alpha(x, y) = [x, y]^{-(n - 2 - \alpha)} G_\alpha(\varphi_x(y))$.

### 6. Subball Representation Boundary Coefficient (`main.tex:855-860`, Equation `(1.19)`)

- **Printed statement**: The first term of Equation `(1.19)` prints $d_\alpha r^n\,{}_2F_1\!\left(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha+1; 1 - |x|^2\right) \int_{\mathbb{S}^{n-1}} u(r\zeta)\,dS(\zeta)$, which has an unbound variable $|x|^2$ instead of $r^2$ and uses $d_\alpha < 0$ instead of $-2(\alpha + 1) d_{\alpha,n} = c_{\alpha,n} > 0$.
- **Counterexample**: `Papers.arxiv_2410_01271.printed_taBr_coeff_counterexample` (`OriginRepresentation.lean`) refutes the printed coefficient for $n = 3$, $\alpha = 0$, $u \equiv 1$, and $r = 1/2$.
- **Repaired statement**: `Papers.arxiv_2410_01271.tAlpha_subball_representation` (`OriginRepresentation.lean`) proves Equation `(1.19)` with coefficient $c_{\alpha,n} r^n\,{}_2F_1\!\left(\frac{\alpha+n}{2}, \frac{\alpha+2}{2}; \alpha+1; 1 - r^2\right)$.

### 7. Majorant Integral Estimate (`main.tex:1028-1032`, Proposition 1.2)

- **Printed statement**: Proposition 1.2 asserts $I_\omega(r e_n) = \int_{\mathbb{S}^{n-1}} \frac{\omega(|e_n - t|)}{|x - t|^n}\,d\sigma(t) \le c\,\frac{\omega(1 - r)}{1 - r}$ for a general majorant $\omega$ without specifying the reverse-Dini growth condition (marked `XXX` in the source).
- **Counterexample**: `Papers.arxiv_2410_01271.sphereModulusIntegral_lipschitz_counterexample` (`SphericalIntegrals.lean`) proves that for the Lipschitz majorant $\omega(s) = s$, $I_\omega(r e_n) \gtrsim -\log(1 - r) \to \infty$ as $r \to 1^-$ while $\omega(1 - r)/(1 - r) = 1$.
- **Repaired statement**: `Papers.arxiv_2410_01271.sphereModulusIntegral_radial_le_of_reverseDini` (`SphericalIntegrals.lean`) proves the bound under the reverse-Dini hypothesis $\int_\delta^2 \frac{\omega(s)}{s^2}\,ds \le A\,\frac{\omega(\delta)}{\delta}$.

### 8. Shifted Spherical Power Integral Exponent (`main.tex:1034-1042`, Proposition 1.3)

- **Printed statement**: `main.tex:1037` prints $J_\alpha^\beta(r e_n) \le \frac{c_{\alpha,n}}{(1 - r)^{\beta - 1 - \alpha}}$, reversing the sign of the exponent in the denominator (it should be $(1 - r)^{1 + \alpha - \beta}$, consistent with the second display `main.tex:1041`).
- **Counterexample**: `Papers.arxiv_2410_01271.shiftedSpherePowerIntegral_printed_exponent_counterexample` (`SphericalIntegrals.lean`) shows that for $\alpha = \beta = 1$, $J_1^1(r e_n) \gtrsim (1 - r)^{-1} \to \infty$ whereas $(1 - r)^{-(\beta - 1 - \alpha)} = 1 - r \to 0$.
- **Repaired statement**: `Papers.arxiv_2410_01271.shiftedSpherePowerIntegral_radial_le` (`SphericalIntegrals.lean`) proves both $J_\alpha^\beta(r e) \le C / (1 - r)^{1 + \alpha - \beta}$ and $(1 - r)^\alpha J_\alpha^\beta(r e) \le C (1 - r)^{\beta - 1}$.

### 9. Forelli–Rudin / Stoll Bracket Integral (`main.tex:1045-1056`, Lemma 1 / Equation `(1.24)`)

- **Printed statement**: Lemma 1 (Equation `(1.24)`) states asymptotics as $\rho \to 1^-$ at fixed $r = |x| \in (1/2, 1)$ in terms of $(1 - \rho)^{-(s - n + 1)}$ and $\log(1 - \rho)$. At fixed $r < 1$, however, $[x, \rho\xi] \ge 1 - r > 0$ so $D(r, \rho)$ stays uniformly bounded as $\rho \to 1^-$; moreover, $\log(1 - \rho) < 0$ for $\rho \in (1/2, 1)$ whereas $D(r, \rho) > 0$.
- **Counterexamples**: `Papers.arxiv_2410_01271.bracketSphereIntegral_fixed_r_counterexample` and `Papers.arxiv_2410_01271.bracketSphereIntegral_critical_log_sign_counterexample` (`SphericalIntegrals.lean`).
- **Repaired statements**: `Papers.arxiv_2410_01271.bracketSphereIntegral_product_supercritical`, `Papers.arxiv_2410_01271.bracketSphereIntegral_product_critical`, `Papers.arxiv_2410_01271.bracketSphereIntegral_product_subcritical`, and `Papers.arxiv_2410_01271.bracketSphereIntegral_diagonal_trichotomy` (`SphericalIntegrals.lean`) prove the sharp two-sided trichotomy in $1 - \|x\|\rho$ (with $-\log(1 - \|x\|\rho)$ in the critical regime $s = n - 1$), as well as the diagonal specialization $\|x\| = \rho \to 1^-$.
