# Formalization of *Dynamical system describing cloud of particles in relativistic and non-relativistic framework* (`arXiv:2412.20791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Robert Stańczy and Dorota Bors, *Dynamical system describing cloud of particles in relativistic and non-relativistic framework* (`arXiv:2412.20791v1`, `pde04-arxiv.tex`). All counterexamples referenced below are formalized on genuine planar ODE and real-analytic carriers in [`Papers/arxiv_2412_20791/Errata.lean`](Papers/arxiv_2412_20791/Errata.lean).

### 1. Omitted Nonnegativity $b(x) \ge 0$ in the Lyapunov Function Theorem (`pde04-arxiv.tex:79-91`)

- **Source statement (`arXiv:2412.20791v1`, Section 5, Theorem 5.1)**:
  Assuming $z > 0$ and a nonnegative continuous function $r$ with $z b(x) - a(x) = -r(x)(z - x)$ (printed `zzb(x)-a(x)=-r(x)(z-x)` on line 82, corrected to `zb(x)-a(x)=-r(x)(z-x)` on line 90) and primitives $A, B$ with $A(z) = B(z) = 0$, Theorem 5.1 concludes that $V(x, y) = z B(x) - A(x) + y - z - z \log(y/z)$ is a nonincreasing Lyapunov function, writing $(z B(x) - A(x) + y - z \log y)' = -b(x)(y - z)^2 + (z b(x) - a(x))(z - x) \le 0$.
- **Note**: The nonnegativity hypothesis $b(x) \ge 0$ (present later in Section 7, line 133, together with $y > 0$ for $\log(y/z)$) is omitted in Theorem 5.1. Choosing $a(x) = -x$, $b(x) = -1$, $A(x) = (1 - x^2)/2$, $B(x) = 1 - x$, $r(x) = 1$, and $z = 1$ satisfies every printed hypothesis of Theorem 5.1, yet along a local integral curve $\gamma$ passing through $\gamma(0) = (1, 2)$ in $y > 0$, one has $(V \circ \gamma)'(0) = 1 > 0$.
- **Formalization resolution**: `hasDerivAt_lyapunovFun_nonpos` and `antitoneOn_lyapunovFun` in [`LyapunovAndStability.lean`](Papers/arxiv_2412_20791/LyapunovAndStability.lean) require `0 ≤ b` and `0 < y`. The counterexample without `0 ≤ b` is proved in `Papers.arxiv_2412_20791.errata_thm51_neg_b_counterexample`.

### 2. Printed Factor $x$ in the $8\pi$-Rescaled Coefficient $b(x)$ (`pde04-arxiv.tex:102, 179`)

- **Source statement (`arXiv:2412.20791v1`, Section 6, Example 3 and Section 7, Remark 1)**:
  The $8\pi$-rescaled relativistic system writes $a(x) = \frac{2 - 24\pi x}{1 - 8\pi x}$ and $b(x) = \frac{8\pi x}{1 - 8\pi x}$ alongside primitive $B(x) = -\log(1 - 8\pi x) - \log 2$, equilibrium $z = \frac{1}{16\pi}$, and identity $2(1 - 8\pi x)(z b - a) = 3(16\pi x - 1)$.
- **Note**: The numerator of $b(x)$ has a spurious factor $x$. At $z = \frac{1}{16\pi}$, the printed $b_{\mathrm{pr}}(x) = \frac{8\pi x}{1 - 8\pi x}$ satisfies $b_{\mathrm{pr}}(z) = 1 \neq B'(z) = 16\pi$, $z \, b_{\mathrm{pr}}(z) \neq a(z)$, and $2(1 - 8\pi z)(z \, b_{\mathrm{pr}}(z) - a(z)) \neq 3(16\pi z - 1)$. Under the $8\pi$-rescaling $x \mapsto 8\pi x$, $b(x) = \frac{8\pi}{1 - 8\pi x}$ is the derivative of $B(x)$ and satisfies both the equilibrium and structural identities.
- **Formalization resolution**: [`Defs.lean`](Papers/arxiv_2412_20791/Defs.lean) defines `rescaledRelB x = 8 * Real.pi / (1 - 8 * Real.pi * x)`, verified in `rescaledRel_primitives_and_structural`. The discrepancy for `printedRescaledB` is proved in `Papers.arxiv_2412_20791.errata_sec6_example3_printed_b_counterexample`.

### 3. Missing Factor $2$ in Section 6 Example 4 (`pde04-arxiv.tex:121`)

- **Source statement (`arXiv:2412.20791v1`, Section 6, Example 4)**:
  For the linear equation of state $p = \kappa c^2 \varrho$, line 121 displays
  $$V = 2y - (5 + 1/\kappa) x - 2 x_\kappa \log\bigl(y(1 - x)^{\delta_\kappa}\bigr) + C_\kappa.$$
- **Note**: The left-hand side omits a factor $2$ (unlike Examples 1–3, which display $2V$ or $16\pi V$). Using the normalized Lyapunov function $V(x, y) = z B(x) - A(x) + y - z - z \log(y/z)$, the right-hand side equals $2V$. At $\kappa = 1$ and $(x, y) = (0, 2)$, one has $V(0, 2) = 3 - \frac{5}{2}\log 2 > 0$, which differs from the printed right-hand side $2 V(0, 2)$.
- **Formalization resolution**: `two_mul_kappa_lyapunovFun` in [`LyapunovAndStability.lean`](Papers/arxiv_2412_20791/LyapunovAndStability.lean) proves the exact `2 * lyapunovFun ...` identity, and `Papers.arxiv_2412_20791.errata_sec6_example4_missing_two_counterexample` proves the mismatch at `κ = 1, (0, 2)`.

### 4. Third Hypothesis and Proof Inequalities in Theorem 7.1 (`pde04-arxiv.tex:137, 147, 148`)

- **Source statement (`arXiv:2412.20791v1`, Section 7, Theorem 7.1 and proof)**:
  Line 137 states the third hypothesis as $(a(0) + 1) w \, b(x) \ge a(x) - a(0)$ for $x \le w$, and line 147 writes along $y = (a(0) + 1) x$ that $\frac{y'}{x'} = (a(x) - b(x)(a(0) + 1) w)(a(0) + 1) / a(0) \le a(0) + 1$ for $x \le w$. Line 148 also writes on $0 \le y = x \le z$ that $y' = y(r(z - x) + b(z - y)) \le 0$ while concluding that the vector field is directed upwards.
- **Note**:
  1. Along the line $y = (a(0) + 1) x$, the vector-field ratio is $\frac{y'}{x'} = \bigl(a(x) - (a(0) + 1) x \, b(x)\bigr)(a(0) + 1)/a(0)$, so the tangent-barrier condition for $x \in [0, w]$ is $(a(0) + 1) x \, b(x) \ge a(x) - a(0)$ (NOT $w b(x)$, and restricted to $[0, w]$ rather than $x \le w$). For Corollary 2 (`nonrelA x = 2 - x`, `nonrelB x = 0`, `w = 2`), the literal $x \le w$ condition already fails at $x = -1$. Moreover, there exist global $C^1$ functions $a, b$ satisfying every literal printed hypothesis of Theorem 7.1—including $(a(0) + 1) w \, b(x) \ge a(x) - a(0)$ for all $x \le w$—and a genuine heteroclinic trajectory $\gamma$ from $(0, 0)$ to $(1, 1)$ whose first coordinate strictly exceeds $H^{-1}(E)$.
  2. On $0 \le y = x \le z$, $y' = y(r(x)(z - x) + b(x)(z - y)) \ge 0$ (not $\le 0$), matching the paper's stated upward direction.
- **Formalization resolution**: `slope_le_on_unstable_tangent`, `heteroclinic_x_le_upperBound` (`HeteroclinicBound.lean`), and `exists_heteroclinicTrajectory` (`HeteroclinicExistence.lean`) use the amended condition `∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x` (together with `0 < r x` for `x > z` and `E ∈ H '' (I ∩ Ici z)` so `H⁻¹(E)` is well-defined), and `diagonal_field_nonneg` proves `0 ≤ y'` on `[0, z]`. Both the negative-`x` failure and the full global $C^1$ overshoot counterexample are proved in `Papers.arxiv_2412_20791.errata_thm71_neg_x_nonrel` and `Papers.arxiv_2412_20791.errata_thm71_unrepaired_heteroclinic_counterexample`.

### 5. Logarithmic Coefficient and Radiation Bound in Corollary 3 (`pde04-arxiv.tex:205-239, 296`)

- **Source statement (`arXiv:2412.20791v1`, Section 7, Corollary 3 and Section 10, fourth bullet)**:
  Corollary 3 writes
  $$z B(x) - A(x) = -\frac{1 + 5\kappa}{2\kappa} x - \frac{1 + \kappa}{2\kappa}\frac{4\kappa + (1 + \kappa)^3}{4\kappa + (1 + \kappa)^2} \log(1 - x) + D_\kappa,$$
  uses the factor $\frac{1 + \kappa}{2\kappa}\frac{4\kappa + (1 + \kappa)^3}{4\kappa + (1 + \kappa)^2}$ in $D_\kappa$, $\alpha_\kappa$, and $X$, and concludes at $\kappa = 1/3$ that $X = 1 + \frac{25}{42} W(-8 \cdot 3^{41/50} \cdot 7^{9/50} e^{-6/5}/25) < 0.622$ (repeated in Section 10, line 296).
- **Note**: For $z = \frac{4\kappa}{4\kappa + (1 + \kappa)^2}$, $B'(x) = \frac{1 + \kappa}{2(1 - x)}$, and $A'(x) = \frac{4\kappa - (1 + 5\kappa)x}{2\kappa(1 - x)}$, the exact coefficient of $-\log(1 - x)$ in $z B(x) - A(x)$ is
  $$c_\kappa = \frac{1 + \kappa}{2\kappa}\bigl(\kappa z + 1\bigr) = \frac{(5\kappa + 1)(1 + \kappa)^2}{2\kappa\bigl(4\kappa + (1 + \kappa)^2\bigr)},$$
  rather than $\frac{1 + \kappa}{2\kappa}\frac{4\kappa + (1 + \kappa)^3}{4\kappa + (1 + \kappa)^2}$, giving $\alpha_\kappa = \frac{4\kappa + (1 + \kappa)^2}{(1 + \kappa)^2}$. The two expressions agree at $\kappa = 1$ but differ for $\kappa \neq 1$: at $\kappa = 1/3$, $c_{1/3} = 16/7$ (printed $c_{1/3}^{\mathrm{pr}} = 50/21$), $\alpha_{1/3} = 7/4$ (printed $42/25$), and the true bound is $X = 1 + \frac{4}{7} W\bigl(-(7/3)^{3/16} e^{-5/4}\bigr) \approx 0.63912$, which strictly exceeds $0.622 = 311/500$ while remaining strictly below Bondi's $0.64 = 16/25$.
- **Formalization resolution**: `kappa_potential_eq`, `constDKappa_eq`, `kappa_heteroclinicUpperBound_eq`, `kappa_one_third_upperBound_eq`, and `kappa_one_third_lt` in [`AstrophysicalBounds.lean`](Papers/arxiv_2412_20791/AstrophysicalBounds.lean) prove the exact formulas for all $\kappa > 0$ and the bound $X < 16/25$. The mismatch with the printed expression and the lower bound $311/500 < X$ are proved in `Papers.arxiv_2412_20791.errata_cor3_log_coeff_and_bound_counterexample`.

### 6. Reversed Ordering $w \ge z \ge x_0 > 0$ in Remark 2 (`pde04-arxiv.tex:246`)

- **Source statement (`arXiv:2412.20791v1`, Section 7, Remark 2)**:
  For the antitone nullcline map $x \colon [0, (a(0)+1)w] \to [w, x_0]$ satisfying $a(x(y)) = y \, b(x(y))$, $x(z) = z$, $x((a(0)+1)w) = w$, and $a(x_0) = 0$, line 246 states $w \ge z \ge x_0 > 0$.
- **Note**: Since $x(y)$ is nonincreasing and $0 \le z \le (a(0) + 1)w$, the endpoints of the target interval $[w, x_0] \ni z$ satisfy $0 < w \le z \le x_0$, the reverse of $w \ge z \ge x_0$. For Corollary 1 ($a(x) = \frac{2 - 3x}{1 - x}$, $b(x) = \frac{1}{1 - x}$), one has $w = 1/3 < z = 1/2 < x_0 = 2/3$.
- **Formalization resolution**: `existsUnique_extended_nullcline_curve` (`HeteroclinicBound.lean`) and `rel_extended_nullcline_curve`, `kappa_extended_nullcline_curve` (`AstrophysicalBounds.lean`) use `0 < w ≤ z ≤ x₀`, and `Papers.arxiv_2412_20791.errata_remark2_order_counterexample` verifies $1/3 < 1/2 < 2/3$ for the stiff relativistic system.

### 7. Stability Condition and Eigenvalue Real-Part Formulas in Sections 8–9 (`pde04-arxiv.tex:257, 262`)

- **Source statement (`arXiv:2412.20791v1`, Section 8 and Section 9, second bullet)**:
  1. Line 257 writes $2\lambda_{+/-} = -(1 + a) - \sqrt{(1 - a)^2 - 4 z r}$, claims $\operatorname{Re}(\lambda_{+/-}) = -(1 + a(z))$ when $4 z r(z) > (1 - a(z))^2$, claims $\operatorname{Re}(\lambda_{+/-}) < -2a(z)$ when $4 z r(z) \le (1 - a(z))^2$, and concludes that $(z, z)$ is asymptotically stable whenever $a(z) > -1$.
  2. Section 9 (line 262) writes the complex eigenvalues at $(1/2, 1/2)$ as $-1 + i\sqrt{3}$ and $-1 - i\sqrt{-3}$.
- **Note**:
  1. For $4 z r(z) > (1 - a(z))^2$, the trace is $-(1 + a(z))$, so $\operatorname{Re}(\lambda_{+/-}) = -(1 + a(z))/2$ (missing factor $1/2$). At $(a_z, z, r_z) = (1, 1/2, 6)$, the eigenvalue $\mu_1 = -1 + i\sqrt{3}$ has $\operatorname{Re}(\mu_1) = -1 \neq -(1 + 1)$.
  2. For $4 z r(z) \le (1 - a(z))^2$, $\operatorname{Re}(\lambda_{+/-}) < -2a(z)$ fails: at $(a_z, z, r_z) = (1, 1, 0)$ (so $4 z r_z = 0 \le 0$), $\mu_2 = -1$ is an eigenvalue with $\operatorname{Re}(\mu_2) = -1 \not< -2$.
  3. Under $z b(x) - a(x) = -r(x)(z - x)$ with $b \ge 0$, $r \ge 0$, and $z > 0$, the condition $a(z) > -1$ alone does not guarantee asymptotic stability of $(z, z)$: the determinant condition $a(z) + z r(z) > 0$ is also required. For $a \equiv b \equiv r \equiv 0$ and $z = 1$, every point $(c, c)$ is a stationary solution, so $(1, 1)$ is not locally asymptotically stable despite $a(1) = 0 > -1$.
  4. In line 262, $-1 - i\sqrt{-3}$ is a sign typo for $-1 - i\sqrt{3}$.
- **Formalization resolution**: `jacobianStationary_spectral_properties`, `jacobianStationary_charpoly_re_neg_iff`, `isLocallyAsymptoticallyStable_stationary`, and `rel_stationary_eigenvalues` in [`LyapunovAndStability.lean`](Papers/arxiv_2412_20791/LyapunovAndStability.lean) establish the exact real parts, Routh–Hurwitz criterion `-1 < a z ∧ 0 < a z + z * r z`, and eigenvalues `-1 ± i √3`. The counterexamples are proved in `Papers.arxiv_2412_20791.errata_sec8_zero_field_not_asymptotically_stable` and `Papers.arxiv_2412_20791.errata_sec8_eigenvalue_formula_counterexample`.

### 8. Numerical Decimal Values in Section 10 (`pde04-arxiv.tex:293-294`)

- **Source statement (`arXiv:2412.20791v1`, Section 10, first and second bullets)**:
  Lines 293–294 print $8/9 = 0.97$ (Buchdahl bound) and $12\sqrt{2} - 16 = 0.95$ (Bondi bound for $\varrho \ge 0$).
- **Note**: Numerically, $8/9 = 0.888\dots < 0.89 \neq 0.97$, whereas $12\sqrt{2} - 16 = 0.97056\dots > 0.97 \neq 0.95$.
- **Formalization resolution**: `section10_mass_radius_comparisons` in [`AstrophysicalBounds.lean`](Papers/arxiv_2412_20791/AstrophysicalBounds.lean) establishes the true ordering `16 / 25 < 7 / 10 < 3 / 4 < 8 / 9 < 12 * √2 - 16 < 1`, and `Papers.arxiv_2412_20791.errata_sec10_numerical_typos_counterexample` proves `8 / 9 < 89 / 100`, `8 / 9 ≠ 97 / 100`, `97 / 100 < 12 * √2 - 16`, and `12 * √2 - 16 ≠ 95 / 100`.

## Source & Attribution

- **Title**: *Dynamical system describing cloud of particles in relativistic and non-relativistic framework*
- **Author(s)**: Robert Stańczy, Dorota Bors
- **Copyright**: Copyright © 2024 Robert Stańczy, Dorota Bors (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20791 (`arXiv:2412.20791v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This repository contains a Lean 4 formalization of Robert Stańczy and Dorota Bors, *Dynamical system describing cloud of particles in relativistic and non-relativistic framework* (`arXiv:2412.20791v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Sections 1–4 (`Defs`, `AstrophysicalBounds`)**: Planar dynamical system `cloudField a b` (`x' = y - x`, `y' = a(x) y - b(x) y^2`), heteroclinic trajectories `IsHeteroclinicTrajectory`, the linear pressure identity $p = \theta \varrho$ from the Smoluchowski–Poisson equation of state with $P = \mathrm{id}$ (Section 3), and the logarithmic-radius $t = \log r$ reduction of the static Tolman–Oppenheimer–Volkoff (TOV) equations with linear equation of state $p = \kappa c^2 \varrho$ (`tov_change_of_variables`, `tov_change_of_variables_stiff`, `tov_change_of_variables_of_integral`, Section 4).
- **Sections 5–6 (`LyapunovAndStability`)**: Construction, derivative identity, monotonicity along integral curves, and strict positive-definiteness of the Lyapunov functional `lyapunovFun` on $I \times (0, \infty)$ (Section 5, Theorem 5.1, with the omitted hypothesis `0 ≤ b`), together with closed-form Lyapunov formulas and structural relations for the non-relativistic Smoluchowski–Poisson model, the stiff relativistic TOV model ($p = c^2 \varrho$), its $8\pi$-rescaled variant, and the general linear equation of state $p = \kappa c^2 \varrho$ for $\kappa > 0$ (Section 6).
- **Section 7 (`HeteroclinicBound`, `HeteroclinicExistence`, `AstrophysicalBounds`)**: Full proof of existence (`exists_heteroclinicTrajectory`, instantiated to all four astrophysical models via the $C^1$ unstable saddle separatrix at `(0, 0)`, roof and Lyapunov-sublevel compact trapping, and Barbalat convergence) and the general coordinate upper bound $x(t) \le H^{-1}\bigl((a(0)+1)w - z - z\log((a(0)+1)w/z)\bigr)$ (Theorem 7.1, using the repaired tangent-barrier condition on `[0, w]` and well-definedness of $H^{-1}$); closed-form square-root and Lambert-$W$ bounds for Corollaries 1–3 and Remark 1 (`X < 0.7` for $\kappa = 1$, exact $8\pi$-rescaling, `X = 2 + 2 √(2 - log 3)` for Smoluchowski–Poisson, exact formula for all $\kappa > 0$, agreement at $\kappa = 1$, and `X < 0.64` for $\kappa = 1/3$); and smooth extended antitone nullcline parameterizations (Remark 2).
- **Sections 8–9 (`LyapunovAndStability`)**: Linearization at `(0, 0)` (saddle eigenvalues `-1`, `a(0)`, eigenvectors `[1, 0]`, `[1, a(0) + 1]`, saddle instability, and asymptotic slope `y(t)/x(t) → a(0) + 1` as `t → -∞`), linearization and Routh–Hurwitz characterization at `(z, z)` (`-1 < a(z)` and `0 < a(z) + z r(z)`), complex-focus real part `-(1 + a(z)) / 2`, and stability verifications for the non-relativistic, stiff relativistic (`-1 ± i √3`), and general $\kappa > 0$ TOV models.
- **Section 10 (`AstrophysicalBounds`)**: Verified ordering of the mass-radius ratio limits `16/25 < 7/10 < 3/4 < 8/9 < 12√2 - 16 < 1` and conditional TOV mass-radius ratio bounds `2 G m(r)/(r c²) < 0.7 < 3/4` for $p = c^2 \varrho$ and `< 0.64` for $p = c^2 \varrho / 3$ along heteroclinic radial profiles. (The illustrative phase portraits and parameter-dependence plots in `dyn.pdf`, `lap.pdf`, `sol.pdf`, `pyttt.pdf`, `cuv.pdf`, and `cus.pdf`, together with the `0.55` numerical evaluation cited from Chavanis and Bors–Stańczy in Section 10, are non-theorem illustrations/literature references.)
- **Statement Discrepancies (`Errata`)**: Eight statement and numerical discrepancies in `arXiv:2412.20791v1` are documented in `## Formalization Notes` with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2412_20791/Errata.lean).

## Module Structure

- [`Papers/arxiv_2412_20791.lean`](Papers/arxiv_2412_20791/): Root entry point importing all formalization modules.
- [`Papers/arxiv_2412_20791/Defs.lean`](Papers/arxiv_2412_20791/Defs.lean): Planar vector field, heteroclinic predicate, Lyapunov functions, astrophysical models, and TOV change of variables.
- [`Papers/arxiv_2412_20791/LyapunovAndStability.lean`](Papers/arxiv_2412_20791/LyapunovAndStability.lean): Sections 5–6 Lyapunov identities and Sections 8–9 stability analysis.
- [`Papers/arxiv_2412_20791/HeteroclinicBound.lean`](Papers/arxiv_2412_20791/HeteroclinicBound.lean): Positivity, slope `a(0) + 1`, nullclines, roof trapping, and Section 7 Theorem 7.1 upper bound.
- [`Papers/arxiv_2412_20791/HeteroclinicExistence.lean`](Papers/arxiv_2412_20791/HeteroclinicExistence.lean): Existence of heteroclinic trajectories for Theorem 7.1 and all four astrophysical models.
- [`Papers/arxiv_2412_20791/AstrophysicalBounds.lean`](Papers/arxiv_2412_20791/AstrophysicalBounds.lean): Sections 3–4 bridges, Section 7 Corollaries 1–3 and Remarks 1–2, and Section 10 TOV mass-radius bounds.
- [`Papers/arxiv_2412_20791/Errata.lean`](Papers/arxiv_2412_20791/Errata.lean): Genuine-carrier counterexamples for all discrepancies listed in `## Formalization Notes`.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2412.20791v1`) | Lean 4 Declarations (`Papers.arxiv_2412_20791`) |
|:--- |:--- |
| Section 1 (Planar cloud system & heteroclinic trajectory) | `cloudField`, `cloudField_zero`, `IsHeteroclinicTrajectory` |
| Section 3 (Smoluchowski–Poisson EOS $p = \theta\varrho$ & system) | `smoluchowski_poisson_pressure_id`, `nonrelA`, `nonrelB`, `exists_heteroclinicTrajectory_nonrel` |
| Section 4 (TOV equation & logarithmic-radius reduction) | `tov_change_of_variables`, `tov_change_of_variables_stiff`, `tov_change_of_variables_of_integral` |
| Section 5, Theorem 5.1 (Lyapunov function) | `lyapunovPotential`, `lyapunovFun`, `hasDerivAt_lyapunovFun_structural`, `hasDerivAt_lyapunovFun_nonpos`, `antitoneOn_lyapunovFun`, `lyapunovFun_nonneg`, `lyapunovFun_eq_zero_iff` (`errata_thm51_neg_b_counterexample` in `Errata.lean`) |
| Section 6 (Astrophysical Lyapunov examples 1–4) | `nonrel_primitives_and_structural`, `two_mul_nonrel_lyapunovFun`, `rel_primitives_and_structural`, `two_mul_rel_lyapunovFun`, `rescaledRel_primitives_and_structural`, `sixteen_pi_mul_rescaledRel_lyapunovFun`, `kappa_primitives_and_structural`, `two_mul_kappa_lyapunovFun` (`errata_sec6_example3_printed_b_counterexample`, `errata_sec6_example4_missing_two_counterexample` in `Errata.lean`) |
| Section 7, Theorem 7.1 (Heteroclinic bound & existence) | `heteroclinic_pos`, `tendsto_heteroclinic_slope_atBot`, `slope_le_on_unstable_tangent`, `diagonal_field_nonneg`, `existsUnique_nullcline_curve`, `roofSet`, `heteroclinic_mem_roof`, `heteroclinic_lyapunovPotential_le`, `heteroclinicUpperBound`, `heteroclinic_x_le_upperBound`, `exists_heteroclinicTrajectory` (`errata_thm71_neg_x_nonrel`, `errata_thm71_unrepaired_heteroclinic_counterexample` in `Errata.lean`) |
| Section 7, Corollary 1 & Remark 1 (Stiff relativistic & $8\pi$-rescaled) | `exists_heteroclinicTrajectory_rel`, `rel_heteroclinicPotential_eq`, `rel_heteroclinicUpperBound_eq`, `rel_heteroclinicUpperBound_lt`, `rel_heteroclinic_x_le`, `exists_heteroclinicTrajectory_rescaledRel`, `rescaledRel_heteroclinicUpperBound_eq`, `rescaledRel_heteroclinic_x_le` |
| Section 7, Corollary 2 (Non-relativistic bound) | `nonrel_heteroclinicPotential_eq`, `nonrel_heteroclinicUpperBound_eq`, `nonrel_heteroclinic_x_le` |
| Section 7, Corollary 3 (General $\kappa > 0$ & $\kappa = 1, 1/3$) | `exists_heteroclinicTrajectory_kappa`, `kappa_potential_eq`, `constDKappa_eq`, `constEKappa_eq`, `exists_kappa_upperBound`, `kappa_heteroclinicUpperBound_eq`, `kappa_heteroclinic_x_le`, `kappa_one_agreement`, `kappa_one_upperBound_eq_rel`, `kappa_one_third_lt`, `kappa_one_third_upperBound_eq` (`errata_cor3_log_coeff_and_bound_counterexample` in `Errata.lean`) |
| Section 7, Remark 2 (Smooth extended antitone nullcline parameterizations) | `existsUnique_extended_nullcline_curve`, `rel_extended_nullcline_curve`, `nonrel_degenerate_nullcline_curve`, `kappa_extended_nullcline_curve` (`errata_remark2_order_counterexample` in `Errata.lean`) |
| Section 8 (Stability of $(0, 0)$ and $(z, z)$; slope $a(0)+1$) | `jacobianOrigin`, `hasFDerivAt_cloudField_origin`, `jacobianOrigin_mulVec_stable`, `jacobianOrigin_mulVec_unstable`, `not_isLyapunovStable_origin`, `tendsto_slope_atBot_of_isIntegralCurveOn_Iic`, `jacobianStationary`, `hasFDerivAt_cloudField_stationary`, `jacobianStationary_spectral_properties`, `jacobianStationary_charpoly_re_neg_iff`, `isLocallyAsymptoticallyStable_stationary`, `isLocallyAsymptoticallyStable_stationary_of_pos` (`errata_sec8_zero_field_not_asymptotically_stable`, `errata_sec8_eigenvalue_formula_counterexample` in `Errata.lean`) |
| Section 9 (Stability examples) | `isLocallyAsymptoticallyStable_nonrel`, `hasDerivAt_relA_and_relB`, `rel_stationary_values`, `rel_stationary_eigenvalues`, `isLocallyAsymptoticallyStable_rel`, `isLocallyAsymptoticallyStable_kappa` |
| Section 10 (Mass-radius ratio limits) | `section10_mass_radius_comparisons`, `tov_mass_radius_bound_stiff`, `tov_mass_radius_bound_radiation` (`errata_sec10_numerical_typos_counterexample` in `Errata.lean`) |
