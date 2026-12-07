# Formalization of `arXiv:2403.17604v1` — *Massless fermions in black string spacetime*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Darlla, Ö. Yeşiltaş, and J. Furtado, *Massless fermions in black string spacetime* (`arXiv:2403.17604v1`), carried out across `Papers.arxiv_2403_17604` and two paper-independent `PaperLib` theory modules (`Complex.parabolicCylinderD` and `Polynomial.radialLaguerrePolyEigenfun`).

Minor typographical and algebraic discrepancies found in `main.tex` are logged in `## Formalization Notes`, together with verified counterexamples/discrepancy formulas and sharp amended formulations for all downstream derivations.

## Formalization Notes

The notes below record typographical and algebraic discrepancies observed in `main.tex` (`arXiv:2403.17604v1` by R. Darlla, Ö. Yeşiltaş, and J. Furtado). All locations are cited by exact line number in `main.tex` (and source equation/section labels where present). All underlying mathematical claims have been repaired and verified in `Papers.arxiv_2403_17604` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Christoffel symbol index typo (`main.tex:122`)**
   - **Printed**: $\Gamma^3_{13} = \Gamma^2_{31} = \frac{1}{r}$.
   - **Exact**: $\Gamma^2_{31} = 0$ and $\Gamma^3_{13} = \Gamma^3_{31} = \frac{1}{r}$ (for $r \neq 0$).
   - **Formalization**: `Papers.arxiv_2403_17604.bsChristoffel_erratum_231`, `Papers.arxiv_2403_17604.bsChristoffel_eq_invMetric_koszul`, and `Papers.arxiv_2403_17604.leviCivitaConnection_coordField_eq` in `Spacetime.lean`.

2. **Fock–Ivanenko spin connection summation convention (`main.tex:137,141–144`)**
   - **Printed**: $\Gamma_\mu = \frac{1}{4}\omega_{AB\mu}\gamma^A\gamma^B$ (`main.tex:137`) followed by $\Gamma_0 = \frac{1}{4}\omega_{01t}\gamma^0\gamma^1$, $\Gamma_2 = \frac{1}{4}\omega_{12\phi}\gamma^1\gamma^2$, $\Gamma_3 = \frac{1}{4}\omega_{13z}\gamma^1\gamma^3$ (`main.tex:141–144`), keeping only a single index ordering $(A < B)$.
   - **Exact**: Summing over all ordered pairs $(A, B) \in \{0,1,2,3\}^2$ with antisymmetric $\omega_{AB\mu} = -\omega_{BA\mu}$ yields $\Gamma_0 = 0$ (since $\gamma^0 = I_2$ commutes with $\gamma^1 = \sigma^1$), $\Gamma_1 = 0$, and twice the printed expressions on $\Gamma_2, \Gamma_3$ (since $\gamma^j\gamma^1 = -\gamma^1\gamma^j$ for $j \in \{2,3\}$).
   - **Formalization**: `fockIvanenkoFull_zero`–`fockIvanenkoFull_three` vs. `fockIvanenkoOrdered_zero`–`fockIvanenkoOrdered_three` in `Spacetime.lean`.

3. **Weyl matrix off-diagonal operators $\Delta_1, \Delta_2$ (`main.tex:149,170–171,175,181–182`)**
   - **Printed**: `main.tex:170–171` writes $-\frac{i\sqrt{A(r)}}{2r} \mp \frac{m}{r}$ inside $\Delta_1, \Delta_2$ in the homogeneous system $\Sigma_1\psi_1 + \Delta_1\psi_2 = 0$, $\Delta_2\psi_1 + \Sigma_2\psi_2 = 0$. Moving $\Delta_1\psi_2$ and $\Delta_2\psi_1$ to the right-hand side flips $-\frac{i\sqrt{A(r)}}{2r}$ to $+\frac{i\sqrt{A(r)}}{2r}$, so `main.tex:170–171` matches `main.tex:181–182` with $\Lambda(r)$ from `main.tex:175`. However, `main.tex:170–171` disagrees with the curved Dirac/Weyl reduction from $i\bar{\gamma}^\mu D_\mu \psi = 0$ (`main.tex:149`): with $\bar{\gamma}^2 = \sigma^2 / r$ and $\partial_\phi \psi = -im\psi$, the $m$-contribution is $i\bar{\gamma}^2(-im) = (m/r)\sigma^2$, whose off-diagonal entries are $\mp i m / r$ rather than $\mp m / r$, and the ordered spin connection $\Gamma_2, \Gamma_3$ gives $+\frac{i\sqrt{A(r)}}{2r}$ rather than $-\frac{i\sqrt{A(r)}}{2r}$ in the matrix operator (while the full spin connection doubles the $\Gamma_2, \Gamma_3$ contribution).
   - **Formalization**: `printedMatrixSystem_iff_sigma_lambda`, `weylRadialOp_vs_printedMatrixSystem`, and `weylRadialOp_mul_sqrt_iff` in `Spacetime.lean`.

4. **Diagonal $\frac{k}{\alpha r}$ terms in the coupled first-order system (`main.tex:189–190`)**
   - **Printed**: Multiplying `main.tex:181–182` by $\sqrt{A(r)}$, `main.tex:189–190` places $\mp \frac{k\sqrt{A(r)}}{\alpha r}$ on $\psi_2$ and $\psi_1$ (the off-diagonal right-hand side) rather than keeping $\mp \frac{k\sqrt{A(r)}}{\alpha r}\psi_1$ and $\pm \frac{k\sqrt{A(r)}}{\alpha r}\psi_2$ on the same component as $\Sigma_1 \psi_1$ and $\Sigma_2 \psi_2$. The resulting discrepancy on each row is $\frac{k\sqrt{A(r)}}{\alpha r}(\psi_1 - \psi_2)$.
   - **Formalization**: `radial181_mul_sqrt_iff` and `radial181_vs_printed189_discrepancy` in `Spacetime.lean`. Note that the downstream decoupling in `main.tex:196–207` starts from the printed system `main.tex:189–190` (`printedFirstOrderSystem`), which is formalized explicitly in `Decoupling.lean`.

5. **Component index typo in the decoupled $\psi_2$ equation (`main.tex:197`, label `d01`)**
   - **Printed**: $-A(r)^2 \psi''_2 + (\frac{1}{2}A(r)S(r) - A(r)A'(r))\psi'_1 + V_2(r)\psi_1 = E^2 \psi_2$, writing $\psi'_1$ and $V_2(r)\psi_1$ instead of $\psi'_2$ and $V_2(r)\psi_2$.
   - **Exact / Repaired**: $-A(r)^2 \psi''_2 + (\frac{1}{2}A(r)S(r) - A(r)A'(r))\psi'_2 + V_2(r)\psi_2 = E^2 \psi_2$.
   - **Formalization**: `decoupling_eq197`, `blackString_decoupling_eq196_eq197`, `printed_eq197_iff_of_repaired`, and the genuine black-string counterexample `printed_eq197_counterexample` ($\alpha = 1, \mu = 1/8, m = k = E = 0, r = 1, \psi_1 = 0, \psi_2(x) = (x^6 - x^3/2)^{1/8}$) in `Decoupling.lean`.

6. **Three discrepancies in the printed Liouville potential $U(r)$ (`main.tex:223–224`, label `d4`)**
   - **Printed**: Lists $\frac{(k - m\alpha)^2}{\alpha^2 r^2 A(r)^2}$, $+\frac{i(-k+m\alpha)}{r^2 \alpha A(r)}$, and $+\frac{A'(r)^2}{A(r)^2}$.
   - **Exact**: Applying the transformation `main.tex:215` to the $\psi_1$-equation `main.tex:196` produces `liouvilleExactPotential` with $\frac{(k - m\alpha)^2}{\alpha^2 r^2 A(r)}$, $+\frac{i(-k+m\alpha)}{r^2 \alpha A(r)^{1/2}}$, and $+\frac{A'(r)^2}{4 A(r)^2}$. Notice that Appendix A (`main.tex:346–352`) expands `liouvilleExactPotential` (not the printed `main.tex:223–224` formula).
   - **Formalization**: `eq196_iff_liouville_eq219`, `blackString_eq196_iff_liouville_eq219`, `liouvillePrintedPotential_sub_exact`, `liouvillePrintedPotential_ne_exact_witness`, and `liouvilleExactPotential_eq_nearPointC1` / `deriv_liouvilleExactPotential_eq_nearPointC2` / `half_deriv2_liouvilleExactPotential_eq_nearPointC3` in `Decoupling.lean`.

7. **Near-point expansion center, Figure 3 caption, and exterior QNM spectrum (`main.tex:231,252,263–266,346–352`, label `d5`)**
   - **Printed**: `main.tex:231` (label `d5`) and Appendix A (`main.tex:346–352`) write the expansion center symbol as $r_h$ (identifying it with the horizon radius at `main.tex:226`), whereas the formulas have denominators $r_h^3\alpha^3 - 4\mu$ that vanish identically at the true horizon $r_h = (4\mu/\alpha^3)^{1/3}$, and `main.tex:233` introduces the expansion point parameter as $a$ (with `main.tex:244` using $a$). Additionally, the Figure 3 caption (`main.tex:252`) writes `e = 10` for $E = 10$ and cites the Liouville potential equation (`d4`, $U(r)$) while plotting $U_a(r)$ from the near-point expansion (`d5`) at interior points $a \in \{0.1, 0.2, 0.3\} < r_h = 32^{1/3} \approx 3.175$.
   - **Exact / Repaired**: The Taylor expansion holds around any regular point $a \neq 0$ with $A(a) \neq 0$ (in particular $a > r_h$). Furthermore, for $\alpha > 0$, $\mu > 0$, and any exterior point $a > r_h$, neither $\nu(E)$ nor $\upsilon(E)$ can be real for any $E \in \mathbb{R}$, whereas real-energy roots $\nu(E) = 0$ can occur strictly inside the horizon ($0 < a < r_h$).
   - **Formalization**: `nearPoint_horizonRadius_singularity`, `nearPoint_coeffs_of_gt_horizonRadius` (`Decoupling.lean`), `fig3_potential_ordering`, `exterior_no_real_eigenvalue`, and `interior_horizon_real_energy_witness` (`NearPointSolutions.lean`).

8. **Three discrepancies in the printed asymptotic effective potential $V_{\mathrm{eff}}(r)$ (`main.tex:280–281`, label `d11`)**
   - **Printed**: $-\frac{1}{4}A'(r) - \frac{(-k+m\alpha)^2}{r^2\alpha^2} + \frac{i(k-m\alpha)A(r)^{3/2}}{r^2\alpha} + \frac{i(-k+m\alpha)\sqrt{A(r)A'(r)}}{2r\alpha} - \frac{1}{2}A(r)A''(r)$.
   - **Exact**: From `main.tex:196` and `main.tex:272,274`, the exact effective potential `asympVeffExact` is $-\frac{1}{4}A'(r)^2 - \frac{(-k+m\alpha)^2}{r^2\alpha^2}A(r) + \frac{i(k-m\alpha)A(r)^{3/2}}{r^2\alpha} + \frac{i(-k+m\alpha)\sqrt{A(r)}A'(r)}{2r\alpha} - \frac{1}{2}A(r)A''(r)$ (i.e., $A'(r)^2$ rather than $A'(r)$, an $A(r)$ factor on the second term, and $\sqrt{A(r)}\,A'(r)$ rather than $\sqrt{A(r)A'(r)}$).
   - **Formalization**: `asympRho_transform_iff`, `asympVeffPrinted_sub_asympVeffExact`, and `asympVeffPrinted_ne_asympVeffExact_witness` in `AsymptoticSolutions.lean`.

9. **Square-root typo $\sqrt{\alpha}$ in $V_\infty(r)$ (`main.tex:285`, label `d12`)**
   - **Printed**: $\frac{6i(-k+m\alpha)\mu}{\sqrt{\alpha} r^2}$ in the large-$r$ asymptotic potential $V_\infty(r)$.
   - **Exact**: Expanding `asympVeffExact` for $r \to \infty$ gives $-2\alpha^4 r^2 - (k - m\alpha)^2 + \frac{4\alpha\mu}{r} + \frac{6i(-k+m\alpha)\mu}{\alpha r^2} + O(r^{-3})$ (with $\alpha$, not $\sqrt{\alpha}$, in the denominator).
   - **Formalization**: `asympVeffExact_sub_asympVInfExact_isBigO`, `asympVInfPrinted_sub_asympVInfExact`, and `asympVInfPrinted_ne_asympVInfExact` in `AsymptoticSolutions.lean`.

10. **Factor and sign discrepancies in the small-$\alpha$ radial ODE and Laguerre eigenfunctions (`main.tex:293,297`, labels `14` and `d15`)**
    - **Printed**: `main.tex:293` writes $y'' + \left(\frac{(E^2 + k)r^2}{16\mu^2} - \frac{2}{r^2} + \frac{3ik\alpha^{3/2}}{8\mu}\right)y(r) = 0$, while `main.tex:297` writes $y_n = \frac{2^{1/4}}{\sqrt{r}}\exp\left(\frac{i\sqrt{E^2+k}\,\alpha r^2}{8\mu}\right) r^{5/2} L_n^{3/2}\left(-\frac{i(E^2+k)^{1/2} r^2 \alpha}{4\mu}\right)$.
    - **Exact**:
      - Substituting $Y_1(r) = r y(r)$ into `main.tex:289` (`-\frac{16\mu^2}{\alpha^2 r^2} Y_1'' + \frac{32\mu^2}{\alpha^2 r^3} Y_1' + V_\infty Y_1 = E^2 Y_1`) produces an $\alpha^2$ factor in $\frac{(E^2 - V_\infty(r))\alpha^2 r^2}{16\mu^2}$, uses $k^2$ (at $m=0$, vs. $k$ in `main.tex:293`), drops higher $O(\alpha^3)$/$O(\alpha^6)$ terms from $V_\infty$, and has denominator $\alpha$ instead of $\sqrt{\alpha}$ from `main.tex:285`.
      - In the resulting harmonic-oscillator Laguerre ODE, the solution `main.tex:297` (`asympLaguerreSol`) with $+i$ in the exponential solves $y'' + \left(\frac{(E^2 + k)\alpha^2 r^2}{16\mu^2} - \frac{2}{r^2} - \frac{3ik\alpha^{3/2}}{8\mu}\right) y(r) = 0$ (with $-\frac{3ik\alpha^{3/2}}{8\mu}$, whereas $+ \frac{3ik\alpha^{3/2}}{8\mu}$ corresponds to the conjugate exponential `asympLaguerreSolNeg`), both sharing the quantized energy spectrum $E_n$ (`main.tex:301`) under $9k\alpha > 4(5+4n)^2$ (`main.tex:305`).
    - **Formalization**: `asympSmallAlpha_subst_iff`, `asympSmallAlpha_coeff_VInfExact`, `asympLaguerreSol_ode`, `asympLaguerreSolNeg_ode`, `asympSmallAlphaPrintedCoeff_sub_negCoeff`, `asympSmallAlphaPrintedCoeff_sub_posCoeff`, `asympSmallAlphaPrintedCoeff_sub_VInfPrinted_m0`, and `asympLaguerreSol_witness` in `AsymptoticSolutions.lean`.

## Source & Attribution

- **Title**: *Massless fermions in black string spacetime*
- **Author(s)**: R. Darlla, Ö. Yeşiltaş, J. Furtado
- **Copyright**: Copyright © 2024 R. Darlla, Ö. Yeşiltaş, J. Furtado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17604 (`arXiv:2403.17604v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical coverage**:
  - **Section 2 (Black string spacetime & Weyl radial reduction)**: exterior Lorentzian manifold metric (`ContMDiffNondegenerateMetric`, `IsLorentzianMetric 3`, `TimeOrientation`) via `TauCeti`, orthonormal tetrad/cotetrad, Levi-Civita Koszul Christoffel symbols on all $4^3 = 64$ entries, spin connection $\omega_{AB\mu}$, Fock–Ivanenko coefficients $\Gamma_\mu$, curved Weyl equation reduction using `TauCeti.pauli`, and equivalence/discrepancy analysis of the first-order radial systems.
  - **Section 3 (Decoupling & Liouville transformation)**: exact decoupling into second-order equations for $\psi_1, \psi_2$ with potentials $V_1, V_2$, Liouville reduction $Y_1'' + U(r) Y_1 = 0$, exact discrepancy decomposition against the printed potential `U(r)`, and full identification of `U(a)`, `U'(a)`, and $\frac{1}{2} U''(a)$ with Appendix A coefficients `C_1, C_2, C_3` at any regular point $a \neq 0$ with $A(a) \neq 0$.
  - **Section 3.1 (Near-point solutions, Figure 3 & Appendix A)**: Weber parabolic cylinder ODE solutions $Y_1, Y_2$ via `Complex.parabolicCylinderD`, Wronskian linear independence, quantitative potential ordering from `fig3.eps.png` (`fig3_potential_ordering`), proof via a degree-24 Bernstein positivity certificate that no real energy $E \in \mathbb{R}$ solves the quantization condition outside the horizon (`exterior_no_real_eigenvalue`), and an intermediate-value witness showing real-energy solutions exist inside the horizon (`interior_horizon_real_energy_witness`).
  - **Section 3.2 (Asymptotic `r → ∞` & small-`α` solutions)**: asymptotic weight $\rho(r)$, exact effective potential $V_{\mathrm{eff}}(r)$, large-$r$ expansion $V_\infty(r)$ with an explicit $O(r^{-3})$ remainder bound at `Filter.atTop`, generalized Laguerre eigenfunctions $y_n(r)$ via `Polynomial.radialLaguerrePolyEigenfun`, energy spectrum $E_n$, threshold $9k\alpha > 4(5+4n)^2$, and exact reconciliation of sign/factor discrepancies in the printed small-$\alpha$ ODE.
- **Naming note**: Several Lean theorem names (`radial181_*`, `printed_eq197_*`, `eq196_iff_liouville_eq219`) encode line numbers of `main.tex` rather than compiled PDF equation numbers, while `bsChristoffel_erratum_231` encodes tensor indices $\Gamma^2_{31}$.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/ParabolicCylinder.lean`: `Complex.parabolicCylinderEven`, `Complex.parabolicCylinderOdd`, `Complex.parabolicCylinderD`, Weber ODEs, Wronskian non-vanishing, linear independence, and affine quadratic-potential ODE solver.
- `PaperLib/Analysis/OrthogonalPolynomials/Laguerre/RadialODE.lean`: `Polynomial.radialLaguerreEigenfun`, `Polynomial.radialLaguerrePolyEigenfun`, global/exterior second-order radial Laguerre ODEs, and non-vacuity witnesses.

### `Papers/arxiv_2403_17604` Modules
- `Papers/arxiv_2403_17604.lean`: Top-level paper export importing all five submodules.
- `Papers/arxiv_2403_17604/Defs.lean`: Lapse `blackStringLapse`, horizon radius `horizonRadius`, potentials `blackStringV1`, `blackStringV2`, `liouvilleExactPotential`, `liouvillePrintedPotential`, and Appendix A coefficients `nearPointC1`–`nearPointC3`.
- `Papers/arxiv_2403_17604/Spacetime.lean`: Black string geometry, `TauCeti` metric/Levi-Civita connection, spin connection, Fock–Ivanenko coefficients, and Weyl radial operators.
- `Papers/arxiv_2403_17604/Decoupling.lean`: Second-order decoupling, Liouville transformation, Appendix A Taylor identities, and counterexample/discrepancy theorems.
- `Papers/arxiv_2403_17604/NearPointSolutions.lean`: Parabolic cylinder solutions, Figure 3 check, exterior non-real QNM spectrum theorem, and interior IVT witness.
- `Papers/arxiv_2403_17604/AsymptoticSolutions.lean`: Asymptotic transform $\rho(r)$, $V_\infty(r)$ with $O(r^{-3})$ remainder, small-$\alpha$ Laguerre eigenfunctions, and quantized energies.
- `## Formalization Notes`: Detailed log of minor source discrepancies and verified repairs.
