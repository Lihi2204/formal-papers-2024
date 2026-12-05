# Irregular Fixation: I. Fixed Points and Librating Orbits of the Brown Hamiltonian

Formalization in Lean 4 of the analytical theory in Evgeni Grishin, *Irregular Fixation: I. Fixed points and librating orbits of the Brown Hamiltonian* (`arXiv:2407.05122v1`, MNRAS, 533, 486, 2024).

## Formalization Notes

The following discrepancies between compiled expressions in `mnras_guide.tex` (`arXiv:2407.05122v1`) and their exact mathematical derivations were identified during formalization:

1. **Coplanar circular nodal and longitude-of-pericentre precession rates (`Section 2.1.1`, `mnras_guide.tex:211`)**:
   Differentiating the total Delaunay Hamiltonian $\mathcal{H}_{\rm sec} + \mathcal{H}_{\rm B}$ (`Eq. (8)`, `mnras_guide.tex:199`) with respect to $H_1$ and evaluating at the coplanar circular limit ($e_1 = 0$, $\iota = 0$, $G_1 = H_1 = L_1$) gives
   $$\tau_{\rm sec} \frac{d\Omega_1}{dt} = \tau_{\rm sec}\left(\frac{\partial \mathcal{H}_{\rm sec}}{\partial H_1} + \frac{\partial \mathcal{H}_{\rm B}}{\partial H_1}\right) = -1 + \frac{9}{24}\epsilon_{\rm SA}, \qquad \tau_{\rm sec} \frac{d\varpi_1}{dt} = \tau_{\rm sec}\left(\frac{d\omega_1}{dt} + \frac{d\Omega_1}{dt}\right) = 1 + \frac{225}{24}\epsilon_{\rm SA},$$
   so that multiplying by $\frac{3}{4}\epsilon$ yields $\frac{3}{4}\epsilon\left(1 + \frac{225}{24}\epsilon\right) = \frac{3}{4}\epsilon + \frac{225}{32}\epsilon^2$ in agreement with `Eq. (1)`. In `mnras_guide.tex:211`, the Brown nodal rate $\dot{\Omega}_1$ is printed as $-9\epsilon_{\rm SA}/32$ (missing the quadrupole contribution $-1$ and using denominator $32$ instead of $24$, even though $9/24$ is used in the next step), and $\dot{\varpi}_1$ is printed as $2 + 225\epsilon_{\rm SA}/24$ instead of $1 + 225\epsilon_{\rm SA}/24$.
   - **Formalization & counterexample**: [`tauSecOmegaNodeDot_coplanar_circular`](Papers/arxiv_2407_05122/Hamiltonian.lean) and [`tauSecVarpiDot_coplanar_circular`](Papers/arxiv_2407_05122/Hamiltonian.lean) establish the exact Delaunay partial derivatives, and [`coplanar_nodal_varpi_paper_counterexample`](Papers/arxiv_2407_05122/Hamiltonian.lean) provides a compiling counterexample at $\epsilon_{\rm SA} = 1/10$.

2. **Eccentricity equation of motion (`Section 2.1.1`, `Eq. (11)`, `mnras_guide.tex:215-216`)**:
   Differentiating the Brown Hamiltonian $\mathcal{H}_{\rm B}$ with respect to $\omega_1$ via $\frac{d}{d\omega_1}(\sin^2\omega_1) = \sin(2\omega_1)$ and substituting $\tau_{\rm sec} = L_1 / (6C)$ gives
   $$\left.\tau_{\rm sec}\frac{de_1}{dt}\right|_{\rm B} = -\tau_{\rm sec}\frac{\sqrt{1 - e_1^2}}{L_1 e_1}\frac{\partial \mathcal{H}_{\rm B}}{\partial\omega_1} = -\frac{45}{16}\epsilon_{\rm SA}(1 - e_1^2)e_1\cos\iota\sin^2\iota\sin(2\omega_1).$$
   In `arXiv:2407.05122v1` (`mnras_guide.tex:216`), `Eq. (11)` prints $+\frac{45}{64}\epsilon_{\rm SA}(1 - e_1^2)e_1\cos\iota\sin^2\iota\cos(2\omega_1)$, replacing $\sin(2\omega_1)$ by $\cos(2\omega_1)$ and replacing the prefactor $-45/16$ by $+45/64$ (line 215 also prints a redundant $1/\tau_{\rm sec}$ in the intermediate denominator). At the fixed-point angle $\omega_1 = \pi/2$, $\sin(2\omega_1) = 0$ whereas $\cos(2\omega_1) = -1 \neq 0$.
   - **Formalization & counterexample**: [`tauSecDeDtBrown_eq_deriv`](Papers/arxiv_2407_05122/Hamiltonian.lean) establishes the exact derivative identity, and [`tauSecDeDtBrown_paper_cos_counterexample`](Papers/arxiv_2407_05122/Hamiltonian.lean) provides a compiling counterexample at $\epsilon_{\rm SA} = 1/10$, $e_1 = 1/2$, $\iota = \pi/3$, $\omega_1 = \pi/2$.

3. **Mutual inclination exponent at the fixed point (`Section 2.2`, `mnras_guide.tex:259` and `Eq. (16)`, `mnras_guide.tex:275`)**:
   With $x^2 = 1 - e_1^2$ ($x > 0$), the conserved vertical angular momentum $j_z = \sqrt{1 - e_1^2}\cos\iota$ satisfies $\cos\iota = j_z / x$ (printed as $\cos\iota = j_z / x^{1/2}$ in prose on line 259, whereas `Eq. (13)` on line 261 uses $\cos\iota = j_z / x$). Since $x_{\rm fix}^2 = 1 - e_{\rm fix}^2 = \sqrt{\frac{5(1 + \frac{9}{8}\epsilon_{\rm SA} j_z)}{3(1 - \frac{9}{8}\epsilon_{\rm SA} j_z)}} |j_z|$ (`Eq. (14)`, `mnras_guide.tex:266`), taking the square root gives $x_{\rm fix} = (x_{\rm fix}^2)^{1/2} = \left(\frac{5}{3}\right)^{1/4}\left(\frac{1 + \frac{9}{8}\epsilon_{\rm SA} j_z}{1 - \frac{9}{8}\epsilon_{\rm SA} j_z}\right)^{1/4}|j_z|^{1/2}$, so
   $$\cos\iota_{\rm fix} = \frac{j_z}{x_{\rm fix}} = \mathrm{sign}(j_z)\left(\frac{3}{5}\right)^{1/4}\left(\frac{1 - \frac{9}{8}\epsilon_{\rm SA} j_z}{1 + \frac{9}{8}\epsilon_{\rm SA} j_z}\right)^{1/4}|j_z|^{1/2}.$$
   In `Eq. (16)` (`mnras_guide.tex:275`), the factor $\left(\frac{1 - \frac{9}{8}\epsilon_{\rm SA} j_z}{1 + \frac{9}{8}\epsilon_{\rm SA} j_z}\right)^{1/4}$ is printed as a square root $\sqrt{\frac{1 - \frac{9}{8}\epsilon_{\rm SA} j_z}{1 + \frac{9}{8}\epsilon_{\rm SA} j_z}}$ (exponent $1/2$ instead of $1/4$).
   - **Formalization & counterexample**: [`fixedPointCosInc_eq_jz_div_sqrt`](Papers/arxiv_2407_05122/FixedPoints.lean) proves the amended identity $\cos\iota_{\rm fix} = j_z / \sqrt{x_{\rm fix}^2}$, and [`fixedPointCosInc_paper_sqrt_counterexample`](Papers/arxiv_2407_05122/FixedPoints.lean) provides a compiling counterexample at $\epsilon_{\rm SA} = 1/10$, $j_z = 1/2$ showing that the exponent $1/2$ fails to satisfy $\sqrt{1 - e_{\rm fix}^2}\cos\iota_{\rm fix} = j_z$.

## Source & Attribution

- **Title**: *Irregular Fixation: I. Fixed points and librating orbits of the Brown Hamiltonian*
- **Author(s)**: Evgeni Grishin
- **Copyright**: Copyright © 2024 Evgeni Grishin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05122 (`arXiv:2407.05122v1`); DOI: https://doi.org/10.1093/mnras/stae1833; MNRAS, 533, 486 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, coordinate transformations, equations of motion, fixed-point formulas, separatrix energy-gap identities, global phase-space maximality, and bifurcation results in Sections 2 and Appendix A (together with the Hill-radius scaling relation and empirical boundary formula in Section 3) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical three-body (`REBOUND`) and secular (`SecuLab`) integration grids and simulation figures in Section 3 are empirical integrations outside the scope of deductive theorems.

## Module Structure

- [`Papers/arxiv_2407_05122.lean`](Papers/arxiv_2407_05122/): Root module re-exporting all submodules under `Papers.arxiv_2407_05122`.
- [`Papers/arxiv_2407_05122/Basic.lean`](Papers/arxiv_2407_05122/Basic.lean): Hierarchical triple orbital parameters (`TripleParams`), physical validity bounds (`TripleParams.IsPhysical`), Delaunay action variables (`L₁`, `L₂`, `G₁`, `G₂`, `H`), invariable-plane mutual inclination reduction (`cos ι = cos(i₁ + i₂)`), secular quadrupole timescale `τ_sec = L₁ / (6 C)` (generalized to arbitrary `e₂ ∈ [0, 1)` and specialized to `e₂ = 0`), mild hierarchy parameter `ε_SA = 2 P₂ / (3 π τ_sec)`, and Hill-radius parameterization.
- [`Papers/arxiv_2407_05122/Hamiltonian.lean`](Papers/arxiv_2407_05122/Hamiltonian.lean): Double-averaged quadrupole Hamiltonian `ℋ_sec`, Brown Hamiltonian `ℋ_B`, Delaunay-element coordinate transformations (accounting for the `-5 C` additive gauge shift in `ℋ_sec`), partial derivatives `∂ℋ/∂G₁`, `∂ℋ/∂H₁`, and `∂ℋ/∂ω₁` (`HasDerivAt`), bridge to `tauSecOmegaDot`, coplanar nodal and longitude-of-pericentre rates, orthogonal circular sanity check, and compiling counterexamples for the misprinted coplanar `Ω̇₁`/`ϖ̇₁` expressions and `Eq. (11)`.
- [`Papers/arxiv_2407_05122/FixedPoints.lean`](Papers/arxiv_2407_05122/FixedPoints.lean): Analytical fixed-point eccentricity `e_fix` and mutual inclination cosine `cos ι_fix` at `ω₁ = π / 2`, interior admissibility domain `HasInteriorFixedPoint`, full Delaunay equilibrium verification (`∂ℋ/∂G₁ = 0` and `∂ℋ/∂ω₁ = 0`), uniqueness among interior states with `√(1 - e₁²) cos ι = j_z`, hierarchical double-averaging limit (`ε_SA = 0`), prograde vs. retrograde monotonicity of `e_fix` in `ε_SA`, and counterexample to the misprinted square-root exponent in `Eq. (16)`.
- [`Papers/arxiv_2407_05122/PhaseSpace.lean`](Papers/arxiv_2407_05122/PhaseSpace.lean): Normalized total Hamiltonian (`C = 1`), separatrix energy `ℋ_sep = 1 - 3 j_z² - (9/8) ε_SA j_z (1 - j_z²)`, exact fixed-point energy gap `ℋ_fixed - ℋ_sep = 9 (1 - (9/8) ε_SA j_z) e_fix⁴`, global 2D `(e₁, ω₁)` phase-space maximality of `ℋ_fixed` over all `0 ≤ e₁ < 1` and `ω₁ ∈ ℝ` at fixed `j_z`, prograde/retrograde monotonicity of `ℋ_fixed - ℋ_sep`, Appendix A bifurcation curve `ε_SA(j_z)` and its first-order derivative `-40/27` at `j_z = √(3/5)`, empirical boundary fit (`Eq. 20`), and retrograde fixed-point birth benchmark (`j_z = -0.8`).
