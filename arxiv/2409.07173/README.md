# Discrete Euler-Bernoulli Beam Lattices with Beyond Nearest Connections (`arXiv:2409.07173v1`)

## Formalization Notes

The following two minor typographical discrepancies in `arXiv:2409.07173v1` (`ArXiv.tex`) were identified during formalization. Neither affects the subsequent physical derivations or numerical results of the preprint, as the authors' downstream equations use the mathematically exact expressions.

### 1. Cubic Hermite Polynomial Coefficients in Eq. (5)

- **Source location**: `ArXiv.tex` (`arXiv:2409.07173v1`), Section II ("Theory"), Eq. (5) (lines 125–126).
- **Printed statement**: For the cubic polynomial $w(y) = C_0(y - n)^3 + C_1(y - n)^2 + C_2(y - n) + C_3$ on the beam segment between nodes $n$ and $n \pm p$ with boundary conditions $w(n) = W_0$, $w'(n) = \Theta_0$, $w(n \pm p) = W_{\pm p}$, and $w'(n \pm p) = \Theta_{\pm p}$, Eq. (5) prints:
  $$C_{0,\pm p} = \pm\left(12\lvert p^{-3}\rvert(W_0 - W_{\pm p})\right) + 6\lvert p^{-2}\rvert(\Theta_0 + \Theta_{\pm p}), \qquad C_{1,\pm p} = 6\lvert p^{-2}\rvert(W_{\pm p} - W_0) \mp 2\lvert p^{-1}\rvert(2\Theta_0 + \Theta_{\pm p}).$$
- **Note**: Those printed expressions equal $+w'''(n) = 6 C_{0,\pm p}$ and $+w''(n) = 2 C_{1,\pm p}$ rather than the polynomial coefficients $C_0 = \frac{1}{6}w'''(n)$ and $C_1 = \frac{1}{2}w''(n)$. Thus $C_{0,\pm p}$ carries an extra factor of $6$ and $C_{1,\pm p}$ carries an extra factor of $2$ (for both $\pm p$, with no sign discrepancy), so substituting the printed coefficients into $w(y)$ fails the endpoint boundary conditions $w(n \pm p) = W_{\pm p}$ and $w'(n \pm p) = \Theta_{\pm p}$. Because Eqs. (6)–(7) evaluate shear force $F_S = -w'''(0) = -6 C_0$ and bending moment $M_F = w''(0) = 2 C_1$, the stiffness matrices $A_p^\pm, B_p^\pm$ in Eq. (8) (`ArXiv.tex:147–187`) are unaffected.
- **Amended expressions & counterexample**:
  $$C_{0,\pm p} = \pm \frac{2}{p^3}(W_0 - W_{\pm p}) + \frac{1}{p^2}(\Theta_0 + \Theta_{\pm p}), \qquad C_{1,\pm p} = \frac{3}{p^2}(W_{\pm p} - W_0) \mp \frac{1}{p}(2\Theta_0 + \Theta_{\pm p}).$$
  - Amended definitions and uniqueness proofs: `hermiteCoeff0Plus`, `hermiteCoeff1Plus`, `hermiteCoeff0Minus`, `hermiteCoeff1Minus`, `beamProfilePlus_unique`, and `beamProfileMinus_unique` in `Papers/arxiv_2409_07173/BeamStiffness.lean`.
  - Counterexample at $p = 1$, $(W_0, \Theta_0, W_1, \Theta_1) = (0, 0, 1, 0)$: `erratum_eq5_counterexample` in `Papers/arxiv_2409_07173/ErrataCounterexamples.lean`.

### 2. Critical Rotational Inertia Exponent in Eq. (16)

- **Source location**: `ArXiv.tex` (`arXiv:2409.07173v1`), Section III ("Results and Discussion"), Eq. (16) (line 280).
- **Printed statement**: At the Brillouin zone edge $k = \pi$, the translational and rotational squared frequencies are
  $$\omega_1^2 = 48\left(1 + \sum_{p > 1,\, p\text{ odd}} p^{-3}\right), \qquad \omega_2^2 = \frac{4}{\mu}\left(1 + \sum_{p > 1,\, p\text{ odd}} p^{-1} + \sum_{p > 1,\, p\text{ even}} 3p^{-1}\right),$$
  assuming $1 \in \mathcal{P}$. Eq. (16) states that $\omega_1^2 < \omega_2^2$ holds if and only if
  $$\mu < \frac{1 + \sum_{p > 1,\, p\text{ odd}} p^{-1} + \sum_{p > 1,\, p\text{ even}} 3p^{-1}}{12\left(1 + \sum_{p > 1,\, p\text{ odd}} p^{-1}\right)}.$$
- **Note**: Equating $\omega_1^2 = \omega_2^2$ and dividing $4$ by $48$ yields $p^{-3}$ rather than $p^{-1}$ in the denominator:
  $$\mu_c(\mathcal{P}) = \frac{1 + \sum_{p > 1,\, p\text{ odd}} p^{-1} + \sum_{p > 1,\, p\text{ even}} 3p^{-1}}{12\left(1 + \sum_{p > 1,\, p\text{ odd}} p^{-3}\right)}.$$
  For $\mathcal{P} = \{1, 3\}$, the true critical rotational inertia is $\mu_c(\{1, 3\}) = \frac{1 + 1/3}{12(1 + 1/27)} = \frac{3}{28} \approx 0.1071$, whereas the printed formula gives $\frac{1 + 1/3}{12(1 + 1/3)} = \frac{1}{12} \approx 0.0833$. Thus for $\mu = \frac{9}{100} \in (0, 1)$, $\mu$ exceeds the printed threshold $1/12$ even though $\omega_1^2 < \omega_2^2$ still holds.
- **Amended threshold & counterexample**:
  - Exact critical threshold and strict ordering equivalences: `criticalRotationalInertia`, `bandEdge_lt_iff_mu_lt`, `bandEdge_eq_iff_mu_eq`, and `bandEdge_gt_iff_mu_gt` in `Papers/arxiv_2409_07173/BandGapAndGreen.lean`.
  - Counterexample for $\mathcal{P} = \{1, 3\}$ at $\mu = 9/100$: `erratum_eq16_counterexample` in `Papers/arxiv_2409_07173/ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Discrete Euler-Bernoulli Beam Lattices with Beyond Nearest Connections*
- **Author(s)**: R. G. Edge, E. Paul, K. H. Madine, D. J. Colquitt, T. A. Starkey, G. J. Chaplain
- **Copyright**: Copyright © 2024 R. G. Edge, E. Paul, K. H. Madine, D. J. Colquitt, T. A. Starkey, G. J. Chaplain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07173 (`arXiv:2409.07173v1`); arXiv physics.app-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of the mathematical derivations and analytical results in `arXiv:2409.07173v1` (`ArXiv.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_07173`.

Every analytical derivation in Sections II–IV of the preprint is formalized:

1. **Euler–Bernoulli Beam Kinematics & Nodal Stiffness Matrices (`BeamStiffness.lean`)**:
   - Cubic polynomial deflection profile $w(y) = C_0(y-n)^3 + C_1(y-n)^2 + C_2(y-n) + C_3$ satisfying $w^{(4)} = 0$ (`beamProfile`, `derivative_four_beamProfile`).
   - Unique cubic Hermite interpolants connecting node $n$ to $n \pm p$ for any connection span $p \ge 1$ (`beamProfilePlus`, `beamProfileMinus`, `beamProfilePlus_unique`, `beamProfileMinus_unique`).
   - Exact $2 \times 2$ nodal stiffness matrices $A_p^\pm, B_p^\pm$ for shear force $F_S = \mp w'''(0)$ and bending moment $M_F = \pm w''(0)$, normalized inertia matrix $M(\mu) = \mathrm{diag}(1, \mu)$, and Hermitian symmetry relations $(A_p^\pm)^\dagger = A_p^\pm$ and $(B_p^+)^\dagger = B_p^-$ (`nodalForcePlus_eq`, `nodalForceMinus_eq`, `stiffnessAPlus_conjTranspose`, `stiffnessBPlus_conjTranspose_eq_stiffnessBMinus`).

2. **Bloch–Floquet Dynamic Matrix & Dispersion Relation (`Dispersion.lean`)**:
   - Lattice sums $\alpha(\mathcal{P}, k)$, $\beta(\mathcal{P}, k)$, $\gamma(\mathcal{P}, k)$, and dynamic stiffness matrix $G(\mathcal{P}, \mu, \omega, k)$ (`latticeStiffnessAction_blochWave`, `dynamicMatrix_isHermitian`).
   - Closed-form quartic dispersion equation $\det G(\mathcal{P}, \mu, \omega, k) = 0$ (`det_dynamicMatrix_eq_dispersionPoly`, `exists_ne_zero_mulVec_dynamicMatrix_eq_zero_iff`).
   - Explicit acoustic and optical frequency-squared branches $\omega_\pm^2(k)$, discriminant non-negativity, branch ordering $0 \le \omega_-^2(k) \le \omega_+^2(k)$, and analytical zero group velocity (ZGV) conditions (`dispersionPoly_eq_mul_branches`, `dispersionBranchSqMinus_nonneg`, `dispersionBranchSqMinus_le_plus`, `zgv_branchPlus_iff`, `zgv_branchMinus_iff`).

3. **Brillouin-Zone Edge Modes, Band-Gap Threshold & Green's Function (`BandGapAndGreen.lean`)**:
   - Exact factorization of the dispersion equation at the Brillouin zone boundary $k = \pi$ into pure translational ($\omega_1^2 = 24\alpha(\mathcal{P}, \pi)$) and pure rotational ($\omega_2^2 = \beta(\mathcal{P}, \pi)/\mu$) eigenmodes (`dispersionPoly_pi_eq`, `dynamicMatrix_pi_translational_mode`, `dynamicMatrix_pi_rotational_mode`).
   - Exact critical rotational inertia threshold $\mu_c(\mathcal{P}) = \beta(\mathcal{P}, \pi) / (24\alpha(\mathcal{P}, \pi))$ governing the relative ordering of $\omega_1^2$ and $\omega_2^2$ (`bandEdge_lt_iff_mu_lt`, `bandEdge_eq_iff_mu_eq`, `bandEdge_gt_iff_mu_gt`).
   - Exact $2 \times 2$ lattice Green's matrix $G^{-1}$ and benchmark $\mathcal{P} = \{1, 3\}$ band-gap excitation (`dynamicMatrix_mul_greensMatrix`, `dynamicMatrix_mulVec_greensFunction`, `benchmark_p3_bandGap_excitation`).

4. **Energy Flux, Group Velocity & ZGV Tuning (`EnergyFluxAndTuning.lean`)**:
   - Time-averaged normalized energy flux $E_{\mathrm{Flux}}(\mathcal{P}, \omega, k, U)$ and its exact identity with the wavenumber derivative of $G$ (`energyFlux_eq_neg_half_omega_quadForm`).
   - Exact energy-flux / group-velocity relation $E_{\mathrm{Flux}} = \omega^2 \frac{d\omega}{dk} (\lvert U_0 \rvert^2 + \mu \lvert U_1 \rvert^2)$ along any differentiable dispersion branch, and vanishing energy flux at every ZGV point (`energyFlux_eq_omega_sq_mul_groupVelocity`, `energyFlux_eq_zero_of_zgv`).
   - Algebraic reduction of the squared ZGV tuning equation (`zgvTuningPoly_eq_mu_mul_reduced`) and rigorous proof of the benchmark $\mathcal{P} = \{1, 3\}$, $k = 0.75\pi$ tuned rotational inertia root $\mu^* \in (0.34, 0.35)$ (`exists_benchmark_p3_zgv_tuning_root`).

5. **Source Formula Discrepancies (`ErrataCounterexamples.lean` & `## Formalization Notes`)**:
   - Explicit counterexamples and amended statements for two minor typographical discrepancies in Eqs. (5) and (16) of `arXiv:2409.07173v1`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_07173.lean` | Root module re-exporting all submodules |
| `Papers/arxiv_2409_07173/BeamStiffness.lean` | Hermite beam profiles, uniqueness, stiffness matrices $A_p^\pm, B_p^\pm$, inertia matrix $M(\mu)$ |
| `Papers/arxiv_2409_07173/Dispersion.lean` | Dynamic matrix $G$, Hermitian symmetry, dispersion polynomial, branches $\omega_\pm^2$, ZGV criteria |
| `Papers/arxiv_2409_07173/BandGapAndGreen.lean` | Zone-edge eigenmodes at $k = \pi$, critical threshold $\mu_c$, Green's matrix $G^{-1}$, $\mathcal{P} = \{1,3\}$ benchmark |
| `Papers/arxiv_2409_07173/EnergyFluxAndTuning.lean` | Normalized energy flux $E_{\mathrm{Flux}}$, group-velocity theorem, ZGV tuning polynomial & $\mu^* \in (0.34, 0.35)$ |
| `Papers/arxiv_2409_07173/ErrataCounterexamples.lean` | Counterexamples for the typographical discrepancies in Eqs. (5) and (16) |
| `## Formalization Notes` | Detailed mathematical notes on Eqs. (5) and (16) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2409_07173'
```
