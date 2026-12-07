# Lean 4 Formalization of `arXiv:2401.04586v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of C. Quesne, *Quasi-exactly solvable potentials in Wigner-Dunkl quantum mechanics*, `arXiv:2401.04586v2` (Europhys. Lett. 145 (2024) 62001), in Lean 4 (`v4.36.0`, `module` system), strictly under `namespace Papers.arxiv_2401_04586` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Quasi-exactly solvable potentials in Wigner-Dunkl quantum mechanics*
- **Author(s)**: C. Quesne
- **Copyright**: Copyright © 2024 C. Quesne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04586 (`arXiv:2401.04586v2`); Europhys. Lett. 145 (2024) 62001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization proves every mathematical definition, similarity transformation, differential-difference eigenvalue equation, Sturm nodal-count ordering, weighted $L^2$ integrability and orthogonality theorem, ground-state minimality result, and explicit $n = 0, 1$ solution in Sections 2–4 of `main.tex` (Section 5 being a prose summary of Sections 2–4), under standard Lean axioms:

1. **Spectral & Sturm Oscillation Foundations ([`TridiagonalSpectrum.lean`](Papers/arxiv_2401_04586/TridiagonalSpectrum.lean))**: Symmetrizable unreduced tridiagonal polynomial-operator spectrum (`exists_strictMono_eigenvalues_polyOp`, `exists_strictAnti_eigenvalues_polyOp`) and radial Sturm comparison / nodal-count theory on `(0, ∞)` (`nodal_count_eq_index_of_radial_family`, `no_eigenvalue_below_ground_state_of_posRootsCount_zero`).
2. **1D ES & QES Dunkl Oscillators ([`RadialOscillatorQES.lean`](Papers/arxiv_2401_04586/RadialOscillatorQES.lean), [`LineDunklOscillator.lean`](Papers/arxiv_2401_04586/LineDunklOscillator.lean))**: Generalized Hermite eigenstates of the ES Dunkl oscillator (Eqs. (1)–(3)), radial similarity to the 3D radial oscillator (Eqs. (4)–(8)), global $C^2$ operator identity between the QES Dunkl oscillator `lineDunklQESHam` and its extended-Dunkl form `lineDunklQESHamExt` (Eqs. (9)–(10)), existence of $n+1$ nodal eigenstates with same-parity and cross-parity orthogonality and parity-sector ground-state minimality (`exists_lineDunklQES_eigenstates`), and explicit $n = 0, 1$ solutions (Eqs. (11)–(13), repairing the missing `b` factor in Eq. (11)).
3. **2D Polar Separation & Isotropic QES Dunkl Oscillator ([`PlanarDunklPolar.lean`](Papers/arxiv_2401_04586/PlanarDunklPolar.lean), [`PlanarDunklOscillator.lean`](Papers/arxiv_2401_04586/PlanarDunklOscillator.lean))**: Two-variable Dunkl operators and Hamiltonian (repairing the $+1/2$ kinetic sign at line 174), polar separation with Jacobi-polynomial angular eigenfunctions (Eqs. (14)–(15)), radial similarity to $l = 2\nu + \mu_1 + \mu_2 - 1/2$, weighted planar $L^2$ integrability (`integrable_polarSep_weight`), ES planar oscillator eigenstates, QES planar oscillator eigenstates (`exists_planarQESOsc_eigenstates`, Eq. (16)), and explicit $n = 0, 1$ solutions (Eqs. (17)–(18)).
4. **2D ES & QES Dunkl-Coulomb Potentials ([`RadialCoulombQES.lean`](Papers/arxiv_2401_04586/RadialCoulombQES.lean), [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean))**: ES planar Dunkl-Coulomb eigenvalues and Laguerre radial eigenstates (`planarESCoulomb_dunklHamiltonian2D`, Eq. (19), repairing the denominator square placement), general $n$ QES radial and planar Dunkl-Coulomb families (`exists_radialQESCoulomb_eigenstates`, `exists_planarQESCoulomb_eigenstates`, Eqs. (20)–(22)) with repaired regularity threshold $4\nu + 2\mu_1 + 2\mu_2 + 1 > 0$ and Sturm nodal order $n - k$, and explicit $n = 0, 1$ states (`planarQESCoulomb_n0_dunklHamiltonian2D`, `planarQESCoulomb_n1_dunklHamiltonian2D`, Eqs. (23)–(26), repairing the reversed $\pm$ sign pairing and ground/excited labeling in Eqs. (24)–(25)).
5. **Errata Witnesses & Non-Vacuity ([`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean))**: Explicit counterexamples under standard Lean axioms for all five repaired statement discrepancies in `arXiv:2401.04586v2`, together with joint intended-domain non-vacuity checks (`intended_domain_nonvacuity`). See [Formalization Notes](#formalization-notes) for details.

## Module Map

| File | Role |
| :--- | :--- |
| [`../arxiv_2401_04586.lean`](Papers/arxiv_2401_04586/) | Root export umbrella importing all formalization modules |
| [`TridiagonalSpectrum.lean`](Papers/arxiv_2401_04586/TridiagonalSpectrum.lean) | Unreduced tridiagonal matrix spectra and radial Sturm nodal theory |
| [`PlanarDunklPolar.lean`](Papers/arxiv_2401_04586/PlanarDunklPolar.lean) | 2D Dunkl Hamiltonian, polar separation, Jacobi angular eigenfunctions, and $L^2$ weights |
| [`RadialOscillatorQES.lean`](Papers/arxiv_2401_04586/RadialOscillatorQES.lean) | 3D ES and QES sextic radial oscillators (Eqs. (4)–(8)) |
| [`RadialCoulombQES.lean`](Papers/arxiv_2401_04586/RadialCoulombQES.lean) | 3D ES and QES radial Coulomb families (Eqs. (19)–(21)) |
| [`LineDunklOscillator.lean`](Papers/arxiv_2401_04586/LineDunklOscillator.lean) | Section 2: 1D ES and QES Dunkl oscillators and extended Dunkl equivalence |
| [`PlanarDunklOscillator.lean`](Papers/arxiv_2401_04586/PlanarDunklOscillator.lean) | Section 3: 2D ES and QES isotropic Dunkl oscillators |
| [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean) | Section 4: 2D ES and QES Dunkl-Coulomb potentials and eigenstates |
| [`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean) | Formal counterexamples for source discrepancies and non-vacuity checks |
| [Formalization Notes](#formalization-notes) | Notes on the five repaired source statement discrepancies |

## Upstream Canonical Infrastructure Used

- **Dunkl & Orthogonal Polynomials (`PaperLib`)**: `Polynomial.dunklOp`, `Polynomial.dunklAnalyticOp`, `Polynomial.genHermite`, `Polynomial.genHermiteWeight`, `Polynomial.genLaguerre`, `Polynomial.jacobiPoly`, and their differential equations and weighted $L^2$ orthogonality relations (`DunklOperator`, `GeneralizedHermite`, `GenLaguerre`, `Laguerre.Basic`, `Jacobi`).
- **Tridiagonal Matrices (`PaperLib` & `TauCeti`)**: `Matrix.symTridiag`, `Matrix.isHermitian_symTridiag`, `Matrix.IsHermitian.eigenvaluesInc`, and `Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq`.
- **Measure & Integration (`Mathlib` & `TauCeti`)**: `polarCoord`, `lintegral_comp_polarCoord_symm`, `TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow`, and odd/even symmetric integral lemmas.

## Formalization Notes

This document records the five statement discrepancies identified in C. Quesne, *Quasi-exactly solvable potentials in Wigner-Dunkl quantum mechanics*, `arXiv:2401.04586v2` (`main.tex`, Europhys. Lett. 145 (2024) 62001). Every discrepancy below is a local, repairable presentation issue: each has been verified with an explicit counterexample `theorem` under standard Lean axioms in `Papers.arxiv_2401_04586`, and every repaired statement and downstream theorem in the paper is proved in full.

---

### 1. Missing factor $b$ in the 1D $n = 0$ QES energy (Eq. (11))

- **Location**: `main.tex:156` (Eq. (11), `arXiv:2401.04586v2`).
- **Source statement**: For $n = 0$, Eq. (11) prints
  $$\mathcal{E}^{(a,b,\mu)}_{\epsilon} = \mu + \epsilon + \frac{1}{2}, \qquad \psi^{(a,b,\mu)}_{\epsilon}(x) \propto e^{-\frac{1}{4}ax^4 - \frac{1}{2}bx^2} x^\epsilon.$$
- **Discrepancy**: A factor of $b$ is omitted. Applying $\mathcal{H}^{(0)}_{a,b,\mu}$ to $\psi^{(a,b,\mu)}_\epsilon$ (equivalently via the radial oscillator $n=0$ eigenvalue $E^{(0)}_{a,b,l,0} = b(2l+3)$ with $l = \mu - 1 + \epsilon$ and energy scaling $1/2$) gives $(\mu + \epsilon + \frac{1}{2})b$, matching Eq. (12) and the planar $n=0$ formula Eq. (17).
- **Lean witnesses & repair**:
  - Counterexamples: `Papers.arxiv_2401_04586.erratum_eq11_missing_b` (for any $a > 0$, $\mu > -1/2$, $\epsilon \in \{0,1\}$, $b \ne 1$) and `Papers.arxiv_2401_04586.erratum_eq11_concrete_witness` (`a = 1, b = 2, μ = 0, ε = 0, x = 1`) in [`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean).
  - Repaired eigenvalue & eigenstate proofs: `lineDunklQES_n0_energy`, `lineDunklQES_n0_ham`, `lineDunklQES_n0_hamExt` in [`LineDunklOscillator.lean`](Papers/arxiv_2401_04586/LineDunklOscillator.lean).

### 2. Kinetic term sign in the 2D Dunkl Hamiltonian

- **Location**: `main.tex:174` (`arXiv:2401.04586v2`).
- **Source statement**: Section 3 defines the 2D Dunkl Hamiltonian as
  $$\mathcal{H}_{\mu_1,\mu_2} = \frac{1}{2}(D_{\mu_1}^2 + D_{\mu_2}^2) + V(x_1, x_2).$$
- **Discrepancy**: The kinetic term requires a minus sign, $-\frac{1}{2}(D_{\mu_1}^2 + D_{\mu_2}^2) + V(x_1,x_2)$, matching the 1D Eq. (1) and the radial Eq. (14) at `main.tex:181` (where $-\frac{d^2}{d\rho^2}$ appears). With the printed $+\frac{1}{2}$ sign and $V(x_1,x_2) = \frac{1}{2}(x_1^2 + x_2^2)$, the kinetic and harmonic potential terms reinforce rather than cancel, so $\exp(-\frac{1}{2}(x_1^2+x_2^2))$ gives $(x_1^2+x_2^2 - (\mu_1+\mu_2+1))\psi$ rather than a constant eigenvalue.
- **Lean witnesses & repair**:
  - Counterexamples: `Papers.arxiv_2401_04586.dunklHamiltonian2DLiteral`, `Papers.arxiv_2401_04586.erratum_line174_literal_eigen_eq`, and `Papers.arxiv_2401_04586.erratum_line174_not_eigenstate` in [`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean).
  - Repaired operator & 2D eigenvalue proofs: `dunklHamiltonian2D` in [`PlanarDunklPolar.lean`](Papers/arxiv_2401_04586/PlanarDunklPolar.lean) and all Section 3–4 theorems in [`PlanarDunklOscillator.lean`](Papers/arxiv_2401_04586/PlanarDunklOscillator.lean) and [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean).

### 3. Bracket placement in ES planar Dunkl-Coulomb eigenvalues

- **Location**: `main.tex:240` (`arXiv:2401.04586v2`).
- **Source statement**: The ES planar Dunkl-Coulomb energy with potential $-\alpha/(2\rho)$ is written as
  $$\mathcal{E}_{k,\nu} = -\alpha^2 / [8(k + 2\nu + \mu_1 + \mu_2 + 1/2)]^2.$$
- **Discrepancy**: Placing `[` before `8` squares the factor `8` as well, yielding $-\alpha^2 / (64(k + 2\nu + \mu_1 + \mu_2 + 1/2)^2)$. Because the 1D Eq. (19) eigenvalues are $-\alpha^2 / (4(k+l+1)^2)$ and $\mathcal{H}_{\mu_1,\mu_2}$ carries an overall factor $1/2$ with $l = 2\nu + \mu_1 + \mu_2 - 1/2$, the true energy is $-\alpha^2 / (8(k + 2\nu + \mu_1 + \mu_2 + 1/2)^2)$, consistent with $\beta = \sqrt{-8\mathcal{E}_{k,\nu}} = \alpha / (k + 2\nu + \mu_1 + \mu_2 + 1/2)$.
- **Lean witnesses & repair**:
  - Counterexamples: `Papers.arxiv_2401_04586.planarESCoulombEnergy_source_typo_mismatch` in [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean), and `Papers.arxiv_2401_04586.planarESCoulombEnergyLiteral`, `Papers.arxiv_2401_04586.erratum_line240_radial_ode_mismatch` in [`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean).
  - Repaired definition & proofs: `planarESCoulombEnergy`, `sqrt_neg_eight_mul_planarESCoulombEnergy`, `planarESCoulomb_radialEq`, `planarESCoulomb_dunklHamiltonian2D` in [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean).

### 4. Omitted regularity threshold $4\nu + 2\mu_1 + 2\mu_2 + 1 > 0$ in Section 4

- **Location**: `main.tex:240, 244–299` (Section 4, Eqs. (20)–(26), `arXiv:2401.04586v2`).
- **Source statement**: Only the standing Dunkl parameter bounds $\mu_1, \mu_2 > -1/2$ are assumed throughout Sections 3–4.
- **Discrepancy**: While $\mu_1, \mu_2 > -1/2$ suffices in Section 3 (forcing $2l + 3 = 4\nu + 2\mu_1 + 2\mu_2 + 2 > 0$, i.e. $l > -3/2$), the Coulomb problem requires $l > -1$, i.e.
  $$4\nu + 2\mu_1 + 2\mu_2 + 1 > 0,$$
  for the $k=0, \nu=0$ ES state and for general $n \ge 1$ QES states. When $\nu = 0$ ($\epsilon_1 = \epsilon_2 = m = 0$) and $-1/2 < \mu_1, \mu_2$ satisfy $\mu_1 + \mu_2 \le -1/2$:
  - at $\mu_1 = \mu_2 = -1/4$ ($l = -1$), the $k=0, \nu=0$ ES denominator vanishes and the $n=1, b=0$ QES couplings collapse to $\alpha_0 = \alpha_1 = 0$;
  - at $\mu_1 = \mu_2 = -3/8$ ($l = -5/4$), the $k=0, \nu=0$ ES $\beta$ is negative so the state fails weighted $L^2(\mathbb{R}^2)$ integrability, and the $n=1, b=0$ QES polynomial operator has no real eigenvalues (`b² + 2a(4ν + 2μ₁ + 2μ₂ + 1) < 0`).
  Notice that for $n = 0$ QES ($\alpha_0 = 0, p = 1$), no extra bound beyond $\mu_1, \mu_2 > -1/2$ is required (`planarQESCoulomb_n0_dunklHamiltonian2D`, `planarQESCoulomb_n0_integrable`), and $4\nu + 2\mu_1 + 2\mu_2 + 1 > 0$ holds automatically whenever $\nu > 0$ or $\mu_1 + \mu_2 > -1/2$.
- **Lean witnesses & repair**:
  - Counterexamples: `Papers.arxiv_2401_04586.planarQESCoulomb_n1_discriminant_neg_example` in [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean), and `Papers.arxiv_2401_04586.erratum_esCoulomb_not_integrable_example`, `erratum_qesCoulomb_n1_no_real_eigenvalues`, `erratum_qesCoulomb_n1_degenerate_boundary` in [`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean).
  - Sharp sufficiency lemmas & regularized theorems: `four_nu_add_two_mu_add_one_pos_of_nu_pos`, `four_nu_add_two_mu_add_one_pos_of_sum`, `exists_planarQESCoulomb_eigenstates`, `planarQESCoulomb_n1_dunklHamiltonian2D` in [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean).

### 5. Reversed $\pm$ pairing and ground/excited ordering in QES Coulomb (Eqs. (21), (24), (25))

- **Location**: `main.tex:251–258, 282–293` (Eqs. (21), (24)–(25), `arXiv:2401.04586v2`).
- **Source statement**:
  1. Ordering $\alpha_0 > \alpha_1 > \dots > \alpha_n$, line 258 states that $\phi^{(n)}_{a,b,l,k}$ is the ground state for $k = 0$, first-excited state for $k = 1$, $\dots$, and $n$th-excited state for $k = n$.
  2. For $n = 1$, Eqs. (24)–(25) give $\alpha_{\begin{smallmatrix}0\\1\end{smallmatrix}} = b \pm \sqrt{b^2 + 2a(4\nu+2\mu_1+2\mu_2+1)}$ paired with the same-sign wavefunction factor $2a\rho + b \pm \sqrt{b^2 + 2a(4\nu+2\mu_1+2\mu_2+1)}$, labeling $\alpha_0$ as ground state and $\alpha_1$ as first-excited state.
- **Discrepancy**: Because the Coulomb coupling enters the potential as $-\alpha_k / \rho$, a larger $\alpha_k$ yields a *deeper* potential well. At fixed energy $E^{(n)}_{a,b,l}$, Sturm comparison forces $p^{(n)}_k$ under $\alpha_0 > \alpha_1 > \dots > \alpha_n$ to have $n - k$ positive roots: $\alpha_0$ corresponds to the $n$th-excited state ($n$ nodes) of $H^{(n)}_{a,b,l,0}$, while $\alpha_n$ corresponds to the nodeless ground state ($0$ nodes) of $H^{(n)}_{a,b,l,n}$. In particular, for any $n \ge 1$, the Rayleigh quotient of $H_0$ evaluated on the nodeless eigenfunction $\phi_n$ is strictly below $E^{(n)}_{a,b,l}$. For $n = 1$, the eigenvalue identity requires opposite signs between $\alpha = b + \sigma s$ and $2a\rho + b - \sigma s$: $\alpha_0 = b + s$ pairs with $2a\rho + b - s$ ($1$ positive root, first-excited state) and $\alpha_1 = b - s$ pairs with $2a\rho + b + s$ ($0$ positive roots, ground state).
- **Lean witnesses & repair**:
  - Counterexamples: `Papers.arxiv_2401_04586.planarQESCoulomb_n1_sameSign_mispaired` in [`PlanarDunklCoulomb.lean`](Papers/arxiv_2401_04586/PlanarDunklCoulomb.lean), and `Papers.arxiv_2401_04586.erratum_eq25_eq26_sameSign_2d_mismatch`, `Papers.arxiv_2401_04586.erratum_eq25_eq26_sameSign_2d_exists`, and `Papers.arxiv_2401_04586.erratum_qesCoulomb_k0_not_ground_state` in [`ErrataWitnesses.lean`](Papers/arxiv_2401_04586/ErrataWitnesses.lean).
  - Repaired nodal & ground-state minimality proofs: `exists_radialQESCoulomb_eigenstates`, `radialQESCoulomb_one_nodal`, `exists_planarQESCoulomb_eigenstates`, `planarQESCoulomb_n1_alpha`, `planarQESCoulomb_n1_poly`, `planarQESCoulomb_n1_nodal`, `planarQESCoulomb_n1_ground_minimality`.
