# A Non-diffracting Resonant Angular Filter (`arXiv:2410.17329v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record formalization notes and statement discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2410.17329v1`).

### 1. Missing Parity Condition in Equation (16) (Binary Transmission)

- **Compiled location**: Section 3 (Scattering Analysis), `main.tex` lines 412--428 (`arXiv:2410.17329v1`).
- **Source statement**: Equation (16) writes for arbitrary integers $p, q \in \mathbb{Z}$:
  $$t_\mu = \begin{cases} 1, & \text{if } k\ell_\mu = p\pi \text{ and } \kappa_y = \kappa_y^{(q)} = q\pi/(\mu\ell), \\ 0, & \text{if } k\ell_\mu = p\pi \text{ and } \kappa_y \neq \kappa_y^{(q)}. \end{cases}$$
  Line 421 also states that when $k\ell_\mu = p\pi$ "the denominator is zero" before discussing the $\kappa_y = \kappa_y^{(q)}$ cancellation.
- **Note**: Evaluating Equation (15) at $k\ell_\mu = p\pi$ and $\kappa_y = q\pi/(\mu\ell)$ gives $\sin(k\ell_\mu) = 0$, $\cos(k\ell_\mu) = (-1)^p$, and $\cos(\kappa_y\mu\ell) = (-1)^q$. Hence the denominator of Equation (15) equals $(-1)^q - (-1)^p$:
  1. When $p \not\equiv q \pmod 2$ (opposite parity), the denominator is $(-1)^q - (-1)^p = \pm 2 \neq 0$ while the numerator is $0$, so $t_\mu = 0$ both directly at $k = p\pi/\ell_\mu$ and in the limit $k' \to p\pi/\ell_\mu$ (matching Figure 1(b), where for $\mu = 4$, $\ell_\mu = 3\pi$, $k = 1/\ell$ ($p = 3$ odd), transmission $T = 1$ occurs only at $q = 1$ ($\kappa_y = \pi/(4\ell)$) and $T = 0, R = 1$ at $q = 0$ ($\kappa_y = 0$) and $q = 2$ ($\kappa_y = \pi/(2\ell)$)).
  2. When $p \equiv q \pmod 2$ (same parity), both numerator and denominator of Equation (15) vanish ($0/0$), so the value $1$ in Equation (16) holds as the punctured limit $\lim_{k' \to p\pi/\ell_\mu} t_\mu(k') = 1$ (and directly on the Kirchhoff--Neumann + Bloch boundary-value system via $b_l^{\mathrm{out}} = b_r^{\mathrm{in}}$, $b_r^{\mathrm{out}} = b_l^{\mathrm{in}}$).
- **Lean counterexample & repair** (`Papers/arxiv_2410_17329/ScatteringAnalysis.lean`):
  - Counterexample: `Papers.arxiv_2410_17329.errata_eq_binary_transmission_parity_counterexample` constructs $\mu = 4 > 1$, $\ell = 1 > 0$, $\ell_\mu = 3\pi > 0$, $k = 1 > 0$ ($p = 3$), $\kappa_y = \kappa_y^{(0)} = 0$ ($q = 0$), verifying $k\ell_\mu = 3\pi$ and $\kappa_y = \kappa_y^{(0)}$ while proving `leadTransmission 4 1 (3 * Real.pi) 0 1 = 0`, `interfaceScatteringMatrix 4 1 (3 * Real.pi) 0 1 = -1`, and `Tendsto (fun k' ↦ leadTransmission 4 1 (3 * Real.pi) 0 k') (𝓝 1) (𝓝 0)`.
  - Amended theorems: `Papers.arxiv_2410_17329.leadTransmission_eq_one_iff_parity`, `Papers.arxiv_2410_17329.tendsto_leadTransmission_resonant_same_parity`, `Papers.arxiv_2410_17329.tendsto_leadTransmission_resonant_opposite_parity`, and `Papers.arxiv_2410_17329.resonant_same_parity_kn_solution`.

## Source & Attribution

- **Title**: *A Non-diffracting Resonant Angular Filter*
- **Author(s)**: Tristan. M. Lawrie, Gregor. Tanner, Gregory. J. Chaplain
- **Copyright**: Copyright © 2024 Tristan. M. Lawrie, Gregor. Tanner, Gregory. J. Chaplain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17329 (`arXiv:2410.17329v1`); arXiv physics.app-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical mathematical models, scattering derivations, resonance theorems, boundary-condition characterizations, and parameter scaling/grating separation statements in the compiled manuscript `main.tex` (`arXiv:2410.17329v1`), proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `MetricGraph`, `Complex`, `Matrix.unitaryGroup`, and `Real.cos`/`Real.sin` carriers:

- **Section 2 (Quantum Graph Formulation)**: The beyond-nearest-neighbour (BNN) periodic metric graph `bnnFilterGraph` with vertex valency `4`, Bloch Helmholtz plane-wave edge solutions `edgeWave` / `filterField` solving $(\partial_z^2 + k^2)\psi_{m,e}(z) = 0$, Kirchhoff--Neumann vertex conditions `IsKirchhoffNeumann`, unitary symmetric $4 \times 4$ vertex scattering matrix $\mathbf{S}_{pq} = \frac{1}{2} - \delta_{pq}$, $2 \times 2$ lead/bond block reduction, Bloch bond propagation $\mathbf{B}_\mu$ with endpoint matching, Schur-complement elimination (`bnn_elimination_scattering`), lead transmission $t_\mu$, unitary $2 \times 2$ interface scattering matrix $\mathbf{S}_\mu \in U(2)$, and energy conservation $T + R = 1$.
- **Section 3 (Scattering Analysis)**: Off-resonance total reflection ($t_\mu = 0$, $\mathbf{S}_\mu = -I_2$) with decoupled standing waves and vertex Dirichlet boundary conditions $\psi_{m,d}(0) = \psi_{m,u}(0) = 0$; equivalence $t_\mu = 1 \iff \cos(k\ell_\mu) = \cos(\kappa_y\mu\ell)$ when $\sin(k\ell_\mu) \neq 0$; resonant limit $\lim_{k' \to p\pi/\ell_\mu} t_\mu(k') = 1$ under the required parity congruence $p \equiv q \pmod 2$ together with an explicit counterexample and proof of $t_\mu = 0$ for opposite parity (see `## Formalization Notes`); direct solution of the Kirchhoff--Neumann + Bloch system at $\Omega = 0$ yielding $b_l^{\mathrm{out}} = b_r^{\mathrm{in}}$, $b_r^{\mathrm{out}} = b_l^{\mathrm{in}}$, and $y$-periodic vertex values $\psi_{m,d}(0) = \psi_{m,u}(0) = e^{i\kappa_y m\ell}(b_l^{\mathrm{in}} + b_r^{\mathrm{in}})$.
- **Section 4 (Acoustic Pipe Scaling, Grating Separation & Filter Configuration)**: Linear resonance scaling under uniform length rescaling, strict separation and evanescence of higher grating diffraction orders $\kappa_y + 2\pi n/\ell$ below the first diffraction threshold, and joint non-vacuity checks on the Figure 1(b) / Section 4 parameter choice $\mu = 4$, $\ell = 1$, $\ell_\mu = 3\pi$, $k = 1$ off resonance ($\kappa_y = 1/2$) and on resonance ($\kappa_y = \pi/4$).

The numerical finite-element (COMSOL Multiphysics) simulations and 2D/3D acoustic waveguide/pipe field plots in Section 4 (Figure 3 / Figure 2) are empirical/numerical illustrations outside the formalizable analytical content. Draft/commented-out manuscript sections in the source TeX (lines 469--644) are uncompiled and excluded from scope.

## Module Map

- `Papers/arxiv_2410_17329.lean`: Root entrypoint importing all modules below.
- `Papers/arxiv_2410_17329/GraphModel.lean`: BNN metric graph, Bloch Helmholtz edge solutions, Kirchhoff--Neumann conditions, $4 \times 4$ unitary vertex scattering matrix $\mathbf{S}$, and $2 \times 2$ block decomposition.
- `Papers/arxiv_2410_17329/ScatteringReduction.lean`: Bloch bond matrix $\mathbf{B}_\mu$, endpoint matching, $\boldsymbol{\rho}_\mu$, $t_\mu$, $\mathbf{S}_\mu \in U(2)$, bond elimination, and $T + R = 1$.
- `Papers/arxiv_2410_17329/ScatteringAnalysis.lean`: Off-resonance Dirichlet decoupling, parity-repaired resonant transmission limit, $\Omega = 0$ periodic vertex solution, parity counterexample, grating order separation, linear scaling, and $\mu = 4, \ell_\mu = 3\pi, k = 1$ realizations.
- `## Formalization Notes`: Formalized statement discrepancy and counterexample for Equation (16).
