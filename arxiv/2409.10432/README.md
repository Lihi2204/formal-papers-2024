# Structure-Preserving Learning for Multi-Symplectic PDEs

Lean 4 formalization of Süleyman Yıldız, Pawan Goyal, and Peter Benner, *"Structure-preserving learning for multi-symplectic PDEs"* (`arXiv:2409.10432v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formal verification of Süleyman Yıldız, Pawan Goyal, and Peter Benner, *"Structure-preserving learning for multi-symplectic PDEs"* (`arXiv:2409.10432v1`).

### 1. Semi-discrete local energy flux formula (Section 3, `rom.tex`, Theorem 2)

- **Location**: `rom.tex`, Section 3, Theorem 2 (lines 79–81 and proof lines 89–90).
- **Note**: For the elementwise semi-discrete reduced-order equation
  $$K \dot{\tilde{\mathbf{z}}}_m + L (\tilde{\mathbf{D}}_x \tilde{\mathbf{z}})_m = \nabla_{\tilde{\mathbf{z}}_m} S(\tilde{\mathbf{z}}_m), \qquad m = 1, \ldots, r,$$
  with elementwise energy $E_m = S(\tilde{\mathbf{z}}_m) - \frac{1}{2}\langle \tilde{\mathbf{z}}_m, L(\tilde{\mathbf{D}}_x \tilde{\mathbf{z}})_m \rangle$, the preprint writes the local energy flux as
  $$F_m^{\mathrm{lit}} = \sum_{k=1}^{r} (\tilde{D}_x)_{m,k} \langle \tilde{\mathbf{z}}_m, L(\tilde{\mathbf{D}}_x \dot{\tilde{\mathbf{z}}})_m \rangle$$
  (and omits the $\frac{1}{2}$ factor inside the time derivative on lines 89–90). Differentiating $E_m$ yields
  $$\frac{d}{dt} E_m = \langle \dot{\tilde{\mathbf{z}}}_m, \nabla_{\tilde{\mathbf{z}}_m} S(\tilde{\mathbf{z}}_m) \rangle - \frac{1}{2}\langle \dot{\tilde{\mathbf{z}}}_m, L(\tilde{\mathbf{D}}_x \tilde{\mathbf{z}})_m \rangle - \frac{1}{2}\langle \tilde{\mathbf{z}}_m, L(\tilde{\mathbf{D}}_x \dot{\tilde{\mathbf{z}}})_m \rangle = -\frac{1}{2}\sum_{k=1}^r (\tilde{D}_x)_{m,k}\bigl(\langle \tilde{\mathbf{z}}_m, L \dot{\tilde{\mathbf{z}}}_k \rangle - \langle \dot{\tilde{\mathbf{z}}}_m, L \tilde{\mathbf{z}}_k \rangle\bigr),$$
  using $\langle \dot{\tilde{\mathbf{z}}}_m, K \dot{\tilde{\mathbf{z}}}_m \rangle = 0$ and skew-symmetry of $L$. Thus the exact flux requires the factor $\frac{1}{2}$ and the antisymmetrized two-point pairing $\langle \tilde{\mathbf{z}}_m, L \dot{\tilde{\mathbf{z}}}_k \rangle - \langle \dot{\tilde{\mathbf{z}}}_m, L \tilde{\mathbf{z}}_k \rangle$ (which also ensures $\sum_{m=1}^r F_m = 0$ whenever $\tilde{D}_x$ is skew-symmetric).
- **Formalized counterexample & repair**:
  - Counterexample: [`preprint_local_energy_flux_counterexample`](Papers/arxiv_2409_10432/ReducedOrderModel.lean) constructs a concrete $d = 2, r = 2$ system with skew-symmetric $K, L, \tilde{D}_x$ and quadratic $S$ where $\frac{d}{dt} E_1(0) = -1$ and $F_1^{\mathrm{lit}}(0) = -1$, so $\frac{d}{dt} E_1(0) + F_1^{\mathrm{lit}}(0) = -2 \neq 0$.
  - Repaired conservation laws: [`semiDiscrete_local_energy_conservation_law`](Papers/arxiv_2409_10432/ReducedOrderModel.lean) proves $\frac{d}{dt} E_m(t) = -F_m(t)$ for `reducedElementEnergyFlux`, and [`semiDiscrete_local_energy_flux_sum_zero`](Papers/arxiv_2409_10432/ReducedOrderModel.lean) proves $\sum_{m=1}^r F_m = 0$.

### 2. KdV discrete polarized energy cross-term coefficient (Section 4.2, `num.tex`, Eqs. (4.14) and (4.16))

- **Location**: `num.tex`, Section 4.2, Eq. (4.14) (line 222) and Eq. (4.16) (line 238).
- **Note**: For the LIGEP / Kahan discretization of the Korteweg--de Vries equation $u_t + \eta u u_x + \gamma^2 u_{xxx} = 0$, the preprint writes the conserved polarized discrete energy as
  $$\bar{\mathcal{E}}^{\mathrm{lit}}(t_n) = \frac{\Delta x}{6}\sum_{j=1}^{N}\Bigl(-\gamma^2(\delta_x^{1/2} u_j^n)^2 + 2(\delta_x^{1/2} u_j^n)(\delta_x^{1/2} u_j^{n+1}) + \eta (u_j^n)^2 u_j^{n+1}\Bigr),$$
  omitting the factor $-\gamma^2$ in front of the cross-term $2(\delta_x^{1/2} u_j^n)(\delta_x^{1/2} u_j^{n+1})$ (and similarly in the reduced-order formula on line 238). In the Kahan polarization of the KdV Hamiltonian $\mathcal{H}(u) = \int \bigl(-\frac{\gamma^2}{2} u_x^2 + \frac{\eta}{6} u^3\bigr)\,dx$, both the diagonal quadratic term $(D u^n)_j^2$ and the polarized cross-term $2(D u^n)_j (D u^{n+1})_j$ carry the coefficient $-\gamma^2$.
- **Formalized counterexample & repair**:
  - Counterexample: [`kdv_preprint_energy_formula_counterexample`](Papers/arxiv_2409_10432/KdVEnergyCounterexample.lean) constructs a global exact trajectory $u : \mathbb{N} \to \mathbb{R}^3$ of the 3-node periodic LIGEP KdV scheme with $\eta = 2, \gamma = 1, \Delta t = 1, \Delta x = 1$ (so $-\gamma^2 = -1 \neq +1$) and proves $\bar{\mathcal{E}}^{\mathrm{lit}}(t_1) \neq \bar{\mathcal{E}}^{\mathrm{lit}}(t_0)$.
  - Repaired conservation laws: [`kdv_polarized_energy_conserved`](Papers/arxiv_2409_10432/KdVCaseStudy.lean) and [`kdv_rom_polarized_energy_conserved`](Papers/arxiv_2409_10432/KdVCaseStudy.lean) prove exact conservation for all skew-symmetric spatial operators and all $\eta, \gamma, \Delta t, \Delta x \in \mathbb{R}$.

### 3. Minor notation typos in `num.tex`

- **KdV auxiliary variable prose (`num.tex`, line 177)**: Line 177 prints $w = \gamma v_x \phi_t + \frac{\gamma^2 u^2}{2}$ in prose, whereas the defining first-order system in Eq. (4.11) (line 181) states $-\frac{1}{2}\phi_t - \gamma v_x = -w + \frac{\eta}{2}u^2$. Theorem [`kdv_multisymplectic_equiv`](Papers/arxiv_2409_10432/KdVCaseStudy.lean) formalizes the exact system in Eq. (4.11).
- **ZK reduced energy summation index (`num.tex`, line 381)**: Line 381 prints `\sum_{j=1}^{N} \sum_{j=1}^{N}` with duplicate summation variable `j` in Eq. (4.24); [`zkRomPolarizedEnergy`](Papers/arxiv_2409_10432/ZKCaseStudy.lean) indexes the spatial grid cleanly over `Fin m`.

## Source & Attribution

- **Title**: *Structure-preserving learning for multi-symplectic PDEs*
- **Author(s)**: Süleyman Yıldız, Pawan Goyal, Peter Benner
- **Copyright**: Copyright © 2024 Süleyman Yıldız, Pawan Goyal, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10432 (`arXiv:2409.10432v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, conservation laws, reduction identities, and counterexamples in this formalization are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 2 (`fom.tex`)**: Continuous multi-symplectic PDEs $K z_t + L z_x = \nabla_z S(z)$, multi-symplectic conservation law, local momentum conservation law, local energy conservation law, global energy conservation under periodic boundary conditions, finite-difference/averaging operator commutation and discrete Leibniz rules, and Kronecker-product semi-discrete full-order operators.
- **Section 3 (`rom.tex`)**: Structure-preserving POD Galerkin projection identities (Eq. (3.4)), equivalence between projected FOM and reduced multi-symplectic ODEs, Theorem 1 (semi-discrete multi-symplectic conservation law and conservation of total symplecticity), Theorem 2 (repaired semi-discrete local energy conservation law, zero-sum flux balance, and global ROM energy conservation), and discrete symplecticity of the implicit midpoint scheme and skew-symmetric Operator Inference (OpInf) models.
- **Section 4 (`num.tex`)**: Analytical multi-symplectic formulations, auxiliary-variable eliminations, OpInf residual objectives, and exact polarized discrete energy conservation (at both full-order and Galerkin-projected reduced-order levels) for the linear wave equation, Korteweg--de Vries (KdV) equation, and two-dimensional Zakharov--Kuznetsov (ZK) equation, together with a joint intended-domain non-vacuity witness. Numerical PyTorch/Adam optimization runs and empirical error plots in Section 4 are simulation figures rather than theorem statements.

## Module Map

- [`Papers/arxiv_2409_10432.lean`](Papers/arxiv_2409_10432/): Umbrella module re-exporting all formalization modules.
- [`Defs.lean`](Papers/arxiv_2409_10432/Defs.lean): Core definitions of skew-symmetric structure matrices, symplectic 2-form pairings, multi-symplectic PDEs, finite-difference/averaging operators, Kronecker-lifted operators, and OpInf residual objectives.
- [`FullOrderModel.lean`](Papers/arxiv_2409_10432/FullOrderModel.lean): Continuous multi-symplectic, local momentum, local energy, and global energy conservation laws, discrete operator identities, and semi-discrete full-order Kronecker structure.
- [`ReducedOrderModel.lean`](Papers/arxiv_2409_10432/ReducedOrderModel.lean): POD projection identities, Theorem 1 (semi-discrete multi-symplectic conservation law), Theorem 2 (repaired elementwise local energy conservation law, global ROM energy conservation, and counterexample to the preprint flux formula), and implicit midpoint / OpInf symplecticity.
- [`KahanHelpers.lean`](Papers/arxiv_2409_10432/KahanHelpers.lean): Skew-symmetric bilinear identities, Crank--Nicolson quadratic energy conservation, and Kahan linearly implicit polarized energy conservation for full-order and Galerkin-projected systems.
- [`WaveCaseStudy.lean`](Papers/arxiv_2409_10432/WaveCaseStudy.lean): Multi-symplectic form, auxiliary-variable elimination, and polarized discrete energy conservation for the linear wave equation (Section 4.1).
- [`KdVCaseStudy.lean`](Papers/arxiv_2409_10432/KdVCaseStudy.lean): Multi-symplectic form, auxiliary-variable elimination, and repaired full-order and reduced-order polarized discrete energy conservation for the Korteweg--de Vries equation (Section 4.2).
- [`KdVEnergyCounterexample.lean`](Papers/arxiv_2409_10432/KdVEnergyCounterexample.lean): Explicit 3-node periodic counterexample refuting the un-repaired preprint KdV polarized energy formula.
- [`ZKCaseStudy.lean`](Papers/arxiv_2409_10432/ZKCaseStudy.lean): Two-dimensional multi-symplectic form, full-order and reduced-order polarized discrete energy conservation for the Zakharov--Kuznetsov equation (Section 4.3), and joint intended-domain non-vacuity witness.
