# Formalization of `arXiv:2406.01325v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Angular velocity of the exact circular vortex ring (`main.tex`, lines 385–390, Eq. (25))**

   For the circular vortex ring of radius $R > 0$,
   \[
   \boldsymbol{r}_0(\tau, \xi) = \boldsymbol{q} + R\bigl(\cos(\xi + \phi_0 + \beta\tau)\,\boldsymbol{e}_x + \sin(\xi + \phi_0 + \beta\tau)\,\boldsymbol{e}_y + A\tau\,\boldsymbol{e}_z\bigr),
   \]
   the paper states $\beta = B / R$ as a solution to the extended local induction equation (Eq. (2), lines 95–101),
   \[
   \partial_{t^*}\boldsymbol{r} = A\bigl(\partial_s\boldsymbol{r}\times\partial_s^2\boldsymbol{r}\bigr) + B\left(\partial_s^3\boldsymbol{r} + \frac{3}{2}\,\lvert\partial_s^2\boldsymbol{r}\rvert^2\partial_s\boldsymbol{r}\right),
   \]
   with $s = R\xi$ and $t^* = R^2\tau$. Direct differentiation gives $\partial_s^3\boldsymbol{r}_0 = -R^{-2}\partial_s\boldsymbol{r}_0$ and $\frac{3}{2}\lvert\partial_s^2\boldsymbol{r}_0\rvert^2\partial_s\boldsymbol{r}_0 = \frac{3}{2}R^{-2}\partial_s\boldsymbol{r}_0$, whose sum is $+\frac{1}{2}R^{-2}\partial_s\boldsymbol{r}_0$. On the other hand, $\partial_{t^*}\boldsymbol{r}_0 = (\beta / R)\,\partial_s\boldsymbol{r}_0 + (A / R)\,\boldsymbol{e}_z$. Equating the tangential components gives $\beta = B / (2R)$ rather than $\beta = B / R$ (whenever $B \ne 0$).

   - **Formalized statement and verification**: `circularVortexRing_solves_extendedLIE` in [LinearizedVortexRing.lean](Papers/arxiv_2406_01325/LinearizedVortexRing.lean) proves that for every $R > 0$ and $A, B \in \mathbb{R}$, the physical-coordinate curve with $\beta = B / (2R)$ satisfies `SolvesExtendedLIE A B`. Setting `R = 1` gives `circularVortexRing_unit_solves_extendedLIE` with $\beta = B / 2$, and substituting $\beta = B / R$ with $B \ne 0$ disagrees by $\frac{B}{2R^2}\,\partial_s\boldsymbol{r}_0$.

2. **Kinetic prefactor in the specialized $M$-vortex free Hamiltonian (`main.tex`, lines 484–531, Eqs. (29), (30), and (31))**

   In Eq. (29) (lines 483–487), the kinetic energy operator is written with prefactor $\frac{\hbar^2}{2m_0}$:
   \[
   \hat{\mathcal{H}}_0^M = \frac{\hbar^2}{2m_0}\sum_{\mathfrak{n}}\int \boldsymbol{p}^2 \hat{a}^+(\boldsymbol{p}, \mathfrak{n})\hat{a}(\boldsymbol{p}, \mathfrak{n})\,d\boldsymbol{p} + \cdots,
   \]
   matching the eigenvalue formula Eq. (31) (lines 527–531), whose kinetic part is $\frac{\hbar^2}{2m_0}\sum_{\ell=1}^M \lambda_{w(\ell)}^2$. However, the intermediate specialized display Eq. (30) (lines 497–502) writes the kinetic prefactor as $\frac{1}{2m_0 M}$ instead of $\frac{\hbar^2}{2m_0}$.

   - **Counterexample and verified repair**: `errata_ham_free1_kinetic_prefactor_counterexample` in [VortexFockQuantization.lean](Papers/arxiv_2406_01325/VortexFockQuantization.lean) exhibits the concrete witness $M = 2$, $\hbar = 1$, $m_0 = 1$, $\lambda_{w(\ell)} = 1$, where the prefactors are $\frac{1}{4} \ne \frac{1}{2}$ and the full kinetic energies evaluate to $(2 m_0 M)^{-1}\sum_{\ell=1}^M \lambda_{w(\ell)}^2 = \frac{1}{2} \ne 1 = \frac{\hbar^2}{2m_0}\sum_{\ell=1}^M \lambda_{w(\ell)}^2$. Both `freeVortexHamiltonian_eigenvalue` (with $\frac{\hbar^2}{2m_0}$ matching Eq. (31)) and `literalHamFree1_eigenvalue` (tracking the literal $(2 m_0 M)^{-1}$ prefactor) are proved.

3. **Conjugate amplitude in the coupled normal-mode expansion (`main.tex`, lines 347–360, Eqs. (21) and (22))**

   The linearized perturbation equation (Eq. (21)) includes the anti-linear conjugation term $-\frac{i}{2}(\mathfrak{J} - \overline{\mathfrak{J}})$. Substituting a mode pair $\mathfrak{j}_n e^{i(n\xi + \omega_n \tau)} + \mathfrak{j}_{-n} e^{-i(n\xi + \omega_n \tau)}$ matches coefficients of $e^{i(n\xi + \omega_n \tau)}$ only when $\overline{\mathfrak{j}_{-n}} = 2[n\sqrt{n^2 - 1} - n^2 + \frac{1}{2}]\mathfrak{j}_n$, i.e., $\mathfrak{j}_{-n} = 2[n\sqrt{n^2 - 1} - n^2 + \frac{1}{2}]\overline{\mathfrak{j}_n}$ for general complex $\mathfrak{j}_n \in \mathbb{C}$.

   - **Formalized statement**: `ringCoupledNormalMode` in [LinearizedVortexRing.lean](Papers/arxiv_2406_01325/LinearizedVortexRing.lean) places the conjugate on `jn` in the $-n$ branch, and `ringCoupledNormalMode_solves_linearizedRingEq` proves that every mode with $1 \le \lvert n\rvert$ solves `SolvesLinearizedRingEq` for arbitrary $\mathfrak{j}_n \in \mathbb{C}$, alongside the involutivity identity `ringModeCouplingCoeff_involution` ($c_{-n} c_n = 1$).

4. **Identical-filament uniformity condition for Bose-symmetrized eigenstates (`main.tex`, lines 497–531, Eqs. (30) and (31))**

   For the $M$-vortex free Hamiltonian $\hat{\mathcal{H}}_0^M$ with filament-dependent parameters $\alpha_1(1), \dots, \alpha_1(M)$, the paper writes the eigenvalue equation $\hat{\mathcal{H}}_0^M |\Phi_{[\sigma]}^M\rangle = E_{[\sigma]}(\alpha_1(1), \dots, \alpha_1(M)) |\Phi_{[\sigma]}^M\rangle$ on the Bose-symmetrized product state $|\Phi_{[\sigma]}^M\rangle$ (Eq. (28), symmetric under permutations of $(\boldsymbol{p}_\ell, \mathfrak{n}_\ell)$) with
   \[
   E_{[\sigma]}\bigl(\alpha_1(1),\dots,\alpha_1(M)\bigr) = \frac{\hbar^2}{2m_0}\sum_{\ell=1}^M \lambda_{w(\ell)}^2 + \frac{\hbar}{t_0}\sum_{\ell=1}^M \sum_{k=1}^K \alpha_1(\ell)\,k\sqrt{k^2 - 1}\left(s_k(\ell) + \frac{1}{2}\right).
   \]
   When $\alpha_1(\ell)$ varies with $\ell$, the oscillator operator $\sum_{\ell=1}^M \alpha_1(\ell)\,\Omega_k (n_k(\ell) + \tfrac{1}{2})$ assigns different weights to permuted occupation slots $\mathfrak{n}_\ell = \mathfrak{s}_{\tau^{-1}(\ell)}$, so $|\Phi_{[\sigma]}^M\rangle$ is an eigenstate of $\hat{\mathcal{H}}_0^M$ only when $\alpha_1(\ell) = \alpha$ is independent of $\ell \in \{1, \dots, M\}$.

   - **Counterexample and verified repair**: `errata_freeVortexHamiltonian_nonuniform_alpha_counterexample` in [VortexFockQuantization.lean](Papers/arxiv_2406_01325/VortexFockQuantization.lean) exhibits the concrete witness $M = 2$, $K = 2$, $\hbar = m_0 = t_0 = 1$, $\alpha_1 = (1, 2)$, $\lambda \equiv 1$ ($0 < \lambda_i$), shell-supported spatial mode $g_i(\boldsymbol{q}) = \mathbf{1}_{\|\boldsymbol{q}\|^2 = \lambda_i^2}$, $\mathfrak{s}_0 = (0, 1)$, $\mathfrak{s}_1 = (0, 0)$, evaluated at the swapped configuration $\mathfrak{n}_0 = (0, 0)$, $\mathfrak{n}_1 = (0, 1)$, $\boldsymbol{p}_\ell = \boldsymbol{e}_1$ ($\|\boldsymbol{p}_\ell\|^2 = 1$), where $|\Phi_{[\sigma]}^2\rangle(\mathfrak{n}, \boldsymbol{p}) = \frac{1}{2} \ne 0$ and $\hat{\mathcal{H}}_0^2 |\Phi_{[\sigma]}^2\rangle(\mathfrak{n}, \boldsymbol{p}) = \frac{1}{2} + \frac{7}{4}\Omega_2 \ne \frac{1}{2} + \frac{5}{4}\Omega_2 = E_{[\sigma]}(\alpha_1)\,|\Phi_{[\sigma]}^2\rangle(\mathfrak{n}, \boldsymbol{p})$ (with $\Omega_2 = 2\sqrt{3}$ corresponding to `oscModeFreq 1`). `freeVortexHamiltonian_eigenvalue` and `literalHamFree1_eigenvalue` prove the eigenvalue formula under the uniformity hypothesis `∀ ℓ : Fin M, α₁ ℓ = α`.

5. **Frenet–Serret torsion sign convention and constant-speed $R$-scaling (Section 2, unnumbered Frenet–Serret display after Eq. (13))**

   In the unnumbered Frenet–Serret display following Eq. (13) in Section 2, the paper expresses the extended internal Hamiltonian as
   \[
   H_{\mathrm{int}}[\boldsymbol{j}; \alpha_1, \alpha_2] = \mathcal{E}_0 \left(\alpha_1 \int_0^{2\pi} \bigl(k(\xi)\bigr)^2\,d\xi + \alpha_2 \int_0^{2\pi} \bigl(k(\xi)\bigr)^2 \varkappa(\xi)\,d\xi\right),
   \]
   using unit-radius normalization $R = 1$ and the torsion sign convention $\varkappa = +\|\gamma'\|^{-1}\langle B', N\rangle$. In the formalization, `PaperLib.Geometry.DifferentialGeometry.FrenetSerret` defines torsion with the opposite sign convention `frenetTorsion` $\tau = -\|\gamma'\|^{-1}\langle B', N\rangle$. Moreover, for a general constant-speed curve $\gamma(\xi)$ with $\|\gamma'(\xi)\| = R > 0$ (so that the unit tangent is $\boldsymbol{j} = R^{-1}\gamma'$ and $\xi = s / R$), differentiating with respect to $\xi$ introduces explicit powers of $R$: $\|\partial_\xi \boldsymbol{j}\|^2 = R^2 \kappa^2$ and $\langle \partial_\xi \boldsymbol{j}, \boldsymbol{j} \times \partial_\xi^2 \boldsymbol{j}\rangle = -R^3 \kappa^2 \tau$.

   - **Formalized statement**: `extendedInternalHamiltonian_eq_frenet_integral` in [HamiltonianHierarchy.lean](Papers/arxiv_2406_01325/HamiltonianHierarchy.lean) proves
     \[
     H_{\mathrm{int}}[\boldsymbol{j}; \alpha_1, \alpha_2] = \mathcal{E}_0 \left(\alpha_1 R^2 \int_0^{2\pi} \kappa(\xi)^2\,d\xi - \alpha_2 R^3 \int_0^{2\pi} \kappa(\xi)^2 \tau(\xi)\,d\xi\right)
     \]
     for arbitrary $R > 0$, while `extendedInternalHamiltonian_unitRadius_frenet` specializes to $R = 1$ (differing from the paper's display solely by the torsion sign convention).

6. **Coupled Fock Hilbert spaces and distributional momentum-shell eigenstates (Section 3, Eqs. (26)–(31))**

   In Eqs. (26)–(28), the single-vortex state space is written as $\boldsymbol{H}_1 = \boldsymbol{H}_{pq} \otimes \boldsymbol{H}_j = L^2(\mathbb{R}^3) \otimes \ell^2(\mathbb{N}^K)$ and the $M$-vortex sector as $\boldsymbol{H}_M = \boldsymbol{H}_{pq}^M \otimes \boldsymbol{H}_j^M$ inside $\mathfrak{H} = \bigoplus_{M=0}^\infty \boldsymbol{H}_M$. [VortexFockHilbert.lean](Papers/arxiv_2406_01325/VortexFockHilbert.lean) formalizes these coupled Hilbert spaces directly via `SingleVortexHilbert K`, `ExternalHilbertM M`, `MVortexHilbert M K`, and `VortexFockHilbert K`, together with `singleVortexTensor`, `externalTensorProd`, and `vortexTensorState`.

   On the other hand, the exact free $M$-vortex eigenstates $|\Phi_{[\sigma]}^M\rangle$ in Section 3 (Eqs. (28)–(31)) involve sharp momentum-shell factors $\delta(\boldsymbol{p}_\ell^2 - \lambda_{w(\ell)}^2)$: `sphere_supported_externalHilbert_eq_zero` in [VortexFockQuantization.lean](Papers/arxiv_2406_01325/VortexFockQuantization.lean) proves that any element of `ExternalHilbert` ($L^2(\mathbb{R}^3; \mathbb{C})$) supported on a sphere $\|\boldsymbol{q}\|^2 = \lambda^2$ is $0$ almost everywhere. Accordingly, [VortexFockQuantization.lean](Papers/arxiv_2406_01325/VortexFockQuantization.lean) bridges both levels:

   - **Ambient distributional space**: `MVortexHilbert.toWavefunction` canonically maps `MVortexHilbert M K` into `VortexFockWavefunction M K` (`MultiModeOccupations M K → (Fin M → Vec3) → ℂ`), on which exact distributional shell eigenstates `boseEigenstateWavefunction` and exact eigenvalue identity `freeVortexHamiltonian_eigenvalue` are established.
   - **Genuine $L^2$/$\ell^2$ Weyl approximate eigenstates**: `boseEigenstateL2` embeds Bose-symmetrized product states into `MVortexHilbert M K` (satisfying `IsBoseSymmetricL2` via `boseEigenstateL2_isBoseSymmetricL2`), `exists_shell_externalHilbert` constructs unit-norm states in `ExternalHilbert` supported on $\varepsilon$-thickened momentum shells $\lvert \|\boldsymbol{q}\|^2 - \lambda^2 \rvert \le \varepsilon$ for every $\varepsilon > 0$, `boseEigenstateL2_approx_eigenvalue` proves the quantitative Weyl approximate-eigenvalue bound $\|H\Phi - E\Phi\|_{\boldsymbol{H}_M} \le \lvert \hbar^2 / (2 m_0) \rvert M \varepsilon \|\Phi\|_{\boldsymbol{H}_M}$, and `exists_boseEigenstateL2_approx_eigenstate` provides a joint unit-norm ($\|\Phi\| = 1$) witness.

7. **Binary selector bit ordering in $\varkappa$ (`main.tex`, lines 264–270, Eq. (15))**

   In Eq. (15), the binary fraction representing $\varkappa \in [0, 1]$ from the $\mathsf{N}$ mode signs $b_j \in \{0, 1\}$ is written symbolically as $0.b_{\mathsf{N}-1}\dots b_0$. In [HamiltonianHierarchy.lean](Papers/arxiv_2406_01325/HamiltonianHierarchy.lean), `hierarchyKappa α` assigns bit $b_0 = \mathrm{activeModeBit}(\alpha(0))$ weight $2^{-1}$ and bit $b_{\mathsf{N}-1} = \mathrm{activeModeBit}(\alpha(\mathsf{N}-1))$ weight $2^{-\mathsf{N}}$ ($\sum_{i=0}^{\mathsf{N}-1} b_i\,2^{-(i+1)}$ with $b_i = \mathrm{activeModeBit}(\alpha(i)) \in \{0, 1\}$). Reversing the finite bit index order preserves the full $2^{\mathsf{N}}$-element image in $[0, 1]$ (`hierarchyKappa_mem_Icc`, `card_range_hierarchyKappa_eq`, `hierarchyKappa_snoc_zero`, `hierarchyKappa_append_zeros`) while ensuring trailing zero modes do not rescale earlier bits and making the $\mathsf{N} \to \infty$ expansion converge directly.

8. **Excited-mode restriction ($m \ge 2$) in the oscillator partition product (`main.tex`, lines 563–570)**

   For the lowest normal-mode index $m = 1$ (`k = 0 : Fin K`), `oscModeFreq` vanishes ($1\sqrt{1^2 - 1} = 0$), so the Boltzmann sum $\sum_{n_1=0}^\infty e^{-\beta (\hbar / t_0)\alpha \Omega_1 (n_1 + 1/2)} = \sum_{n_1=0}^\infty 1$ diverges. Both `singleFilamentOscillatorPartition` and `singleFilamentOscillatorPartition_eq_prod_tsum` in [VortexFockQuantization.lean](Papers/arxiv_2406_01325/VortexFockQuantization.lean) therefore restrict the infinite geometric product to excited modes `0 < k.1` ($m \ge 2$), where `oscModeFreq_pos` guarantees $0 < \Omega_k$.

## Source & Attribution

- **Title**: *The system of the vortex-like structures: the viewpoint on a turbulence modelling*
- **Author(s)**: Sergei V. Talalov
- **Copyright**: Copyright © 2024 Sergei V. Talalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01325 (`arXiv:2406.01325v1`); DOI: https://doi.org/10.1016/j.chaos.2024.115097; Chaos, Solitons and Fractals 185 (2024) 115097
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, equations, and derivations in Sections 2, 3, and 4 of `arXiv:2406.01325v1` (`main.tex`). All results are proved in Lean 4 inside `namespace Papers.arxiv_2406_01325` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Because the source text states the AKNS conserved integrals $I_k[\boldsymbol{j}]$ ($k \ge 3$), the full nonlinear interaction Hamiltonian $\hat{U} = \sum_{m,n}\varepsilon_{mn}\hat{U}_{m\leftrightarrow n}$, and the $K \to \infty$, $\mathsf{N} \to \infty$ renormalization limits only schematically, those parts are modeled at the structural level matching the paper's explicit definitions (`hierarchyInternalHamiltonian` for arbitrary conserved functionals $I_k$, and finite-mode $K$ Fock sectors for the free Hamiltonian eigenvalue spectrum and partition function, under the identical-filament condition $\alpha_1(\ell) = \alpha$ required for Bose-symmetrized states to be eigenstates of $\hat{\mathcal{H}}_0^M$; see `## Formalization Notes`).

## Module Map

- [FilamentGeometry.lean](Papers/arxiv_2406_01325/FilamentGeometry.lean) — dimensional scales $(R_0, t_0, \mathcal{E}_0)$, periodic integer-part kernel $[\xi - \eta] = \lfloor (\xi - \eta)/(2\pi)\rfloor$, closed vortex filament reconstruction $\boldsymbol{r}(\tau, \xi)$, derivative identity $\partial_\xi \boldsymbol{r} = R\boldsymbol{j}$, center-of-mass formula, gauge equivalence between the local induction equation (LIE) and the continuous Heisenberg spin chain (CHSC), and the hydrodynamical linear impulse identity $\boldsymbol{p} = \varrho_0 R^2 \Gamma \boldsymbol{f}$.
- [HamiltonianHierarchy.lean](Papers/arxiv_2406_01325/HamiltonianHierarchy.lean) — conserved integrals $I_1[\boldsymbol{j}]$ and $I_2[\boldsymbol{j}]$, local-induction and extended internal Hamiltonians, general $\mathsf{N}$-mode AKNS hierarchy Hamiltonian, Frenet–Serret curvature-torsion formula (built on `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`; see `## Formalization Notes` for the torsion sign convention and $R$-scaling), Kirillov–Kostant Lie–Poisson bracket with Casimir leaves $\|\boldsymbol{j}(\xi)\|^2$, CHSC flow recovery, and the binary selector $\varkappa \in [0, 1]$ taking $2^{\mathsf{N}}$ distinct values.
- [LinearizedVortexRing.lean](Papers/arxiv_2406_01325/LinearizedVortexRing.lean) — exact translating-rotating circular vortex ring solution $\boldsymbol{r}_0(\tau, \xi)$ of the extended LIE (see `## Formalization Notes` for the angular velocity $\beta = B / (2R)$), local orthonormal moving frame, radial variable $\Delta R = \sqrt{R^2 - R_0^2}$, transverse tangent perturbations, complex linearized ring PDE, coupled $(n, -n)$ normal-mode solutions with frequencies $n\sqrt{n^2 - 1}$ and involutive coupling coefficients, and canonical complex Poisson bracket evolution.
- [VortexFockHilbert.lean](Papers/arxiv_2406_01325/VortexFockHilbert.lean) — single-vortex Hilbert spaces `ExternalHilbert` ($L^2(\mathbb{R}^3; \mathbb{C})$), `OscillatorHilbert K` ($\ell^2(\mathbb{N}^K; \mathbb{C})$), and `SingleVortexHilbert K` ($\boldsymbol{H}_{pq} \otimes \boldsymbol{H}_j$); multi-vortex oscillator algebra `MultiOscillatorHilbert M K` with creation/annihilation operators, canonical commutation relations, and symmetrized number operator; coupled $M$-vortex Hilbert space `MVortexHilbert M K` ($\boldsymbol{H}_{pq}^M \otimes \boldsymbol{H}_j^M$), total Fock space `VortexFockHilbert K` ($\bigoplus_{M=0}^\infty \boldsymbol{H}_M$), and pure tensor constructors `externalTensorProd` and `vortexTensorState`.
- [VortexFockQuantization.lean](Papers/arxiv_2406_01325/VortexFockQuantization.lean) — canonical embedding `MVortexHilbert.toWavefunction` into the ambient distributional space `VortexFockWavefunction M K`, Bose-symmetrized eigenstates `boseEigenstateL2` and `boseEigenstateWavefunction`, Fock number and kinetic operators, exact free Hamiltonian energy spectrum $E_{[\sigma]}$ (under $\alpha_1(\ell) = \alpha$), $L^2$-vanishing of sharp momentum-sphere states (`sphere_supported_externalHilbert_eq_zero`), Weyl $\varepsilon$-shell approximate-eigenvalue theorem in `MVortexHilbert M K` (`boseEigenstateL2_approx_eigenvalue` with unit-norm witnesses `exists_shell_externalHilbert` and `exists_boseEigenstateL2_approx_eigenstate`), canonical partition function $\mathcal{Z}$ factorization and closed-form geometric product over excited modes ($m \ge 2$), and compiling counterexamples to the specialized kinetic prefactor $(2 m_0 M)^{-1}$ and non-uniform $\alpha_1(\ell)$ (see `## Formalization Notes`).
