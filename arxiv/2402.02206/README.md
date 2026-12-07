# Preserving the Hermiticity of the One-Body Density Matrix for a Non-Interacting Fermi Gas

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This formalization targets `arXiv:2402.02206v3` (*Preserving the Hermiticity of the One-Body
Density Matrix for a Non-Interacting Fermi Gas*, L. M. Farrell, D. Eaton, P. Chitnelawong,
K. Bencheikh, B. P. van Zyl; staged manuscript files `main2.tex`, `Introduction2.tex`,
`KODM2.tex`, `Summary2.tex`, and `Appendix2.tex`). Below we document: (1) two localized
typographical slips still present in `arXiv:2402.02206v3`, each isolated to a local formula,
explicitly refuted on genuine Euclidean carriers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and repaired so that all downstream derivations and the main
three-way unification hold in arbitrary dimension $d \ge 1$; (2) a distributional formalization
note for low-dimensional inverse Laplace transforms; and (3) six earlier `arXiv:2402.02206v1`
typographical slips that were already corrected by the authors in `arXiv:2402.02206v3`, for which
the formalization retains verification lemmas.

### Typographical Slips Present in `arXiv:2402.02206v3` (Refuted and Repaired)

1. **Mass exponent $m^{d/2}$ vs. $m^{d/2 - 1}$ in $Y_c$ (Section 2.2, Eq. (2.25), `KODM2.tex`)**
   - **Printed formula**: writes $m^{d/2}$ in the prefactor of $Y_c$, exceeding the true prefactor
     $m^{d/2 - 1}$ by a factor of $m$ relative to $Y_a$ and $Y_b$ (Eqs. (2.23)–(2.24)), the
     radial-gradient identity Eq. (B.7), the inverse Laplace identity Eq. (B.4), and the resulting
     symmetrized expression Eq. (2.26).
   - **Disproof & repair** (`Papers.arxiv_2402_02206`, `KirzhnitsSymmetrization.lean`):
     `symmYcPrinted_eq_mul_symmYc` exhibits the factor-$m$ discrepancy,
     `symmYa_add_symmYb_add_symmYcPrinted_ne_kodmA1Symm_harmonic` refutes the printed prefactor on
     a 3D harmonic trap with $m = 2$, and `symmYc` / `symmYa_add_symmYb_add_symmYc_eq_kodmA1Symm`
     establish the corrected identity.

2. **Linear $k_F$ vs. quadratic $k_F^2$ in the boxed GVODM formula (Section 2.4, Eq. (2.28),
   `KODM2.tex`)**
   - **Printed formula**: prints $\nabla_{\mathbf{R}}^2 k_F$, $(\nabla_{\mathbf{R}} k_F)^2$, and
     $\nabla_{\mathbf{R}}(\nabla_{\mathbf{R}} k_F \cdot \mathbf{s}/s) \cdot \mathbf{s}/s$ in the
     boxed equation instead of $\nabla_{\mathbf{R}}^2 (k_F^2)$, $(\nabla_{\mathbf{R}} k_F^2)^2$,
     and $\nabla_{\mathbf{R}}(\nabla_{\mathbf{R}} k_F^2 \cdot \mathbf{s}/s) \cdot \mathbf{s}/s$
     resulting from Eqs. (2.20), (2.26), and (2.27).
   - **Disproof & repair** (`KirzhnitsSymmetrization.lean`, `DensityMatrixDefs.lean`):
     `gvodmPrinted_ne_kodmSymm_harmonic` refutes the linear-$k_F$ formula on the 3D isotropic
     harmonic trap $V(\mathbf{x}) = \frac{1}{2}\|\mathbf{x}\|^2$; `gvodm` uses $k_F^2$ and agrees
     identically with `kodmSymm` and `wkodmSymm`.

### Distributional Inverse Laplace Formulation (Low-Dimension Integrability)

- **Distributional $\mathcal{L}_\mu^{-1}$ formulation (Appendix B.2, Eq. (B.4), `Appendix2.tex`)**:
  when $\nu = d/2 + \xi - 1 \le -1$ (for instance $d = 1$ with $\xi \in \{0, -1, -2\}$, or $d = 3$
  with $\xi = -2$), the classical pointwise kernel $(\mu - V)^{\nu/2} J_\nu(2\sqrt{a(\mu - V)})$
  fails to be locally integrable at $\mu = V^+$. `CausalInvLaplace.lean` formalizes
  $\mathcal{L}_V^{-1}$ rigorously via the causal primitive relation `HasCausalInvLaplace`
  ($\nu + k > 0$), making Eq. (B.4) (`causalInvLaplace_bessel`) uniquely defined and exact for
  every $d \in \mathbb{N}$ and $\xi \in \mathbb{R}$.

### Earlier `arXiv:2402.02206v1` Slips Already Resolved in `arXiv:2402.02206v3`

The following six typographical slips appeared in the initial preprint `arXiv:2402.02206v1` and were
already corrected by the authors in `arXiv:2402.02206v3` (`Introduction2.tex`, `KODM2.tex`,
`Appendix2.tex`). The formalization retains companion verification lemmas confirming the v3 forms:

1. **Self-referential Kohn–Sham effective potential (removed in `Introduction2.tex` of v3)**:
   `ksEffectivePotential_eq_add_self_iff` and `not_ksPotential_self_add_of_vext_ne_zero`
   (`PotentialExpansions.lean`) confirm that repeating $v_{\mathrm{eff}}(\mathbf{r})$ in place of
   $v_{\mathrm{ext}}(\mathbf{r})$ fails whenever $v_{\mathrm{ext}}(\mathbf{r}) \ne 0$;
   `ksEffectivePotential` and `hasDerivAt_dftEnergyFunctional_ksEffectivePotential` implement and
   justify the standard variational derivative $v_{\mathrm{eff}} = \delta E_{\mathrm{int}}/\delta\rho + v_{\mathrm{ext}}$.
2. **Duplicated $-(\mathrm{i}\beta^2/(2m))$ prefactor in $C_1$ (corrected in v3 Appendix C,
   Eq. (C.19), `Appendix2.tex`)**: `blochC1NonSymmPrinted_eq_mul`,
   `blochC1NonSymmPrinted_ne_blochC1NonSymm_linear`, and `exists_wkBlochC1SymmPrinted_ne`
   (`KirzhnitsNonSymmetric.lean`, `WignerKirkwoodODM.lean`) document the v1 prefactor duplication;
   the main definitions `blochC1`, `blochC1NonSymm`, and `wkBlochC1Symm` (`DensityMatrixDefs.lean`)
   match v3 Eqs. (2.10) and (C.19).
3. **Cubic vs. quadratic $\beta$-exponent in the $\Delta V$ term of $w_2$ and $\tilde{w}_2$
   (corrected to $-\frac{\beta^2}{4m}\nabla^2 V$ in v3 Section 2, Eq. (2.11), `KODM2.tex`, and
   Appendix C.2, Eqs. (C.9) and (C.13), `Appendix2.tex`)**:
   `blochC2NonSymmPrinted_ne_blochC2NonSymm_quadratic`,
   `causalInvLaplace_blochC2NonSymmPrinted_ne_kodmA2`, and `exists_blochBracket2_printed_ne_zero`
   (`KirzhnitsNonSymmetric.lean`, `WignerKirkwoodODM.lean`) document the v1 cubic exponent;
   `wkWeight2` and `wkTildeW2` match v3.
4. **Missing square on $(\nabla_{\mathbf{r}} V(\mathbf{r}) \cdot \mathbf{s})$ in Appendix A
   (corrected to $(\nabla_{\mathbf{r}} V(\mathbf{r}) \cdot \mathbf{s})^2$ in v3 Appendix A,
   `Appendix2.tex`)**: `kodmA2InvLaplacePrinted_eq_kodmA2_add`,
   `kodmA2InvLaplacePrinted_ne_kodmA2_linear`, and
   `kodmA2InvLaplacePrinted_ne_wkodmA2NonSymm_linear` (`KirzhnitsNonSymmetric.lean`) document the v1
   omission; `hasCausalInvLaplace_blochC2NonSymm`, `wkodmA2NonSymm_eq_kodmA2`, and
   `symmA2InvLaplace` (`KirzhnitsSymmetrization.lean`) use the squared factor matching v3.
5. **Exact shift equality vs. $O(\|\mathbf{s}\|)$ error for the directional Hessian (changed from
   $=$ to $\approx$ in v3 Appendix B.3, Eq. (B.10), `Appendix2.tex`)**:
   `not_forall_directionalHessian_leftEndpoint_eq` and
   `not_forall_gradient_leftEndpoint_center_eq` (`PotentialExpansions.lean`) verify that exact
   equality fails on non-quadratic potentials such as $V(x) = x_0^3$;
   `directionalHessian_leftEndpoint_eq_of_quadratic` proves exactness for quadratic potentials, and
   `exists_directionalHessian_leftEndpoint_sub_bound` proves the sharp $O(\|\mathbf{s}\|)$ error
   bound for general $C^3$ potentials needed at second order in $\hbar$.
6. **Bloch transport $O(\hbar^2)$ bracket typos (corrected to
   $+\frac{\mathrm{i}}{m}(\mathbf{p}\cdot\nabla_{\mathbf{R}})\tilde{w}_1 + \frac{\partial\tilde{w}_2}{\partial\beta}$
   in v3 Appendix C.2, Eq. (C.7), `Appendix2.tex`)**: `exists_blochBracket2Printed_ne_zero`
   (`WignerKirkwoodODM.lean`) documents the v1 typos; `blochBracket2`,
   `blochAnsatzU_hbar_expansion`, `blochBracket2_wkTildeW2`, and
   `eq_wkTildeW2_of_blochBracket2_eq_zero` formalize the exact $O(\hbar^2)$ transport equation
   matching v3 Eq. (C.7) and its IVP uniqueness.

## Source & Attribution

- **Title**: *Preserving the Hermiticity of the One-Body Density Matrix for a Non-Interacting Fermi Gas*
- **Author(s)**: L. M. Farrell, D. Eaton, P. Chitnelawong, K. Bencheikh, B. P. van Zyl
- **Copyright**: Copyright © 2024 L. M. Farrell, D. Eaton, P. Chitnelawong, K. Bencheikh, B. P. van Zyl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02206 (`arXiv:2402.02206v3`); DOI: https://doi.org/10.1088/1751-8121/ad74be; *J. Phys. A: Math. Theor.* **57** 395201 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the semiclassical one-body density matrix derivations and results of
`arXiv:2402.02206v3` (`main2.tex`, `Introduction2.tex`, `KODM2.tex`, `Summary2.tex`, `Appendix2.tex`)
in arbitrary spatial dimension $d \ge 1$, inside `namespace Papers.arxiv_2402_02206`, verified
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Asymptotic
Taylor/shift steps connecting non-symmetric and symmetric expansions are proved with explicit
$O(\|\mathbf{s}\|^k)$ / $o(\|\mathbf{s}\|^2)$ remainders (and exact equality for quadratic
potentials), and exact $L^2$ operator self-adjointness and idempotency are formalized at uniform
potential $V \equiv V_0$, $g = 1$, order $\hbar^0$ (bridged to both `kodmA0` and `gvodmCartesian`).

Main formalized results:

- **Causal distributional inverse Laplace calculus & Bessel moments** (`BesselMoments.lean`, `CausalInvLaplace.lean`, Appendix B.1–B.2 of `Appendix2.tex`): contiguous two- and three-step cylindrical Bessel recurrences (Eqs. (B.1)–(B.2)), radial power-derivative ladder identities (Eq. (B.3)), multidimensional oscillatory Gaussian moments over $\mathbb{R}^d$, Lerch uniqueness and order lifting for `HasCausalInvLaplace`, and the Bessel--exponential inversion identity (`hasCausalInvLaplace_bessel`, `causalInvLaplace_bessel`, Eq. (B.4)) for all $d \in \mathbb{N}$ and $\xi \in \mathbb{R}$.
- **Symmetric coordinates, potential Taylor approximations & Kohn--Sham DFT** (`SymmetricCoordinates.lean`, `PotentialExpansions.lean`, Appendix B.3 of `Appendix2.tex`): the linear equivalence $(\mathbf{r}, \mathbf{r}') \leftrightarrow (\mathbf{R}, \mathbf{s})$, chain rules (Eqs. (B.5)–(B.7)), `directionalHessian`, second-order Taylor approximations (Eq. (2.13)), $O(\|\mathbf{s}\|)$ gradient/Laplacian/directional-Hessian shift bounds (`isBigO_gradient_leftEndpoint_sub_self`, `isBigO_gradient_leftEndpoint_sub`, `exists_directionalHessian_leftEndpoint_sub_bound`, Eqs. (B.8)–(B.10)) for $C^3$ potentials, local Fermi wavenumber calculus, and the Kohn--Sham variational derivative (`hasDerivAt_dftEnergyFunctional_ksEffectivePotential`).
- **Non-symmetric Wigner--Kirkwood = Kirzhnits equivalence** (`KirzhnitsNonSymmetric.lean`, Section 2 of `KODM2.tex` & Appendix A of `Appendix2.tex`): Putaja et al. (2012) two-Bessel reduction (`kodmA2_eq_kodmA2TwoBessel`, Eqs. (2.1)–(2.4)), closed-form Gaussian Bloch integrals $C_0, C_1, C_2$ (Eqs. (2.9)–(2.12)), Appendix A inverse-Laplace equality `wkodmNonSymm_eq_kodmNonSymm` ($\rho_{WK}(\mathbf{r}, \mathbf{r}') = \rho_K(\mathbf{r}, \mathbf{r}')$), and explicit disproofs of earlier v1 printed discrepancies (`kodmA2InvLaplacePrinted_ne_kodmA2_linear`, `kodmA2InvLaplacePrinted_ne_wkodmA2NonSymm_linear`).
- **Symmetrization prior to inverse Laplace transformation** (`KirzhnitsSymmetrization.lean`, Section 2.1–2.4 of `KODM2.tex`): asymptotic Taylor/shift bridges (`isBigO_blochC0NonSymm_div_sub_symmBloch0Kernel`, `isLittleO_blochC1NonSymm_div_sub_symmBloch1Kernel`, `isBigO_blochC1NonSymm_div_sub_symmBloch1Kernel`, `isBigO_blochC2NonSymm_div_sub_symmBloch2Kernel`, `isBigO_kodmA2_leftEndpoint_sub_kodmA2Symm`, and quadratic exactness `fermiWavenumberSq_coeff_leftEndpoint_eq_of_quadratic`) connecting the non-symmetric Bloch/Kirzhnits terms to the symmetric kernels `symmBloch0Kernel`--`symmBloch2Kernel`, evaluating them to $X_a + X_b + X_c$ (Eqs. (2.16)–(2.20)), $Y_a + Y_b + Y_c$ (Eqs. (2.22)–(2.26)), and $A_2^{\mathrm{sym}}$ (Eq. (2.27)), and summing via exact algebraic cancellation (`kodmSymm_eq_gvodm`) to the $d$-dimensional Grammaticos--Voros ODM (`symmInvLaplace_sum_eq_gvodm`, Eq. (2.28)).
- **Symmetric Wigner--Kirkwood Bloch PDE derivation** (`WignerKirkwoodODM.lean`, Appendix C of `Appendix2.tex`): unitary translation operator on $L^2(\mathbb{R}^d, \mathbb{C})$, momentum intertwiner and Schrödinger conjugation (Eqs. (C.1)–(C.6)), exact Bloch transport PDE (`blochAnsatzU_pde_residual`) and $\hbar$-graded expansion (`blochAnsatzU_hbar_expansion`, Eq. (C.7)), IVP uniqueness for $\tilde{w}_1, \tilde{w}_2$ (Eqs. (C.8)–(C.9)), momentum reflection (Eqs. (C.10)–(C.13)), asymptotic Taylor-shift bridges from `blochC{0,1,2}NonSymm` / `wkBlochC{0,1,2}Symm` to `wkSymmBloch{0,1,2}` (`isBigO_wkBlochC0Symm_div_sub_wkSymmBloch0`--`isBigO_blochCNonSymm_symm_sum_div_sub_wkSymmBloch_sum`), and the full Appendix C chain (`wkBlochCSymm_chain_wkodmSymm_eq_gvodm`, Eqs. (C.14)–(C.20)) proving $\rho_{WK}^{\mathrm{sym}} = \rho_K^{\mathrm{sym}} = \rho_{GV}$.
- **Exact free Fermi-sea projector & uniform-$V_0$ kernel bridge** (`FreeFermiSeaProjector.lean`): $L^2(\mathbb{R}^d, \mathbb{C})$ Fourier-multiplier projector `fermiSeaProjector` at uniform potential $V \equiv V_0 < \mu$, $g = 1$, order $\hbar^0$, self-adjointness (`fermiSeaProjector_isSelfAdjoint`), idempotency (`fermiSeaProjector_idempotent`), exact inverse Fourier transform of the Fermi ball equal to `kodmA0` for every $d \ge 1$ (`fourierInv_fermiBall_eq_kodmA0`), uniform-potential kernel equivalence `gvodmCartesian_const_eq_kodmA0`, and Schwartz-state integral-kernel bridges (`fermiSeaProjector_coeFn_eq_integral_kodmA0`, `fermiSeaProjector_coeFn_eq_integral_gvodmCartesian`).
- **Three-way unification, low dimensions, diagonal limits & Hermiticity** (`EquivalenceHermiticity.lean`, Section 2.4 of `KODM2.tex` & `Summary2.tex`):
  - `semiclassical_odm_unification` and `semiclassical_odm_unification_cartesian` uniting $\rho_{WK}^{\mathrm{sym}}$, $\rho_K^{\mathrm{sym}}$, the inverse-Laplace sum, and $\rho_{GV}$.
  - Exact closed-form formulas for $d = 1, 2, 3, 4$ (`gvodm_one_dim`--`gvodm_four_dim`).
  - Diagonal ($\mathbf{s} \to 0$) limits with explicit punctured-neighborhood non-vacuity (`nhdsNE_zero_neBot`): `tendsto_kodmA0_diag` gives `localDensityTF` for all $d \ge 1$; `tendsto_gvodm_diag` gives `localDensityGV` (explicitly guarded at the Gamma-pole dimensions $d \in \{0, 2\}$ and $d \in \{0, 2, 4\}$, coinciding with `localDensityTF` in $d = 2$ and for any constant potential in `tendsto_gvodm_diag_uniform`, and evaluated for $d = 1..4$ in `localDensityGV_one_dim`--`localDensityGV_four_dim` with $V(\mathbf{R}) < \mu$ positivity guards in odd dimensions).
  - Cartesian Hermiticity of $\rho_{GV}$, $\rho_K^{\mathrm{sym}}$, and $\rho_{WK}^{\mathrm{sym}}$ (`gvodmCartesian_hermitian`, `kodmSymm_cartesian_hermitian`, `wkodmSymm_cartesian_hermitian`) contrasted on a concrete 3D anisotropic harmonic trap (`anisotropicHarmonic3D 1 2 3`) with proven non-Hermiticity of both non-symmetric expansions (`kodmNonSymm_not_hermitian_anisotropicHarmonic3D`, `wkodmNonSymm_not_hermitian_anisotropicHarmonic3D`, bundled in `joint_nonvacuity_anisotropic_harmonic`).

## Module Map

- [Papers/arxiv_2402_02206.lean](Papers/arxiv_2402_02206/) — Root re-export module importing all 10 submodules.
- [BesselMoments.lean](Papers/arxiv_2402_02206/BesselMoments.lean) — Bessel recurrences, radial power derivatives, and oscillatory Gaussian moments (Appendix B.1).
- [CausalInvLaplace.lean](Papers/arxiv_2402_02206/CausalInvLaplace.lean) — Causal distributional inverse Laplace transform and Bessel--exponential inversion (Appendix B.2).
- [SymmetricCoordinates.lean](Papers/arxiv_2402_02206/SymmetricCoordinates.lean) — Center-of-mass/relative coordinates, chain rules, and directional Hessians (Appendix B.3).
- [PotentialExpansions.lean](Papers/arxiv_2402_02206/PotentialExpansions.lean) — Potential Taylor expansions, Fermi wavenumber calculus, and Kohn--Sham DFT (Section 2.1 & Appendix B.3).
- [DensityMatrixDefs.lean](Papers/arxiv_2402_02206/DensityMatrixDefs.lean) — Shared KODM, WKODM, GVODM, and Bloch definitions and algebraic cancellation.
- [KirzhnitsNonSymmetric.lean](Papers/arxiv_2402_02206/KirzhnitsNonSymmetric.lean) — Non-symmetric KODM Bessel reduction and Appendix A equivalence $\rho_{WK} = \rho_K$.
- [KirzhnitsSymmetrization.lean](Papers/arxiv_2402_02206/KirzhnitsSymmetrization.lean) — Section 2 symmetrization of $A_0, A_1, A_2$ into $(\mathbf{R}, \mathbf{s})$ coordinates with Taylor/shift bridges.
- [WignerKirkwoodODM.lean](Papers/arxiv_2402_02206/WignerKirkwoodODM.lean) — Unitary translation, Bloch PDE transport, Taylor bridges, and symmetric $\rho_{WK}^{\mathrm{sym}} = \rho_{GV}$ (Appendix C).
- [FreeFermiSeaProjector.lean](Papers/arxiv_2402_02206/FreeFermiSeaProjector.lean) — $L^2(\mathbb{R}^d, \mathbb{C})$ Fermi-sea projector ($V \equiv V_0$, $g = 1$, $\hbar^0$), self-adjointness, idempotency, and `kodmA0`/`gvodmCartesian` kernel bridges.
- [EquivalenceHermiticity.lean](Papers/arxiv_2402_02206/EquivalenceHermiticity.lean) — Three-way unification, $d = 1..4$ formulas, diagonal limits, and 3D trap non-Hermiticity.
- `## Formalization Notes` — Detailed log of source typographical/algebraic discrepancies (distinguishing active v3 slips from v1 slips already resolved in v3), counterexamples, and repairs.

## Formalization Context

- **Axioms**: Every theorem in `Papers.arxiv_2402_02206` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.
- **Formalization Scope**: For inhomogeneous potentials at order $\hbar^2$, the formalization establishes the Section 2 and Appendix C semiclassical Taylor/shift derivations up to sharp $O(\|\mathbf{s}\|^k)$ remainders, exact three-way equivalence, diagonal limits, and kernel-level Hermiticity ($\rho(\mathbf{r}', \mathbf{r}) = \rho(\mathbf{r}, \mathbf{r}')^*$). Exact $L^2(\mathbb{R}^d, \mathbb{C})$ operator self-adjointness and idempotency are proved at zeroth order ($\hbar^0$, $g = 1$, uniform potential $V \equiv V_0$) via `fermiSeaProjector` and `gvodmCartesian_const_eq_kodmA0`.
- **Repaired Source Discrepancies**: Both typographical slips still present in `arXiv:2402.02206v3` (Section 2.2 Eq. (2.25) and Section 2.4 Eq. (2.28) in `KODM2.tex`), together with six earlier `arXiv:2402.02206v1` slips already corrected by the authors in v3, are documented with compiling standard-Lean-axioms counterexample theorems on smooth Euclidean potentials and repaired in the main definitions; see `## Formalization Notes`.
