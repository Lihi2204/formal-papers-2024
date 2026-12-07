# Formalization of `arXiv:2406.18296v2`: Kink-Kink Solutions in BPS Impurity Models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Kink-kink solutions in BPS impurity models*
- **Author(s)**: Katarzyna Sławińska
- **Copyright**: Copyright © 2024 Katarzyna Sławińska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18296 (`arXiv:2406.18296v2`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, identities, and spectral theorems in Sections 2, 3, and 4 of `main.tex` (`arXiv:2406.18296v2`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture hypotheses.

Illustrative plots (`sg_sol.pdf`, `sg_vef.pdf`, `sg_eta.pdf`, `p6_sol.pdf`, `cl_vef.pdf`, `cl_eta.pdf`, `kkcl_modes.pdf`) and outlook remarks in Section 4 (`main.tex:271-289`) are non-theorem prose/figures; their analytical mathematical content (two-kink profiles, double-well and plateau limits, odd zero modes, finite-energy parity obstruction forcing odd modes, uniqueness at threshold `a = 0`, and unbounded growth of odd `L²` bound states as `a → ∞` illustrated in `kkcl_modes.pdf`) is proved analytically in `SineGordon`, `SineGordonSpectral`, `PhiSix`, and `PhiSixSpectral`.

## Formalization Notes

Two minor typographical discrepancies in `arXiv:2406.18296v2` (`main.tex:112, 164, 168` and `main.tex:186`) are refuted under standard Lean axioms and replaced by their sharp mathematical repairs so that all downstream results hold unconditionally:

1. **Linearized mode equation right-hand side (`main.tex:112, 164, 168`, `arXiv:2406.18296v2`)**:
   The compiled text prints $-\omega^2(a)\eta^2(x;a)$ on the right-hand side of the linearized perturbation equation (`main.tex:112`: $\left.\left(\frac{d^2}{dx^2} - \sigma_x W_\phi - \frac{\sigma^2}{2}(W^2)_{\phi\phi}\right)\right|_{\phi = \Phi(x;a)} \eta(x;a) = -\omega^2(a)\eta^2(x;a)$, and similarly `main.tex:164, 168`), whereas linearizing the Euler–Lagrange equation gives $-\omega^2(a)\eta(x;a)$. On the concrete $a = 1$ sine-Gordon Pöschl–Teller potential $V_{\mathrm{eff}}(x;1) = 1 - 6/\cosh^2 x$, the $\omega^2 = -3$ bound state $\eta(x) = 1/\cosh^2 x$ satisfies `ODE.schrodingerOp V η x = (-3) * η x` everywhere while `= (-3) * (η x)^2` fails at $x = 1$.
   - **Disproofs**: `Papers.arxiv_2406_18296.erratum_mode_rhs_sq_false` (`BpsFramework.lean`) and `Papers.arxiv_2406_18296.erratum_sg_mode_rhs_sq_false` (`SineGordonSpectral.lean`).
   - **Repaired declarations**: `Papers.arxiv_2406_18296.hasDerivAt_bpsEomResidual_perturb`, `Papers.arxiv_2406_18296.zeroMode_solves_schrodinger`, and `Papers.arxiv_2406_18296.IsSchrodingerEigenmode` (`ODE.schrodingerOp V η x = lam * η x`).

2. **Exponent in the $a = 1$ sine-Gordon negative mode (`main.tex:186`, `arXiv:2406.18296v2`)**:
   For $V_{\mathrm{eff}}(x; a=1) = 1 - 6/\cosh^2 x$ (Pöschl–Teller $\lambda = 2$, `main.tex:184`), `main.tex:186` writes $\eta_{-1}(x) \sim 1/\cosh(x)$ at $\omega^2_{-1} = -3$. However, $(-\frac{d^2}{dx^2} + 1 - 6/\cosh^2 x)(1/\cosh x) = -4/\cosh^3 x$, which cannot equal $\omega^2(c/\cosh x)$ for any $c \neq 0$ and $\omega^2 \in \mathbb{R}$ (matching at $x = 0$ forces $\omega^2 = -4$, which fails at $x = 1$). The true $\omega^2_{-1} = -3$ ground-state eigenfunction is $1/\cosh^2 x$.
   - **Disproof**: `Papers.arxiv_2406_18296.erratum_sg_neg_mode_cosh_false` (`SineGordonSpectral.lean`).
   - **Repaired declarations**: `Papers.arxiv_2406_18296.sgNegMode` (`sgNegMode x = 1 / Real.cosh x ^ 2`), `Papers.arxiv_2406_18296.isSchrodingerEigenmode_sgNegMode`, and `Papers.arxiv_2406_18296.sgNegMode_infinite_energy`.

## Module Map

All public declarations reside strictly inside `namespace Papers.arxiv_2406_18296` and are re-exported by `Papers/arxiv-2406.18296.lean`:

- **`Papers/arxiv-2406.18296/BpsFramework.lean`** (Section 2 & singular `coth` framework):
  - `bpsPotential`, `bpsLagrangian`, `bpsLagrangian_one_eq`, `bpsDroppedLagrangian`, `bpsEnergyDensity`, `bpsStaticEnergyDensity`, `bpsDroppedStaticEnergyDensity`, `bpsEnergy`, `bpsDroppedEnergy`, `IsBogomolnySolOn`.
  - Static and dynamic Bogomolny bounds and saturation (`bpsEnergyDensity_ge`, `bpsEnergyDensity_eq_iff`, `topological_integral_eq_intervalIntegral`, `bpsDroppedEnergy_nonneg`, `bpsDroppedEnergy_eq_zero_iff`, `bpsEnergy_eq_bpsDroppedEnergy_add`, `bpsEnergy_ge_topological`, `bpsEnergy_eq_topological_iff`, `bpsEnergy_eq_topological_of_isBogomolnySolOn`, `bpsDynamicEnergy_ge_topological`, `bpsDynamicEnergy_eq_topological_iff`).
  - Euler–Lagrange reduction and null-Lagrangian invariance via `TauCeti.eulerLagrange1D` (`bpsEomResidual`, `bpsEomResidual_eq_zero_of_isBogomolnySolOn`, `eulerLagrange1D_nullTerm_eq_zero`, `eulerLagrange1D_nullTerm_eq_zero_via_totalTimeDeriv`, `eulerLagrange1D_neg_bpsDroppedLagrangian`, `eulerLagrange1D_neg_bpsLagrangian`, `eulerLagrange1D_neg_bpsLagrangian_eq_zero_of_isBogomolnySolOn`).
  - Impurity-free coordinate reduction (`isBogomolnySol_comp_of_impFree`, `isBogomolnySolOn_comp_of_impFree`).
  - Linearized mode equation and zero-mode generation (`bpsLinearPotential`, `hasDerivAt_bpsEomResidual_perturb`, `zeroMode_solves_schrodinger_of_lin`, `zeroMode_solves_schrodinger`), plus quadratic-RHS disproof (`erratum_mode_rhs_sq_false`).
  - Singular impurity `singularImpurity x = Real.coth x`: vacuum pinning at the origin (`vacuum_at_zero_of_bogomolny_coth`), `coth` pole cancellation (`tendsto_coth_mul_of_zero`), and non-integrable energy obstructions (`not_integrableOn_bpsDropped_coth_of_ne_zero`, `not_integrableOn_bps_coth_of_ne_zero`, `not_integrable_bps_coth_of_ne_zero`, `not_integrableOn_perturb_coth_of_ne_zero`, `not_integrableOn_bps_perturb_coth_of_ne_zero`).
- **`Papers/arxiv-2406.18296/SturmSpectral.lean`** (1D Schrödinger spectral toolkit):
  - `IsSchrodingerEigenmode`, asymptotic vanishing of `η` and `deriv η` (`tendsto_zero_and_deriv_of_isSchrodingerEigenmode`), parity dichotomy (`even_or_odd_of_isSchrodingerEigenmode`), half-line Sturm comparison (`no_odd_eigenmode_lt_zero`, `no_odd_eigenmode_in_Ioo_of_one_zero_threshold`), and Darboux spectral exclusion (`eq_smul_of_darbouxPotential_gt`).
- **`Papers/arxiv-2406.18296/SchrodingerShooting.lean`** (global linear IVP and Sturm shooting):
  - Global IVP `schrodingerIVP` via `TauCeti.dysonSeriesLeft`, uniqueness (`eq_mul_schrodingerIVP_of_zero`), odd symmetry (`schrodingerIVP_neg_of_even`), parametric continuity (`exists_delta_schrodingerIVP_sub_lt`), and multi-mode shooting (`exists_distinct_odd_eigenmodes_of_well`).
- **`Papers/arxiv-2406.18296/SineGordon.lean`** (Section 3.1 sine-Gordon solutions and double sine-Gordon equivalence):
  - `sgSuperpotential`, `sgLagrangian`, `sgSolution`, Bogomolny and Euler–Lagrange verification (`isBogomolnySolOn_sgSolution`, `bpsEomResidual_sgSolution`), vanishing dropped and total energy (`bpsDroppedEnergy_sgSolution`, `sg_topological_integral_eq_zero`, `bpsEnergy_sgSolution`).
  - Two-kink decomposition (`sgSolution_cosh_eq_two_kink`, `sgSolution_cosh_neg`, `hasDerivAt_sgAsymptoticKink`), asymptotic separated-kink limits (`tendsto_sgSolution_cosh_sub_atTop`, `tendsto_sgSolution_cosh_add_atTop`), compressed imaginary-modulus branch and step-function limit (`sg_compressed_branch_cosh`, `sg_compressed_branch_range`, `sg_moduli_space_complete`, `tendsto_sgSolution_nhdsGT_zero_of_pos`, `tendsto_sgSolution_nhdsGT_zero_of_neg`).
  - Double sine-Gordon equivalence (`doubleSgPotential`, `doubleSgPotentialOfModulus`, `half_deriv_sq_sgSolution_eq_doubleSgPotential`, `deriv_deriv_sgSolution_eq_deriv_doubleSgPotential`, `half_deriv_sq_sgSolution_eq_doubleSgPotentialOfModulus`, `deriv_deriv_sgSolution_eq_deriv_doubleSgPotentialOfModulus`).
- **`Papers/arxiv-2406.18296/SineGordonSpectral.lean`** (Section 3.1 spectral problem):
  - `sgEffectivePotential`, `sgEffectivePotentialReg`, identification with `bpsLinearPotential` (`bpsLinearPotential_sgSolution`), threshold asymptotics, separated-kink limits, and well depth (`tendsto_sgEffectivePotentialReg_atTop`, `tendsto_sgEffectivePotentialReg_cosh_sub_atTop`, `tendsto_sgEffectivePotentialReg_cosh_add_atTop`, `sgEffectivePotentialReg_zero`, `tendsto_sgEffectivePotentialReg_zero_atBot`).
  - Zero mode `sgZeroMode` (`hasDerivAt_param_sgSolution`, `isSchrodingerEigenmode_sgZeroMode`, `sgZeroMode_solves_bpsLinear`, `integrable_bpsStaticEnergyDensity_sgSolution_add_zeroMode`).
  - `a = 1` Pöschl–Teller $\lambda = 2$ limit (`sgEffectivePotentialReg_one`, `sgZeroMode_one_eq`), repaired negative mode `sgNegMode` (`isSchrodingerEigenmode_sgNegMode`, `sgNegMode_infinite_energy`), and statement disproofs (`erratum_sg_neg_mode_cosh_false`, `erratum_sg_mode_rhs_sq_false`).
  - Finite-energy parity obstruction (`sg_even_mode_infinite_energy`, `sg_even_mode_infinite_dropped_energy`, `sg_finite_energy_eigenmode_odd`) and Darboux uniqueness of the zero mode below threshold `1` (`darbouxPotential_sgZeroMode`, `one_lt_darbouxPotential_sgZeroMode`, `sg_no_other_odd_eigenmode_le_threshold`, `sg_finite_energy_eigenmode_eq_zeroMode`, `sg_finite_energy_eigenmode_witness`).
- **`Papers/arxiv-2406.18296/PhiSix.lean`** (Section 3.2 $\phi^6$ solutions and Christ–Lee equivalence):
  - `phi6Superpotential`, `phi6Lagrangian`, `phi6Solution` (`-1 < a`), Bogomolny and Euler–Lagrange verification (`isBogomolnySolOn_phi6Solution`, `bpsEomResidual_phi6Solution`), vanishing dropped and total energy (`bpsDroppedEnergy_phi6Solution`, `phi6_topological_integral_eq_zero`, `bpsEnergy_phi6Solution`).
  - Two-kink decomposition (`phi6SingleKink`, `phi6Solution_eq_two_kink`, `tendsto_phi6SingleKink_atTop`, `hasDerivAt_phi6AsymptoticKink`, `tendsto_phi6Solution_add_log_atTop`, `tendsto_phi6Solution_sub_log_atTop`), complexified separation (`phi6_complex_modulus_exp`), compressed limit (`tendsto_phi6Solution_nhdsGT_neg_one_of_pos`, `tendsto_phi6Solution_nhdsGT_neg_one_of_neg`), vacuum mass thresholds (`phi6_vacuum_mass_sq`), and Christ–Lee single-kink equivalence (`christLeePotential`, `half_deriv_sq_phi6Solution_eq_christLeePotential`, `deriv_deriv_phi6Solution_eq_deriv_christLeePotential`).
- **`Papers/arxiv-2406.18296/PhiSixSpectral.lean`** (Section 3.2 spectral flow):
  - Effective potential (`phi6EffectivePotential`, `phi6EffectivePotentialReg`, `bpsLinearPotential_phi6Solution`, `tendsto_phi6EffectivePotentialReg_atTop`, `tendsto_phi6EffectivePotentialReg_atTop_param`) and `L²` zero mode (`phi6ZeroMode`, `hasDerivAt_param_phi6Solution`, `isSchrodingerEigenmode_phi6ZeroMode`, `phi6ZeroMode_solves_bpsLinear`, `integrable_bpsStaticEnergyDensity_phi6Solution_add_zeroMode`).
  - General `-1 < a` finite-energy parity obstruction and zero-mode lower bound (`phi6_even_mode_infinite_energy`, `phi6_finite_energy_eigenmode_odd`, `phi6_no_odd_eigenmode_lt_zero`, `phi6_finite_energy_eigenmode_le_zero`, `phi6_finite_energy_eigenmode_le_zero_witness`).
  - Exact `a = 0` Pöschl–Teller $\lambda = 3$ potential and even modes (`phi6EffectivePotentialReg_zero_param`, `isSchrodingerEigenmode_phi6PT_neg5`, `isSchrodingerEigenmode_phi6PT_three`).
  - Odd threshold mode `phi6ThresholdMode`, uniqueness of the odd zero mode at `a = 0` below threshold `4` (`phi6_a_zero_only_odd_zeroMode`, `phi6_a_zero_finite_energy_eigenmode_eq_zeroMode`, `phi6_a_zero_finite_energy_eigenmode_witness`), and unbounded growth of odd `L²` bound states below threshold `4` as `a → ∞` (`phi6_exists_many_odd_eigenmodes_of_large`).
