# Multivalued Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multivalued Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics*
- **Author(s)**: P. B. Wiegmann
- **Copyright**: Copyright © 2024 P. B. Wiegmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19909 (`arXiv:2403.19909v4`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory provides a Lean 4 formalization of every compiled mathematical definition, construction, identity, variational derivation, equation of motion, and appendix comparison in `arXiv:2403.19909v4` (`main.tex`), organized inside `namespace Papers.arxiv_2403_19909`. All declarations compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where printed equations in `arXiv:2403.19909v4` contain sign, numerical-factor, index-notation, or nonzero-field discrepancies under the paper's `(-, +, +, +)` Lorentz metric and standard exterior-calculus / antisymmetrization conventions, both explicit counterexamples to the literal printed expressions and repaired theorems establishing the corrected identities are proved and documented in [Formalization Notes](#formalization-notes). In Appendix D (`main.tex:845`), Vilenkin's low-temperature Fermi-gas formula Eq. (52) is proved to agree with the rotating equilibrium spin current Eq. (54) up to the explicit $O(T^4)$ remainder $\frac{\pi^4 T^4}{18\mu^2}\bm{\omega}$ (`vilenkin_fermi_gas_comparison`), reflecting the paper's low-temperature approximation.

## Module Structure

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2403_19909.lean`](Papers/arxiv_2403_19909/) | Root export | Re-exports all nine submodules of `Papers.arxiv_2403_19909` |
| [`Defs.lean`](Papers/arxiv_2403_19909/Defs.lean) | Secs. 1–2, 4, 10; App. A | `minkowskiSign`, `minkowskiDot`, `lowerIndex`, `pair4`, `leviCivita4_schouten`, `curl4`, `vorticityTensor`, `dualTensor`, `dualContract`, `helicityCurrent`, `noetherCurrent`, `kineticHelicity`, `gaugeInvariantCurrent`, `chiralCurrent2D`, `stressTensor`, `flowFieldWZN`, `entropyCurrent`, `div4`, `tensorDiv4` |
| [`HelicityAnomaly.lean`](Papers/arxiv_2403_19909/HelicityAnomaly.lean) | Secs. 1–3 (Eqs. (4), (5), (16), (17), (19), (23), (24)) | `helicityCurrent_zero_eq_dotProduct_curl3D`, `helicityCurrent_gauge_shift`, `noetherCurrent_gauge_shift`, `div4_gauge_shift_eq_zero`, `div4_helicityCurrent`, `particle_production_anomaly`, `two_mul_div4_kineticHelicity`, `chiral_anomaly_gaugeInvariantCurrent`, `anomalousCurrentForm`, `div2_chiralCurrent2D`, `pontryagin_integral_exact_eq_zero`, `delta_particleNumber_eq_neg_half_k_delta_helicity`, `level_integer_of_linking_jump`, plus Notes 1–4 witnesses (incl. `erratum_particle_helicity_sign`) |
| [`Thermodynamics.lean`](Papers/arxiv_2403_19909/Thermodynamics.lean) | Secs. 4, 6, 10 (Eqs. (25)–(27), (36), (37), (46), (47)) | `particleDensity`, `IsTimelikeCurrent`, `fourVelocity`, `isoEnthalpy`, `isoTemperature`, `isoPressure`, `isoMomentum`, `neg_pressure_eq_pair4_add_energy`, `hasFDerivAt_energy_fixed_S`, `hasFDerivAt_pressure_neg`, `canonical_euler_iff_stress_divergence`, `thermo_euler_equiv_stress_divergence`, `perfect_fluid_euler_equiv_stress`, `thermo_fluid_nonvacuous`, plus Notes 5–6 witnesses (`erratum_energy_differential_sign`, `erratum_lichnerowicz_index_typo`, `erratum_lichnerowicz_equation_witness`) |
| [`CartanHamilton.lean`](Papers/arxiv_2403_19909/CartanHamilton.lean) | Secs. 5–6 (Eqs. (30)–(35)) | `oneForm_cartan_formula`, `covectorLieDeriv4_eq_smoothForm_lieDeriv`, `carter_equation_of_diffeo_invariance`, `noether_conservation_of_gauge_invariance`, `perfectFluid_pressure_variation`, `perfectFluid_euler_of_hamilton_invariance`, `perfectFluid_hamilton_invariance_of_euler`, `perfectFluid_hamilton_nonvacuous` |
| [`PhaseSpaceWZN.lean`](Papers/arxiv_2403_19909/PhaseSpaceWZN.lean) | Secs. 7–10 (Eqs. (39), (40), (43), (44)) | `isNondegenerate_iff_wedge_self_ne_zero`, `darboux_canonical_local`, `darboux_clebsch_local`, `hopfNovikovForm`, `phaseSpace_contact_iff_hopfNovikovForm_ne_zero`, `hopfNovikovForm_homotopy_invariant`, `wznFourForm`, `hopfNovikov5_cylinder_eq`, `wznActionDensity`, `global_gauge_shift_helicity`, `wznActionDensity_theta_variation_coeff`, `div4_flowFieldWZN_eq_div4`, `wznActionDensity_pi_variation_flowFieldWZN`, plus Note 7 witnesses |
| [`EquationsOfMotion.lean`](Papers/arxiv_2403_19909/EquationsOfMotion.lean) | Secs. 1, 7–10 (Eqs. (42), (45)–(47)) | `integralTopForm_hopfNovikovForm_eq_boundary`, `integralTopForm_hopfNovikovForm_cylinder_eq_boundary`, `integralTopForm_hopfNovikovForm_contact_pos`, `mextDerivₗ_anomalousCurrentForm`, `four_mul_sum_dualTensor_mul_eq_trace`, `carter_wzn_theta_cancellation`, `wzn_euler_of_carter`, `carter_of_wzn_euler`, plus Notes 7–8 witnesses (incl. `erratum_schouten_index_collision`) |
| [`VariationalEOM.lean`](Papers/arxiv_2403_19909/VariationalEOM.lean) | Sec. 10 (Eqs. (7), (16), (33), (46), (47)) | `covariantVariationIntegrand`, `carter_equation_of_covariant_diffeo_invariance`, `wzn_eom_of_variational_principle`, `wzn_variational_invariance_of_eom`, `wzn_eom_nonvacuous` (general `A ≠ 0`) |
| [`SpinOrbit.lean`](Papers/arxiv_2403_19909/SpinOrbit.lean) | Sec. 11 & App. C (Eqs. (49), (51)) | `covariantSpinHelicity`, `kineticHelicity_eq_covariantSpinHelicity_add`, `dualTensor_contract_antisymm`, `half_p_mul_div4_kineticHelicity_zeroF`, `spin_orbit_newtonian_euler_zeroF`, `half_p_mul_div4_kineticHelicity`, `spin_orbit_newtonian_euler_repaired`, `antisym3`, `spinCurrent`, `spinTensor`, `dualSpinTensor`, `spinDensity`, `spinDensity_spinCurrent_eq`, plus Notes 9 & 12 witnesses |
| [`Appendices.lean`](Papers/arxiv_2403_19909/Appendices.lean) | Apps. A, B, D (Eqs. (50), (52)–(54)) | `reservoirIsoEnergyDeriv`, `div4_entropyCurrent_eq`, `div4_entropyCurrent_vorticity_eq`, `dualContract_eq_four_mul_pfaffian`, `dualContract_sq_eq_sixteen_mul_det`, `alternating4_det_eq_zero_of_kernel`, `homentropic_euler_degeneracy`, `homentropic_helicity_anomaly`, `spatialKineticHelicity_stationary_leading`, `spatialKineticHelicity_rotating_equilibrium`, `vilenkin_fermi_gas_comparison`, `liquid_state_magnetic_correction`, `antiparticle_current_diff_iff`, plus Notes 10–11 witnesses |

## Canonical Foundations Reused

- **Differential forms, Stokes theorem, and de Rham / Poincaré lemmas**: `TauCeti.SmoothForm`, `SmoothForm.wedge`, `mextDerivₗ`, `integralTopForm_mextDeriv_eq_zero`, `integralTopForm_mextDeriv`, `integralTopForm_pos`, `SmoothForm.mpullback`, homotopy invariance, and Poincaré lemma from `TauCeti.Geometry.Manifold.DifferentialForm.*` and `TauCeti.Analysis.Calculus.DifferentialForm.Poincare`.
- **Symplectic and contact geometry**: `SmoothTwoForm.IsSymplectic`, `SmoothTwoForm.volumeForm`, local Darboux theorem (`TauCeti.Geometry.Symplectic.Darboux.Basic`), and `SmoothForm.IsContactForm` (`TauCeti.Geometry.Contact.{Basic,Volume}`).
- **Cartan calculus, 3D vector calculus, and Pfaffians**: `SmoothForm.lieDeriv`, `SmoothForm.interior`, and `lieDeriv_eq_interior_mextDeriv_add` from `PaperLib.Geometry.Manifold.CartanCalculus`; `Dynamics.partialDeriv`, `grad`, `divergence`, and `curl3D` from `PaperLib.Dynamics.NoncanonicalPoisson.{Basic,CrossProduct}`; and `Matrix.IsAlternating.pfaffian` from `PaperLib.LinearAlgebra.Determinant.Pfaffian`.
- **Measure theory and multivariable calculus**: divergence theorem (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`), fundamental theorem of calculus, bump functions, and Schwarz symmetry of mixed second derivatives from `Mathlib`.

## Formalization Notes

All entries below record verified sign, numerical-factor, index-notation, and nonzero-field discrepancies between the literal formulas printed in `main.tex` (`arXiv:2403.19909v4`) and the exact identities established in Lean 4 under the paper's `(-, +, +, +)` Minkowski metric ($\eta = \mathrm{diag}(-1, 1, 1, 1)$) and standard exterior-calculus and antisymmetrization conventions. Every counterexample theorem below compiles with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2403_19909`.

---

### 1. Lower-Index Time Component of Helicity Current (`main.tex:259–261`, Sec. 1)

- **Printed statement (`main.tex:259–261`)**: "The time-like component of the helicity current $h_0 = \bm{p}\cdot \nabla\times \bm{p}$".
- **Discrepancy & repair**: Under $\eta_{\mu\nu} = \mathrm{diag}(-1, 1, 1, 1)$, the contravariant $0$-component is $h^0 = \varepsilon^{0ijk} p_i \partial_j p_k = \bm{p}\cdot \nabla\times \bm{p}$ (`helicityCurrent_zero_eq_dotProduct_curl3D` in `HelicityAnomaly.lean`), whereas lowering the index negates the $0$-component: $h_0 = -h^0 = -\bm{p}\cdot \nabla\times \bm{p}$ (`lowerIndex_helicityCurrent_zero`).
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_helicity_lower_time_component` (`HelicityAnomaly.lean`).

### 2. Gauge-Shift Coefficient of the Noether Current (`main.tex:335–338`, Eqs. (13)–(14), Sec. 2)

- **Printed statement (`main.tex:335–338`, Eqs. (13)–(14))**: Under $\pi_\mu \to \pi_\mu + \partial_\mu \Theta$, the Noether current $I^\mu = n^\mu + \frac{k}{2} h^\mu$ (Eq. (4)) transforms as $I^\mu \to I^\mu + k \partial_\nu \Theta\, {}^\star\Omega^{\mu\nu}$.
- **Discrepancy & repair**: Since $h^\mu = \varepsilon^{\mu\nu\lambda\sigma}\pi_\nu \partial_\lambda \pi_\sigma$ and ${}^\star\Omega^{\mu\nu} = \frac{1}{2}\varepsilon^{\mu\nu\lambda\sigma}\Omega_{\lambda\sigma} = \varepsilon^{\mu\nu\lambda\sigma}\partial_\lambda \pi_\sigma$, the helicity current shifts by $h^\mu \to h^\mu + \partial_\nu\Theta\,{}^\star\Omega^{\mu\nu}$ (`helicityCurrent_gauge_shift`). Multiplying by $\frac{k}{2}$ in $I^\mu = n^\mu + \frac{k}{2} h^\mu$ yields a shift of $\frac{k}{2}\partial_\nu\Theta\,{}^\star\Omega^{\mu\nu}$ (`noetherCurrent_gauge_shift` in `HelicityAnomaly.lean`), not $k\partial_\nu\Theta\,{}^\star\Omega^{\mu\nu}$. Both shifts remain divergence-free by the Bianchi identity (`div4_gauge_shift_eq_zero`).
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_noether_gauge_shift_coeff` (`HelicityAnomaly.lean`).

### 3. Divergence Coefficient of Canonical Helicity (`main.tex:346`, Sec. 2)

- **Printed statement (`main.tex:346`)**: $\partial_\mu h^\mu = \frac{1}{4}\Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$.
- **Discrepancy & repair**: Differentiating $h^\mu = \varepsilon^{\mu\nu\lambda\sigma}\pi_\nu\partial_\lambda\pi_\sigma$ gives $\partial_\mu h^\mu = \varepsilon^{\mu\nu\lambda\sigma}\partial_\mu\pi_\nu \partial_\lambda\pi_\sigma = \frac{1}{2}\Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$ (`div4_helicityCurrent` in `HelicityAnomaly.lean`), twice the printed $\frac{1}{4}$. This factor $\frac{1}{2}$ restores consistency with $\partial_\mu n^\mu = -\frac{k}{2}\partial_\mu h^\mu$ (Eq. (5)) and $\partial_\mu n^\mu = -\frac{k}{4}\Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$ (Eq. (16), `particle_production_anomaly`), as well as with $2\partial_\mu\Sigma^\mu = \Omega_{\mu\nu}{}^\star\Omega^{\mu\nu} - F_{\mu\nu}{}^\star F^{\mu\nu}$ (`two_mul_div4_kineticHelicity`) and the global gauge shift `main.tex:682` (`global_gauge_shift_helicity`).
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_div4_helicity_coeff` (`HelicityAnomaly.lean`).

### 4. Sign in Integrated Particle-Number Jump (`main.tex:429`, Eq. (23), Sec. 3)

- **Printed statement (`main.tex:429`, Eq. (23))**: Integrating Eq. (5) ($\partial_\mu n^\mu = -\frac{k}{2}\partial_\mu h^\mu$) over spacetime prints $\Delta N = \frac{k}{2}\Delta\mathcal{H} = k\,\Delta\mathrm{Lk}[\text{vortex loops}]$.
- **Discrepancy & repair**: Conservation $\partial_\mu I^\mu = \partial_\mu(n^\mu + \frac{k}{2} h^\mu) = 0$ on spatially compactly supported smooth fields yields $\Delta N = -\frac{k}{2}\Delta\mathcal{H}$ via the 4D divergence theorem (`delta_particleNumber_eq_neg_half_k_delta_helicity` in `HelicityAnomaly.lean`). Level quantization $k \in \mathbb{Z}$ (Eq. (24)) remains valid (`level_integer_of_linking_jump`).
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_particle_helicity_sign` (`HelicityAnomaly.lean`).

### 5. Sign in Fixed-`S` Energy Differential (`main.tex:483`, Eq. (26), Sec. 4)

- **Printed statement (`main.tex:483`, Eq. (26))**: $(d\varepsilon)_S = p_\mu dn^\mu$ under $n^\mu n_\mu = -n^2$ (Eq. (25)) and $p_\mu = w u_\mu = w n_\mu/n$ (Eq. (27)).
- **Discrepancy & repair**: Differentiating $n = \sqrt{-n^\mu n_\mu}$ at fixed $S$ gives $dn = -u_\mu dn^\mu$, hence $(d\varepsilon)_S = w\,dn = -p_\mu dn^\mu$ (`hasFDerivAt_energy_fixed_S`, `fderiv_energy_fixed_S_apply` in `Thermodynamics.lean`). Note that $-P = p_\mu n^\mu + \varepsilon$ (`neg_pressure_eq_pair4_add_energy`) and $-dP - \partial_S\varepsilon\,dS = n^\mu dp_\mu$ (Eq. (36), `hasFDerivAt_pressure_neg`) hold with the printed signs.
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_energy_differential_sign` (`Thermodynamics.lean`).

### 6. Index Typo in Lichnerowicz Equation (`main.tex:573`, Eq. (37), Sec. 6)

- **Printed statement (`main.tex:573`, Eq. (37))**: $n^\mu\Omega_{\mu\nu} + \pi_\nu(\partial_\nu n^\nu) = (\partial_\nu \varepsilon)_n$ (without summation on the repeated $\nu$ in $\partial_\nu n^\nu$).
- **Discrepancy & repair**: The rocket term arising from Carter's canonical equation Eq. (34) (`main.tex:541`) and Eq. (46) (`main.tex:703`) is $\pi_\nu(\partial_\mu n^\mu)$ using the full 4-divergence $\partial_\mu n^\mu$, not the single directional derivative $\partial_\nu n^\nu$ (`perfect_fluid_euler_equiv_stress` in `Thermodynamics.lean`).
- **Counterexample theorems**: `Papers.arxiv_2403_19909.erratum_lichnerowicz_index_typo` and `Papers.arxiv_2403_19909.erratum_lichnerowicz_equation_witness` (`Thermodynamics.lean`).

### 7. WZN 4-Form `Φ` and Action `Λ` Coefficients (`main.tex:659, 667, 669`, Eqs. (43), (44), Secs. 8–9)

- **Printed statements (`main.tex:659, 667, 669`)**:
  - Eq. (43) (`main.tex:659`): $\Phi = \frac{1}{2}\Theta(\Omega\wedge\Omega)$ as a 4-form primitive of $\pi\wedge(d\pi)^2 = d\Phi$.
  - Eq. (44) (`main.tex:667, 669`): $\Lambda := \Lambda_0 + \frac{k}{4}\mathrm{H}_+ = \int_{M^4} [-P + \frac{k}{8}\Theta(\Omega\wedge\Omega)]$.
- **Discrepancy & repair**:
  - On a 5D cylinder with $\pi = d\Theta + \mathrm{proj}^* p$ (`d\Theta\wedge d\Theta = 0`, $\Omega = dp$), exterior differentiation gives $d(\Theta\,\Omega\wedge\Omega) = d\Theta\wedge\Omega\wedge\Omega = \pi\wedge(d\pi)^2$ with unit prefactor (`wznFourForm`, `hopfNovikovForm_cylinder_eq_mextDerivₗ_wznFourForm`, `hopfNovikov5_cylinder_eq` in `PhaseSpaceWZN.lean`), whereas $\frac{1}{2}\Theta(\Omega\wedge\Omega)$ (`wznFourFormPaper`) differentiates to $\frac{1}{2}\pi\wedge(d\pi)^2$.
  - On 4D spacetime, $(\Omega\wedge\Omega)_{0123} = \frac{1}{2}\Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$ (`wedge_dcoordOneForm4_eq`). Recovering the paper's Noether current $I^\mu = n^\mu + \frac{k}{2} h^\mu$ (Eq. (4)), anomaly $\partial_\mu n^\mu = -\frac{k}{4}\Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$ (Eq. (16)), global gauge shift $\Lambda \to \Lambda + \frac{k}{2}\mathcal{H}$ (`main.tex:682`), $\Theta$-variation (`main.tex:688–689`), and deformed flow field $\mathcal{J}^\mu = n^\mu + k\,{}^\star\Omega^{\mu\nu}\partial_\nu\Theta$ (`main.tex:692`) requires
    $$\Lambda = \Lambda_0 + \frac{k}{2}\mathrm{H}_+ = \int_{M^4}\!\left[-P + \frac{k}{2}\Theta(\Omega\wedge\Omega)\right] = \int_{M^4}\!\left[-P + \frac{k}{4}\Theta\,\Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}\right]$$
    (`wznActionDensity`, `half_k_hopfNovikov5_cylinder_eq`, `wznActionDensity_theta_variation_coeff`, `wznActionDensity_pi_variation_flowFieldWZN`). The printed $\frac{k}{4}\mathrm{H}_+$ and $\frac{k}{8}\Theta(\Omega\wedge\Omega)$ (`wznActionDensityPaper`) yield half the required anomaly, gauge shift, and flow-field deformation.
- **Counterexample theorems**: `Papers.arxiv_2403_19909.erratum_wzn_fourForm_factor` (`PhaseSpaceWZN.lean`), `Papers.arxiv_2403_19909.erratum_wzn_action_factor` (`PhaseSpaceWZN.lean`), and `Papers.arxiv_2403_19909.erratum_wzn_hamilton_quarter_factor` (`EquationsOfMotion.lean`).

### 8. Index Collision in Schouten Contraction (`main.tex:700–701`, Sec. 10)

- **Printed statement (`main.tex:700–701`)**: $4({}^\star\Omega^{\lambda\mu}\Omega_{\mu\nu}) = \delta^\lambda_\nu ({}^\star\Omega^{\lambda\mu}\Omega_{\mu\lambda})$.
- **Formalization note & repair**: The outer index $\lambda$ inside the parenthesized trace on the RHS must be read as a summed dummy trace index $\alpha$ ($\sum_{\alpha,\mu} {}^\star\Omega^{\alpha\mu}\Omega_{\mu\alpha} = -\Omega_{\alpha\beta}{}^\star\Omega^{\alpha\beta}$), distinct from the free index $\lambda$ on the LHS (`four_mul_sum_dualTensor_mul`, `four_mul_sum_dualTensor_mul_eq_trace` in `EquationsOfMotion.lean`). If $\lambda$ on the RHS is held fixed at the LHS value $\lambda$, the two sides differ by the factor of $4$.
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_schouten_index_collision` (`EquationsOfMotion.lean`).

### 9. Nonzero-`F` Spin-Orbit Euler Equation (`main.tex:729–730`, Eq. (49), Sec. 11)

- **Printed statements (`main.tex:729–730`, Eq. (49))**: $\frac{1}{2} p_\nu (\partial_\mu \Sigma^\mu) = \Sigma^\mu \Omega_{\mu\nu}$ and $n^\mu\partial_\mu p_\nu + \partial_\nu P = k \Sigma^\mu \Omega_{\mu\nu}$.
- **Discrepancy & repair**:
  - When $F = 0$, both identities hold verbatim (`half_p_mul_div4_kineticHelicity_zeroF`, `spin_orbit_newtonian_euler_zeroF` in `SpinOrbit.lean`).
  - When $F \neq 0$, Eq. (18) (`main.tex:356`) defines $\Sigma^\mu = \varepsilon^{\mu\nu\lambda\sigma} p_\nu(\partial_\lambda p_\sigma + F_{\lambda\sigma}) = {}^\star\Omega^{\mu\nu} p_\nu + {}^\star F^{\mu\nu} p_\nu$ (`kineticHelicity_eq_covariantSpinHelicity_add`), where $\Omega_{\lambda\sigma} = \partial_\lambda p_\sigma - \partial_\sigma p_\lambda + F_{\lambda\sigma}$ weights $\partial p$ by $2$ relative to $F$, and $2\partial_\mu\Sigma^\mu = \Omega_{\mu\nu}{}^\star\Omega^{\mu\nu} - F_{\mu\nu}{}^\star F^{\mu\nu}$. Contracting the Schouten identity gives
    $$\frac{1}{2} p_\nu (\partial_\mu\Sigma^\mu) = ({}^\star\Omega^{\mu\lambda} p_\lambda)\Omega_{\mu\nu} - \frac{1}{4} p_\nu (F_{\alpha\beta}{}^\star F^{\alpha\beta})$$
    (`half_p_mul_div4_kineticHelicity`), and combining Eq. (46) (Eq. (47)) with Eq. (16) yields the repaired Newtonian Euler / spin-orbit equation retaining the Lorentz force $F_{\nu\lambda} n^\lambda$ (cf. the endnote on the Lorentz force, `main.tex:1142`) and covariant spin helicity `covariantSpinHelicity` ${}^\star\Omega^{\mu\lambda} p_\lambda$:
    $$n^\mu \partial_\mu p_\nu + \partial_\nu P = F_{\nu\lambda} n^\lambda + k({}^\star\Omega^{\mu\lambda} p_\lambda)\Omega_{\mu\nu}$$
    (`spin_orbit_newtonian_euler_repaired`). Even at $k = 0$, literal Eq. (49) omits the Lorentz force $F_{\nu\lambda} n^\lambda$.
- **Counterexample theorems**: `Papers.arxiv_2403_19909.erratum_spin_div_identity_with_F`, `Papers.arxiv_2403_19909.erratum_spin_orbit_euler_with_F`, and `Papers.arxiv_2403_19909.erratum_spin_orbit_euler_zero_k` (`SpinOrbit.lean`).

### 10. Sign in Reservoir Entropy-Production Laws (`main.tex:753, 756`, Eq. (50), Appendix A)

- **Printed statements (`main.tex:753, 756`, Eq. (50))**: $\partial_\mu s^\mu = -\left(\frac{\partial\bar n}{\partial n}\right)_\varepsilon (\partial_\mu n^\mu)$ and $\partial_\mu s^\mu = \frac{k}{4}\left(\frac{\partial\bar n}{\partial n}\right)_\varepsilon \Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$.
- **Discrepancy & repair**: Under signature $(-,+,+,+)$, $p_\mu n^\mu = -n w$ (`pair4_isoMomentum_self`), so contracting Eq. (46) with $n^\nu$ gives $-n w(\partial_\mu n^\mu) = n T\,n^\nu \partial_\nu S$, hence $n^\nu\partial_\nu S = -\frac{w}{T}\partial_\mu n^\mu$. Substituting into $\partial_\mu(S n^\mu) = n^\mu\partial_\mu S + S\partial_\mu n^\mu$ gives
  $$\partial_\mu s^\mu = +\left(S - n\frac{w}{nT}\right)\partial_\mu n^\mu = +\left(\frac{\partial\bar n}{\partial n}\right)_\varepsilon \partial_\mu n^\mu = -\frac{k}{4}\left(\frac{\partial\bar n}{\partial n}\right)_\varepsilon \Omega_{\mu\nu}{}^\star\Omega^{\mu\nu}$$
  (`div4_entropyCurrent_eq`, `div4_entropyCurrent_vorticity_eq` in `Appendices.lean`), opposite in sign to `main.tex:753, 756`.
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_entropy_production_sign` (`Appendices.lean`).

### 11. Factor of 4 and Sign in 4D Pfaffian Relation (`main.tex:778`, Appendix B)

- **Printed statement (`main.tex:778`)**: ${}^\star\Omega^{\mu\nu}\Omega_{\mu\nu} = \sqrt{\det\Omega_{\mu\nu}}$.
- **Discrepancy & repair**: For any real alternating $4\times 4$ matrix $M$, $M_{\mu\nu}{}^\star M^{\mu\nu} = 4\,\mathrm{Pf}(M)$ (`dualContract_eq_four_mul_pfaffian` in `Appendices.lean`), so $(M_{\mu\nu}{}^\star M^{\mu\nu})^2 = 16\det M$ and $|M_{\mu\nu}{}^\star M^{\mu\nu}| = 4\sqrt{\det M}$ (`dualContract_sq_eq_sixteen_mul_det`). The printed equation omits a factor of $4$ and takes the positive square root regardless of the sign of $\mathrm{Pf}(M)$. The subsequent homentropic degeneracy conclusions ($\det\Omega = 0$, $\mathrm{rank}\,\Omega \le 2$, $\Omega\cdot{}^\star\Omega = 0$, $\partial_\mu n^\mu = \partial_\mu h^\mu = 0$) remain unaffected (`alternating4_det_eq_zero_of_kernel`, `homentropic_euler_degeneracy`, `homentropic_helicity_anomaly`).
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_pfaffian_dualContract_factor` (`Appendices.lean`).

### 12. Spin-Current Antisymmetrization Prefactor (`main.tex:787`, Eq. (51), Appendix C)

- **Printed statement (`main.tex:787`, Eq. (51))**: $\sigma^\mu = \frac{1}{2}\Sigma^\mu$ together with $\sigma_{\mu\alpha\beta} = -\frac{1}{6} p_{[\mu}(\partial_\alpha p_{\beta]} + F_{\alpha\beta]})$, where $\sigma_{\alpha\beta} = -u^\nu \sigma_{\nu\alpha\beta}$, ${}^\star\sigma^{\mu\nu} = \frac{1}{2}\varepsilon^{\mu\nu\alpha\beta}\sigma_{\alpha\beta}$, and $\sigma^\nu = u_\mu {}^\star\sigma^{\mu\nu}$ (`main.tex:785`).
- **Discrepancy & repair**: Under unnormalized 6-term antisymmetrization `antisym3`, the printed prefactor $-\frac{1}{6}$ (`spinCurrentPaper`) contracts to $\sigma^\nu = \frac{1}{6}\Sigma^\nu$ (`spinDensity_spinCurrentPaper_eq` in `SpinOrbit.lean`), requiring prefactor $-\frac{1}{2}$ (`spinCurrent`, `spinDensity_spinCurrent_eq`) to obtain $\sigma^\nu = \frac{1}{2}\Sigma^\nu$. Under $\frac{1}{6}$-normalized antisymmetrization, literal $-\frac{1}{6}$ contracts to $\frac{1}{36}\Sigma^\nu$ (`spinDensity_spinCurrent_norm_paper_eq`), requiring prefactor $-3$ (`spinCurrent_eq_neg_three_mul_norm`).
- **Counterexample theorem**: `Papers.arxiv_2403_19909.erratum_spin_current_factor` (`SpinOrbit.lean`).
