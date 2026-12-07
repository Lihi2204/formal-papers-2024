# Some Contributions to Lagrangian Modelling of Power Converters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, Euler-Lagrange variational derivations, and
switched state-space representations in `arXiv:2406.09826v1`.

## Formalization Notes

The notes below record two minor typographical discrepancies in the displayed equations of Section
4.3.1 of `arXiv:2406.09826v1` (`shakie2024EL.tex`), together with
compiling Lean 4 counterexamples on smooth ($C^\infty$) solutions of the Section 4.3.1
Euler-Lagrange equations instantiated with the paper's Section 5.1 physical parameters, and the
amended statements derived from the paper's Lagrangian and Rayleigh dissipation function.

### 1. Section 4.3.1, Unnumbered $\ddot{q}_{Lc}$ Equation (`shakie2024EL.tex`, line 421)

- **Source location (`arXiv:2406.09826v1`)**: Section 4.3.1 (*H-F model of diode rectifier*),
  unnumbered display equation for $q = q_{Lc}$ (`shakie2024EL.tex`, line 421):
  $$\ddot{q}_{Lc} = \frac{R_L}{L_c}\dot{q}_s - \frac{(-R_L - R_c)}{L_c}\dot{q}_{Lc}
    - \frac{q_{Lc}}{C L_s}.$$
- **Description of discrepancy**: Substituting the Lagrangian $\mathcal{L}(q, \dot{q}, u)$
  (Eq. 38, line 404) and Rayleigh dissipation function $\mathcal{D}(\dot{q}, u)$ (Eq. 39,
  line 409) into the Euler-Lagrange equation for coordinate $q_{Lc}$ gives
  $$L_c \ddot{q}_{Lc} + \frac{q_{Lc}}{C}
    = -R_c \dot{q}_{Lc} + R_L(\dot{q}_s - \dot{q}_{Lc}),$$
  so dividing by $L_c$ yields
  $$\ddot{q}_{Lc} = \frac{R_L}{L_c}\dot{q}_s + \frac{-R_L - R_c}{L_c}\dot{q}_{Lc}
    - \frac{q_{Lc}}{C L_c}.$$
  The intermediate display on line 421 has a double minus sign before $\frac{-R_L - R_c}{L_c}$ and
  writes $L_s$ in place of $L_c$ in the denominator of $\frac{q_{Lc}}{C L_c}$. Both typographical
  slips are already corrected in the third row of the state matrix $\mathbf{A}(u)$ on line 433,
  which writes $\frac{-R_L - R_c}{L_c}$ for the $(3,3)$ entry and $\frac{-1}{L_c}$ for the $(3,4)$
  entry (multiplying the fourth state variable $v_c = \frac{q_{Lc}}{C}$).
- **Lean 4 counterexample**: `Papers.arxiv_2406_09826.hfDiode_errata_qLc_printed_discrepancy`
  in `Papers/arxiv-2406.09826/HighFidelityDiode.lean` (exhibiting a smooth $C^\infty$ trajectory
  $q$ satisfying the Section 4.3.1 Euler-Lagrange equations Eqs. 36–39 on the Section 5.1 physical
  parameters $L_s = 10^{-5}\,\mathrm{H}$, $L_c = 10^{-8}\,\mathrm{H}$,
  $C_d = 10^{-8}\,\mathrm{F}$, $C = 10^{-3}\,\mathrm{F}$, $R_s = 0.01\,\Omega$,
  $R_c = 1\,\Omega$, $R_d = 0.05\,\Omega$, $R_L = 10\,\Omega$, $V_i = 12\,\mathrm{V}$,
  $V_D = 0.7\,\mathrm{V}$ that violates the printed display on line 421).
- **Formalized statement**: `Papers.arxiv_2406_09826.hfDiode_el_iff` in
  `Papers/arxiv-2406.09826/HighFidelityDiode.lean`.

### 2. Section 4.3.1, State Matrix $\mathbf{A}(u)$ Entry $(1,3)$ (`shakie2024EL.tex`, line 432)

- **Source location (`arXiv:2406.09826v1`)**: Section 4.3.1 (*H-F model of diode rectifier*),
  first row, third column of the $4 \times 4$ state matrix $\mathbf{A}(u)$ (`shakie2024EL.tex`,
  line 432), which is printed as $\frac{R_c}{L_s}$.
- **Description of discrepancy**: The first state variable is $x_1 = \dot{q}_s$ and the third
  state variable is $x_3 = \dot{q}_{Lc}$. From the Euler-Lagrange equation for $q = q_s$ derived on
  line 417 from Eqs. (36)–(39),
  $$\ddot{q}_s = \frac{-R_s - R_L}{L_s}\dot{q}_s - \frac{q_{cd}}{L_s C_d}
    + \frac{R_L}{L_s}\dot{q}_{Lc} + \frac{V_i}{L_s},$$
  the coefficient of $x_3 = \dot{q}_{Lc}$ in $\dot{x}_1 = \ddot{q}_s$ is $\frac{R_L}{L_s}$ rather
  than $\frac{R_c}{L_s}$.
- **Lean 4 counterexample**: `Papers.arxiv_2406_09826.hfDiode_errata_matrixA_entry02_discrepancy`
  in `Papers/arxiv-2406.09826/HighFidelityDiode.lean` (exhibiting a smooth $C^\infty$ trajectory
  $q$ satisfying the Section 4.3.1 Euler-Lagrange equations Eqs. 36–39 on the Section 5.1 physical
  parameters that violates the printed state-space system using `hfDiodeMatrixAPrinted`).
- **Formalized statement**: `Papers.arxiv_2406_09826.hfDiode_stateSpace_iff` in
  `Papers/arxiv-2406.09826/HighFidelityDiode.lean`.

## Source & Attribution

- **Title**: *Some contributions to Lagrangian modelling of Power Converters*
- **Author(s)**: Shakir Showkat Sofi, Mosaib Ul Munieeb, Fazil Bashir, Munieeb Ul Hassan, Shahkar Ahmad Nahvi
- **Copyright**: Copyright © 2024 Shakir Showkat Sofi, Mosaib Ul Munieeb, Fazil Bashir, Munieeb Ul Hassan, Shahkar Ahmad Nahvi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09826 (`arXiv:2406.09826v1`); DOI: https://doi.org/10.1016/j.fraope.2024.100125; Franklin Open, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, Euler-Lagrange differential equations, constraint reductions, and
switched state-space derivations in Sections 2, 3, 4, and the Appendix of `arXiv:2406.09826v1` are
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with all state-space ODEs expressed directly in terms of componentwise time derivatives
(`vecDeriv`) and with smooth ($C^\infty$) trajectory witnesses verifying joint intended-domain
non-vacuity on the circuit models and the physical parameter sets of Section 5 (the numerical
time-domain simulation plots in Section 5 are empirical illustrations of the Section 4 state-space
ODEs). Two minor typographical discrepancies in the printed display equations of Section 4.3.1 are
documented with compiling smooth Euler-Lagrange solution counterexamples and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2.1: General EL equations (Eqs. 1–3) | `Papers/arxiv-2406.09826/EulerLagrange.lean` | `vecDeriv`, `EulerLagrangeEquation`, `ConstrainedEulerLagrange`, `constrainedEulerLagrange_zero_iff`, `coordPartial_comp_mulVec`, `quadTraj` |
| Sections 2.2–2.4: Simple diode circuit (Eqs. 4–23, Fig. 2) | `Papers/arxiv-2406.09826/SimpleDiode.lean` | `diode_conventional_el_iff`, `diode_conventional_stateSpace_iff`, `diode_conventional_modeOne_iff_modeOne_el`, `diode_conventional_modeZero_disagrees_modeZero_el`, `diode_switched_el_iff`, `diode_descriptor_stateSpace_iff`, `diode_descriptor_modeZero_unconstrained_dqL`, `diode_descriptor_nonvacuous` |
| Section 3: Incorporation of constraints in EL formulation (Eqs. 24–29, Figs. 3–4) | `Papers/arxiv-2406.09826/Constraints.lean` | `kcl_constraint_of_reduced_coords`, `multiplier_projection_zero_of_orthog`, `constrainedEulerLagrange_reduce_coords`, `diode_dissipative_branch_kcl`, `twoSourceRLC_kcl_nodes`, `twoSourceRLC_el_iff`, `twoSourceRLC_potential_forcing_equiv`, `lcCircuit_el_iff`, `lcCircuit_stateSpace_iff`, `lcCircuit_stateSpace_of_charge_diff` |
| Sections 4.1, 4.2, 4.3.1 & 5.1: Switched systems & H-F diode rectifier (Eqs. 30–39, Figs. 5–7) | `Papers/arxiv-2406.09826/HighFidelityDiode.lean` | `switched_nonlinear_stateSpace_iff`, `switched_lti_stateSpace_iff`, `switched_stateDep_lti_not_additive`, `hfDiode_el_iff`, `hfDiode_stateSpace_iff`, `hfDiode_sec51_nonvacuous`, `hfDiode_errata_qLc_printed_discrepancy`, `hfDiode_errata_matrixA_entry02_discrepancy` |
| Sections 4.3.2, 5.2 & Appendix: H-F DC-DC boost converter (Eqs. 40–43, Figs. 8–9, Appendix) | `Papers/arxiv-2406.09826/HighFidelityBoost.lean` | `hfBoost_el_iff`, `hfBoost_stateSpace_iff`, `hfBoost_complementary_stateSpace_iff`, `hfBoost_sec52_hypotheses_nonvacuous` |
| Umbrella module | `Papers/arxiv-2406.09826.lean` | Re-exports all modules in `namespace Papers.arxiv_2406_09826` |
