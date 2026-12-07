# Invariant Measures as Obstructions to Attractors in Dynamical Systems and Their Role in Nonholonomic Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. C. García-Naranjo, R. Ortega, and A. J. Ureña, *"Invariant measures as obstructions to attractors in dynamical systems and their role in nonholonomic mechanics"* (`arXiv:2404.14156`).

## Source & Attribution

- **Title**: *Invariant measures as obstructions to attractors in dynamical systems and their role in nonholonomic mechanics*
- **Author(s)**: L. C. García-Naranjo, R. Ortega, A. J. Ureña
- **Copyright**: Copyright © 2024 L. C. García-Naranjo, R. Ortega, A. J. Ureña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14156 (`arXiv:2404.14156v1`); DOI: https://doi.org/10.1134/s156035472456003x; Regular and Chaotic Dynamics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Mathematical Summary & Scope

The main theorems, propositions, lemmas, and algebraic/dynamical remarks in the compiled text of `arXiv:2404.14156` are formalized in `namespace Papers.arxiv_2404_14156` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Remark 3.2 covered via 3D reversibility involutions, reflection periodic-orbit criteria, and Euler-limit nonlinear Lyapunov stability (omitting Poincaré's planar reversibility center theorem for $a_1 = 0, a_2 \neq 0$ and the numerical phase-portrait remarks in Observation 3):

1. **Measures of class $\mathcal{A}$ and attractor obstructions (Section 2)**:
   - Definition of measures of class $\mathcal{A}$ (`InClassA`) given by densities $M \in L^1_{\mathrm{loc}}(\nu)$ with $M > 0$ $\nu$-almost everywhere, complete flows (`CompleteFlow`, `IsVectorFieldFlow`), flow-invariant measures (`IsFlowInvariantMeasure`), and attractors (`IsAttractor`).
   - **Proposition 2.1**: `not_inClassA_invariant_of_isAttractor` and `not_inClassA_invariant_of_isAttractor_metric`, proving that a complete flow admitting an attractor cannot preserve any measure of class $\mathcal{A}$.
   - **Remark 2.2**: `not_inClassA_invariant_of_partial_attractor`, extending the obstruction to compact sets of measure zero attracting a nonempty open set, together with the 2D linear saddle (`linear2D_inClassA_invariant`, `linear2D_no_strictly_pos_liouville`) and the 1D system $\dot{x} = \sin^2 x$ on $\mathbb{R}$ (`sinSq1D_no_inClassA_invariant`).
   - **Liouville continuity equation (Equation (2.3))**: `vecFieldDiv`, `hasDerivAt_det_fderiv_flow`, and `liouville_measurePreserving_iff_div_eq_zero`, proving equivalence between $\mathrm{div}(M X) = 0$ and flow invariance for non-negative $C^1$ densities $M$.

2. **Carrier-rotor nonholonomic Suslov system (Sections 3.1–3.4)**:
   - Parameter structure `CarrierRotorBody` ($0 < I_3 < I_2 < I_1$, $0 \le K_1$, $0 < K_3$, $a = (a_1, a_2, 1)$), inertia matrices $\mathbb{I}_0, \mathbb{I}_r, \tilde{\mathbb{I}}, \mathbb{K}_a, \mathbb{B}_a$, Euler–Poincaré–Suslov equations (`SolvesEPS`), conservation of axial rotor momentum when $a_3 = 0$ (`eps_a3_zero_conservation`), reduction to $\mathbb{K}_a \dot{\Omega} = (\mathbb{B}_a \Omega) \times \Omega$ (`eps_reduction_to_motionB`), and kinematical reconstruction on $\mathrm{SO}(3) \times S^1$ (`SolvesReconstruction`).
   - Reduced kinetic energy $E(\Omega) = \frac{1}{2}\langle \mathbb{K}_a \Omega, \Omega \rangle$, compactness of constant-energy ellipsoids $\mathcal{E}_\eta$ (`isCompact_energyEllipsoid`), complete $C^\infty$ global flow (`suslovFlow`, `contDiff_suslovFlow`), time-scaling symmetry (`suslovFlow_scale`), time-reversibility (`suslovFlow_neg_rev`), and classification of the six equilibria $\pm v_i$ on $\mathcal{E}_\eta$ (`suslovField_eq_zero_iff`, `energyEllipsoid_inter_equilibria`).

3. **Linear stability and reversibility (Section 3.4.1)**:
   - Linearized operator $G_{v_i}(\delta) = ((\mathbb{B}_a - \lambda_i I)\delta) \times v_i$ (`fderiv_suslovField_eq_of_eq`), invariant tangent plane $W_i = T_{v_i}\mathcal{E}_\eta$ (`tangent_plane_direct_sum`), and characteristic polynomial $p(z) = \det(\mathbb{K}_a)z^3 + \alpha z^2 + \beta z$ (`suslovCharPoly_eq`).
   - **Lemma 3.1**: `lemma_AJ`, relating the trace and determinant of $(\mathbb{K}_a^{-1} G_{v_i})|_{W_i}$ to $-\alpha/\det(\mathbb{K}_a)$ and $\beta/\det(\mathbb{K}_a)$, followed by explicit formulas and signs of $\alpha, \beta$ at $\pm v_1, \pm v_2, \pm v_3$.
   - **Remark 3.2**: time-reversibility involutions $\Sigma^{(1)}, \Sigma^{(2)}$ when $a_1 = 0$ or $a_2 = 0$ (`suslovFlow_reversibilityInv1`, `suslovFlow_reversibilityInv2`), Poincaré reflection periodic-orbit criteria (`reversibility_periodic_orbit_of_inv1`, `reversibility_periodic_orbit_of_inv2`), and nonlinear Lyapunov stability of $\pm v_3$ in the Euler limit $a_1 = a_2 = 0$ (`nonlinear_lyapunov_stable_v3_euler`).

4. **Invariant measures for the generalized Suslov system (Section 3.5)**:
   - Explicit divergence formula (`vecFieldDiv_suslovField`) and vanishing criterion $\mathrm{div}(X) \equiv 0 \iff a_1 = a_2 = 0$ (`vecFieldDiv_suslovField_eq_zero_iff`).
   - **Proposition 3.3**: `proposition_kozlov`, showing that a strictly positive $C^1$ invariant density exists if and only if $a_1 = a_2 = 0$.
   - **Remark 3.5**: `remark_euler_limit`, recovering Euler's equations for a free rigid body when $a_1 = a_2 = 0$.
   - **Theorem 3.6**: `theorem_main_example`, proving that an invariant measure of class $\mathcal{A}$ exists on $\mathbb{R}^3$ if and only if $a_2 = 0$, via the zero-volume sink segment $K \subset V_1$ (`exists_zero_volume_attractor_of_a₂_ne_zero`) when $a_2 \neq 0$ and the explicit $C^1$ density $M(\Omega) = (\Omega_1 - \xi_+ \Omega_3)^{n-1}|\Omega_1 - \xi_- \Omega_3|^{n\gamma - 1}$ (`suslovInvariantDensity`, `vecFieldDiv_smul_suslovInvariantDensity`) when $a_2 = 0$.
   - **Observations 1 & 2**: flow-invariance of the planes $\pi_\pm$ (`suslovInvariantPlanePlus_invariant`, `suslovInvariantPlaneMinus_invariant`), identification of their equilibria on $\mathcal{E}_\eta$ with $\pm v_2$ (`suslovInvariantPlanes_inter_ellipsoid_equilibria`), and conservation of the first integral $F(\Omega) = (\Omega_1 - \xi_+ \Omega_3)|\Omega_1 - \xi_- \Omega_3|^\gamma$ (`suslovFirstIntegral_suslovFlow`).

## File Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2404_14156.lean` | Umbrella export | Publicly re-exports all six paper submodules |
| `Papers/arxiv_2404_14156/AttractorObstruction.lean` | Section 2 | `InClassA`, `CompleteFlow`, `IsAttractor`, `not_inClassA_invariant_of_isAttractor`, `not_inClassA_invariant_of_partial_attractor`, `linear2D_inClassA_invariant`, `sinSq1D_no_inClassA_invariant` |
| `Papers/arxiv_2404_14156/LiouvilleDivergence.lean` | Section 2 (Equation (2.3)) | `vecFieldDiv`, `hasDerivAt_det_fderiv_flow`, `liouville_measurePreserving_iff_div_eq_zero` |
| `Papers/arxiv_2404_14156/SuslovSystem.lean` | Sections 3.1–3.4 | `CarrierRotorBody`, `SolvesEPS`, `eps_reduction_to_motionB`, `SolvesReconstruction`, `suslovField`, `suslovEnergy`, `suslovFlow`, `energyEllipsoid_inter_equilibria` |
| `Papers/arxiv_2404_14156/LinearStability.lean` | Section 3.4.1 | `linearizationOp`, `fderiv_suslovField_eq_of_eq`, `tangent_plane_direct_sum`, `suslovCharPoly_eq`, `lemma_AJ`, `suslovFlow_reversibilityInv1`, `suslovFlow_reversibilityInv2` |
| `Papers/arxiv_2404_14156/SinkSegmentAttraction.lean` | Section 3.5 (Theorem 3.6) | `exists_zero_volume_attractor_of_a₂_ne_zero` |
| `Papers/arxiv_2404_14156/InvariantMeasures.lean` | Section 3.5 | `vecFieldDiv_suslovField`, `proposition_kozlov`, `remark_euler_limit`, `suslovInvariantDensity`, `theorem_main_example`, `suslovInvariantPlanes_inter_ellipsoid_equilibria`, `suslovFirstIntegral_suslovFlow` |
