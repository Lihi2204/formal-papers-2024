# Sharp-Interface Limits for Brittle Fracture via the Inverse-Deformation Formulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timothy J. Healey, Roberto Paroni, and Phoebus Rosakis,
*Sharp-interface limits for brittle fracture via the inverse-deformation formulation*
(`arXiv:2403.00838v1`).

## Formalization Notes

1. **Numerical evaluation of $V_3$ in the Lennard–Jones example (`arXiv:2403.00838v1`, Section 4, display following equation `(17)`)**:
   - **Source location**: Compiled text of `arXiv:2403.00838v1` (`paper_jmps_5.tex`, Section 4, line 1016), evaluating $V_m = m C_{W^*} + \frac{\mu(\lambda - 1)^2}{6 m^2}$ for the Lennard–Jones-type inverse stored energy $W^*(H) = H(1-H)^2$ with $C_{W^*} = \frac{4\sqrt{2}}{15}$, $\mu = 200$, and $\lambda = 1.5$ at $m = 3$ and $m = 4$.
   - **Note**: The compiled text states $V_3 = 2.0753$ and $V_4 = 2.0293$. Direct evaluation at $m = 3$ gives
     $$V_3 = 3 \cdot \frac{4\sqrt{2}}{15} + \frac{200 \cdot (1.5 - 1)^2}{6 \cdot 3^2} = \frac{4\sqrt{2}}{5} + \frac{25}{27} \approx 2.0572968 \approx 2.0573$$
     (a two-digit transposition of `2.0573` as `2.0753`), while $V_4 = \frac{16\sqrt{2}}{15} + \frac{25}{48} \approx 2.0293278 \approx 2.0293$ matches the printed value. Because $V_4 < V_3$, the deduced optimal crack count $n = 4$ is unaffected.
   - **Lean formalization**: Verified in `Papers.arxiv_2403_00838.lennardJones_example_crack_count_four` (`Papers/arxiv-2403.00838/PeriodicCracks.lean`), which proves `optimalCrackCount lennardJonesEnergy 200 (3 / 2) = 4`, `(2.057 : ℝ) < equalLengthEnergy lennardJonesEnergy 200 (3 / 2) 3 < 2.058`, and `(2.029 : ℝ) < equalLengthEnergy lennardJonesEnergy 200 (3 / 2) 4 < 2.030`.
2. **Boundary conditions in Proposition 1 (`arXiv:2403.00838v1`, Section 2, Proposition 1 display equation)**:
   - **Source location**: `arXiv:2403.00838v1` (`paper_jmps_5.tex`, Section 2, line 357).
   - **Note**: The display equation of Proposition 1 prints `h(0)=h(\lambda)=1` as a minor typographical slip for the boundary conditions `h(0)=0, h(\lambda)=1` stated in eq. (6) and used in the proof of Proposition 1. The formalization uses the intended boundary conditions `h(0) = 0` and `h(λ) = 1`.
   - **Lean formalization**: Formalized in `Papers.arxiv_2403_00838.proposition_1_foundation` (`Papers/arxiv-2403.00838/CompressiveMinimizer.lean`).
3. **Domain interval in Proposition 2 (`arXiv:2403.00838v1`, Section 3, Proposition 2)**:
   - **Source location**: `arXiv:2403.00838v1` (`paper_jmps_5.tex`, Section 3, line 466).
   - **Note**: The compactness clause of Proposition 2 prints `H_* \in \{0,1\} a.e. in (0,1)` as a minor typographical slip for `a.e. in (0,\lambda)` matching eq. (9). The formalization proves the intended statement on `(0, λ)`.
   - **Lean formalization**: Formalized in `Papers.arxiv_2403_00838.proposition_2_compactness` (`Papers/arxiv-2403.00838/SharpInterfaceLimit.lean`).

## Source & Attribution

- **Title**: *Sharp-interface limits for brittle fracture via the inverse-deformation formulation*
- **Author(s)**: Timothy J. Healey, Roberto Paroni, Phoebus Rosakis
- **Copyright**: Copyright © 2024 Timothy J. Healey, Roberto Paroni, Phoebus Rosakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00838 (`arXiv:2403.00838v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, lemmas, and worked examples in Sections 1–4 of
`arXiv:2403.00838v1` are formalized in Lean 4 and proved under standard Lean axioms.

## Section-to-Module Overview

| Paper Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (eq. (1), eq. (8)) | `Papers/arxiv-2403.00838/StoredEnergy.lean` | `IsStoredEnergy`, `inverseStoredEnergy`, `convexOn_inverseStoredEnergy_Ici_one`, `growth_condition_iff`, `surfaceEnergyConst`, `lennardJonesEnergy`, `surfaceEnergyConst_lennardJonesEnergy` |
| Sec. 2 (eq. (3), eq. (5), Prop. 1) | `Papers/arxiv-2403.00838/CompressiveMinimizer.lean` | `IsAdmissibleFreeBar`, `freeBarEnergy`, `IsAdmissibleFoundation`, `foundationEnergy`, `convexEnvelopeNonneg`, `proposition_1_free_bar`, `proposition_1_foundation` |
| Sec. 3 (eqs. (7)–(11)) | `Papers/arxiv-2403.00838/SharpInterfaceDefs.lean` | `GammaConverges`, `jumpSet`, `jumpCount`, `IsPiecewiseConstantOnInterval`, `IsPiecewiseAffineOnInterval`, `rescaledFreeBarEnergy`, `sharpFreeBarEnergy`, `rescaledFoundationEnergy`, `sharpFoundationEnergy` |
| Sec. 3 (Prop. 2, compactness & `liminf`) | `Papers/arxiv-2403.00838/SharpInterfaceLimit.lean` | `mmPrimitive`, `proposition_2_compactness`, `sharpFreeBarEnergy_le_liminf` |
| Sec. 3 (step partitions) | `Papers/arxiv-2403.00838/StepPartitions.lean` | `stepFun`, `exists_alternating_partition_of_pc_zero_one`, `intervalIntegral_stepFun` |
| Sec. 3 (Modica–Mortola transition layer) | `Papers/arxiv-2403.00838/TransitionProfile.lean` | `regIntegrand`, `transProfile`, `transHalfWidth`, `hasDerivAt_transProfile`, `transProfile_energy_le` |
| Sec. 3 (`C¹` glued recovery sequence) | `Papers/arxiv-2403.00838/RecoverySequence.lean` | `jumpLayer`, `gluedProfile`, `contDiff_gluedProfile`, `exists_smooth_recovery_seq` |
| Sec. 3 (Prop. 2 `limsup` & minimizers of `I[H]`) | `Papers/arxiv-2403.00838/FreeBarGammaRecovery.lean` | `proposition_2_gamma_convergence`, `oneField`, `free_bar_limit_minimizer_eq_one`, `rightCrackField`, `leftCrackField`, `free_bar_limit_minimizer_gt_one` |
| Sec. 3 (Prop. 3, `H¹` compactness) | `Papers/arxiv-2403.00838/FoundationGammaCompactness.lean` | `rescaledFreeBarEnergy_le_rescaledFoundationEnergy`, `h1_tendsto_of_l2_gradient_tendsto`, `tendsto_foundation_coupling`, `proposition_3_compactness` |
| Sec. 3 (Prop. 3, `H¹` $\Gamma$-limit) | `Papers/arxiv-2403.00838/FoundationGammaLimit.lean` | `proposition_3_gamma_convergence` |
| Sec. 4 (eqs. (12)–(18), Thm. 4) | `Papers/arxiv-2403.00838/PeriodicCracks.lean` | `foundation_limit_minimizer_eq_one`, `segmentTemplateOne`, `segmentTemplateTwo`, `alternatingConfigOne`, `alternatingConfigTwo`, `equalLengthEnergy`, `sharpFoundationEnergy_ge_equalLengthEnergy`, `optimalCrackCount`, `theorem_4_minimizing_configurations`, `optimalCrackCount_mono`, `lennardJones_example_crack_count_four` |
| Root umbrella | `Papers/arxiv-2403.00838.lean` | Re-exports all 11 modules above |
