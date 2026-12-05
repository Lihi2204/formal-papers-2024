# On the Generalization Ability of Coarse-Grained Molecular Dynamics Models for Non-Equilibrium Processes

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Liyao Lyu and Huan Lei**, *On the generalization ability of coarse-grained molecular dynamics
> models for non-equilibrium processes*, `arXiv:2409.11519v1` (`physics.comp-ph`), 2024.  
> Source: `https://arxiv.org/abs/2409.11519` (`main.tex`)

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the generalization ability of coarse-grained molecular dynamics models for non-equilibrium processes*
- **Author(s)**: Liyao Lyu, Huan Lei
- **Copyright**: Copyright © 2024 Liyao Lyu, Huan Lei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11519 (`arXiv:2409.11519v1`); arXiv physics.comp-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every formalizable mathematical definition, construction, symmetry theorem, dissipation law,
projection identity, and embedding proposition in the compiled source
`main.tex` (Sections 2.1–2.4, Section 3 model specifications, and
Appendix B) is formalized faithfully in `Papers.arxiv_2409_11519` atop `Mathlib` under standard
Lean axioms. Three explicit scope and hypothesis notes apply:

1. **Empirical MD simulations and neural-network training experiments (Section 3 & Appendix A)**:
   Numerical molecular dynamics simulations, neural-network parameter trainings, and empirical
   plots (radial distribution functions, velocity auto-correlation functions, reverse Poiseuille
   velocity profiles, and 2D Taylor vortex snapshots) are numerical experiments rather than
   mathematical theorems and are not formalized; we formalize the exact analytical model
   specifications underlying Section 3 (star-branched polymer atom count $N_m = 106$, WCA and
   FENE potentials, transverse fluctuation force projector, reverse Poiseuille body force, and
   incompressible 2D Taylor vortex field).
2. **Invertibility guard on the restrained dynamics projector (Section 2.4)**: The orthogonal
   projector $\mathbf{P}_\perp = \mathbf{I}_{N_m} - \mathbf{W}(\mathbf{W}^T\mathbf{W})^{-1}
   \mathbf{W}^T$ (`restraintProjector`) includes the explicit nonsingularity hypothesis
   `IsUnit (cgMassMatrix W).det` so that $(\mathbf{W}^T\mathbf{W})^{-1}$ is genuinely a matrix
   inverse rather than Lean's totalized fallback at determinant zero.
3. **Strict stochastic weight embedding (Appendix B)**: In the Appendix B Proposition
   (`exists_strictStochastic_cgMap`), the affine shift and scaling constants $\tilde{w}$ and
   $\bar{w}$ are chosen strictly below the minimum entry and strictly above the maximum shifted row
   sum so that the strict bounds $0 < \check{w}_{nj} < 1$ hold for every matrix entry, and both
   position and momentum linear recovery maps $\mathbb{T}_Q, \mathbb{T}_P$ are constructed
   explicitly.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2409_11519/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2.2 (Eqs. 7–8) | `LinearCG.lean` | `cgMassMatrix`, `HasNonzeroColSums`, `IsStrictStochasticWeight`, `cgPosMap`, `cgMomMap`, `cgMap`, `cgMap_translate`, `cgMap_rotate_so3`, `cgPosMap_com_conservation`, `exampleNonuniformWeight` |
| Section 2.3 (Eqs. 10–12) & Section 2.4 (Eqs. 13–19) | `SymmetryAndDissipation.lean` | `radialCutoff`, `radialCutoff_inter_at_rcs`, `radialCutoff_taper_at_rc`, `localEnvFeature`, `totalFreeEnergy`, `totalFreeEnergy_translate`, `totalFreeEnergy_rotate_so3`, `totalFreeEnergy_permute_molecules`, `offDiagFrictionBlock`, `frictionTensor`, `frictionTensor_translate`, `frictionTensor_rotate_so3`, `frictionTensor_permute_molecules`, `frictionTensor_row_sum_zero`, `newton_third_law_cg_force`, `lyapunov_coupling_posSemidef`, `lyapunov_kronecker_posSemidef` |
| Section 2.1 (Eqs. 1–4), Section 2.2 (Eqs. 7, 9), Section 2.3 ($C^1$ cutoff & non-invariance), Section 2.4 (Eqs. 16, 18), & Section 3 (Eqs. 21–24) | `MoriZwanzigDynamics.lean` | `symplecticMatrix`, `hamiltonian_energy_conservation`, `zwanzigProj`, `zwanzigOrthProj`, `zwanzigProj_idempotent`, `zwanzigProj_comp_orthProj`, `cgMassMatrix_posSemidef`, `cgMassMatrix_posDef`, `ticaCorrelationObjective`, `radialCutoff_taper_hasDerivAt_rcs`, `radialCutoff_taper_hasDerivAt_rc`, `totalFreeEnergy_not_cgCoord_perm_invariant`, `frictionGram_posSemidef`, `nonMarkovianCGMD_energy_dissipation`, `restraintProjector`, `restrainedDynamics_conserves_cgPos`, `restrainedDynamics_conserves_cgMom`, `dendrimerAtomCount_benchmark`, `wcaPotential_nonneg`, `fenePotential_nonneg`, `transverseProjector_idempotent`, `reversePoiseuilleForce_antisymm`, `taylorVortexForce_div_free` |
| Section 2.2 & Appendix B (Definition B.1 & Proposition B.2) | `CGTrainingEquivalence.lean` | `CGLe`, `CGEquiv`, `cgLe_refl`, `cgLe_trans`, `cgEquiv_equivalence`, `cgLe_observable_factor`, `augmentedWeight`, `augmentedWeight_strictStochastic`, `augmentedPosRecovery`, `augmentedPosRecovery_apply`, `augmentedMomRecovery`, `augmentedMomRecovery_apply`, `exists_strictStochastic_cgMap`, `exampleUnconstrainedWeight_embedding` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2409_11519`
- `lake exe axioms --module Papers.arxiv_2409_11519`
