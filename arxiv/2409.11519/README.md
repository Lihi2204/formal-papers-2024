# On the Generalization Ability of Coarse-Grained Molecular Dynamics Models for Non-Equilibrium Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Liyao Lyu and Huan Lei**, *On the generalization ability of coarse-grained molecular dynamics
> models for non-equilibrium processes*, `arXiv:2409.11519v1` (`physics.comp-ph`), 2024.  
> Source: `https://arxiv.org/abs/2409.11519` (`main.tex`)

## Formalization Notes

- **Right-action $\mathrm{SO}(3)$ equivariance of the friction tensor (`SymmetryAndDissipation.lean`,
  Section 2.4, Eq. (17))**: Under right multiplication $\mathbf{Q} \mapsto \mathbf{Q}\mathcal{U}$
  by $\mathcal{U} \in \mathrm{SO}(3)$, each generalized coordinate difference row vector
  $\hat{\mathbf{Q}}_{\mu\nu}^k$ transforms as $\hat{\mathbf{Q}}_{\mu\nu}^k \mapsto
  \hat{\mathbf{Q}}_{\mu\nu}^k \mathcal{U}$, so each outer product
  $(\hat{\mathbf{Q}}_{\mu\nu}^k)^T \hat{\mathbf{Q}}_{\mu\nu}^k$ transforms as
  $\mathcal{U}^T (\cdots) \mathcal{U}$ rather than $\mathcal{U} (\cdots) \mathcal{U}^T$.
  Accordingly, `offDiagFrictionBlock_rotate_so3` and `frictionTensor_rotate_so3` prove
  $\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}\mathcal{U}) =
  \mathcal{U}^T \boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q}) \mathcal{U}$, and
  `frictionTensor_rotate_so3_literal_conj_false` provides a concrete non-symmetric
  $\mathcal{U} \in \mathrm{SO}(3)$ showing that the literal
  $\mathcal{U}\boldsymbol{\Xi}_{\mu\nu}(\mathbf{Q})\mathcal{U}^T$ order in Eq. (17) fails under
  right multiplication.
- **Neighbor set $\mathcal{N}_\mu$ and friction-tensor diagonal sum (`SymmetryAndDissipation.lean`,
  Sections 2.3–2.4)**: Combining the radial cutoff condition $r_{\mu\nu} < r_c$ with the
  intra-molecular persistence rule from Section 2.3 of `main.tex`, `isNeighbor` defines
  $\nu \in \mathcal{N}_\mu$ by $\nu \neq \mu$ together with ($\mu$ and $\nu$ belong to the same
  molecule or $r_{\mu\nu} < r_c$). Both `localEnvFeature` and `genCoordFeature` restrict their
  sums to $\mathcal{N}_\mu$. For `frictionTensor`, the diagonal block is defined as
  $\boldsymbol{\Xi}_{\mu\mu} = -\sum_{\nu \neq \mu} \boldsymbol{\Xi}_{\mu\nu}$ (matching the
  explicit formula later in Section 2.4 rather than restricting to $\mathcal{N}_\mu$ while the
  off-diagonal encoders $h_k, h_0$ are unconstrained), preserving exact row-sum conservation
  (`frictionTensor_row_sum_zero`).
- **Invertibility guard on the restrained dynamics projector (`MoriZwanzigDynamics.lean`,
  Section 2.4, Eq. (20))**: The orthogonal projector $\mathbf{P}_\perp = \mathbf{I}_{N_m} -
  \mathbf{W}(\mathbf{W}^T\mathbf{W})^{-1}\mathbf{W}^T$ (`restraintProjector`) includes the
  explicit nonsingularity hypothesis `IsUnit (cgMassMatrix W).det` in
  `restraintProjector_mul_weights`, `restraintProjector_idempotent`,
  `restrainedDynamics_conserves_cgPos`, and `restrainedDynamics_conserves_cgMom` so that
  $(\mathbf{W}^T\mathbf{W})^{-1}$ is a genuine matrix inverse rather than Lean's totalized
  fallback at determinant zero.
- **Strict stochastic weight embedding (`CGTrainingEquivalence.lean`, Appendix B, Proposition B.2)**:
  In `main.tex`, the unshifted choice $\tilde{w} = \min_{n,i} w_{ni}$ and
  $\bar{w} = \max_n \sum_{i=1}^k (w_{ni} - \tilde{w})$ (written with a minor index typo $\max_i$
  and $w^1_{ni} - \tilde{w}^1$) yields only non-strict bounds $0 \le \check{w}_{nj} \le 1$ and
  vanishes ($\bar{w} = 0$) when $W$ is constant. Choosing `weightLowerShift` $= \min_{n,i} w_{ni}
  - 1$ strictly below every entry and `weightUpperScale` $= \max_n \sum_{i=1}^k (w_{ni} -
  \tilde{w}) + 1$ strictly above every shifted row sum ensures $\bar{w} > 0$ and establishes the
  strict bounds $0 < \check{w}_{nj} < 1$ (`augmentedWeight_strictStochastic`), together with
  explicit linear recovery maps $\mathbb{T}_Q, \mathbb{T}_P$ (`exists_strictStochastic_cgMap`).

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
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Empirical MD simulations and neural-network training experiments (Section 3 & Appendix A)**:
  Numerical molecular dynamics simulations, neural-network parameter trainings, and empirical
  plots (radial distribution functions, velocity auto-correlation functions, reverse Poiseuille
  velocity profiles, and 2D Taylor vortex snapshots) are numerical experiments rather than
  mathematical theorems and are not formalized; we formalize the exact analytical model
  specifications underlying Section 3 (star-branched polymer atom count $N_m = 106$, WCA and
  FENE potentials, transverse fluctuation force projector, reverse Poiseuille body force, and
  incompressible 2D Taylor vortex field).

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2409_11519/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2.2 (Eqs. 7–8) | `LinearCG.lean` | `cgMassMatrix`, `HasNonzeroColSums`, `IsStrictStochasticWeight`, `cgPosMap`, `cgMomMap`, `cgMap`, `cgMap_translate`, `cgMap_rotate_so3`, `cgPosMap_com_conservation`, `exampleNonuniformWeight` |
| Section 2.3 (Eqs. 10–13) & Section 2.4 (Eqs. 14–21) | `SymmetryAndDissipation.lean` | `radialCutoff`, `radialCutoff_inter_at_rcs`, `radialCutoff_taper_at_rc`, `isNeighbor`, `localEnvFeature`, `totalFreeEnergy`, `totalFreeEnergy_translate`, `totalFreeEnergy_rotate_so3`, `totalFreeEnergy_permute_molecules`, `offDiagFrictionBlock`, `frictionTensor`, `frictionTensor_translate`, `frictionTensor_rotate_so3`, `frictionTensor_rotate_so3_literal_conj_false`, `frictionTensor_permute_molecules`, `frictionTensor_row_sum_zero`, `newton_third_law_cg_force`, `lyapunov_coupling_posSemidef`, `lyapunov_kronecker_posSemidef` |
| Section 2.1 (Eqs. 1–5), Section 2.2 (Eqs. 7–9), Section 2.3 ($C^1$ cutoff & non-invariance), Section 2.4 (Eqs. 16, 18, 20), & Section 3 (Eqs. 23–25) | `MoriZwanzigDynamics.lean` | `symplecticMatrix`, `hamiltonian_energy_conservation`, `zwanzigProj`, `zwanzigOrthProj`, `zwanzigProj_idempotent`, `zwanzigProj_comp_orthProj`, `cgMassMatrix_posSemidef`, `cgMassMatrix_posDef`, `ticaCorrelationObjective`, `radialCutoff_taper_hasDerivAt_rcs`, `radialCutoff_taper_hasDerivAt_rc`, `totalFreeEnergy_not_cgCoord_perm_invariant`, `frictionGram_posSemidef`, `nonMarkovianCGMD_energy_dissipation`, `restraintProjector`, `restrainedDynamics_conserves_cgPos`, `restrainedDynamics_conserves_cgMom`, `dendrimerAtomCount_benchmark`, `wcaPotential_nonneg`, `fenePotential_nonneg`, `transverseProjector_idempotent`, `reversePoiseuilleForce_antisymm`, `taylorVortexForce_div_free` |
| Section 2.2 & Appendix B (Definition B.1 & Proposition B.2) | `CGTrainingEquivalence.lean` | `CGLe`, `CGEquiv`, `cgLe_refl`, `cgLe_trans`, `cgEquiv_equivalence`, `cgLe_observable_factor`, `augmentedWeight`, `augmentedWeight_strictStochastic`, `augmentedPosRecovery`, `augmentedPosRecovery_apply`, `augmentedMomRecovery`, `augmentedMomRecovery_apply`, `exists_strictStochastic_cgMap`, `exampleUnconstrainedWeight_embedding` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2409_11519`
- `lake exe axioms --module Papers.arxiv_2409_11519`
