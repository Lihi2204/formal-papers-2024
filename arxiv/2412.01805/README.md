# Formalization of `arXiv:2412.01805v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, and Christian Schilling, *"Solving one-body ensemble N-representability problems with spin"* (`arXiv:2412.01805v2`; published in *Quantum* 9, 1921 (2025), DOI `10.22331/q-2025-12-02-1921`), based on the compiled source `w-spin-v5quantum.tex`.

## Scope

- Formalizes the full mathematical development across Sections 2–5, Appendices A.1–A.2, and Figures 1–8 in [Papers/arxiv_2412_01805/](Papers/arxiv_2412_01805/) (`Papers/arxiv_2412_01805/*.lean`) under standard Lean axioms: spin-`1/2` fermionic Fock space and spin-symmetry sectors, orbital 1RDM spin-block diagonality and `U(d)` invariance, `M`-independence, von Neumann entropy monotonicity, the orbital configuration poset and ballot multiplicities, the stability `m_i = 1` theorem, the spectral-polytope equivalence `Σ_{N,S}(w) = spectralPolytopeVRep`, explicit V-rep/H-rep characterizations for `r = 1` (spin-adapted Pauli Minkowski sum), generic `r = 2, 3`, and singlet `S = 0, r = 2, 3, 4`, and functional applications (GOK variational principle, spin-adapted `w`-RDMFT Legendre–Fenchel duality and convex envelope, lattice EDFT Schur–Horn domain, and `p`-RDM contraction conditions).
- Three compiled source discrepancies/typos identified during formalization (the `sumOrder` poset definition at line 358, the `S = 0, r = 3` polytope-inclusion converse at lines 522/596, and the `v^{(5)}` subscript typo at line 609) are backed by counterexample theorems and sharp repaired theorems documented under [## Formalization Notes](#formalization-notes) below.
- Minor typographic cross-reference and index typos in `w-spin-v5quantum.tex` (`L400` citing Fig. 4 for $N=9, S=3/2$; `L440` omitting `N` in $\Sigma_{S,M}(\mathbf{w})$; `L521` printing $\lambda_3$ for $\lambda_i$; `L591` printing sum upper limit $N$ instead of $d$; `L732` lowercase `j` for `J`; `L738–739` $(w, 1-w)$ for $(w_1, w_2)$; `L832` self-reference to Appendix A.1; `L854` citing Eq. (51) instead of Eq. (49)) are adjusted to their intended mathematical statements as noted here.

## Formalization Notes

Each note below records a literal formula/quantifier discrepancy or typo in the compiled source `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), backed by a machine-checked counterexample theorem strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alongside the sharp repaired formalization used downstream.

### 1. Total-Index-Sum Order vs. Componentwise Partial Order on Orbital Configurations (`§3.1`, `w-spin-v5quantum.tex:358`)

- **Source statement (`w-spin-v5quantum.tex:358`, `arXiv:2412.01805v2`)**:
  > *"Beyond the ground state configuration, the partial ordering of the configurations $\mathbf{i}$ is defined equivalently to Ref. [29]: $\mathbf{i} \leq \mathbf{j}$ if and only if $i_{k_1} + \ldots + i_{k_N} \leq j_{k_1} + \ldots + \leq j_{k_N}$."*
- **Discrepancy**: The written relation compares only the total index sum $\sum_{a=1}^N i_a \le \sum_{a=1}^N j_a$ (`sumOrder`), omitting the componentwise condition $i_a \le j_a$ for every $a \in \{1,\dots,N\}$ used in Ref. [29] (`LCLS21`) and throughout the paper's Hasse diagrams. Comparing only total sums fails antisymmetry on distinct spin-valid configurations and fails to characterize monotone single-particle energy ordering $\sum_{a=1}^N h(i_a) \le \sum_{a=1}^N h(j_a)$.
- **Machine-checked counterexample**: `Papers.arxiv_2412_01805.erratum_sumOrder_not_antisymmetric_and_violates_energy` in [ConfigurationPoset.lean](Papers/arxiv_2412_01805/ConfigurationPoset.lean) exhibits explicit configurations in `OrbitalConfig 6 6` ($S = 0$) and `OrbitalConfig 7 7` ($S = 3/2$) (all five verified spin-valid via `IsSpinValid 0` / `IsSpinValid 3` in `fig4_singlet_hasse_witness` and `fig3_generic_hasse_witness` in [ConfigExamples.lean](Papers/arxiv_2412_01805/ConfigExamples.lean)):
  1. $(1,1,2,2,4,4)$ and $(1,1,2,2,3,5)$ are distinct and componentwise incomparable, yet have equal index sum $14$ (so `sumOrder` holds in both directions).
  2. $(1,1,2,2,4,4)$ has strictly smaller index sum $14 < 15$ than $(1,1,2,3,3,5)$, yet strictly larger energy under the monotone single-particle spectrum $(0,0,0,1,1,1)$.
  3. $(1,1,2,3,3,4,5)$ and $(1,1,2,2,3,4,6)$ are distinct, componentwise incomparable, and have equal index sum $19$ while inverting order under $(0,0,1,1,1,1,1)$.
- **Repaired formalization**: `OrbitalConfig` in [ConfigurationPoset.lean](Papers/arxiv_2412_01805/ConfigurationPoset.lean) defines $\mathbf{i} \le \mathbf{j}$ componentwise (`orbitalConfig_le_def`), proved equivalent both to ordering under every monotone single-particle energy spectrum (`orbitalConfig_le_iff_forall_monotone_energy_le`) and to reverse prefix-sum ordering on orbital occupation numbers (`orbitalConfig_le_iff_prefixSum_occ_ge`). All downstream Hasse diagrams, lineups, and spectral polytopes use this componentwise partial order.

### 2. Weight-Majorization Characterization of Spectral Polytope Inclusion (`§§4.2 & 4.4`, `w-spin-v5quantum.tex:522` and `596`)

- **Source statement (`w-spin-v5quantum.tex:522`, `arXiv:2412.01805v2`, and analogously `w-spin-v5quantum.tex:596`)**:
  > *"Moreover, we observe an inclusion relation with respect to $\mathbf{w}$ in analogy to Refs. [29, 30], namely $\Sigma(\mathbf{w}') \subseteq \Sigma(\mathbf{w})$ if and only if $\mathbf{w}' \prec \mathbf{w}$."*
- **Discrepancy**: While $\mathbf{w}' \prec \mathbf{w} \implies \Sigma_{N,S}(\mathbf{w}') \subseteq \Sigma_{N,S}(\mathbf{w})$ holds universally (formalized in `spectralPolytopeVRep_subset_of_majorizedBy`), and the converse holds for $r = 2$ (`spectralPolytopeVRep_subset_iff_majorizedBy_two`), the converse $\Sigma_{N,S}(\mathbf{w}') \subseteq \Sigma_{N,S}(\mathbf{w}) \implies \mathbf{w}' \prec \mathbf{w}$ does not hold for general $r \ge 3$ in the singlet ($S = 0$) case: at $S = 0, r = 3$, the hyperplane representation depends on $\mathbf{w}$ only through $w_1$ and $2 w_1 + w_2$, whereas $\mathbf{w}' \prec \mathbf{w}$ requires $w'_1 \le w_1$ and $w'_1 + w'_2 \le w_1 + w_2$.
- **Machine-checked counterexample**: `Papers.arxiv_2412_01805.sig_r3_polytope_subset_not_majorizedBy` in [SingletPolytopeConstraints.lean](Papers/arxiv_2412_01805/SingletPolytopeConstraints.lean) proves for $N = d = 4$, $S = 0$, $r = 3$ with $\mathbf{w}' = (2/5, 2/5, 1/5)$ and $\mathbf{w} = (9/20, 31/100, 6/25)$ (both nonnegative, antitone, and summing to $1$) that
  $$\Sigma_{4,0}(\mathbf{w}') \subseteq \Sigma_{4,0}(\mathbf{w}) \quad \text{even though} \quad \mathbf{w}' \not\prec \mathbf{w}$$
  (since $w'_1 + w'_2 = 4/5 > 19/25 = w_1 + w_2$, whereas $w'_1 \le w_1$ and $2 w'_1 + w'_2 = 6/5 \le 121/100 = 2 w_1 + w_2$).
- **Repaired formalization**:
  - `Papers.arxiv_2412_01805.spectralPolytopeVRep_subset_of_majorizedBy` and `Papers.arxiv_2412_01805.spectralPolytopeVRep_subset_iff_majorizedBy_two` in [LineupPolytope.lean](Papers/arxiv_2412_01805/LineupPolytope.lean) prove the universal `←` direction and the sharp `r = 2` biconditional.
  - `Papers.arxiv_2412_01805.singlet_r3_polytope_subset_iff` in [SingletPolytopeConstraints.lean](Papers/arxiv_2412_01805/SingletPolytopeConstraints.lean) proves the exact necessary and sufficient condition for singlet $r = 3$ inclusion:
    $$\Sigma_{N,0}(\mathbf{w}') \subseteq \Sigma_{N,0}(\mathbf{w}) \iff w'_1 \le w_1 \;\wedge\; 2 w'_1 + w'_2 \le 2 w_1 + w_2.$$

### 3. Typo in Generating Vertex $\mathbf{v}^{(5)}$ for $S = 0, r = 4$ (`§4.4`, `Eq. (51)`, `w-spin-v5quantum.tex:609`)

- **Source statement (`w-spin-v5quantum.tex:609`, `Eq. (51)`, `arXiv:2412.01805v2`)**:
  > *$\mathbf{v}^{(5)} = (2, \dots, 2, 2 - w_3, 2w_1 + w_2 + 2w_3, 2 - 2w_1 - w - 2 - w_3, 0, \dots)$* (`2-2w_1-w-2-w_3`).
- **Discrepancy**: A missing LaTeX subscript turns `-w_2` into `-w-2`, printing `2 - 2w_1 - w - 2 - w_3` instead of `2 - 2w_1 - w_2 - w_3` in the third nonzero slot of $\mathbf{v}^{(5)}$. Taken literally (even interpreting `-w-2` as `-w_2-2`), that entry becomes negative and the coordinates fail to sum to $N$.
- **Machine-checked counterexample**: `Papers.arxiv_2412_01805.erratum_singletV4_5_typo_witness` in [SingletR4HRep.lean](Papers/arxiv_2412_01805/SingletR4HRep.lean) proves for $N = d = 6$ and $\mathbf{w} = (1/2, 1/4, 1/8, 1/8)$ that the literal printed expression has negative coordinate $v_{\mathrm{typo},4} < 0$ and $\sum_{i=1}^6 v_{\mathrm{typo},i} \ne 6$, whereas the corrected vertex `singletV45` has nonnegative coordinates summing to $6$ and lies in `generatingVertices 6 0 6 4 w` and `spectralPolytopeVRep 6 0 6 4 w`.
- **Repaired formalization**: `Papers.arxiv_2412_01805.singletV45` in [SingletR4Constraints.lean](Papers/arxiv_2412_01805/SingletR4Constraints.lean) implements the intended coordinate `2 - 2 * w 0 - w 1 - w 2`, which realizes the singlet $r = 4$ lineup $(c_0, c_1, c_{2c}, c_{2b})$, satisfies `generatingVertices_singlet_four`, and matches the H-representation equivalence `singlet_r4_vrep_iff_hrep` in [SingletR4HRep.lean](Papers/arxiv_2412_01805/SingletR4HRep.lean).

## Module Map

Directory: [Papers/arxiv_2412_01805/](Papers/arxiv_2412_01805/) (`21` modules; no umbrella file).

### Configuration Poset, Multiplicities, and Lineup Polytopes (§§3–4, Apps. A.1–A.2)

| Module | Paper Scope | Key Declarations |
| :--- | :--- | :--- |
| [ConfigurationPoset.lean](Papers/arxiv_2412_01805/ConfigurationPoset.lean) | §3.1 (`L358`) | `OrbitalConfig`, `orbitalConfig_le_iff_forall_monotone_energy_le`, `orbitalConfig_le_iff_prefixSum_occ_ge`, `erratum_sumOrder_not_antisymmetric_and_violates_energy` |
| [SpinMultiplicities.lean](Papers/arxiv_2412_01805/SpinMultiplicities.lean) | §§3.1–3.2, Eqs. (26)–(28) | `OrbitalConfig.unpairedCount`, `OrbitalConfig.IsSpinValid`, `spinMultiplicity`, `highestWeightConfig`, `exists_spinValid_lt_of_unpairedCount_gt`, `spinMultiplicity_cfg9_112234567` |
| [LineupPolytope.lean](Papers/arxiv_2412_01805/LineupPolytope.lean) | §§3.1–3.3, 4.2, Eqs. (26)–(28), (31)–(32) | `SatisfiesStability`, `IsValidLineup.unpairedCount_eq_and_spinMultiplicity_eq_one`, `lineupVertex`, `spectralPolytopeVRep`, `sup_spectralPolytopeVRep_eq_top_sum`, `spectralPolytopeVRep_subset_of_majorizedBy`, `spectralPolytopeVRep_subset_iff_majorizedBy_two` |
| [ConfigExamples.lean](Papers/arxiv_2412_01805/ConfigExamples.lean) | §§3.1–3.2, Figs. 3–5 | `card_orbitalConfig_3_3`, `spinMultiplicity_cfg123`, `generatingVertices_3_1_3_5`, `cfg123_mem_convexHull_bd_pure`, `fig3_generic_hasse_witness`, `fig4_singlet_hasse_witness` |
| [SpinPauliPolytope.lean](Papers/arxiv_2412_01805/SpinPauliPolytope.lean) | §4.1, Eqs. (35)–(39), Fig. 6 | `SatisfiesSpinPauliConstraints`, `permOrbitHull_spinPauliVertex_eq_minkowski`, `mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli`, `fig6_minkowski_witness` |
| [GenericExcitations.lean](Papers/arxiv_2412_01805/GenericExcitations.lean) | §§4.2–4.3, App. A.1 | `moveOne`, `hwExc`, `excA`, `excB`, `excA2`, `excA3`, `excB3`, `excB4`, `exists_min_exc1_le`, `exists_min_exc2_le`, `ray_decomp_le` |
| [GenericPolytopeConstraints.lean](Papers/arxiv_2412_01805/GenericPolytopeConstraints.lean) | §4.2, Eqs. (40)–(41), App. A.1, Fig. 7 | `genericV2_1`, `genericV2_2`, `generatingVertices_generic_two`, `SatisfiesGenericR2Constraints`, `generic_r2_vrep_iff_hrep`, `fig7_generic_r2_witnesses` |
| [GenericR3Constraints.lean](Papers/arxiv_2412_01805/GenericR3Constraints.lean) | §4.3, Eq. (42), App. A.1 | `genericV3_1`, `genericV3_2`, `genericV33`–`genericV36`, `generatingVertices_generic_three`, `SatisfiesGenericR3Constraints` |
| [GenericR3HRep.lean](Papers/arxiv_2412_01805/GenericR3HRep.lean) | §4.3, Eq. (43), App. A.1 | `generic_r3_vrep_iff_hrep`, `spectralPolytopeVRep_three_zero_last_eq_two`, `generic_r3_strict_refinement_witness` |
| [SingletConfigPoset.lean](Papers/arxiv_2412_01805/SingletConfigPoset.lean) | §4.4, Fig. 4, App. A.2 | `patchOcc`, `singletState`, `cfgC0`–`cfgC3e`, `singlet_strict_order`, `singlet_r3_strict_order`, `singlet_r4_strict_order` |
| [SingletR2Constraints.lean](Papers/arxiv_2412_01805/SingletR2Constraints.lean) | §4.4, Eqs. (46)–(48) | `singletV2`, `generatingVertices_singlet_two`, `SatisfiesSingletR2Constraints`, `singlet_r2_vrep_iff_hrep` |
| [SingletPolytopeConstraints.lean](Papers/arxiv_2412_01805/SingletPolytopeConstraints.lean) | §4.4, Eqs. (49)–(50), Fig. 8, App. A.2 | `singletV3_1`, `singletV3_2`, `singletV33`, `generatingVertices_singlet_three`, `singlet_r3_vrep_iff_hrep`, `fig8_singlet_polytope_witnesses`, `singlet_r3_polytope_subset_iff`, `sig_r3_polytope_subset_not_majorizedBy` |
| [SingletR4Constraints.lean](Papers/arxiv_2412_01805/SingletR4Constraints.lean) | §4.4, Eq. (51), App. A.2 | `singletV4_1`, `singletV4_2`, `singletV43`–`singletV48`, `generatingVertices_singlet_four` |
| [SingletR4HRep.lean](Papers/arxiv_2412_01805/SingletR4HRep.lean) | §4.4, Eq. (52), App. A.2 | `SatisfiesSingletR4Constraints`, `singlet_r4_vrep_iff_hrep`, `spectralPolytopeVRep_singlet_four_zero_last_eq_three`, `erratum_singletV4_5_typo_witness` |

### Fermionic Representation Theory, 1RDMs, and Functional Applications (§§2, 5)

| Module | Paper Scope | Key Declarations |
| :--- | :--- | :--- |
| [FermionAlgebra.lean](Papers/arxiv_2412_01805/FermionAlgebra.lean) | §2.1, Eqs. (1)–(4), (11) | `FermionFockSpace`, `FermionHilbertSpace`, `fockCreation`, `fockAnnihilation`, `isSl2StarRep_fermionSpin`, `symmSector`, `uGenOp` |
| [FermionUnitaryAction.lean](Papers/arxiv_2412_01805/FermionUnitaryAction.lean) | §2.2 | `uOrbSpin`, `uOrbLift`, `uOrbLift_comm_spinSz`, `uOrbLift_uGenOp_conj` |
| [SpinConfigDecomp.lean](Papers/arxiv_2412_01805/SpinConfigDecomp.lean) | §§2.1, 3.1 | `slaterConfig`, `configSubspace`, `configSubspaceEquivTensor`, `spinConfigBasis`, `finrank_symmSector_eq_card_spinConfigState`, `highestWeightState_unique` |
| [OrbitalReducedDensity.lean](Papers/arxiv_2412_01805/OrbitalReducedDensity.lean) | §§2.1–2.2, 3.1, Eqs. (5)–(19), Fig. 1 | `fullOneRDM`, `orbitalRDM`, `fullOneRDM_comm_spinSz_eq_zero`, `sectorOrbitalRDMLin`, `pureSpinStates`, `ensembleSpinStates`, `fixedSpecOrbitalRDMs`, `relaxedOrbitalRDMs`, `convexHull_pureSpinStates_eq`, `unitary_conj_mem_relaxedOrbitalRDMs_iff`, `relaxedOrbitalRDMs_indep_twoM` |
| [SpectralPolytopeEquiv.lean](Papers/arxiv_2412_01805/SpectralPolytopeEquiv.lean) | §§2.2, 3.1–3.2, Eqs. (17), (21), Fig. 2 | `zeroPadWeights`, `spectralSet`, `orderedSpectralSet`, `vonNeumannEntropy_le_of_mem_ensembleSpinStates`, `mem_spectralSet_iff_mem_spectralPolytopeVRep` |
| [FunctionalApplications.lean](Papers/arxiv_2412_01805/FunctionalApplications.lean) | §§5, 5.1–5.2, Eqs. (53)–(60) | `gokEnergy`, `gok_variational_principle`, `gokSectorEnergy`, `pureFunctionalCS`, `ensembleFunctionalCS`, `universalFunctionalLF`, `isConvexEnvelopeOf_ensembleFunctionalCS`, `universalFunctionalLF_eq_ensembleFunctionalCS`, `siteOccs`, `admissibleSiteOccs`, `latticeFunctionalCS`, `admissibleSiteOccs_eq_spectralPolytopeVRep`, `siteOccs_chain_majorizedBy` |
| [HigherOrderRDMContraction.lean](Papers/arxiv_2412_01805/HigherOrderRDMContraction.lean) | §5.3, Eqs. (61)–(63) | `fockCreateSubset`, `fockAnnihilSubset`, `pPartialTraceOp`, `trace_pPartialTraceOp_eq`, `pPartialTraceOp_matrix_posSemidef`, `pBodyOrbitalRDM`, `relaxedPRDMSet`, `pBodyOrbitalRDM_mem_relaxedOrbitalRDMs`, `pBodyOrbitalRDM_eigenvalues_mem_spectralPolytopeVRep` |

### Reusable Upstream Modules Imported

- `PaperLib.Analysis.Convex.MajorizationPolytope`, `PaperLib.Analysis.Convex.ArrangementOrder`, `PaperLib.Analysis.Convex.NonconvexEnvelope`
- `PaperLib.InformationTheory.QuantumEntropy.Gibbs`, `PaperLib.InformationTheory.Quantum.EnsembleVariational`
- `PaperLib.RepresentationTheory.SU2.Sl2StarRep`, `PaperLib.RepresentationTheory.SU2.SatoTate`, `PaperLib.RepresentationTheory.SU2.TensorBranching`
- `TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn`, `TauCeti.Analysis.Matrix.Spectrum`, `TauCeti.Analysis.Matrix.Eigenvalues.Basic`, `TauCeti.Analysis.Convex.Caratheodory`, `TauCeti.LinearAlgebra.ExteriorPower.Basic`

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2412_01805'
lake exe axioms --module 'Papers.arxiv_2412_01805'
```

## Source & Attribution

- **Title**: *Solving one-body ensemble N-representability problems with spin*
- **Authors / Creators**: Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling
- **Copyright**: Copyright (c) 2025 the author(s)
- **Source Identifiers**: [https://arxiv.org/abs/2412.01805](https://arxiv.org/abs/2412.01805) (`arXiv:2412.01805v2`), *Quantum* 9, 1921 (2025), DOI [https://doi.org/10.22331/q-2025-12-02-1921](https://doi.org/10.22331/q-2025-12-02-1921)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties of any kind; see Section 5 of the CC BY 4.0 legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated mathematical adaptation derived from the original preprint and published paper, translating the mathematical definitions, constructions, theorems, and proofs into Lean 4 (with formalization-level notes documented under [## Formalization Notes](#formalization-notes)).
- **Non-Endorsement Notice**: No endorsement of this adaptation or its formalization by the original authors or publisher is implied.
