# Reduction of unitary operators, quantum graphs and quantum channels (`arXiv:2407.19536v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of L. L. Salcedo, *Reduction of unitary operators, quantum graphs and quantum channels* (`arXiv:2407.19536v2`, `paper.v2.tex`).

All definitions, lemmas, propositions, theorems, corollaries, examples, and figure-based constructions are formalized `sorry`-free in `namespace Papers.arxiv_2407_19536` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external megatheorems.

## Source & Attribution

- **Title**: *Reduction of unitary operators, quantum graphs and quantum channels*
- **Author(s)**: L. L. Salcedo
- **Copyright**: Copyright © 2024 L. L. Salcedo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19536 (`arXiv:2407.19536v2`); DOI: https://doi.org/10.1088/1751-8121/ada2c8; J. Phys. A58 (2025) 035202
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2407_19536.lean`: root module re-exporting all 13 modules below.
- `Papers/arxiv_2407_19536/Defs.lean`: orthogonal decomposition lemma (Lemma 1 / `lm:3`), `ReductionSystem`, existence/uniqueness/unitarity (Theorem 1 / `th:1`), `unitaryReduction` (Def. 1 / `df:1`, `pc:1`), block operators `(2.44)`, `fixedSubspace`, and `maxInvariantSubspace`.
- `Papers/arxiv_2407_19536/UnitaryProperties.lean`: invariant-subspace stripping (Lemma 2 / `lm:1`, `(2.10)` / `eq:1.5`), extreme cases (`pc:2`, `pc:3`), spectral criterion (Lemma 3 / `lm:2`), 2D example (`ex:1`), sequential/inverse/chiral/tensor properties (Props. 1–4 / `pr:1`–`pr:3`, `pr:5`), and reciprocity (Theorem 2 / `th:2`, Cor. 1 / `cor:1`, lines 1151–1186).
- `Papers/arxiv_2407_19536/SeriesAndKraus.lean`: resolvent formulas `(2.43)` (`eq:1.10a`), `(2.45)` (`eq:1.10`), `(2.47)` (`eq:1.37`), orthogonal direct sum `(2.7)` (`eq:1.20`), Neumann series convergence (Theorem 3 / `th:3`, `(2.46)` / `eq:1.1c`), and ambient projector limit (Prop. 5 / `pr:4`, `(2.51)` / `eq:1.40`, `(2.48)` / `eq:1.38a`).
- `Papers/arxiv_2407_19536/KrausReduction.lean`: iterative sequences `(2.52)` (`eq:1.53`), Kraus operators `(2.55)` (`eq:1.55`), Kraus completeness and POVM (Prop. 6 / `pr:10`, `(2.56)` / `eq:1.56`), associated quantum channel `(2.60)` (`eq:2.59`), and adjoint/unitality theorem (Prop. 7 / `pr:11`).
- `Papers/arxiv_2407_19536/UnitaryNetworks.lean`: unitary networks (Def. 2 / `df:2`), sector dimension balances, nodewise equations, and two-node instantiation (`FIG2`).
- `Papers/arxiv_2407_19536/QuantumGraphs.lean`: metric-graph degree balance, star-graph scattering matrix `(ik B + A)⁻¹ (ik B - A)`, general graph scattering via Helmholtz continuity, and compact/disconnected components.
- `Papers/arxiv_2407_19536/QuantumGraphReduction.lean`: reduced metric graph (Def. 3 / `df:3`), scattering reduction theorem (Theorem 4 / `th:5`), sequential pairing order-independence, block Schur formula `(3.12)` (`eq:2.12`), and the 5-to-3 graph example (`FIG3`).
- `Papers/arxiv_2407_19536/NonUnitary.lean`: non-unitary operator reduction (Prop. 8 / `pr:6a`), uniqueness vs. series convergence counterexamples, Def. 4 (`df:7`), ambient projector limit (Prop. 9 / `pr:13`, `(4.8)` / `eq:1.43a`), and contraction criterion (Theorem 5 / `th:6`).
- `Papers/arxiv_2407_19536/QuantumChannelNorms.lean`: completely positive combinators, `QuantumChannel` (Def. 5 / `df:4`), phase-covariance no-go counterexample, positive/operator trace norms `posTraceNorm` / `opTraceNorm` (Def. 6 / `df:6`), and trace-preserving channel sums (Lemma 4 / `lm:4`).
- `Papers/arxiv_2407_19536/QuantumChannels.lean`: Stinespring partial-trace non-uniqueness, sector decoherence `decohereChannel`, full/block systems `(4.14)`/`(4.19)` (`eq:2.12a`/`eq:2.12c`), inconsistency counterexample `(4.20)` (`eq:2.15`), block superoperators `(4.21)` (`eq:2.58`), iterates `(4.22)` (`eq:2.22`), convergence/channel reduction (Prop. 10 / `pr:14`, Def. 7 / `df:5`, `(4.27)` / `eq:2.18`), series `(4.29)` (`eq:2.23b`), and resolvents `(4.30)` (`eq:2.23a`).
- `Papers/arxiv_2407_19536/ChannelCriteria.lean`: subspace contraction criterion (Theorem 6 / `th:7`), block-unitary mixture / random-unitary example (Ex. 2 / `ex:2`, `(4.33)` / `eq:3.30`), maximal positive invariant subspace `V̂`, divergence when positive weight enters `V̂`, compactness attainment, and invariant-free spectral criteria (Lemma 5 / `lm:5`, Cor. 2 / `cor:2`).
- `Papers/arxiv_2407_19536/QuantumCircuits.lean`: optical beam-splitter loop (`FIG4`), control-qubit circuit (`FIG5`), black-box `C(V)` phase-covariance no-go, unphysical self-controlled gate (`FIG6`) and `X ⊗ I` non-invertibility, orthonormal non-collapse & incoherent partial trace, and optical polarization-momentum setup (`FIG8`).
- `Papers/arxiv_2407_19536/ChannelApplications.lean`: unitary channel reduction (Prop. 11 / `pr:12`), explicit multiqubit circuit (`FIG7`) with concrete Hadamard/SWAP witness, Pauli-`Z` non-selective measurement protocol, and `(5.2)` (`eq:2.18a`).

## Source Correspondence

| Paper Item | Location (`paper.v2.tex`) | Main Lean Declarations |
|:--- |:--- |:--- |
| Lemma 1 (`lm:3`) | Sec. 2.1, L477–490 | `submodule_eq_sup_starProjection_inf` |
| Theorem 1 (`th:1`), Def. 1 (`df:1`), `pc:1` | Sec. 2.1, L492–628 (`FIG1`) | `reductionSystem_exists_unique`, `unitaryReduction`, `subspaceReduction`, `unitaryReduction_id` |
| Direct sum `(2.7)` (`eq:1.20`) & Blocks `(2.44)` | Sec. 2.1, L566–603 | `range_block10_map_subtype_sup_inf`, `block00`–`block11` |
| Lemma 2 (`lm:1`), `(2.10)` (`eq:1.5`), `pc:2`, `pc:3` | Sec. 2.1, L638–726 | `unitaryReduction_strip_maxInvariant`, `pow_extLoopOp_comp_U_eq_stripped`, `unitaryReduction_of_map_eq`, `unitaryReduction_of_map_eq_orthogonal` |
| Lemma 3 (`lm:2`), Example 1 (`ex:1`) | Sec. 2.1, L732–814 | `exists_invariant_submodule_iff_opNorm_pow_eq_one`, `ex1_case_i`–`ex1_case_iii`, `ex1_phi1_unbounded`, `ex1_discontinuous_at_resonant` |
| Propositions 1–4 (`pr:1`–`pr:3`, `pr:5`) | Sec. 2.2, L821–1037 | `unitaryReduction_sequential`, `unitaryReduction_symm`, `unitaryReduction_chiral`, `unitaryReduction_tensorProduct` |
| Theorem 2 (`th:2`), Corollary 1 (`cor:1`) | Sec. 2.2, L1047–1186 | `unitaryReduction_reciprocity_tfae`, `reciprocity_corollary`, `reciprocity_corollary_converse_counterexample`, `unitaryReduction_realization_*` |
| Resolvents, Theorem 3 (`th:3`), Prop. 5 (`pr:4`) | Sec. 2.3, L1189–1330 | `unitaryReduction_toContinuousLinearMap_eq_resolvent`, `unitaryReduction_toContinuousLinearMap_eq_tsum`, `ambient_projector_pow_unitary_eq`, `tendsto_unitary_projector_pow` |
| Props. 6–7 (`pr:10`, `pr:11`), `(2.52)`–`(2.60)` | Sec. 2.4, L1332–1507 | `iterPhi0`, `iterPhi1`, `krausOp`, `tsum_krausOp_adjoint_comp`, `krausChannel`, `krausPOVM`, `krausOp_adjoint_eq`, `krausChannel_id` |
| Definition 2 (`df:2`), `FIG2` | Sec. 2.5, L1509–1591 | `unitaryNetwork`, `network_node_finrank_sum_eq`, `unitaryNetwork_apply_iff`, `fig2TwoNodeNetwork` |
| Quantum Graphs & Star Scattering | Sec. 3, L1595–1723 | `metricGraph_card_ray_add_two_mul_bEdge`, `starScatteringOp`, `starScattering_bc_iff`, `graphScattering`, `graphScattering_disjointUnion` |
| Definition 3 (`df:3`), Theorem 4 (`th:5`), `FIG3`, `(3.12)` (`eq:2.12`) | Sec. 3, L1725–1888 | `reducedMetricGraph`, `graphScattering_reducedMetricGraph`, `graphScattering_reducedSequential_comm`, `unitaryReduction_matrix_eq_schur`, `fig3_reducedScattering_schur` |
| Prop. 8 (`pr:6a`), Def. 4 (`df:7`), Prop. 9 (`pr:13`), Thm. 5 (`th:6`) | Sec. 4.1, L1891–2066 | `nonUnitarySystem_existsUnique_iff`, `existsUnique_without_series_convergence`, `series_convergence_without_uniqueness`, `nonUnitaryReduction`, `tendsto_nonUnitary_projector_pow`, `summable_norm_nonUnitaryIter1_of_subspace_contraction` |
| Defs. 5–7 (`df:4`, `df:6`, `df:5`), Lemma 4 (`lm:4`), Prop. 10 (`pr:14`), `(4.20)` (`eq:2.15`) | Sec. 4.2, L2071–2415 | `QuantumChannel`, `phaseCovariance_counterexample`, `posTraceNorm`, `opTraceNorm`, `quantumChannel_sum_comp`, `stinespring_reduction_non_unique`, `channelSystem_inconsistent_counterexample`, `channelAmbientStep_pow_apply`, `channelReduction`, `channelReduction_eq_extResolvent` |
| Theorem 6 (`th:7`), Example 2 (`ex:2`), Lemma 5 (`lm:5`), Cor. 2 (`cor:2`) | Sec. 4.2, L2416–2521, L2637–2708 | `opTraceNormOn`, `channelConverges_of_subspace_contraction`, `ex2_channelSystem_iff`, `ex2_channelReduction_eq_tsum_levelChannel`, `channelMaxPosInvariantSubspace`, `not_channelConverges_of_mem_maxPosInvariant`, `channelMaxPosInvariantSubspace_eq_bot_iff_opTraceNorm_pow_lt_one`, `channelConverges_of_maxPosInvariantSubspace_eq_bot` |
| Prop. 11 (`pr:12`) | Sec. 4.2, L2526–2633 | `unitaryChannelReduction_converges`, `channelReduction_unitary_eq_krausChannel` |
| Circuits, `FIG4`–`FIG8`, `Z`-measurement, `(5.2)` (`eq:2.18a`) | Sec. 5, L2712–2934 | `beamSplitterReduction_phase`, `controlCircuitReduction_apply_iff`, `controlledGate_not_phaseCovariant`, `selfControlledGate_pow_eq`, `selfControlledGate_pauliX_not_unitary`, `fig7Circuit_apply`, `fig7Ctrl_incoherent_mixture_ne_coherent_sum`, `fig8_optical_implementation`, `tendsto_zMeasurement_channelAmbientStep_pow`, `tendsto_channelAmbientStep_pow_block00_add_block10` |
