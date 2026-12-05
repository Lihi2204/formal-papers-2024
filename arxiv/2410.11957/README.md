# Agnostic Process Tomography (`arXiv:2410.11957`)

Lean 4 formalization of the compiled LaTeX source `main.tex`
(Section 2 preliminaries and Section 3, Lemmas 1–5) of *"Agnostic Process Tomography"* by Chirag
Wadhwa, Laura Lewis, Elham Kashefi, and Mina Doosti (`arXiv:2410.11957v1`,
DOI `10.1103/q2nb-zg9m`). All theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Agnostic Process Tomography*
- **Author(s)**: Chirag Wadhwa, Laura Lewis, Elham Kashefi, Mina Doosti
- **Copyright**: Copyright © 2024 Chirag Wadhwa, Laura Lewis, Elham Kashefi, Mina Doosti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11957 (`arXiv:2410.11957`, version `v1`); DOI: https://doi.org/10.1103/q2nb-zg9m
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Summary

The staged TeX source `main.tex` (lines 1–466) consists of the
introduction (Section 1), quantum-information preliminaries (Section 2: `n`-qubit Pauli expansions,
Parseval's identity, Choi–Jamiołkowski states, channel Fourier expansions, operator norm,
`k`-locality, normalized Frobenius distance), and Section 3 (*Useful Lemmas*, Lemmas 1–5). Every
compiled definition and lemma in `main.tex` is formalized in full inside
`namespace Papers.arxiv_2410_11957`:

| Source item (`main.tex`) | Lean module | Main declaration(s) |
| :--- | :--- | :--- |
| Section 2 preliminaries (`main.tex:125-227`) | `Defs.lean` | `Pauli1`, `PauliString`, `pauliStringMatrix`, `pauliCoeff`, `pauli_expansion`, `pauli_parseval`, `vecState`, `IsQuantumChannel`, `choiState`, `channelFourierCoeff`, `choiState_fourier_expansion`, `OpNormLE`, `IsKLocal`, `frobeniusNormSq`, `normalizedFrobeniusDist` |
| Lemma 1 (*Empirical estimation of a distribution*, `main.tex:234-241`) | `EmpiricalDistribution.lean` | `empiricalProb`, `empiricalL2Dist`, `lemma_1_empirical_distribution`, `lemma_1_empirical_distribution_bigO` |
| Lemma 2 (*Estimating any Pauli coefficient of a unitary*, `main.tex:250-305`) | `UnitaryPauliEstimation.lean` | `hadamardTestRealPMF`, `hadamardTestImagPMF`, `pauliCoeffEstimate`, `lemma_2_estimate_pauli_coeff_unitary`, `uncontrolled_unitary_query_cannot_estimate_pauliCoeff`, `ancilla_cswap_circuit_decoheres_pauliX`, `lemma_2_nonvacuity_witness` |
| Lemma 3 (*Estimating any Fourier coefficient of a quantum channel*, `main.tex:311-352`) | `ChannelFourierEstimation.lean` | `swapTestUnitary`, `swapTestPMF`, `psiPlus`, `psiMinus`, `channelFourierEstimate`, `lemma_3_estimate_fourier_coeff_channel`, `lemma_3_nonvacuity_witness` |
| Lemma 4, Parts 2 & 3 (*Classical shadows — Pauli measurements*, `main.tex:377-393`) | `PauliShadows.lean` | `pmf_medianOfMeans_simultaneous`, `pauliShadowPMF`, `pauliSnapshot`, `pauliShadowObs`, `pauliShadowObs_pauliStringMatrix_eq_prod_support`, `pauliShadowObs_tensorProd_kLocal`, `lemma_4_pauli_k_local`, `lemma_4_pauli_k_local_pauli`, `lemma_4_pauli_nonvacuity_witness` |
| Lemma 4, Part 1 & Combined Lemma 4 (*Classical shadows — Clifford measurements*, `main.tex:356-393`) | `QuadPhase.lean`, `StabilizerStates.lean`, `CliffordGates.lean`, `CliffordGroup.lean`, `CliffordShadows.lean` | `QuadPhase.card_quadPhase`, `StabState.card_stabState`, `StabState.overlap_six_mul_symDim_eq`, `cliffordPermGroup_transitive`, `stabState_three_design`, `stabState_two_design_trace`, `cliffordShadowPMF`, `cliffordShadowObs_expect`, `cliffordShadowObs_variance_le`, `lemma_4_clifford`, `lemma_4_clifford_max`, `lemma_4_clifford_stabilizer_observables`, `lemma_4_classical_shadows`, `lemma_4_clifford_nonvacuity_witness` |
| Lemma 5 (*Unitary projection*, `main.tex:403-458`) | `UnitaryProjection.lean` | `unitaryProjFin`, `unitaryProj`, `lemma_5_unitary_projection`, `unitaryProj_eq_self_of_unitary`, `lemma_5_nonvacuity_witness` |

While all statistical and sample-complexity guarantees, algebraic identities, and explicit
post-processing operation counts (`2 m + 2` in Lemma 2, `4 m + 12` in Lemma 3, `O(k)` per-snapshot
factorizations for product `k`-local observables and `k`-local Pauli strings in Lemma 4 Parts 2–3,
and `2 · (2^n)³` multiplication operations for exact SVD factors in Lemma 5) are formalized,
computational runtime claims—notably the `O(n² M N)` stabilizer-tableau simulation time in Lemma 4
Part 1 and the approximate numerical SVD runtime in Lemma 5—are not formalized inside a formal
computational cost model.

## Upstream Libraries Reused

The formalization builds directly on canonical upstream carriers and results:

- **`Cslib.Quantum`** (`Cslib.Foundations.Quantum.Pauli`, `Cslib.Foundations.Quantum.State`):
  `pauliX`, `pauliY`, `pauliZ`, `hadamard`, `ket`, `pureState`, `norm_ket`.
- **`CslibFrontier.Foundations.Quantum`** (`DensityMatrix`, `Measurement`, `UnitaryGroup`,
  `PosSemidefTrace`): `IsDensityMatrix`, `isDensityMatrix_pureState`, `posSemidef_pureState`,
  `Matrix.PosSemidef.trace_mul_nonneg`, `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`.
- **`Cslib.Probability`** (`CslibFrontier.Probability.PMF`, `CslibFrontier.Probability.Concentration`,
  `CslibFrontier.Probability.MedianOfMeans`): `PMF.iidSamples`, `PMF.sum_toReal`,
  `PMF.mcdiarmid_upper_tail`, `PMF.hoeffding_two_sided`, `Cslib.median`,
  `Cslib.median_abs_sub_le_of_count_gt_half`.
- **`PaperLib.LinearAlgebra.Matrix.OrderedSVD`**: `Matrix.exists_ordered_svd` (used for Lemma 5).
- **`Mathlib`**: `Matrix`, `EuclideanSpace`, `Submodule`, `Module.Basis`, `ZMod`, `Equiv.Perm`,
  `Subgroup.closure`, `PMF`, and real/complex analysis.

## Formalization Notes

1. **Controlled-`U` access in Lemma 2 (`main.tex:260-261`, `arXiv:2410.11957`)**:
   In the proof of Lemma 2, `main.tex:260-261` remarks
   that controlled-`U` access is not required because one can simulate controlled-`U` from
   uncontrolled query access to `U` by preparing an arbitrary `n`-qubit ancilla state `|a⟩`,
   applying controlled-SWAP, applying `U` on the ancilla register, applying controlled-SWAP again,
   and tracing out the ancilla. Under uncontrolled query access to `U`, however, any channel or
   circuit querying `U` is invariant under global phases `U ↦ -U`, whereas the Pauli coefficient
   `Û_x = 2⁻ⁿ Tr(σ_x U)` negates under `U ↦ -U`. Moreover, the ancilla controlled-SWAP circuit
   entangles the ancilla with the control and target registers and decoheres the off-diagonal
   coherence (e.g., for `U = X` and `|a⟩ = |0⟩`, the joint control-target off-diagonal entry
   `ρ (false, false) (true, true)` vanishes). Both counterexamples are formalized unconditionally
   under standard Lean axioms:
   - `Papers.arxiv_2410_11957.uncontrolled_unitary_query_cannot_estimate_pauliCoeff`:
     `I` and `-I` induce identical output density matrices on every uncontrolled query circuit
     (for any workspace dimension and any ancilla state) while `|pauliCoeff (pauliId n) I - pauliCoeff (pauliId n) (-I)| = 2`.
   - `Papers.arxiv_2410_11957.ancilla_cswap_circuit_decoheres_pauliX`:
     on 1 qubit with `U = σ_X` and `|a⟩ = |0⟩`, the reduced joint control-target density matrix
     `ρ` after tracing out the ancilla satisfies `ρ (false, false) (true, true) = 0`.
   Lemma 2 itself (`Papers.arxiv_2410_11957.lemma_2_estimate_pauli_coeff_unitary`) is formalized
   sharply using the controlled-`U` Hadamard tests directly (exactly as in the remainder of the
   proof in `main.tex:262-305`), with exact sample complexity `2 m` controlled-`U` queries where
   `m ≥ (4 / ε²) log(4 / δ)` (so total queries `2 m ≥ (8 / ε²) log(4 / δ)`) and classical
   post-processing `2 m + 2` operations.

2. **Scope and exact constants in Lemma 4 (`main.tex:356-393`) and Lemma 5 (`main.tex:403-458`)**:
   - In Lemma 4, Part 1 (`CliffordShadows.lean`), the 3-design and 2-design identities for the
     uniform `n`-qubit stabilizer ensemble are proved directly from first principles via quadratic
     `ZMod 4` phases, binary Grassmannian counting, transitivity of the projective Clifford group
     generated by `{S, H, CNOT}`, and the Welch bound (`stabState_three_design`,
     `stabState_two_design_trace`), yielding exact sample complexity `N = K · B` with
     `B ≥ 12 Tmax / ε²` and `K ≥ 8 log(M / δ)`.
   - In Lemma 4, Part 2 (`PauliShadows.lean`), `pauliShadowObs_tensorProd_kLocal` establishes the
     exact `O(k)` per-snapshot factorization for product `k`-local observables (yielding `O(k N M)`
     post-processing), and `pauliShadowObs_pauliStringMatrix_eq_prod_support` establishes the exact
     `O(k)` per-snapshot product formula for `k`-local Pauli strings (Part 3).
   - In Lemma 5 (`UnitaryProjection.lean`), `lemma_5_unitary_projection` proves exact optimality of
     `Proj_U(A) = U Vᴴ` obtained from the exact singular value decomposition
     (`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Matrix.exists_ordered_svd`), while
     `unitaryProjMulOps_eq` records the `O(2^{3n})` matrix-multiplication complexity for exact
     factors (Lemma 5 states `O(2^{3n})` and `main.tex:456-457` cites `O(m³)` for numerical
     approximate SVD of an `m × m` matrix, without formalizing approximate numerical SVD runtime
     inside a formal cost model).
