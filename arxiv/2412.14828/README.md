# Quantum Circuit Synthesis with SQiSW (`arXiv:2412.14828`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jialiang Tang, Jialin Zhang, and Xiaoming Sun, *Quantum circuit synthesis with SQiSW* (`arXiv:2412.14828`, DOI `10.22331/q-2025-10-20-1889`), formalized in `namespace Papers.arxiv_2412_14828` across 12 modules under `Papers/arxiv_2412_14828/`. Every mathematical definition, property, lemma, and theorem in `main.tex` is proved unconditionally under standard Lean axioms (with minor domain, formula, and global-phase discrepancies documented and accompanied by explicit counterexample/mismatch theorems; see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Quantum circuit synthesis with SQiSW*
- **Author(s)**: Jialiang Tang, Jialin Zhang, Xiaoming Sun
- **Copyright**: Copyright © 2024 Jialiang Tang, Jialin Zhang, Xiaoming Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14828 (`arXiv:2412.14828v3`); DOI: https://doi.org/10.22331/q-2025-10-20-1889
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds directly on canonical upstream representations from `Cslib`, `CslibFrontier`, `Mathlib`, `TauCeti`, and `PaperLib`:

- Quantum circuits, gates, and wire placement: `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Circuit.matrix`, `Cslib.Quantum.Circuit.mapWires`, `Cslib.Quantum.place`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.toffoli`, `Cslib.Quantum.Gate.ofPerm`.
- Matrix groups and spectral/SVD decompositions: `Matrix.unitaryGroup`, `Matrix.specialUnitaryGroup`, `Matrix.specialOrthogonalGroup`, `TauCeti.Analysis.Matrix.Normal` (`Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`), `TauCeti.RepresentationTheory.SU2.Adjoint`, `PaperLib.LinearAlgebra.Matrix.UnitarySymmetric`, and `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`.
- Group actions and asymptotics: `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group` (Burnside's lemma) and `Filter.Tendsto`.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_14828/Defs.lean` | Base gates (`sqisw`, `iswap`, `swap`, `cz`, `rzz`, rotations), Definition 1 (`multiplexor`), `SQiSW` circuit synthesis counts, Weyl chamber `W` / `W'`, Definition 2 (`LocallyEquiv`), Property 2 |
| `Papers/arxiv_2412_14828/MagicBasis.lean` | Magic basis `magicQ`, `SU(2) × SU(2) ↠ SO(4)`, Property 1 (`property_1_locallyEquiv_of_weylEquiv`), Weyl-chamber reduction |
| `Papers/arxiv_2412_14828/KAK.lean` | Lemma 2 (`kak_decomposition`), Makhlin invariants, unique `interactionCoeffs`, Fig. 1 gate coordinates |
| `Papers/arxiv_2412_14828/TwoQubitSQiSW.lean` | 2-qubit `SQiSW` normal forms, 1-`SQiSW` characterization (`lemma_3_one_sqisw_iff`), 2-`SQiSW` Makhlin obstruction |
| `Papers/arxiv_2412_14828/TwoQubitDecomp.lean` | Complete Lemma 3 (`lemma_3_at_most_two_sqisw_iff`, `lemma_3_at_most_three_sqisw`), `SWAP` lower bound, Lemma 6 (`lemma_6_two_sqisw_and_diagonal_left`/`right`), 2-`SQiSW` diagonal and multiplexor-`Ry` corollaries |
| `Papers/arxiv_2412_14828/Multiplexor.lean` | Lemma 1 (recursive `CZ`/`CNOT`/`SQiSW` synthesis of `multiplexorRy` and `multiplexorRz`, including left-`CZ` peeling) |
| `Papers/arxiv_2412_14828/QSD.lean` | Lemma 7 (Cosine-Sine Decomposition), Lemma 8 (Demultiplexing), Lemma 9 (Quantum Shannon Decomposition) |
| `Papers/arxiv_2412_14828/Chen3Qubit.lean` | Lemma 5 (11 two-qubit gate decomposition of arbitrary 3-qubit unitaries matching `main.tex:439-462`) |
| `Papers/arxiv_2412_14828/ExactSynthesis.lean` | Theorem 1 (`24` `SQiSW` and `23` `SQiSW` + left diagonal), Theorem 2 (`n ≥ 3` recursive bound and `n = 2` counterexample), synthesis non-vacuity witnesses |
| `Papers/arxiv_2412_14828/PruningEquiv.lean` | Trace-fidelity error `circuitError`, Definitions 3–5 (`CircuitStructure`, `NumericallyEquiv`, `pruningClosure`), `S₃ × ℤ₂` symmetry group `PruningGroup`, error invariance for `{Gate.toffoli}` and `SU(8)` |
| `Papers/arxiv_2412_14828/Pruning.lean` | Theorem 3 (`pruningClosure_card_mem`, Burnside exact counts for even and odd `N ≥ 1`, `1/12` asymptotic ratio, odd-`N` literal counterexamples) |
| `Papers/arxiv_2412_14828/Toffoli.lean` | Theorem 4 (exact 28-gate Fig. 5 circuit synthesizing `Gate.toffoli` with `8` `SQiSW` gates via `gatePz`, plus literal `gateRz` circuit up to global phase `e^{iπ/8}`) |

## Paper-to-Lean Coverage

All declarations live in `namespace Papers.arxiv_2412_14828`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (`main.tex:147-149, 585-713, 905`) | `theorem_1_three_qubit_sqisw_bound`, `theorem_1_three_qubit_23_sqisw_and_diagonal` | Faithful |
| Theorem 2 (`main.tex:151-153, 852-916`) | `theorem_2_n_qubit_sqisw_bound`, `theorem_2_literal_fails_at_two` | Repaired (`n ≥ 3`; see notes) |
| Theorem 3 (`main.tex:161-164, 1121-1279`) | `pruningClosure_card_mem`, `twelve_mul_prunedSpaceCard`, `theorem_3_pruning_space_size_even`, `theorem_3_pruning_space_size_odd`, `theorem_3_pruning_space_size`, `theorem_3_pruning_asymptotic`, `theorem_3_literal_fails_at_one`, `theorem_3_literal_fails_at_three` | Repaired (odd `N`; see notes) |
| Theorem 4 & Fig. 5 (`main.tex:167-169, 1354-1433`) | `toffoliFig5Angle`, `toffoliFig5Circuit`, `toffoliFig5Circuit_isSingleOrSQiSW`, `toffoliFig5Circuit_sqiswCount`, `toffoliFig5Circuit_matrix`, `toffoliFig5RzCircuit`, `toffoliFig5RzCircuit_isSingleOrSQiSW`, `toffoliFig5RzCircuit_sqiswCount`, `toffoliFig5RzCircuit_matrix`, `toffoliFig5RzCircuit_matrix_ne_toffoli`, `theorem_4_toffoli_eight_sqisw`, `theorem_4_toffoli_at_most_eight_sqisw` | Repaired (global phase; see notes) |
| Definition 1: Quantum multiplexor (`main.tex:187-197`) | `multiplexor`, `multiplexorRy`, `multiplexorRz` | Faithful |
| Lemma 1 (`main.tex:220-255, 868-870`) | `lemma_1_multiplexorRy_cz_left`, `lemma_1_multiplexorRy_cnot_bound`, `lemma_1_multiplexorRz_cnot_left`, `lemma_1_multiplexorRz_cnot_bound`, `lemma_1_multiplexorRy_sqisw_peel`, `lemma_1_multiplexorRz_sqisw_bound` | Faithful |
| Lemma 2: KAK decomposition & Fig. 1 (`main.tex:260-303`) | `kak_decomposition`, `interactionCoeffs`, `existsUnique_weylChamber_weylEquiv`, `interactionCoeffs_sqisw`, `interactionCoeffs_cnot`, `interactionCoeffs_cz`, `interactionCoeffs_swap`, `interactionCoeffs_iswap`, `interactionCoeffs_rzz_mem_W'` | Faithful |
| Definition 2: Local equivalence (`main.tex:306-308`) | `LocallyEquiv`, `locallyEquiv_iff_interactionCoeffs_eq` | Faithful |
| Property 1 (`main.tex:311-327`) | `WeylEquiv`, `property_1_locallyEquiv_of_weylEquiv`, `exists_weylChamber_weylEquiv` | Faithful |
| Property 2 (`main.tex:351-358`) | `property_2_commute_zz`, `property_2_commute_rz_kron`, `property_2_qubit_symmetric`, `property_2_conjTranspose_locallyEquiv`, `sqisw_sq_eq_iswap` | Faithful |
| Lemma 3 & Fig. 2 (`main.tex:401-407`) | `WeylChamberTwoSQiSW`, `lemma_3_one_sqisw_iff`, `lemma_3_at_most_two_sqisw_iff`, `lemma_3_at_most_three_sqisw`, `not_synthesizableBySQiSW_two_swap` | Faithful |
| Lemma 5 (`main.tex:420-469`) | `lemma_5_three_qubit_eleven_two_qubit_gates`, `lemma_5_eleven_two_qubit_circuit` | Faithful |
| Lemma 6 (`main.tex:472-581`) | `lemma_6_two_sqisw_and_diagonal_left`, `lemma_6_two_sqisw_and_diagonal_right` | Faithful |
| Lemma 7: Cosine-Sine Decomposition (`main.tex:724-760`) | `lemma_7_cosine_sine_decomposition` | Faithful |
| Lemma 8: Demultiplexing (`main.tex:762-798`) | `lemma_8_demultiplexing` | Faithful |
| Lemma 9: Quantum Shannon Decomposition (`main.tex:802-846`) | `lemma_9_quantum_shannon_decomposition` | Faithful |
| Definition 3: Circuit structure (`main.tex:932-934`) | `QubitPair3`, `CircuitStructure`, `structureGate`, `circuitError`, `RealizableByStructure`, `ApproxRealizableByStructure` | Faithful |
| Definition 4: Numerical equivalence (`main.tex:1062-1073`) | `NumericallyEquiv`, `ErrorEquiv`, `errorEquiv_toffoli_of_pruningEquiv`, `numericallyEquiv_toffoli_of_pruningEquiv`, `errorEquiv_su8_of_pruningEquiv`, `numericallyEquiv_su8_of_pruningEquiv` | Faithful |
| Definition 5 & Algorithm 3 (`main.tex:1077-1102`) | `PruningStep`, `PruningEquiv`, `PruningGroup`, `pruningClosure`, `pruningEquiv_iff_orbit`, `prunedSpaceCard` | Faithful |

*(Note: the source paper numbers its lemmas 1, 2, 3, 5, 6, 7, 8, 9 with no Lemma 4. Section 4 also includes L-BFGS-B numerical optimization pseudocode in Algorithms 1–2 and experimental convergence plots in Figs. 3–4 (`main.tex:975-1029, 1284-1338`), which report empirical optimization runs rather than formal mathematical claims; every mathematical theorem on pruning and Toffoli synthesis is formalized above.)*

## Formalization Notes

1. **Domain condition `n ≥ 3` in Theorem 2 (`main.tex:152`, `arXiv:2412.14828`)**:
   The statement of Theorem 2 in `main.tex:152` gives the upper bound `(139 / 192) * 4^n - 3 * 2^n + 5 / 3` for an arbitrary `n`-qubit gate without explicitly writing `n ≥ 3`. The proof in `main.tex:905-913` stops the Quantum Shannon Decomposition recursion at the 3-qubit base case `l = 3` (Theorem 1), so the recurrence holds for `n ≥ 3`. For `n = 0, 1`, the formula is negative (`-39 / 64` and `-23 / 16`), and at `n = 2`, the formula evaluates to `5 / 4 < 3`, which is not an integer and lies below the exact worst-case 2-qubit `SQiSW` count `3` achieved by `SWAP` (Lemma 3). We formalize the sharp bound for all `n ≥ 3` in `Papers.arxiv_2412_14828.theorem_2_n_qubit_sqisw_bound` and record the `n = 2` counterexample in `Papers.arxiv_2412_14828.theorem_2_literal_fails_at_two`.

2. **Odd-`N` factor `1 / 2` in the summary formula of Theorem 3 (`main.tex:162`, `arXiv:2412.14828`)**:
   In the proof of Theorem 3, the paper correctly derives `(1 / 12) * 3^N + 3^(N / 2 - 1) + 1 / 4` for even `N ≥ 2` (`main.tex:1221`) and `(1 / 12) * 3^N + (1 / 2) * 3^((N - 1) / 2) + 1 / 4` for odd `N ≥ 1` (`main.tex:1272`). When combining both parities into a single display formula in the theorem statement (`main.tex:162`), `(1 / 12) * 3^N + 3^⌊(N - 1) / 2⌋ + 1 / 4`, the factor `1 / 2` in the odd-`N` case was omitted (yielding `3 / 2 ≠ 1` at `N = 1` and `11 / 2 ≠ 4` at `N = 3`). We prove both exact parity formulas (`theorem_3_pruning_space_size_even`, `theorem_3_pruning_space_size_odd`), their unified statement (`theorem_3_pruning_space_size`), the exact asymptotic `1 / 12` ratio (`theorem_3_pruning_asymptotic`), and the odd-`N` counterexamples to the merged summary formula (`theorem_3_literal_fails_at_one`, `theorem_3_literal_fails_at_three`).

3. **Single-qubit phase convention (`R_z` vs `P_z`) and global phase `e^{iπ/8}` in Theorem 4 / Fig. 5 (`main.tex:1354-1433`, `arXiv:2412.14828`)**:
   In `main.tex:591-601`, the paper defines `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` (`gateRz`, determinant `1`). Because `R_y(θ)`, `R_z(θ)`, and `SQiSW` all have determinant `1` whereas `det(Toffoli) = -1`, literally substituting `gateRz` into the 28-gate circuit of Fig. 5 (`main.tex:1360-1387`, `toffoliFig5RzCircuit`) yields `exp(I * π / 8) • Gate.toffoli` (`toffoliFig5RzCircuit_matrix`), which differs from `Gate.toffoli` by a global phase (`toffoliFig5RzCircuit_matrix_ne_toffoli`). Replacing each `R_z(θ)` with the single-qubit phase gate `P_z(θ) = diag(1, e^{iθ}) = e^{iθ/2} R_z(θ)` (`gatePz`, whose angles in Fig. 5 sum to `-π/4`, contributing the factor `e^{-iπ/8}` that cancels `e^{iπ/8}`) matches the explicit matrix entry expressions in `main.tex:1401-1404` and yields exact matrix equality `Circuit.matrix toffoliFig5Circuit = Gate.toffoli` (`toffoliFig5Circuit_matrix`), proving `theorem_4_toffoli_eight_sqisw` using `8` `SQiSW` gates and `20` single-qubit gates.
