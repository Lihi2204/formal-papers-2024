# All You Need is pi: Quantum Computing with Hermitian Gates (`arXiv:2402.12356`)

This package formalizes all results of Ben Zindorf and Sougato Bose, *All You Need is pi: Quantum Computing with Hermitian Gates* (`arXiv:2402.12356`), in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2402_12356`.

Every compiled claim in the paper — Lemmas 1–13, Theorems 1–4, Circuits 1–9, Section 2.3 and Table 1 Hermitian gate-set translations, both 16-gate Hermitian Toffoli circuits, and the Table 2 basic-gate counts — is proved unconditionally without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), together with concrete non-degenerate intended-domain witnesses.

## Source & Attribution

- **Title**: *All You Need is pi: Quantum Computing with Hermitian Gates*
- **Author(s)**: Ben Zindorf, Sougato Bose
- **Copyright**: Copyright © 2024 Ben Zindorf, Sougato Bose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12356 (`arXiv:2402.12356`); DOI: https://doi.org/10.22331/q-2025-12-02-1925
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical upstream carriers and theorems rather than re-implementing quantum circuit semantics or linear algebra:

- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.pauliZ`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.phaseT`, `Cslib.Quantum.Gate.controlled`, `Cslib.Quantum.Gate.ofInvolutive`, `Cslib.Quantum.Gate.ofPerm`, and `CslibFrontier.Computability.Circuit.Quantum.GateMatrix` (`Circuit.matrix`, `PlacedGate.matrix`, `Gate.cnot_apply`, `Gate.not_apply`, `Gate.pauliZ_apply`, `Gate.hadamard_apply`, `Gate.phaseT_apply`, `Gate.controlled_apply`).
- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.specialUnitaryGroup`, `Matrix.rodrigues` (3D Rodrigues rotations), `Matrix.IsHermitian` and `Matrix.IsHermitian.spectral_theorem`, `Matrix.kroneckerMap`, `Complex.arg`, and `Real.arcsin` / trigonometric identities.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_12356.lean` | Root umbrella re-exporting all nine submodules |
| `Papers/arxiv_2402_12356/Defs.lean` | Bloch vectors, `π`-rotations `Π(v)`, rotations `R_v(λ)`, phase/Euler gates, wire placement (`place1`, `place2`, `cnotAt`, `swapAt`, `multiCtrl`, `ctrl1`, `ctrl2`), and circuit/LNN/counting predicates |
| `Papers/arxiv_2402_12356/SingleQubit.lean` | Lemmas 1–4 (`lem_2_rpi`, `lem_sq_trans`, `lem_1q_transform`, `lem_MC_transform`), ZYZ and two-`π`-rotation decompositions, and Circuit 1 (`circuit_crpi`) |
| `Papers/arxiv_2402_12356/HermitianSets.lean` | Section 2.3 and Table 1 standard-to-Hermitian gate sets (`π`-rotations `Π_S`, `Π_T`, ancilla-assisted `X` removal) and both explicit 16-gate Hermitian Toffoli circuits |
| `Papers/arxiv_2402_12356/OneCNOT.lean` | Lemmas 5–6 (`lem_1cx_gen_struct`, `lem_rpi_if_1cx`) and Theorem 1 (`thm_1CNOT_iff`) |
| `Papers/arxiv_2402_12356/CartanSU4.lean` | Magic-basis `SO(4) ≃ (SU(2) ⊗ SU(2))/±1` theorem, Cartan/KAK decomposition, and Vatan–Williams `SU(4)` decomposition (`exists_su4_gen_decomp`) |
| `Papers/arxiv_2402_12356/ControlledU4.lean` | Lemmas 7–9 (`lem_SU4_pi_rot`, `lem_is_SU4`, `lem_CU4_a2a_lem`) — `10`-CNOT all-to-all controlled-`U(4)` decomposition |
| `Papers/arxiv_2402_12356/ControlledU4LNN.lean` | Lemmas 10–11 (`lem_CU4_LNN_top`, `lem_CU4_LNN_mid`) — `13`-CNOT LNN controlled-`U(4)` decompositions for boundary and central control qubits |
| `Papers/arxiv_2402_12356/BasicGateSkeleton.lean` | Lemmas 12–13 (`lem_Cpi_dec_yz`, `lem_Cpi_zz_yy`), `X`-absorption identities, and unified 3-topology skeleton (`CU4Skeleton`, `exists_cu4Skeleton`) |
| `Papers/arxiv_2402_12356/BasicGateDecomp.lean` | Theorems 2–4 (`thm_csu4_rzry`, `thm_csu4_rv`, `thm_csu4_rpi`), Table 2 counts, and concrete non-degenerate intended-domain witnesses |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2402_12356`.

| Paper claim (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:2_rpi`, L299) | `lem_2_rpi` | `SingleQubit` |
| Two-`π`-rotation & hemisphere `U(2)` decompositions (§2.1, L317–367) | `exists_two_piRot_of_mem_SU2`, `exists_two_piRot_of_mem_U2`, `exists_two_piRotSph_hemisphere_of_mem_U2` | `SingleQubit` |
| Lemma 2 (`lem:sq_trans`, L376) | `lem_sq_trans` | `SingleQubit` |
| Lemma 3 (`lem:1q_transform`, L397) | `lem_1q_transform` | `SingleQubit` |
| Lemma 4 (`lem:MC_transform`, L441) | `lem_MC_transform` | `SingleQubit` |
| Circuit 1 (`qc:crpi`, L482) | `circuit_crpi` | `SingleQubit` |
| Lemma 5 (`lem:1cx_gen_struct`, L486) | `lem_1cx_gen_struct` | `OneCNOT` |
| Lemma 6 (`lem:rpi_if_1cx`, L627) | `lem_rpi_if_1cx` | `OneCNOT` |
| Theorem 1 (`thm:1CNOT_iff`, L644) | `thm_1CNOT_iff` | `OneCNOT` |
| Section 2.3 & Table 1 (`tab:herm_sets`, L651–728) | `gateS_eq_phase_piRotS_mul_X`, `gateT_eq_phase_piRotT_mul_X`, `ancilla_X_via_piRotXY`, `ancilla_X_via_piRotT`, `ancilla_X_via_cnot_hadamard`, `stdSetUniversal_to_hermSetUniversal`, `stdSetHadamardRz_to_hermSetHadamardPiXY`, `stdSetClifford_to_hermSetClifford`, `stdSetCliffordT_to_hermSetCliffordTWithX`, `stdSetCliffordT_to_hermSetMinimal` | `HermitianSets` |
| 16-gate Hermitian Toffoli circuits (§2.3, L697–706) | `toffoliHermitianWithXCircuit_isOver`, `toffoliHermitianWithXCircuit_correct`, `toffoliMinimalHermitianCircuit_isOver`, `toffoliMinimalHermitianCircuit_cnotCount`, `toffoliMinimalHermitianCircuit_correct` | `HermitianSets` |
| Vatan–Williams `SU(4)` decomposition (`qc:su4_gen`, L757) | `exists_cartan_kak_of_mem_SU4`, `exists_su4_gen_decomp` | `CartanSU4` |
| Lemma 7 (`lem:SU4_pi_rot`, `qc:su4_ours`, L741–788) | `lem_SU4_pi_rot` | `ControlledU4` |
| Lemma 8 (`lem:is_SU4`, L791) | `lem_is_SU4` | `ControlledU4` |
| Lemma 9 (`lem:CU4_a2a_lem`, `qc:CU4_a2a`, L813–839) | `lem_CU4_a2a_lem` | `ControlledU4` |
| Lemma 10 (`lem:CU4_LNN_top`, `qc:a2a2lnn`, L841–867) | `lem_CU4_LNN_top` | `ControlledU4LNN` |
| Lemma 11 (`lem:CU4_LNN_mid`, `qc:CU4_LNN_mid`, L869–922) | `lem_CU4_LNN_mid` | `ControlledU4LNN` |
| Lemma 12 (`lem:Cpi_dec_yz`, L928) | `lem_Cpi_dec_yz` | `BasicGateSkeleton` |
| Lemma 13 (`lem:Cpi_zz_yy`, L943) | `lem_Cpi_zz_yy` | `BasicGateSkeleton` |
| Theorem 2 (`thm:csu4_rzry`, `qc:CU4_a2a_zy`, L957–985) | `thm_csu4_rzry` | `BasicGateDecomp` |
| Theorem 3 (`thm:csu4_rv`, L989–991) | `thm_csu4_rv` | `BasicGateDecomp` |
| Theorem 4 (`thm:csu4_rpi`, `qc:CU4_a2a_pi`, Table 2, L1008–1030) | `thm_csu4_rpi` | `BasicGateDecomp` |
| Intended-domain non-degenerate witnesses | `witness_thm_1CNOT_iff_nonaxis`, `witness_lem_Cpi_dec_yz_nonaxis`, `witness_lem_Cpi_zz_yy`, `witness_controlled_cnot_decomp` | `BasicGateDecomp` |
