# Full private delegated quantum computing tailored from user to industry (`arXiv:2405.11608v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alejandro Mata Ali, Adriano Mauricio Lusso, and Edgar Mencia,
*Full private delegated quantum computing tailored from user to industry* (`arXiv:2405.11608v2`).

## Source & Attribution

- **Title**: *Full private delegated quantum computing tailored from user to industry*
- **Author(s)**: Alejandro Mata Ali, Adriano Mauricio Lusso, Edgar Mencia
- **Copyright**: Copyright © 2024 Alejandro Mata Ali, Adriano Mauricio Lusso, Edgar Mencia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11608v2 (`arXiv:2405.11608v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Upstream Reuse

All paper declarations live in `namespace Papers.arxiv_2405_11608` and build directly on canonical
upstream definitions from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `CslibFrontier.Computability.Circuit.Quantum.{Basic,GateMatrix,Parallel,PhaseGates}`: `Qubits`,
  `unitaryEquiv`, `Gate`, `PlacedGate`, `place`, `Circuit`, `Circuit.matrix`, `Circuit.eval`,
  `Circuit.run`, `Circuit.measure`, `Circuit.mapWires`, `PlacedGate.mapWires`, `AgreeOff`, `glue`,
  `blockEmb`, `Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.pauliZ`, `Gate.controlled`,
  `Gate.ctrlPhase`, `Gate.phaseT`, `Gate.ofPerm`, `Gate.ofInvolutive`.
- `CslibFrontier.Crypto.Protocols.Quantum.OneTimePad`: `OneTimePad.Op`, `OneTimePad.encrypt`,
  `OneTimePad.decrypt`, `OneTimePad.decrypt_encrypt`, `OneTimePad.averageCiphertextWith`,
  `OneTimePad.averageCiphertextWith_eq`, `OneTimePad.averageCiphertextWith_eq_of_partialTraceLeft_eq`.
- `CslibFrontier.Foundations.Quantum.{Pauli,PauliTwirl,DensityMatrix,Measurement}`: `pauliString`,
  `pauliString_mem_unitaryGroup`, `IsDensityMatrix`, `partialTraceLeft`, `partialTraceRight`,
  `partialTraceLeft_conj_unitary`, `partialTraceRight_kronecker`, `trace_partialTraceLeft`, `ket`.
- `Cslib.Probability.PMF`: `PMF.uniformOfFintype`, `PMF.uniformOfFintype_apply`.

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2405_11608/Gates.lean` | Standard gates (`phaseGate`, `rz`, `rx`, `ry`, `rzz`, `cz`, `ccz`, `swap`, `phaseS`), wire permutations (`wirePerm`), Figure 1 `RZZ` decomposition, trap `CNOT` cancellation, Eq. (1) MBQC `J(θ)` unitarity analysis and repair (`mbqcJ`), MBQC graph states and stabilizers. |
| `Papers/arxiv_2405_11608/OneTimePad.lean` | Multi-qubit Pauli OTP key-update rules for all server Clifford gates (`X`, `Z`, `H`, `S`, `CNOT`, `CZ`, `SWAP`), non-Clifford `CCZ` conjugation & analysis (`ccz_conj_pauliString`), encrypted measurement decryption & uniform masking, and auxiliary `|0⟩`/`|1⟩` control zero-disturbance vulnerability. |
| `Papers/arxiv_2405_11608/Protocols.lean` | Protocols 1–4 (`hadamardLayer`, round-partition arithmetic, unified Protocol 2/3 delegated state machine, server-state privacy, trap vs. `RZZ(θ)` indistinguishability, Section 4 `M ≥ 2` vs. `M = 1` regimes and partial-computer rotation splitting, Protocol 4 two-server execution, encrypted measurement decryption, `ZMod D` angle-share bridge, and angle/measurement privacy). |
| `Papers/arxiv_2405_11608/Verification.lean` | Section 5 uncoupled original + verifier composition (`coupledCircuit`, `mixedCoupledCircuit`), honest marginal invariance, soundness on mismatch, `K`-block classically simulatable verifier ensembles (`ensembleVerifier`), uniform-PMF non-detection probability bounds, exponential decay, and the three `10³`-shot numerical examples. |
| `Papers/arxiv_2405_11608/Examples.lean` | Section 6 worked delegations for Grover's algorithm (Figs. 3–4), QAOA (Figs. 5–7), and QNN (Fig. 8), plus unconditional non-degenerate joint-hypothesis witnesses for Protocols 2, 3, and 4. |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Content | Lean Declaration(s) (`Papers.arxiv_2405_11608.*`) |
| :--- | :--- | :--- |
| Fig. 1 (`fig: RZZ`, lines 58–74) | `RZZ(θ) = CNOT · (I ⊗ RZ(θ)) · CNOT` | `rzz_eq_cnot_rz_cnot`, `placedRZZ_eq_cnot_rz_cnot` |
| §2.1 (lines 112–150) | MBQC graph states & stabilizer equations `K_a |G⟩ = |G⟩` | `graphState`, `norm_graphState`, `graphState_stabilizer` |
| §2.1 Eq. (1) (lines 153–158) | MBQC `J(θ)` gate unitarity discrepancy & DKP repair | `printedJMatrix_mem_unitaryGroup_iff`, `printedJMatrix_zero_not_unitary`, `mbqcJ`, `mbqcJ_zero_eq_hadamard`, `mbqcJ_zero_mul_mbqcJ_pi_div_four`, `mbqcJ_zero_mul_mbqcJ_eq_rz`, `mbqcJ_mul_mbqcJ_zero_eq_rx` |
| §2.2 & §3 (lines 82, 169–185, 223) | Pauli-OTP key updates for Clifford gates & `CCZ` analysis | `conj_encrypt_placedNot`, `conj_encrypt_placedPauliZ`, `conj_encrypt_placedHadamard`, `conj_encrypt_placedPhaseS`, `conj_encrypt_placedCNOT`, `conj_encrypt_placedCZ`, `conj_encrypt_wirePerm`, `ccz_comm_pauliZPow`, `ccz_conj_pauliX_zero_eq`, `ccz_conj_pauliX_zero_not_pauliString`, `ccz_conj_pauliString` |
| §3.1 Protocol 1 (`Protocol: 1`, lines 186–194) | Free-slot `|+⟩` key generation & round count | `hadamardLayer`, `protocol1_measure_eq_uniform`, `protocol1_rounds_sufficient` |
| §3.1 Protocol 2 (`Protocol: 2`, lines 180–248) | Round partition `Q = ⌈N/M⌉`, slot conservation, execution correctness, memory bound, OTP privacy | `protocol2_round_bounds`, `protocol2_lastGroupSize_bounds`, `protocol2_total_qubits`, `protocol2_last_round_slots`, `protocol2_memory_bound`, `protocol2_exec_correct`, `protocol2_server_state_privacy`, `encrypted_measure_decrypt`, `encrypted_measure_avg_eq_uniform` |
| §3.2 Protocol 3 (`Protocol: 3`, lines 249–296) | 1-qubit client + `SWAP` port permutations, trap `CNOT` cancellation, trap vs. `RZZ(θ)` indistinguishability, auxiliary `|0⟩`/`|1⟩` vulnerability | `placedCNOT_trap_cancel`, `zBasisMeasureChannel_encrypt_ket`, `protocol3_exec_correct`, `protocol3_rzz_vs_trap_indistinguishable`, `protocol3_nonvacuity_witness` |
| §4.1–4.4 (lines 297–317) | `M ≥ 2` nontrivial permutations vs. `M = 1` rigidity; partial-computer additive rotation splitting | `nontrivial_perm_of_two_le`, `perm_fin_one_eq_one`, `rz_list_prod`, `rx_list_prod`, `ry_list_prod`, `partialComputer_rz_split` |
| §4.5 Protocol 4 (`Protocol: 4`, lines 318–336) | 2 non-communicating servers + routing node correctness, encrypted measurement decryption, `ZMod D` angle-share bridge, angle & measurement privacy | `protocol4_exec_correct`, `protocol4_measure_correct`, `gridAngle`, `rz_gridAngle_add`, `protocol4_splitRZMod_measure_eq`, `protocol4_angle_shares_sum`, `protocol4_angle_privacy_server1`, `protocol4_angle_privacy_server2`, `protocol4_measurement_privacy`, `protocol4_nonvacuity_witness` |
| §5 (lines 337–360) | Coupled original + verifier circuit, wire mixing, honest marginal, soundness, `K × P` simulatable ensemble | `coupledCircuit_matrix_apply`, `coupledCircuit_measure_apply`, `coupledCircuit_verif_marginal`, `mixedCoupledCircuit_honest_measure`, `mixedCoupledCircuit_honest_verif_marginal`, `verification_soundness_of_marginal_mismatch`, `ensembleVerifier_matrix_apply`, `ensembleVerifier_measure_apply` |
| §5 (lines 353, 357) | Non-detection probability `(N/(N+N'))^n`, decay, and `10³`-shot numerical bounds | `singleAttackBypassProb_eq_ratio`, `multiAttackBypassProb_eq_ratio`, `singleAttack_bypass_pmf`, `multiAttack_bypass_pmf`, `multiAttackBypassProb_antitone_verif`, `multiAttackBypassProb_tendsto`, `verification_num_equal`, `verification_num_tenth`, `verification_num_hundredth` |
| §6.1 Figs. 3–4 (lines 364–425) | Delegated Grover search for `{|101⟩, |110⟩}` | `groverAppliedOracle_eq_cycPerm_mul_oracle`, `groverOracle_matrix_apply`, `groverDiffusion_matrix_apply`, `groverDiffusion_comm_wirePerm`, `groverApplied_matrix_eq`, `groverTarget_one_iter_prob`, `groverApplied_one_iter_prob` |
| §6.2 Figs. 5–7 (lines 427–486) | Delegated & parallelized 3-qubit QAOA + `M = 2` Protocol 2 witness | `qaoaApplied_matrix_eq_target`, `qaoaOptimized_matrix_eq_target`, `qaoa_protocol2_witness` |
| §6.3 Fig. 8 (lines 488–512) | Delegated 3-qubit QNN + `M = 2` Protocol 2 witness | `qnnApplied_matrix_eq_target`, `qnn_protocol2_witness` |

## Formalization Notes

1. **Equation (1) (`main.tex:153-158`, `arXiv:2405.11608v2`)**:
   The matrix printed in Equation (1),
   $$J_{\text{printed}}(\theta) = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & e^{i\theta} \\ 1 & e^{-i\theta} \end{pmatrix},$$
   has Gram matrix $J_{\text{printed}}(\theta)^\dagger J_{\text{printed}}(\theta) = \begin{pmatrix} 1 & \cos\theta \\ \cos\theta & 1 \end{pmatrix}$ (`printedJMatrix_conjTranspose_mul`), and is therefore unitary if and only if $\cos\theta = 0$ (`printedJMatrix_mem_unitaryGroup_iff`), failing unitarity at $\theta = 0$ (`printedJMatrix_zero_not_unitary`). Adopting the standard Danos–Kashefi–Panangaden measurement-calculus gate
   $$J(\theta) = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & e^{i\theta} \\ 1 & -e^{i\theta} \end{pmatrix} = H P(\theta)$$
   (`mbqcJ`) restores unitarity for every $\theta \in \mathbb{R}$ (`mbqcJMatrix_mem_unitaryGroup`) and satisfies the universal-set identities $J(0) = H$ (`mbqcJ_zero_eq_hadamard`), $J(0) J(\theta) = P(\theta)$ (`mbqcJ_zero_mul_mbqcJ`), $J(0) J(\pi/4) = T$ (`mbqcJ_zero_mul_mbqcJ_pi_div_four`), $J(0) J(\theta) = e^{i\theta/2} RZ(\theta)$ (`mbqcJ_zero_mul_mbqcJ_eq_rz`), and $J(\theta) J(0) = e^{i\theta/2} RX(\theta)$ (`mbqcJ_mul_mbqcJ_zero_eq_rx`).

2. **Grover's Algorithm Example (Section 6.1, Fig. 4, `main.tex:382-425`, `arXiv:2405.11608v2`)**:
   - The two client wire exchanges (`SWAP(1, 2)` in Step 6 and `SWAP(0, 1)` in Step 10) leave the physical register cyclically permuted by `groverCycPerm` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`), so the applied oracle of Fig. 4 equals `wirePerm groverCycPerm * U_ω` identically (`groverAppliedOracle_eq_cycPerm_mul_oracle`). Because Grover's diffusion operator `U_s` commutes with every wire permutation (`groverDiffusion_comm_wirePerm`), the full applied circuit satisfies `U_applied = wirePerm groverCycPerm * U_target` (`groverApplied_matrix_eq`), and unpermuting the physical measurement outcomes recovers `{|101⟩, |110⟩}` with exact probability `1` (`groverApplied_one_iter_prob`).
   - Steps 5 and 11 (`main.tex:414, 420`) delegate the non-Clifford `CCZ` gate to the server. Under `Z`-only encryption (`a = 0`, noted at `main.tex:82, 185`), `CCZ` commutes identically with every Pauli `Z`-string (`ccz_comm_pauliZPow`). Under full Pauli `X^a Z^b` one-time pad encryption, `CCZ` is in the third level of the Clifford hierarchy: conjugating `X₀` by `CCZ` produces the entangling Clifford correction `CZ₁₂ · X₀` (`ccz_conj_pauliX_zero_eq`), which is not a scalar multiple of any Pauli string (`ccz_conj_pauliX_zero_not_pauliString`), and for general `X^a Z^b` yields the full Clifford byproduct `cczCliffordCorrection a` (`ccz_conj_pauliString`), so full-OTP server execution of `CCZ` requires Clifford key-correction gates beyond a pure Pauli key update.

3. **QAOA Step 3 Prose Label (`main.tex:448-449`, `arXiv:2405.11608v2`)**:
   In Section 6.2, Step 2 (`main.tex:448`) requests the second qubit (`wire 1`), and Figures 6–7 (`main.tex:464, 479`) apply `RZ(θ₄)` to the second qubit (`wire 1`), whereas the prose of Step 3 (`main.tex:449`) writes "third qubit". The formalization (`qaoaAppliedCircuit`, `qaoaOptimizedCircuit`, `qaoaProtocol2Schedule`) follows Step 2 and Figures 6–7, establishing exact unitary equality with the target QAOA circuit of Figure 5 (`qaoaApplied_matrix_eq_target`, `qaoaOptimized_matrix_eq_target`, `qaoa_protocol2_witness`).
