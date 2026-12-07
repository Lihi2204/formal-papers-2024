# Quantum Algorithm for Reversing Unknown Unitary Evolutions (`arXiv:2403.04704`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Quantum Advantage in Reversing Unknown Unitary Evolutions** (later titled *Quantum Algorithm for Reversing Unknown Unitary Evolutions* on arXiv) by Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei Zhang, and Xin Wang (`arXiv:2403.04704`).

All definitions, lemmas, propositions, theorems, corollaries, resource bounds, and algorithm invariants in the formalized 2024 manuscript (Main Text and Appendices A–C) are formalized in `namespace Papers.arxiv_2403_04704` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, including a self-contained proof of Miyazaki et al.'s (2019) parallel complex conjugation circuit. Two statement-level repairs to Lemma S6 are documented with compiling counterexample witnesses in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Quantum Algorithm for Reversing Unknown Unitary Evolutions*
- **Author(s)**: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei Zhang, Xin Wang
- **Copyright**: Copyright © 2024 Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei Zhang, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04704 (`arXiv:2403.04704`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The Quantum Unitary Reversal Algorithm (QURA) deterministically reverses an arbitrary unknown $d$-dimensional unitary $U \in U(d)$ using a fixed ($U$-independent) quantum circuit making $d \lceil \pi / (2 \Delta_d) \rceil - 1$ calls to $U$, where $\Delta_d = \arcsin(1/d)$:

1. **Transpose and Dual Relations (`ClockShift.lean`, `DualRelations.lean`)**: Using the Weyl–Heisenberg clock and shift operators $Z, X$ on `ZMod d` and the quantum Fourier transform `Cslib.Quantum.qft`, the intrinsic encoder $E(U)$ and shifted decoder $D(U)$ satisfy exact dual relations proved via a general finite-abelian-group bicharacter framework `Bicharacter G` that directly covers both single-qudit (`ZMod d`) and multi-qudit (`∀ s : Fin n, ZMod (dims s)`) spaces.
2. **Duality-Based Amplitude Amplification (`QubitGates.lean`, `Amplifier.lean`)**: Combining $E(U)$, $D(U)$, Pauli gates (`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`), $Y$-rotations $R_y(t)$, and explicit state-preparation unitaries $F_\alpha$ rotates the initial encoder state by $\Delta_d$ per step and lands exactly on $\ket{\Psi_0} = \ket{0}\otimes\ket{0}_{d^2}\otimes U^\dagger$ at step $m + 1 = \lceil \pi / (2 \Delta_d) \rceil$.
3. **Parallel Complex Conjugation (`ComplexConjugation.lean`)**: Using the antisymmetric tensor isometry on $(\mathbb{C}^d)^{\otimes(d-1)}$ and orthonormal basis extension (`Matrix.mem_unitaryGroup_iff_orthonormal_cols`), we construct a $U$-independent unitary $W \in U(d^{d-1})$ satisfying $W^\dagger U^{\otimes(d-1)} W (\mathbbm{1}_d \otimes \ket{0}^{\otimes(d-2)}) = (\det U)(\mathbbm{1}_d \otimes \ket{0}^{\otimes(d-2)}) U^*$ for all $U \in U(d)$ (exact on $SU(d)$).
4. **Explicit Circuit Model, Theorem 1, Remark 1, and Algorithm 1 (`OracleCircuit.lean`, `QuraCircuit.lean`)**: In an explicit $U$-independent parallel-oracle circuit model (`QuditOracleCircuit`), `quraCircuit d` achieves exact query count $d\lceil \pi / (2 \Delta_d)\rceil - 1$ ($0$ at $d = 1$, $5$ at $d = 2$, and $< \frac{\pi}{2} d^2 + d - 1$ for $d \ge 2$), parallel oracle depth $2\lceil \pi / (2 \Delta_d)\rceil - 1 < \pi d + 1$, and ancilla dimension $2 d^d$ for $d \ge 2$. Tracing out the ancilla register via `Cslib.Quantum.partialTraceLeft` gives exact channel inversion $\rho \mapsto U^\dagger \rho U$ for every $U \in U(d)$ (the global phase $(\det U)^{m+1}$ cancels identically on density matrices and equals $1$ on $SU(d)$).
5. **Extensions and Non-Vacuity (`Extensions.lean`)**: Formalizes Appendix B control-gate inversion ($\mathrm{SEL}_{U_\cdot}$ with 1-call decompositions of $\mathrm{SEL}_{E(U_\cdot)}$ and $\mathrm{SEL}_{D(U_\cdot)}$), Appendix C multi-qudit factorization $\mathcal{H}_d = \bigotimes_{s=1}^n \mathcal{H}_{d_s}$, and concrete non-degenerate witnesses on $SU(2)$, $U(3)$, controlled qubit gates, and two-qubit systems.

**Upstream `CslibFrontier` declarations reused:**
- `Cslib.Quantum.qft`, `Cslib.Quantum.qft_apply` (`CslibFrontier.Foundations.Quantum.Fourier`)
- `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ` and unitarity/action lemmas (`CslibFrontier.Foundations.Quantum.Pauli`)
- `Cslib.Quantum.ket`, `Cslib.Quantum.ket_apply` (`CslibFrontier.Foundations.Quantum.Measurement`)
- `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceLeft_kronecker` (`CslibFrontier.Foundations.Quantum.DensityMatrix`)
- `Matrix.mem_unitaryGroup_iff_orthonormal_cols` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_04704/ClockShift.lean` | Clock/shift operators $Z, X$, `statePrepUnitary`, QFT identities, Lemma S1 |
| `Papers/arxiv_2403_04704/QubitGates.lean` | `ketBool`, `projBool`, `ryGate`, smooth two-argument `modAngle` |
| `Papers/arxiv_2403_04704/DualRelations.lean` | `Bicharacter`, `selectEncoderFT`, `selectDecoder`, `encoder`, Lemma S2, Remark 2, Corollary S3 |
| `Papers/arxiv_2403_04704/Amplifier.lean` | `amp`, `ampMod`, Lemma S4, Corollary S5, Lemma S6, Remark 3, Theorem S7 |
| `Papers/arxiv_2403_04704/ComplexConjugation.lean` | Antisymmetric isometry and Miyazaki et al. (2019) parallel complex conjugation |
| `Papers/arxiv_2403_04704/Counterexamples.lean` | Compiling witnesses for the two Lemma S6 formalization notes |
| `Papers/arxiv_2403_04704/OracleCircuit.lean` | Parallel-oracle circuit model (`QuditOracleCircuit`), QURA ancilla split (`2 * d ^ d`) |
| `Papers/arxiv_2403_04704/QuraCircuit.lean` | `quraCircuit`, Theorem 1 (`thm_unitary_inv_cir_exist`), Remark 1, Algorithm 1 |
| `Papers/arxiv_2403_04704/Extensions.lean` | Appendix B (Corollary S8), Appendix C (Lemma S9, multi-qudit QURA), non-vacuity witnesses |

## Theorem & Result Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2403_04704.*`) |
| :--- | :--- |
| Theorem 1 (L591–593) | `thm_unitary_inv_cir_exist` |
| Remark 1: query count, depth $O(d)$, ancilla $O(d \log d)$ (L595–598, L634, L645) | `queryCount_quraCircuit`, `rem_qura_queryCount_two`, `rem_qura_queryCount_one`, `rem_qura_queryCount_bound`, `rem_qura_oracleDepth_eq`, `rem_qura_oracleDepth_bound`, `rem_qura_ancilla_card`, `rem_thm_s7_query_conversion` |
| Section 2 duality equations (Eqs. (4)–(5), L622–626) | `decoder_mul_encoder_zero`, `encoder_mul_decoder_plus` |
| Algorithm 1 (L647–660) | `alg_qura_init`, `alg_qura_loop_invariant`, `alg_qura_correct` |
| Miyazaki et al. (2019) parallel complex conjugation (L637, L800, L1186) | `exists_miyazaki_conj_unitary`, `exists_miyazaki_conj_unitary_specialUnitary` |
| Lemma S1 (L804–811) | `transpose_eq_clock_shift_avg`, `conjTranspose_eq_clock_shift_avg`, `transpose_eq_clock_shift_range_avg` |
| Lemma S2 (L829–852) | `lem_dual_relations_encoderFT`, `lem_dual_relations_decoder` |
| Remark 2 (gate decompositions of $E_{\mathrm{FT}}$ and $D$, L897–900) | `selectEncoderFT_eq_gate_prod`, `selectDecoder_eq_gate_prod` |
| Corollary S3 (L906–923) & decoder identity (L940) | `cor_simplified_dual_encoder`, `cor_simplified_dual_decoder`, `cor_encoder_init`, `selectDecoder_conjTranspose_zero` |
| Lemma S4 (L945–977) | `lem_oracle_d_psiZero`, `lem_oracle_d_psiPerp`, `lem_oracle_d_rotation` |
| Corollary S5 (L1035–1040) | `cor_amp_pow` |
| Lemma S6 (L1094–1115) | `lem_mod`, `lem_mod_paper_arctan` (see [Formalization Notes](#formalization-notes)) |
| Remark 3 ($\alpha = 1$ degeneration, L1158–1160) | `rem_mod_alpha_one` |
| Theorem S7 (L1165–1171) | `thm_conclusion` |
| Appendix B Corollary S8 (control gates $\mathrm{SEL}_{U_\cdot}$, L1191–1205) | `cor_control_gate`, `selectEncoder_eq_one_call`, `selectDecoder_eq_one_call`, `selectAmpMod_eq_prod` |
| Appendix C Lemma S9 & multi-qudit inversion (L1208–1246) | `lem_multi_qudit_dual_relations`, `thm_multi_qudit_conclusion` |
| Non-vacuity witnesses ($SU(2)$, $U(3)$, control gate, two-qubit) | `witness_thm1_su2`, `witness_thm1_u3`, `witness_cor_control_gate`, `witness_multi_qudit_two_qubits` |

## Formalization Notes

During formalization of `arXiv:2403.04704`, two minor statement-level discrepancies in Lemma S6 (`main.tex:1094-1115`) were identified and resolved so that Lemma S6, Remark 3, and Theorem S7 all hold unconditionally.

1. **Parenthesization of $G_\alpha''$ in Lemma S6 (`main.tex:1102`, `1143`)**:
   The printed definition writes
   $$G_\alpha'' \coloneqq \bigl((Z \cdot (R_y(t) - \mathbbm{1}) \otimes \ketbra{0}{0}_{d^2} + \mathbbm{1}\bigr) \cdot (\ketbra{1}{1} \otimes F^\dagger + \ketbra{0}{0} \otimes \mathbbm{1}),$$
   placing the subtraction inside $Z \cdot (R_y(t) - \mathbbm{1})$ rather than $(Z \cdot R_y(t) - \mathbbm{1})$. Under the literal grouping `literalGateGDoublePrime`, the $\ketbra{0}{0}_{d^2}$ qubit block is $Z R_y(t) - Z + \mathbbm{1}$, whose $(1, 1)$ column has squared norm $5 - 4\cos(t/2) \ne 1$ whenever $\cos(t/2) \ne 1$, making the gate non-unitary and invalidating Lemma S6 even on the nonsingular domain $\theta = \pi/4, \alpha = 0$ (witnessed by `Papers.arxiv_2403_04704.literalGateGDoublePrime_not_unitary` and `Papers.arxiv_2403_04704.literal_lem_mod_parenthesization_counterexample`). The intended unitary gate `gateGDoublePrime`,
   $$G_\alpha'' \coloneqq \bigl((Z \cdot R_y(t) - \mathbbm{1}) \otimes \ketbra{0}{0}_{d^2} + \mathbbm{1}\bigr) \cdot (\ketbra{1}{1} \otimes F^\dagger + \ketbra{0}{0} \otimes \mathbbm{1}),$$
   is unitary for all $t \in \mathbb{R}$, degenerates to $G^\dagger$ at $t = -\pi$ as stated in Remark 3 (`rem_mod_alpha_one`), and satisfies Lemma S6 (`lem_mod`).

2. **Two-argument rotation angle $t(\alpha, \theta)$ in Lemma S6 (`main.tex:1095`, `1105`)**:
   Lemma S6 quantifies over $\theta \in [0, 2\pi)$ and $\alpha \in [0, 1]$, and writes $t = -2\arctan\bigl(1 / (\tan\theta \sqrt{1 - \alpha^2})\bigr)$. Even with the repaired unitary gate `gateGDoublePrime`, this single-argument `arctan` formula has division-by-zero singularities at $\alpha = 1$ (which occurs in Theorem S7 at $d = 2$) and at $\theta \in \{0, \pi/2, \pi\}$, and for $\theta \in (\pi, 2\pi)$ where $\sin\theta < 0$ it reverses the sign of the rotated state: at the nonsingular point $d = 2, U = \mathbbm{1}, \theta = 5\pi/4 \in [0, 2\pi), \alpha = 0 \in [0, 1]$ (where $\tan\theta \sqrt{1-\alpha^2} = 1 \ne 0$), the literal `arctan` angle outputs the exact negative of the claimed state (witnessed by `Papers.arxiv_2403_04704.literal_lem_mod_arctan_sign_counterexample`). Defining the angle via the two-argument principal argument `modAngle α θ := -2 * Complex.arg ⟨√(1 - α²) sin θ, cos θ⟩` agrees verbatim with `main.tex:1105` on $\theta \in (0, \pi) \setminus \{\pi/2\}, \alpha \in [0, 1)$ (`modAngle_eq_paper_arctan`, `lem_mod_paper_arctan`), evaluates to $-\pi$ at $\alpha = 1, \cos\theta > 0$ (`modAngle_one`, `rem_mod_alpha_one`), and proves Lemma S6 for all $\theta \in \mathbb{R}$ and $\alpha \in [0, 1]$ (`lem_mod`).
