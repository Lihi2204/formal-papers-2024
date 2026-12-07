# Pauli Quantum Computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$ (`arXiv:2412.03109`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"* (`arXiv:2412.03109`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$*
- **Author(s)**: Zhong-Xia Shang
- **Copyright**: Copyright © 2024 Zhong-Xia Shang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03109 (`arXiv:2412.03109v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live in `namespace Papers.arxiv_2412_03109` and are exported via `Papers/arxiv_2412_03109.lean`.

| Module | Paper Coverage (`main.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 2.1–2.4 (`main.tex:59-162`) | `vectorize`, `IsDensityMatrix`, `IsNDME`, `BlockDiagChannel`, `IsCBE`, `bellCircuit`, `pqcMap`, `pauliEncode`, `IsPQCOp`, `isPQCOp_iff` |
| `Measurement.lean` | Section 2.5 & Eq. `\label{hle}` (`main.tex:164-184, 212-213`) | `trace_pauliXPow_mul`, `trace_swap_expectation`, `trace_pauliX_pauliXPow_mul_ndme`, `trace_neg_pauliY_pauliXPow_mul_ndme`, `purification_expect_pauliX`, `purification_expect_neg_pauliY` |
| `GammaBound.lean` | **Theorem 1** & Appendix C (`main.tex:220-227, 470-494`) | `hadamardN_mul_pauliXPow_mul_hadamardN`, `theorem_gamma_upper_bound`, `isNDME_optimalNDME`, `gammaBound_bounds_of_norm_eq_one`, `eta_le_inv_sqrt_two_of_hadamard` |
| `Gates.lean` | Appendix A1 universal gates (`main.tex:300-406`) | `placeBlockDiagChannel`, `hadamardChannel`, `hSHChannel`, `hTHChannel`, `hCnotHChannel`, `isPQCOp_hadamardChannel`, `isPQCOp_hSHChannel`, `isPQCOp_hTHChannel`, `isPQCOp_hCnotHChannel`, `eta_le_one_hCnotH` |
| `PauliGates.lean` | Appendix A1 Pauli gates (`main.tex:408-468`) | `pauliXChannelProj`, `pauliYChannelProj`, `pauliZChannelProj`, `SinglePauli`, `SignedPauli`, `SignedPauli.isPQCOp_toChannel`, `pauliXChannelId`, `pauliYChannelId`, `pauliZChannelId` |
| `Lindblad.lean` | Section 3.1 Part 1 (`main.tex:190-205`) | `lindbladian`, `pqcPauliHamiltonian`, `pqcJumpOp`, `pqcLindbladian`, `pqcLindbladEvolve`, `isDensityMatrix_pqcLindbladEvolve`, `hasDerivAt_pqcMap_of_lindblad`, `pqcMap_pqcLindbladEvolve`, `tendsto_pqcMap_frustrated` |
| `StabilizerCoherence.lean` | Section 3.1 Part 2 (`main.tex:205`) | `stabilizerProjector`, `exp_commuting_pauli_eq_prod`, `tendsto_pqcMap_frustrationFree`, `finrank_stabilizerGroundSubspace`, `coherenceObservable`, `hasDerivAt_trace_coherenceObservable_eq_zero`, `hasDerivAt_trace_pauliX_coherence_eq_zero` |
| `QAE.lean` | BHMT QAE foundation (`main.tex:210-217, 234-238`) | `groverIterate`, `qaeState`, `qaeProb`, `qaeEstimate`, `qaeProb_eq_dirichlet`, `bhmt_amplitude_estimation` |
| `AmplitudeEstimation.lean` | Section 3.2 & **Theorem 2** (`main.tex:207-239`) | `pqcUniversalGateSet`, `hadamardGateCount`, `compilePQCChannel`, `isPQCOp_compilePQCChannel`, `stinespringPurification`, `exists_local_unitary_dilation`, `theorem_amplitude_estimation`, `theorem_amplitude_estimation_isBigO` |
| `PauliSearch.lean` | Section 3.3 Part 1 & Appendix B (`main.tex:242-280, 495-537`) | `groverOracle`, `IsPauliSearchOracle`, `probeState`, `searchChannelI`, `searchChannelX`, `pauliSearchOracle`, `isPQCOp_pauliSearchOracle`, `partialTraceLeft_controlled_pauliSearchOracle`, `xBasisPOVM`, `searchOutcomeProb_eq`, `sum_searchOutcomeProb_orth_eq`, `pauli_stabilizes_logical_codewords`, `xBasisUnitary_mulVec_logicalX_plusStateAnc`, `search_independence_prob_gt_quarter` |
| `PauliSearchSolver.lean` | Section 3.3 Part 2 & **Theorem 3** (`main.tex:272-283`) | `logicalX_comm_iff`, `solveLinearSystemF2`, `solveLinearSystemF2_eq_some_of_trivial_kernel`, `sum_searchSampleProb_fail_le`, `theorem_pauli_search`, `theorem_pauli_search_high_prob`, `theorem_pauli_search_appendixB`, `pauliSearchQueryCount_isBigO`, `pauliSearchBitOps_isBigO` |
| `Witnesses.lean` | Non-degenerate ($n = 2$) joint witnesses | `witness_theorem1_gamma_bound`, `witness_section31_stabilizer_lindblad`, `witness_section31_frustrated_lindblad`, `witness_theorem2_amplitude_estimation`, `witness_theorem3_pauli_search` |

## Upstream Reuse (`Mathlib`, `Cslib`, `CslibFrontier`)

This formalization builds directly on canonical upstream quantum-computing and linear-algebra carriers without duplicating them:

- `CslibFrontier.Foundations.Quantum.Fourier` (`Cslib.Quantum.qft`, `qft_apply_eq_exp`, `sqrt_inv_mul_sqrt_inv`) for the Quantum Fourier Transform inside BHMT QAE (`QAE.lean`).
- `CslibFrontier.Computability.Circuit.Quantum.Basic` & `PhaseGates` & `GateMatrix` (`Cslib.Quantum.Circuit`, `PlacedGate`, `Gate`, `Gate.hadamard`, `Gate.phaseT`, `Gate.cnot`, `Gate.hadamardMatrix`, `Circuit.matrix`, `Circuit.IsOver`) for universal quantum circuits and gate placement (`Gates.lean`, `AmplitudeEstimation.lean`, `PauliSearch.lean`).
- `CslibFrontier.Foundations.Quantum.POVM.Density` & `POVM` (`Cslib.Quantum.POVM`, `POVM.basis`, `POVM.comap`, `POVM.densityProb`, `densityConj`) for the $(n+1)$-qubit $X$-basis projective measurement (`PauliSearch.lean`).
- `CslibFrontier.Foundations.Quantum.Hadamard` (`Cslib.Quantum.hadamardTransform`) for $H^{\otimes n}$ (`Defs.lean`).
- `CslibFrontier.Foundations.Data.BitString.Parity.DotProduct` (`card_dotProduct_eq_false`) and `CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles` (`signVal`) for $\mathbb{F}_2$ bitstring parity and Walsh–Hadamard orthogonality (`Defs.lean`, `GammaBound.lean`, `PauliSearch.lean`).
- `Mathlib.Analysis.Normed.Algebra.MatrixExponential`, `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Analysis.InnerProductSpace.Projection.Basic`, and `Mathlib.Analysis.Asymptotics.Defs`.

## Formalization Notes

All nine items below refer to compiled equations in `main.tex` (`arXiv:2412.03109`). In every case, the paper's main theorems and physical conclusions remain completely valid; we record each literal expression discrepancy alongside its sharp repaired formulation (and compiling counterexample theorems under standard Lean axioms).

1. **Vectorization normalization factor (`main.tex:70-71`)**:
   In the row-major vectorization convention $\mathcal{V}[O] = \sum_{i,j} o_{ij}|i\rangle|j\rangle$, the unit-normalized maximally entangled state $|\Omega\rangle = 2^{-n/2}\sum_i |i\rangle|i\rangle$ satisfies $(O \otimes I_n)|\Omega\rangle = 2^{-n/2}\mathcal{V}[O]$, so $\mathcal{V}[O] = 2^{n/2}(O \otimes I_n)|\Omega\rangle$ (the display at `main.tex:70` omits the $2^{n/2}$ factor when $|\Omega\rangle$ is unit-normalized). Formalized in `Papers.arxiv_2412_03109.vectorize_eq_sqrt_card_mul_kronecker_maxEntangled`.

2. **Pauli–Bell correspondence for $Y$ (`main.tex:79`, Eq. `\label{PBC}`)**:
   With $Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$, row-major vectorization yields $\mathcal{V}[Y] = -i\sqrt{2}|\Psi^-\rangle = -i(|01\rangle - |10\rangle)$, whereas the rightmost expression at `main.tex:79` writes $|0\rangle|1\rangle - |1\rangle|0\rangle$ without the factor $-i$. Witnessed by `Papers.arxiv_2412_03109.vectorize_pauliY_ne_ket01_sub_ket10` and proved in `Papers.arxiv_2412_03109.vectorize_pauliY_eq_neg_I_sqrt_two_bellPsiMinus`.

3. **Sign of the Pauli-$Y$ amplitude measurement (`main.tex:179, 213`, Eqs. `\label{ampp}`)**:
   Because $\langle 0|Y|1\rangle = -i$ and $\langle 1|Y|0\rangle = +i$, for any $\gamma$-NDME $\rho_S$ of $S(\psi) = 2^{-n/2}\sum_\alpha c_\alpha Q_\alpha$ we have
   $$\mathrm{Tr}((Y \otimes Q_\alpha)\rho_S) = -2^{n/2+1}\gamma\,\mathrm{Im}[c_\alpha]$$
   rather than $+2^{n/2+1}\gamma\,\mathrm{Im}[c_\alpha]$ (equivalently, measuring $(-Y) \otimes Q_\alpha$ yields the positive sign $+2^{n/2+1}\gamma\,\mathrm{Im}[c_\alpha]$). Witnessed by `Papers.arxiv_2412_03109.pauliY_measurement_sign_counterexample` and proved sharply in `Papers.arxiv_2412_03109.trace_pauliY_pauliXPow_mul_ndme`, `Papers.arxiv_2412_03109.trace_neg_pauliY_pauliXPow_mul_ndme`, and `Papers.arxiv_2412_03109.purification_expect_neg_pauliY`.

4. **Hermiticity condition for steady $X \otimes O$ stabilizer coherence (`main.tex:205`)**:
   For a ground-subspace state $|\psi_O\rangle$ and $O = S(\psi_O)$, the Lindbladian preserves the Hermitianized coherence observable $M_O = |0\rangle\langle 1| \otimes O + |1\rangle\langle 0| \otimes O^\dagger$ for every trajectory (`Papers.arxiv_2412_03109.hasDerivAt_trace_coherenceObservable_eq_zero`), which coincides with $X \otimes O$ whenever $O = O^\dagger$ (i.e., real computational-basis amplitudes; `Papers.arxiv_2412_03109.hasDerivAt_trace_pauliX_coherence_eq_zero`). When $O$ is not Hermitian, $X \otimes O$ itself need not be steady: for $n = 1$, $H_p = -Y$, and $|\psi_O\rangle = \frac{1}{\sqrt{2}}(|0\rangle + i|1\rangle)$, there is a valid density matrix $\rho_0$ with $\mathrm{Tr}(\mathcal{L}[\rho_0](X \otimes S(\psi_O))) \neq 0$, witnessed by `Papers.arxiv_2412_03109.nonHermitian_coherence_not_steady`.

5. **Off-target expectation $\mathrm{Tr}((X \otimes Q_\alpha)\rho_{\mathrm{out}})$ in Pauli searching (`main.tex:263`)**:
   Since the off-diagonal block of $\rho_{\mathrm{out}}$ in Eq. `\label{oott}` contains only $2^{-(n+2)}Q_x$ (with all $\alpha \neq x$ canceled), for $\alpha \neq x$ the exact expectation is $\mathrm{Tr}((X \otimes Q_\alpha)\rho_{\mathrm{out}}) = 0$ rather than $-1/2$ as mentioned in passing at `main.tex:263`. Witnessed by `Papers.arxiv_2412_03109.searchRhoOut_off_target_ne_neg_half` and proved in `Papers.arxiv_2412_03109.trace_pauliX_pauliXPow_mul_searchRhoOut`.

6. **Complex conjugation on the lower-block Kraus operators for $H S_g H$ and $H T H$ (`main.tex:330-367`, Appendix A1)**:
   In the CBE equation $\sum_i K_i \otimes L_i^* = \eta\,U_B^{\dagger}(F_0 \otimes V)U_B$, the lower block $L_i$ enters with complex conjugation $L_i^*$. Writing $H S_g H$ and $H T H$ directly in $L_i$ (as in `main.tex:330-367`) implements their adjoints $H S_g^\dagger H$ and $H T^\dagger H$ instead, witnessed by `Papers.arxiv_2412_03109.paperHSHChannel_implements_adjoint` and `Papers.arxiv_2412_03109.paperHTHChannel_implements_adjoint`. Conjugating $L_i$ yields optimal 2-Kraus $\eta = 1$ channels for $H S_g H$ and $H T H$ (`Papers.arxiv_2412_03109.isPQCOp_hSHChannel`, `Papers.arxiv_2412_03109.isPQCOp_hTHChannel`).

7. **Appendix A1 channel for $(H \otimes H)\mathrm{CNOT}(H \otimes H)$ (`main.tex:377-405`)**:
   The 8 Kraus operators listed literally at `main.tex:377-405` satisfy $\sum_{i=1}^8 K_i (I \otimes I) L_i^\dagger = 0$, annihilating the identity Pauli operator and therefore failing to implement $(H \otimes H)\mathrm{CNOT}(H \otimes H)$ for any $\eta > 0$, witnessed by `Papers.arxiv_2412_03109.paperHCnotHChannel_annihilates_identity`. The formalization provides an explicit 4-Kraus $\eta = 1$ block-diagonal channel `hCnotHChannel` achieving optimal $\eta = 1$ (`Papers.arxiv_2412_03109.isPQCOp_hCnotHChannel`, `Papers.arxiv_2412_03109.eta_le_one_hCnotH`), which also strengthens the local dilation ancilla budget in Section 3.2 to $\le 4$ Kraus operators for every gate in $\{H, S_g, T, \mathrm{CNOT}\}$.

8. **Appendix A1 $F_0 = |0\rangle\langle 0|$ channels for Pauli $Y$ and $Z$ (`main.tex:423-446`)**:
   The literal 2-Kraus formulas for $Y$ (`main.tex:423-433`) and $Z$ (`main.tex:436-446`) with $F_0 = |0\rangle\langle 0|$ produce target matrices different from $Y$ and $Z$ (`Papers.arxiv_2412_03109.paperPauliYChannelProj_counterexample`, `Papers.arxiv_2412_03109.paperPauliZChannelProj_counterexample`). Repaired optimal 2-Kraus $\eta = 1$ channels are proved in `Papers.arxiv_2412_03109.isPQCOp_pauliYChannelProj` and `Papers.arxiv_2412_03109.isPQCOp_pauliZChannelProj`, alongside the exact single-Kraus $F_0 = I$ channels `pauliXChannelId`, `pauliYChannelId`, `pauliZChannelId`.

9. **Appendix C display typos (`main.tex:476, 491`)**:
   At `main.tex:476`, $\mathcal{PQC}[|-\rangle\langle -|] = |-\rangle \neq |+\rangle$ (`Papers.arxiv_2412_03109.pqcMap_pureState_minusState1`, `Papers.arxiv_2412_03109.pqcMap_pureState_minusState1_ne_plusState1`). At `main.tex:491` (Eq. `\label{ppppp}`), the middle geometric-mean term $\sum_\alpha \sqrt{p_{0,\alpha} p_{1,\alpha}}$ in the AM–GM inequality carries a stray factor of $\gamma$; the sharp proof in `Papers.arxiv_2412_03109.theorem_gamma_upper_bound` derives $\gamma \le \gamma_S$ cleanly without it.
