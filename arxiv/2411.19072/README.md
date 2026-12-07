# Shallow Quantum Scalar Products with Phase Information (`arXiv:2411.19072v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lila Cadi Tazi, David Muñoz Ramo, and Alex J. W. Thom, *Shallow Quantum Scalar Products with Phase Information* (`arXiv:2411.19072v1`, `main.tex`).

## Formalization Scope

All compiled mathematical definitions, circuit constructions, Born-rule probability identities, scalar-product recovery formulas, explicit CSWAP CNOT decompositions, separable product-state preparation results, and resource-scaling statements in `main.tex` (up to `\end{document}`) are formalized inside `namespace Papers.arxiv_2411_19072` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Two minor statement discrepancies in the compiled source text—the bra-ket order in the middle equality of Eq. (6) (`main.tex:238, 240`) and the missing complex conjugation on `a_0` in Eqs. (11)–(15) (`main.tex:298-329`)—are documented in `## Formalization Notes`, shown not to hold as stated via counterexample theorems (`oneControl_eq6_middle_refuted`, `zeroControl_eq11_refuted`, `zeroControl_eq12_refuted`, `zeroControl_eq15_refuted`), and proved in amended form (`oneControl_prob_false`, `oneControl_prob_true`, `zeroControl_prob_false`, `zeroControl_prob_true`, `zeroControl_real_diff`, `zeroControl_imag_diff`, `zeroControl_scalar_product_recovery`).

The source file `main.tex` contains `%`-commented draft appendix lines (`422–482`) excluded from LaTeX compilation; only compiled text is formalized. Figures `figures/operator_comparison.pdf` (`fig:gates_counts`, `main.tex:381-387`) and `figures/quantum_resources_comparison.pdf` (`fig:resource`, `main.tex:389-394`) report empirical IBM Heron (`{cz, rz, sx, x}`) compilation counts and `depth × qubit_count` values for `n ∈ {2, 4, 6, 8, 10, 12}` rather than general theorems (the `fig:gates_counts` caption notes that a constant cost of two additional `X` gates for the one-control test is omitted from that plot, and Section 3.4 notes crossover above `n = 4`).

## Formalization Notes

All formalizations are checked against the compiled LaTeX source `main.tex` (`arXiv:2411.19072v1`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Both discrepancies documented below are minor, locally repairable conjugation/bra-ket-order slips; sharp amended statements and full downstream recovery theorems are proved in [`ControlReducedTests.lean`](Papers/arxiv_2411_19072/ControlReducedTests.lean) and [`SeparableStatesAndComparison.lean`](Papers/arxiv_2411_19072/SeparableStatesAndComparison.lean).

### 1. Bra-ket order in the middle equality of Eq. (6)

- **Source location**: `main.tex:238, 240` (`arXiv:2411.19072v1`, Section 3.1, Eq. (6)).
- **Note**: Line 232 defines `b_0 = ⟨0...00 | B⟩` (`⟪ketZero n, B⟫_ℂ` in Lean's conjugate-linear-first inner product). Equations (6) on lines 238 and 240 write:
  - `p(0) = 1/2 + (1/2) Re(⟨B | A⟩ ⟨B | 0⟩) = 1/2 + (1/2) Re(⟨B | A⟩ b_0)`
  - `p(1) = 1/2 - (1/2) Re(⟨B | A⟩ ⟨B | 0⟩) = 1/2 - (1/2) Re(⟨B | A⟩ b_0)`
  Because `⟨B | 0⟩ = conj(⟨0 | B⟩) = conj(b_0)`, the middle expression `1/2 ± (1/2) Re(⟨B | A⟩ ⟨B | 0⟩)` disagrees with both the initial state norm `(1/4) (⟨0|⊗⟨B| ± ⟨B|⊗⟨A|)(|0⟩⊗|B⟩ ± |B⟩⊗|A⟩)` and the rightmost expression `1/2 ± (1/2) Re(⟨B | A⟩ b_0)` whenever `Im(b_0) ≠ 0` and `Im(⟨B | A⟩) ≠ 0` contribute unequally to the real part. Notice that the outer equality `p(0) = 1/2 + (1/2) Re(⟨B | A⟩ b_0)` and Eqs. (7)–(10) (`main.tex:245-273`) are completely sound.
- **Formal counterexample (`standard Lean axioms`)**: `Papers.arxiv_2411_19072.oneControl_eq6_middle_refuted` (`ControlReducedTests.lean`), taking `n = 1`, `U_A = I`, and `U_B = X S H` (`b_0 = i / √2 ≠ 0`, `p(0) = 3/4 ≠ 1/4` and `p(1) = 1/4 ≠ 3/4`).
- **Formalization**: Replace `⟨B | 0⟩` by `⟨0 | B⟩ = b_0` in the middle equality of Eq. (6); proved in `Papers.arxiv_2411_19072.oneControl_prob_false` and `Papers.arxiv_2411_19072.oneControl_prob_true`.

### 2. Missing conjugation on `a_0` in zero-control interference and recovery (Eqs. (11)–(15))

- **Source location**: `main.tex:298-329` (`arXiv:2411.19072v1`, Section 3.2, Eqs. (11)–(15)).
- **Note**: With `a_0 = e + i f = ⟨0^⊗n | A⟩` and `b_0 = c + i d = ⟨0^⊗n | B⟩`, Eqs. (11)–(12) write `R = Re(⟨B | A⟩ a_0 b_0)` and `I = Im(⟨B | A⟩ a_0 b_0)`, and Eqs. (14)–(15) set `g = e c - f d`, `h = e d + f c` and claim `⟨B | A⟩ = (g R + h I) / (|a_0|² |b_0|²) + i (g I - h R) / (|a_0|² |b_0|²)`.
  Evaluating the zero-control circuit prior to the final Hadamard gate produces the interference state `(1/√2)(|0⟩ ⊗ |B⟩|A⟩|0⟩^⊗n + |1⟩ ⊗ |A⟩|0⟩^⊗n|B⟩)`. Taking the inner product of the two three-register branches yields
  `⟨B | A⟩ ⟨A | 0^⊗n⟩ ⟨0^⊗n | B⟩ = ⟨B | A⟩ conj(a_0) b_0`,
  rather than `⟨B | A⟩ a_0 b_0`. Expanding `conj(a_0) b_0 = (e - i f)(c + i d) = g' + i h'` therefore requires `g' = e c + f d` and `h' = e d - f c` instead of `g = e c - f d` and `h = e d + f c`. The un-conjugated formulas coincide with the true values when `a_0 ∈ ℝ` (`f = 0`) or under special phase alignments, and fail in general when `Im(a_0) ≠ 0`.
- **Formal counterexamples (`standard Lean axioms`)**:
  - `Papers.arxiv_2411_19072.zeroControl_eq11_refuted` (`n = 1`, `U_A = X S H`, `U_B = I`, showing `R = 1/2 ≠ -1/2`).
  - `Papers.arxiv_2411_19072.zeroControl_eq12_refuted` (`n = 1`, `U_A = H S H`, `U_B = I`, showing `I = 0 ≠ 1/2`).
  - `Papers.arxiv_2411_19072.zeroControl_eq15_refuted` (`n = 1`, `U_A = X S H`, `U_B = I`, showing Eq. (15) with `g, h` fails for `⟨B | A⟩ = i / √2`).
- **Formalization**: Replace `a_0` by `conj(a_0)` in Eqs. (11)–(12) and replace `g, h` by `g' = e c + f d`, `h' = e d - f c` in Eqs. (14)–(15); proved in full generality in `Papers.arxiv_2411_19072.zeroControl_prob_false`, `zeroControl_prob_true`, `zeroControl_real_diff`, `zeroControl_imag_diff`, and `zeroControl_scalar_product_recovery`.

## Source & Attribution

- **Title**: *Shallow Quantum Scalar Products with Phase Information*
- **Author(s)**: Lila Cadi Tazi, David Muñoz Ramo, Alex J. W. Thom
- **Copyright**: Copyright © 2024 Lila Cadi Tazi, David Muñoz Ramo, Alex J. W. Thom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19072 (`arXiv:2411.19072v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2411_19072.lean`](Papers/arxiv_2411_19072/) — top-level module importing all nine components below.
- [`SingleQubitGates.lean`](Papers/arxiv_2411_19072/SingleQubitGates.lean) — `ketZero`, `ket0`, `ket1`, and single-qubit unitaries `hadamardGate`, `sGate`, `sDagGate`, `xGate`.
- [`BipartiteRegisters.lean`](Papers/arxiv_2411_19072/BipartiteRegisters.lean) — `splitFinAdd`, `tensorQubit`, `onLeft`, `onRight`, `ctrl1`, `ctrl0`, and the `0`-control conjugation identity `zeroControl_eq_conj_pauliX`.
- [`RegisterSwaps.lean`](Papers/arxiv_2411_19072/RegisterSwaps.lean) — two- and three-register swaps `swapReg`, `cswap12`, `swapReg12`, `swapReg13`, `cswap12Three`, `zeroCswap13Three`.
- [`BornMeasurements.lean`](Papers/arxiv_2411_19072/BornMeasurements.lean) — Born-rule projective measurements (`ancillaZMeas`, `ancillaZProb`, `compBasisMeas`, `compBasisProb`), Hadamard interference probabilities (`interference_prob_false`, `interference_prob_true`, `interference_prob_diff`, `interference_prob_imag_diff`), and general Hilbert-space tensor lifts (`hadamardOnTensor`, `sDagOnTensor`, `ctrlTensor`, `ancillaZMeasTensor`, `ancillaZProbTensor`).
- [`SingleQubitLift.lean`](Papers/arxiv_2411_19072/SingleQubitLift.lean) — single-qubit `tGate` / `tDagGate` and multi-qubit single-site unitary lifting `applyAt`.
- [`FredkinDecomposition.lean`](Papers/arxiv_2411_19072/FredkinDecomposition.lean) — universal `{CX, H, T, T†, X}` circuit semantics (`CliffordTGate`, `cliffordTCircuitUnitary`, `cliffordTCountCX`), 6-CNOT Toffoli decomposition (`toffoliOp_eq_six_cnot_clifford_t`), 8-CNOT Fredkin decomposition (`qubitCSwap_eq_cnot_toffoli_cnot`, `qubitCSwap_eq_eight_cnot_clifford_t`), `8 * n`-CNOT CSWAP decomposition (`cswap12_eq_cliffordTCircuit`), and `16 * n`-CNOT zero-control swap decomposition (`zeroControlSwaps_eq_cliffordTCircuit`).
- [`ExistingTests.lean`](Papers/arxiv_2411_19072/ExistingTests.lean) — Section 2 SWAP test, Vacuum test, general and scalar-product Hadamard tests, and Overlap Estimation Algorithm (OEA).
- [`ControlReducedTests.lean`](Papers/arxiv_2411_19072/ControlReducedTests.lean) — Section 3.1–3.3 one-control test, zero-control test (with adjusted formulations and counterexample disproofs), and arbitrary-bitstring projection (`zeroCnotBitMaskCircuit`, `oneControlProjCircuit`, `exists_bitstring_inner_ne_zero`).
- [`SeparableStatesAndComparison.lean`](Papers/arxiv_2411_19072/SeparableStatesAndComparison.lean) — Section 3.4 separable state preparation (`tensorPowState`, `tensorPowUnitary`, `tensorPowUnitary_ketZero`, `finMulCommEquiv`, `oneControl_separable_recovery`), Section 4 qubit/CNOT-count scaling (`controlReduced_comparison_summary`), and the joint `n = 2` intended-domain witness (`joint_n2_scalar_product_recovery`).

## Mathematical Overview & Source Correspondence

| Section / Item (`main.tex`) | Content | Key Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1) (`106–111`) | Normalized `n`-qubit states `U_A \|0⟩^⊗n = \|A⟩`, `U_B \|0⟩^⊗n = \|B⟩`, overlap `⟨B\|A⟩` | `ketZero`, `isNormalizedState_ketZero`, `IsNormalizedState.map_linearIsometryEquiv` |
| Sec. 2.1, `fig:stest`, Eq. (2) (`115–138`) | SWAP test probabilities `p(0), p(1)`, `p(0) - p(1) = \|⟨B\|A⟩\|²`, `8n` CNOTs for CSWAP, phase insensitivity | `swapTestCircuit`, `swapTest_prob_false`, `swapTest_prob_true`, `swapTest_eq_norm_sq`, `swapTestCircuit_eq_norm_sq`, `swapTest_cswap_cnot_count`, `swapTest_phase_insensitive` |
| Sec. 2.2, `fig:Vacuum_Test` (`140–153`) | Vacuum test applying `U_B† U_A` and measuring `\|0⟩^⊗n` | `vacuumTestCircuit`, `vacuumTest_inner_ketZero`, `vacuumTest_prob_ketZero` |
| Sec. 2.3, `fig:htest`, Eqs. (3)–(4) (`155–185`) | General Hadamard test for `U : H ≃ₗᵢ[ℂ] H`, real and imaginary parts (`H S†`), Born-PMF bridge | `hadamardTestCircuit`, `hadamardTestImagCircuit`, `hadamardTest_prob_false_operator`, `hadamardTest_prob_true_operator`, `hadamardTest_prob_diff`, `hadamardTest_imag_prob_diff`, `hadamardTest_bornPMF_prob_operator`, `hadamardTest_bornPMF_prob_diff` |
| Sec. 2.3, `fig:ScalarProd_H_Test`, Eq. (5) (`186–209`) | Scalar-product Hadamard test using `U_B† U_A` | `scalarProdHadamardCircuit`, `scalarProdHadamardImagCircuit`, `scalarProdHadamard_real_eq`, `scalarProdHadamard_imag_eq` |
| Sec. 2.4 (`211–213`) | Overlap Estimation Algorithm (OEA) preparing `(1/√2)(\|0⟩\|A⟩ + \|1⟩\|B⟩)` | `oeaStatePrep`, `oeaCircuit`, `oeaImagCircuit`, `oeaStatePrep_ketZero`, `oea_real_eq`, `oea_imag_eq` |
| Sec. 3.1, `fig:one-control`, `fig:Im one-control`, Eqs. (6)–(10) (`217–280`) | One-control test (`2n + 1` qubits, `C₁(U_A)` + `CSWAP`), classical `b₀ = ⟨0^⊗n\|B⟩ ≠ 0` post-processing, middle Eq. (6) counterexample | `oneControlCircuit`, `oneControlImagCircuit`, `oneControl_prob_false`, `oneControl_prob_true`, `oneControl_real_diff`, `oneControl_imag_diff`, `oneControl_scalar_product_recovery`, `oneControl_eq6_middle_refuted` |
| Sec. 3.2, `fig:zero-control`, Eqs. (11)–(15) (`282–333`) | Zero-control test (`3n + 1` qubits, `16n` CNOTs via `0`-control `X`-conjugation), repaired conjugation `⟨B\|A⟩ a₀* b₀`, disproofs of Eqs. (11), (12), (14)–(15) | `zeroControlCircuit`, `zeroControlImagCircuit`, `zeroControl_prob_false`, `zeroControl_prob_true`, `zeroControl_real_diff`, `zeroControl_imag_diff`, `zeroControl_scalar_product_recovery`, `zeroControlSwaps_eq_cliffordTCircuit`, `zeroControl_eq11_refuted`, `zeroControl_eq12_refuted`, `zeroControl_eq15_refuted` |
| Sec. 3.3, `fig:one-control-arbitrary-projection` (`334–352`) | Arbitrary computational-basis projection `\|s⟩` via `0`-CNOT bitmask and existence of `b_s ≠ 0` | `xorMaskOp`, `zeroCnotBitMaskCircuit`, `zeroCnotBitMaskCircuit_eq_ctrl0_xorMask`, `oneControlProjCircuit`, `oneControlProjImagCircuit`, `oneControlProj_real_diff`, `oneControlProj_imag_diff`, `oneControlProj_scalar_product_recovery`, `exists_bitstring_inner_ne_zero` |
| Sec. 3.4, `fig:uA_sep`, Eq. (16) (`362–377`) | Separable product state `\|A⟩ = ⊗^p (U_a \|0⟩^⊗k)` and integration with one-control test | `tensorPowState`, `tensorPowUnitary`, `inner_tensorPowState`, `tensorPowUnitary_ketZero`, `finMulCommEquiv`, `tensorPowUnitaryMulComm_ketZero`, `oneControl_separable_recovery` |
| Sec. 4 (`409–413`) | Qubit counts (`n+1, 2n+1, 3n+1`), Hilbert dimensions, CSWAP CNOT costs (`8n, 16n`), and joint `n = 2` non-vacuity | `finrank_qubitSpace`, `hadamardTest_finrank`, `oneControl_finrank`, `zeroControl_finrank`, `controlReduced_comparison_summary`, `witnessUA`, `witnessUB`, `witnessUB_not_separable`, `joint_n2_scalar_product_recovery` |

### Contextual Literature & Empirical Notes

- Section 2.3 (`main.tex:205-208`) cites external gate-compilation upper bounds (Möttönen et al. for controlled unitary `2`-qubit gate blowup, Krol et al. for `6×` CNOT overhead, and Yuan et al. for ancilla-assisted state preparation) as motivation; Section 3.4 (`main.tex:358-360`) references variational/quantum-Shannon compilation benchmarks (`Blunt2023`, `Benedetti2021`, `shende_synthesis_2006`). These external compilation bounds and empirical plots (`fig:gates_counts`, `fig:resource`) are contextual background outside the paper's formal mathematical derivations.
- Section 3.1 (`main.tex:232`) notes estimating `b_0` by computational-basis measurement of `|B⟩` or by running the one-control test with `|A⟩ = |0⟩^{⊗n}` (note that when `|A⟩ = |0⟩^{⊗n}`, `R = Re(⟨B|0⟩ b_0) = |b_0|²` and `I = 0`, which recovers `|b_0|` just as a computational-basis measurement does, whereas complex phases of `a_0, b_0` must be known classically or calibrated relative to a reference phase).
