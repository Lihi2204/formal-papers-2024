# Amortized Stabilizer Rényi Entropy of Quantum Dynamics (`arXiv:2409.06659v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Amortized Stabilizer Rényi Entropy of Quantum Dynamics"* by
Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan Yu, Zanqiu Shen, and Xin Wang (`arXiv:2409.06659v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`, `admit`, `native_decide`, or custom/megatheorem axioms.

Every compiled mathematical definition, lemma, proposition, theorem, corollary, inline
counterexample, and concrete gate `T`-count lower bound (`CCZ`, `CCR_z(θ)`, `QFT_3`, and
`QFT_4`) in the source paper (`main.tex`) is formally proved in
`namespace Papers.arxiv_2409_06659` (with two minor source-statement repairs documented in
`## Formalization Notes` below). The two numerical optimization/simulation figures (Fig. 1
Riemannian optimization over `R_z(θ)` and Fig. 2 disordered 1D Heisenberg Hamiltonian time
evolution) are empirical numerical evaluations and are not formalized.

## Source & Attribution

- **Title**: *Amortized Stabilizer Rényi Entropy of Quantum Dynamics*
- **Author(s)**: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan Yu, Zanqiu Shen, Xin Wang
- **Copyright**: Copyright © 2024 Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan Yu, Zanqiu Shen, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06659 (`arXiv:2409.06659v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

The formalization builds directly on canonical quantum and mathematical carriers from upstream
libraries:

- **`Cslib.Quantum`** (`Cslib.Foundations.Quantum.Gate`, `State`, `Pauli`, `Entanglement`,
  `BitString`): `Gate`, `Qubits`, `ket`, `pureState`, `unitaryEquiv`, `place`, `maxEntangled`,
  `pauliString`, `pauliXPow`, `pauliZPow`, `signVal`, `Gate.hadamard`, `Gate.phaseT`,
  `Gate.cnot`, `Gate.ofPerm`, `fstBits`, `sndBits`, `append_fstBits_sndBits`.
- **`CslibFrontier`** (`CslibFrontier.Foundations.Quantum.Fourier`): `Cslib.Quantum.qft`
  (directly wrapped by `qftGate n` via the canonical binary equivalence `bitsToZMod n`).
- **`Mathlib`**: `Matrix.PosSemidef`, `Matrix.unitaryGroup`, `EuclideanSpace`, `Real.logb`,
  `ENNReal`, `ENat`, `ZMod`, and finite-dimensional compactness (`isCompact_closedBall`,
  `IsCompact.exists_isMinOn`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2409_06659/Umbrella.lean` | Umbrella re-export and unconditional non-degenerate non-vacuity witnesses (`nonvacuity_magicMeasure_and_tCountDecomp`, `nonvacuity_appendixB_measures_and_decomps`) |
| `Papers/arxiv_2409_06659/Defs.lean` | Pure states (`PureState`), tensor products, Hermitian Pauli basis (`hermPauli`), Pauli expectations (`pauliExpect`), `CliffordGroup`, `IsStabilizerState`, `choiState`, standard gates (`phaseS`, `phaseGate`, `sqrtTGate`, `cczGate`, `ccRzGate`) |
| `Papers/arxiv_2409_06659/PauliReduction.lean` | Clifford conjugation of Pauli strings and canonical reduction of any nontrivial Pauli string to `Z_n` (`exists_clifford_conj_eq_pauliZ_last`) |
| `Papers/arxiv_2409_06659/StabilizerTheory.lean` | Pauli-stabilizer cardinality characterization (`isStabilizerState_iff_card_pauli`), finiteness of stabilizer projectors (`finite_stabilizerProjectors`), bipartite stabilizer factorization (`bipartite_stabilizer_factor`), Choi-state Clifford characterization (`isStabilizerState_choi_iff_clifford`) |
| `Papers/arxiv_2409_06659/StabilizerRenyi.lean` | Stabilizer Rényi entropy `stabilizerRenyiEntropy` (`α = 0, 1`, and general `α > 0`), Clifford invariance, additivity, nonnegativity, and faithfulness (`stabilizerRenyiEntropy_eq_zero_iff`) |
| `Papers/arxiv_2409_06659/StabilizerRenyiBounds.lean` | Universal upper bound `M_α((U ⊗ I_m)|φ⟩) - M_α(|φ⟩) ≤ 2n` (`stabilizerRenyiEntropy_actGate_tensor_one_sub_le`), equatorial-state formulas, and `√T` magic-boost witness (`stabilizerRenyiEntropy_two_sqrtT_magic_boost`) |
| `Papers/arxiv_2409_06659/AmortizedMagic.lean` | `MagicMeasure`, `amortizedMagic`, `strictAmortizedMagic`, `amortizedSRE`, `strictAmortizedSRE`, Appendix A lemmas (faithfulness, subadditivity under composition & tensor product, Clifford invariance), disproof & repair of Lemma 5 (`lem:equal_dim`), and Proposition 1 (`prop:SMA_meqn`) |
| `Papers/arxiv_2409_06659/TGate.lean` | Appendix C Lemma 9 (`lem:P4>=0`) and Lemma 10 (`lem:IZgeXY`), and Theorem 2 / Theorem 11 (`thm:amor_magic_T`, `M_2^A(T) = 2 - log_2 3`) |
| `Papers/arxiv_2409_06659/CCZGate.lean` | Appendix D Lemma 12 (`lem:P4096>=0`) and Lemma 13 (`lem:IZgeXY4096`), `CCR_z(θ)` moment formula, and Appendix D Theorem 14 (`M_2^A(CCZ) = 5 - log_2 11`) |
| `Papers/arxiv_2409_06659/TCountBounds.lean` | Clifford+`T` decompositions (`HasTCountDecomp`), `tCount`, Theorem 3 (`thm:Tcount_lowbound`), Corollary 4 (`cor:M2U_Tlowerbound`), `t(CCZ) ≥ 4`, `t(CCR_z(θ)) ≥ 4`, and 1-qubit stabilizer classification |
| `Papers/arxiv_2409_06659/Counterexamples.lean` | Non-subadditivity of nonstabilizing power (`nonstabilizingPower_not_subadditive`, `main.tex:627`) and ancilla necessity for `√T H √T` (`ancilla_necessary_sqrtT_H_sqrtT`, `main.tex:574`) |
| `Papers/arxiv_2409_06659/RobustnessOfMagic.lean` | Robustness of magic (`robustnessOfMagic`, `logRobustnessOfMagic`), attainment, faithfulness, `amortizedLogRoM`, `strictAmortizedLogRoM`, and Proposition 6 (`pro:str_amo_log_RoM`) |
| `Papers/arxiv_2409_06659/StabilizerExtent.lean` | Stabilizer extent (`stabilizerExtent`, `logStabilizerExtent`), attainment, faithfulness, `amortizedLogExtent`, `strictAmortizedLogExtent`, and Proposition 7 (`pro:str_amo_stab_extent`) |
| `Papers/arxiv_2409_06659/StabilizerExtentT.lean` | Exact `ξ(T|+⟩) = (sec(π/8))²`, disproof of the un-logged equality (`amortizedLogExtent_phaseT_ne_sq_sec`), and repaired Appendix B Lemma 8 (`amortizedLogExtent_phaseT_eq`) |
| `Papers/arxiv_2409_06659/QFTBounds.lean` | `qftGate n` wrapping `Cslib.Quantum.qft (2 ^ n)`, exact `R_2(|Φ_{QFT_3}⟩) = 29/128`, `M_2(|Φ_{QFT_3}⟩) = 7 - log_2 29`, and `t(QFT_3) ≥ 6` (`main.tex:636`) |
| `Papers/arxiv_2409_06659/QFT4Bounds.lean` | Exact `R_2(|Φ_{QFT_4}⟩) = (920 + 117 √2)/8192`, `M_2(|Φ_{QFT_4}⟩) = 13 - log_2(920 + 117 √2)`, and `t(QFT_4) ≥ 8` (`main.tex:636`) |

## Main Results (1:1 Source Mapping)

All declarations live in `namespace Papers.arxiv_2409_06659`.

| Paper Reference (`main.tex`) | Lean Declaration(s) | Status |
| --- | --- | --- |
| Preliminaries: Stabilizer Rényi entropy `M_α(|ψ⟩)` (`main.tex:494-525`) | `stabilizerRenyiEntropy`, `stabilizerRenyiEntropy_nonneg`, `stabilizerRenyiEntropy_eq_zero_iff`, `stabilizerRenyiEntropy_actGate_clifford`, `stabilizerRenyiEntropy_tensorState` | Faithful |
| Definition 1: Amortized magic `M^A(U)` & strict `M̃^A(U)` (`main.tex:534-544`) | `MagicMeasure`, `amortizedMagic`, `strictAmortizedMagic` | Faithful |
| Definition 2: Amortized SRE `M_α^A(U)` & strict `M̃_α^A(U)` (`main.tex:561-570`) | `amortizedSRE`, `strictAmortizedSRE`, `ofReal_amortizedSRE_eq_amortizedMagic` | Faithful |
| Inline claim: `√T` prior-magic boost (`main.tex:519-530`) | `stabilizerRenyiEntropy_two_sqrtT_magic_boost`, `stabilizerRenyiEntropy_two_sqrtT_le_of_isStabilizerState` | Faithful |
| Inline claim: Ancilla necessity for `√T H √T` (`main.tex:574`) | `ancilla_necessary_sqrtT_H_sqrtT` | Faithful |
| Proposition 1 (`prop:SMA_meqn`, `main.tex:576-578`) | `strictAmortizedSRE_eq_iSup_2n`, `strictAmortizedSRE_attained` | Faithful |
| Theorem 2 (`thm:amor_magic_T`, `main.tex:597-599, 992-994`) | `thm_amor_magic_T` (`M_2^A(T) = 2 - log_2 3`) | Faithful |
| Theorem 3 (`thm:Tcount_lowbound`, `main.tex:613-615`) | `thm_Tcount_lowbound`, `thm_Tcount_lowbound_decomp` | Faithful |
| Inline claim: Non-subadditivity of `M_2(U)` (`main.tex:625-627`) | `nonstabilizingPower1`, `nonstabilizingPower_not_subadditive` | Faithful |
| Corollary 4 (`cor:M2U_Tlowerbound`, `main.tex:630-632`) | `cor_M2U_Tlowerbound`, `cor_M2U_Tlowerbound_of_decomp`, `cor_M2U_Tlowerbound_natCeil` | Faithful |
| Inline examples: `t(CCZ) ≥ 4`, `t(CCR_z(θ)) ≥ 4`, `t(QFT_3) ≥ 6`, `t(QFT_4) ≥ 8` (`main.tex:636`) | `tCount_cczGate_ge_four`, `tCount_ccRzGate_ge_four`, `tCount_qft3_ge_six`, `tCount_qft4_ge_eight` | Faithful (see note on `QFT_4` typo) |
| Appendix A, Lemma 1 (Faithfulness) (`main.tex:702-709`) | `amortizedMagic_eq_zero_iff`, `amortizedMagic_pos_iff`, `amortizedSRE_eq_zero_iff` | Faithful |
| Appendix A, Lemma 2 (`lem:subadd_comp`, `main.tex:711-739`) | `amortizedMagic_mul_le`, `amortizedSRE_mul_le` | Faithful |
| Appendix A, Lemma 3 (`lem:inv_clif`, `main.tex:741-759`) | `amortizedMagic_clifford_mul`, `amortizedMagic_mul_clifford`, `amortizedMagic_clifford_mul_clifford`, `amortizedSRE_clifford_mul`, `amortizedSRE_mul_clifford` | Faithful |
| Appendix A, Lemma 4 (Subadditivity under tensor product) (`main.tex:761-785`) | `amortizedMagic_tensor_le`, `amortizedSRE_tensor_le` | Faithful |
| Appendix A, Lemma 5 (`lem:equal_dim`, `main.tex:787-792`) | `lem_equal_dim_literal_swapped_false` (disproof), `lem_equal_dim_repaired`, `lem_equal_dim_pad`, `exists_stabilizer_2n_eq` | Repaired (see below) |
| Appendix B, Definitions (Log RoM & amortized log RoM, `main.tex:847-864`) | `robustnessOfMagic`, `logRobustnessOfMagic`, `logRoMMagicMeasure`, `amortizedLogRoM`, `strictAmortizedLogRoM` | Faithful |
| Appendix B, Proposition 6 (`pro:str_amo_log_RoM`, `main.tex:866-878`) | `pro_str_amo_log_RoM`, `strictAmortizedLogRoM_eq_iSup_2n`, `strictAmortizedLogRoM_attained` | Faithful |
| Appendix B, Definitions (Stabilizer extent & amortized log extent, `main.tex:880-898`) | `stabilizerExtent`, `logStabilizerExtent`, `logExtentMagicMeasure`, `amortizedLogExtent`, `strictAmortizedLogExtent` | Faithful |
| Appendix B, Proposition 7 (`pro:str_amo_stab_extent`, `main.tex:900-926`) | `pro_str_amo_stab_extent`, `strictAmortizedLogExtent_eq_iSup_2n`, `strictAmortizedLogExtent_attained` | Faithful |
| Appendix B, Lemma 8 (`T`-gate amortized log extent, `main.tex:928-930`) | `amortizedLogExtent_phaseT_ne_sq_sec` (disproof), `amortizedLogExtent_phaseT_eq`, `stabilizerExtent_phaseT_plusState` | Repaired (see below) |
| Appendix C, Lemma 9 (`lem:P4>=0`, `main.tex:940-961`) | `lem_P4_posSemidef_plus`, `lem_P4_posSemidef_signed` | Faithful |
| Appendix C, Lemma 10 (`lem:IZgeXY`, `main.tex:963-990`) | `lem_IZgeXY`, `lem_IZgeXY_matrix_form` | Faithful |
| Appendix C, Theorem 11 (`M_2^A(T) = 2 - log_2 3`, `main.tex:992-994`) | `thm_amor_magic_T` | Faithful |
| Appendix D, Lemma 12 (`lem:P4096>=0`, `main.tex:1067-1073`) | `lem_P4096_posSemidef` | Faithful |
| Appendix D, Lemma 13 (`lem:IZgeXY4096`, `main.tex:1075-1096`) | `lem_IZgeXY4096` | Faithful |
| Appendix D, Theorem 14 (`M_2^A(CCZ) = 5 - log_2 11`, `main.tex:1098-1100`) | `thm_amor_magic_CCZ` | Faithful |

## Formalization Notes

1. **Quantifier order and dimension notation in Lemma 5 (`lem:equal_dim`, `main.tex:787-792`, `arXiv:2409.06659v1`)**:
   The literal text of Lemma 5 (`lem:equal_dim`) places `∃ |ψ⟩_{AB'} ∈ Stab_{2n}` *before* `∀ |φ⟩_{AB} ∈ Stab_{n+m}` (and writes `I_{2^{n+m}}` in place of `I_{2^m}`). That swapped quantifier order is false even for `n = 1` and `U = T`, as proved by `Papers.arxiv_2409_06659.lem_equal_dim_literal_swapped_false`: no single 2-qubit stabilizer state `|ψ⟩` matches the SRE of `(T ⊗ I_m)|φ⟩` across all `(m, |φ⟩)`. With the intended quantifier order (`∀ m |φ⟩, ∃ |ψ⟩ ∈ Stab_{2n}` with `I_{2^m}`), the lemma holds as `Papers.arxiv_2409_06659.lem_equal_dim_repaired` (and `exists_stabilizer_2n_eq`), directly yielding Proposition 1 (`prop:SMA_meqn`, `strictAmortizedSRE_eq_iSup_2n` and `strictAmortizedSRE_attained`).

2. **Missing `log_2` in the Appendix B `T`-gate Lemma (Lemma 8, `main.tex:928-930`, `arXiv:2409.06659v1`)**:
   The lemma at `main.tex:928-930` states `ξ_log^A(T) = (sec(π/8))²` for the amortized *logarithmic* stabilizer extent `ξ_log^A` defined in `main.tex:886-898`. Because `ξ(T|+⟩) = (sec(π/8))² = 4 - 2√2 ≈ 1.1716` (`stabilizerExtent_phaseT_plusState`), the logarithmic value is `log_2((sec(π/8))²) ≈ 0.2284`, not `(sec(π/8))²`. We formally disprove the un-logged equality in `Papers.arxiv_2409_06659.amortizedLogExtent_phaseT_ne_sq_sec` and prove the repaired statement `amortizedLogExtent Gate.phaseT = Real.logb 2 ((Real.cos (Real.pi / 8))⁻¹ ^ 2)` in `Papers.arxiv_2409_06659.amortizedLogExtent_phaseT_eq`.

3. **Additional conventions & minor typographic notes**:
   - **Faithfulness of `MagicMeasure`**: `main.tex:532` states faithfulness in one direction (`M(|ψ⟩) = 0` for `|ψ⟩ ∈ Stab_n`), while the proof of faithfulness of amortized magic (`main.tex:708`) uses the standard two-sided faithfulness `M(|ψ⟩) = 0 ↔ |ψ⟩ ∈ Stab_n`. `MagicMeasure.eq_zero_iff` encodes this two-sided property, which is satisfied by all three measures in the paper (`sreMagicMeasure`, `logRoMMagicMeasure`, `logExtentMagicMeasure`).
   - **Pauli rotation convention in the nonstabilizing-power counterexample (`main.tex:627` vs. `main.tex:593`)**: `main.tex:593` writes `R_z(θ) = e^{-i θ Z}`, whereas the non-subadditivity counterexample `U_1 = R_z(π) R_x(π/2) R_z(π/10)`, `U_2 = √T` at `main.tex:627` uses the standard half-angle convention `rotZGate θ = e^{-i θ Z / 2}`, `rotXGate θ = e^{-i θ X / 2}` (so `R_z(π)` and `R_x(π/2)` are Clifford and `R_z(π/10) √T` shifts phase by `π/10 + π/8`), under which `nonstabilizingPower_not_subadditive` holds verbatim.
   - **Square-root notation in Proposition 7 (`pro:str_amo_stab_extent`, `main.tex:905-917`)**: The displayed derivation omits the square/square-root between `∑ |c_i|` and `ξ = (∑ |c_i|)²` in intermediate lines; the final multiplicative inequality `ξ((U ⊗ I_m)|ψ⟩) ≤ ξ(|ψ⟩) · ξ((U ⊗ I_n)|φ*⟩)` (`stabilizerExtent_actGate_tensor_one_le`) and Proposition 7 (`pro_str_amo_stab_extent`) hold as stated.
   - **Typo in `QFT_4` display (`main.tex:636`)**: The sentence at `main.tex:636` repeats `QFT_3` in the second inequality ("`t(QFT_3) ≥ 6` and `t(QFT_3) ≥ 8` ... for `QFT_3` and `QFT_4`, respectively"); both `tCount_qft3_ge_six` and `tCount_qft4_ge_eight` are proved for `qftGate 3` and `qftGate 4`, respectively.
