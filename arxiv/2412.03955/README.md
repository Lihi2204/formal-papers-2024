# Utilizing Redundancies in Qubit Hilbert Space to Reduce Entangling Gate Counts in the Unitary Vibrational Coupled-Cluster Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michal Szczepanik and Emil Zak, *"Utilizing redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary Vibrational Coupled-Cluster Method"* (`arXiv:2412.03955v1`), built on `Mathlib`, `Cslib`, and `CslibFrontier` in `namespace Papers.arxiv_2412_03955`.

## Source & Attribution

- **Title**: *Utilizing redundancies in Qubit Hilbert Space to reduce entangling gate counts in the Unitary Vibrational Coupled-Cluster Method*
- **Author(s)**: Michal Szczepanik, Emil Zak
- **Copyright**: Copyright © 2024 Michal Szczepanik, Emil Zak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03955 (`arXiv:2412.03955v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, quantum circuit constructions, subspace-equivalence theorems, Pauli-string decompositions, CNOT and fault-tolerant Toffoli gate-count formulas, asymptotic reduction limits, Total Variation Distance identities, and noiseless Trotterized UVCCSDT circuit equivalences in Sections 2–5 and Appendix A of `arXiv:2412.03955v1` (`main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Empirical noisy-emulator and Quantinuum H1-1 hardware sampling measurements (`main.tex:473-522`, Figures 3–4) are experimental benchmarks outside formal proof scope; the Total Variation Distance metric (`main.tex:482`) and exact noiseless state/TVD equivalence for Systems S-6 and S-8 (`main.tex:485-490`, Appendix A) are formalized in full.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2412_03955.Defs` | Direct (unary) vibrational encoding, `3^m`-dimensional physical subspace (`IsPhysicalBitstring`, `physicalSubspace`), UVCC cluster unitarity (eq. (2)), `m`-excitation unitary (eqs. (6), (8)–(10)), elementary gates (`pauliY`, `phaseS`, `phaseSdg`, `phaseTdg`, `ryGate`), `multiControlledRY`, circuit adjoints, and `cnotCount`. |
| `Papers.arxiv_2412_03955.Procedure` | 3-CNOT relative-phase Toffoli (`rtofCircuit`), 4-CNOT 3-qubit gate `S_j` (`sGateCircuit`, eq. (14) and its six basis transformations in eqs. (15)–(17)), `(4m - 3)`-CNOT basis transformation `U_m` (`basisTransformCircuit`, eqs. (13), (18), (19)), main subspace equivalence theorem (`proposedUnitary_eval_eq_on_physicalSubspace`, eq. (12)), full-space equality for `m = 1`, and strict unphysical discrepancy for `m ≥ 2`. |
| `Papers.arxiv_2412_03955.Circuits` | Recursive `2^k`-CNOT decomposition of uniformly controlled and multi-controlled `RY` rotations (`ucrCircuit`, `multiControlledRYCircuit`), complete `(8m - 6) + 2^m`-CNOT proposed circuit (`proposedFullCircuit`), and complete `2(2m - 1) + 2^(2m - 1)`-CNOT Givens-rotation circuit (`givensBasisCircuit`, `givensFullCircuit`, eq. (11)). |
| `Papers.arxiv_2412_03955.PauliDecomposition` | Exact single-qubit ladder identities `|0⟩⟨1| = (1/2)(X + iY)` and `|1⟩⟨0| = (1/2)(X - iY)`, expansion of `excitationGen m` into `2^(2m - 1)` pairwise-commuting Pauli strings (`oddYStrings`), zero-Trotter-error product factorization (`excitationUnitary_eq_noncommProd_pauliExp`), and explicit `4^m (2m - 1)`-CNOT circuit (`expMethodCircuit`). |
| `Papers.arxiv_2412_03955.CostAnalysis` | Table 1 and Table 2 gate counts wired to verified circuit CNOT counts, strict savings for `A ≥ 1`, 50% large-`A` and `2/7` Khattar–Gidney asymptotic reduction limits, fault-tolerant Toffoli/RTOF counts, and formal consistency notes for Table 1 and the Toffoli slope. |
| `Papers.arxiv_2412_03955.SystemsAndTVD` | Total Variation Distance `supTVD` proved equal to `Cslib.Probability.PMF.dist`, multi-mode register embedding via `finSigmaFinEquiv`, subspace preservation and Trotterized UVCCSDT equivalence (`supTVD = 0`), benchmark systems S-6 (`![2, 2, 2]`) and S-8 (`![2, 2, 4]`) with Appendix A angles, and a non-degenerate joint non-vacuity witness at `m = 3`. |
| `Papers.arxiv_2412_03955` | Root re-export module importing all six submodules. |

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2, eq. (1) (`main.tex:311-313`) | Direct (unary) encoding & multi-mode physical basis count `∏ i, d i` | `unaryBitstring`, `unaryKet`, `orthonormal_unaryKet`, `IsMultiModeUnary`, `card_multiModeUnary` |
| Section 2 (`main.tex:369, 407`) | Active-mode `3^m`-dimensional physical subspace inside `4^m`-dim space | `IsPhysicalBitstring`, `physicalSubspace`, `card_physicalBitstrings`, `card_allBitstrings` |
| Section 2, eq. (2) (`main.tex:317`) | Unitarity of `exp (T - Tᴴ)` | `exp_sub_conjTranspose_mem_unitaryGroup` |
| Section 2, eqs. (6), (8)–(10) (`main.tex:336-361`) | `m`-excitation unitary & 2D rotation action on `|g_m⟩`, `|e_m⟩`, `|l⟩` | `excitationUnitary`, `excitationUnitary_apply_ground`, `excitationUnitary_apply_excited`, `excitationUnitary_apply_orth` |
| Section 2 (`main.tex:344, 429`) | Pauli ladder identity, `2^(2m-1)` commuting terms, `4^m(2m-1)` CNOTs | `ket0Bra1_eq_pauli`, `card_oddYStrings`, `excitationGen_eq_sum_oddYStrings`, `excitationUnitary_eq_noncommProd_pauliExp`, `expMethodCircuit_matrix`, `cnotCount_expMethodCircuit` |
| Section 2, eq. (11) (`main.tex:364-367`) | Givens decomposition (`2m-1` base CNOTs, global `4^m`-dim exactness) | `givensBasisCircuit`, `cnotCount_givensBasisCircuit`, `givensFullCircuit`, `givensFullCircuit_matrix`, `cnotCount_givensFullCircuit` |
| Section 3, eqs. (14)–(17) (`main.tex:386-406`, Fig. 1) | 3-CNOT `RTOF`, 4-CNOT `S_j`, and all six basis transformations | `rtofCircuit`, `cnotCount_rtofCircuit`, `sGateCircuit`, `cnotCount_sGateCircuit`, `sGate_eval_00_0`, `sGate_eval_00_1`, `sGate_eval_01_0`, `sGate_eval_01_1`, `sGate_eval_10_0`, `sGate_eval_10_1` |
| Section 3, eqs. (13), (18), (19) (`main.tex:382, 409-415`) | `(4m - 3)`-CNOT basis transform `U_m` and images of `|g_m⟩`, `|e_m⟩` | `basisTransformCircuit`, `cnotCount_basisTransformCircuit`, `basisTransform_eval_ground`, `basisTransform_eval_excited`, `oddQubits_basisTransformBits_iff` |
| Section 3, eq. (12) (`main.tex:369, 376, 416`) | Main subspace equivalence on `physicalSubspace m` & strict `m ≥ 2` restriction | `proposedUnitary_eval_eq_on_physicalSubspace`, `proposedFullCircuit_eval_eq_on_physicalSubspace`, `cnotCount_proposedFullCircuit`, `proposedUnitary_eq_excitationUnitary_one`, `proposedUnitary_ne_excitationUnitary_of_two_le` |
| Section 4, Table 1 (`main.tex:428-444`) | Exponential-cost CNOT formulas, values for `m = 1..4`, hierarchy, vanishing ratio | `expMethodCNOT_table1`, `givensExpCNOT_values`, `proposedExpCNOT_values`, `proposedExpCNOT_lt_givensExpCNOT`, `givensExpCNOT_lt_expMethodCNOT`, `tendsto_proposedExpCNOT_div_givensExpCNOT` |
| Section 4, Table 2 (`main.tex:446-464`) | Ancilla-assisted linear CNOT formulas (`TOF`, `RTOF`, `A=2, B=3`), strict savings, `50%` & `2/7` limits | `givensLinearCNOT_tof`, `proposedLinearCNOT_tof`, `givensLinearCNOT_rtof`, `proposedLinearCNOT_rtof`, `givensLinearCNOT_khattarGidney`, `proposedLinearCNOT_khattarGidney`, `proposedLinearCNOT_lt_givensLinearCNOT_rtof`, `tendsto_tof_slope_ratio`, `tendsto_rtof_slope_ratio`, `tendsto_khattarGidney_reduction` |
| Section 4 (`main.tex:466-467`) | Fault-tolerant Toffoli/RTOF gate count and dominance for `A ≥ 2` | `givensToffoliCount_eq`, `proposedToffoliCount_eq`, `proposedToffoliCount_lt_givensToffoliCount` |
| Section 5 & Appendix A (`main.tex:482-542`) | TVD identity (`supTVD = dist`), Trotterized UVCCSDT equivalence, Systems S-6 & S-8, non-vacuity witness | `supTVD_eq_cslib_dist`, `uvccProposedCircuit_eval_eq_givens`, `uvccProposedCircuit_supTVD_eq_zero`, `systemS6_dimensions`, `systemS8_dimensions`, `s6UVCCSDT_correct_and_cnot_savings`, `s8UVCCSDT_correct_and_cnot_savings`, `nonvacuity_witness_m3` |

## Formalization Notes

Three minor notational and arithmetic discrepancies in the compiled preprint (`arXiv:2412.03955v1`) were identified and resolved during formalization, each accompanied by a compiling theorem proved under standard Lean axioms:

1. **Gate-ordering convention in eq. (14) (`main.tex:386`)**: Equation (14) writes `S_j = CX(q_{2j+1}, q_{2j}) RTOF({q_0, q_{2j}}, q_{2j+1})` in left-to-right circuit order (applying `CX` first and `RTOF` second), whereas eq. (12) (`main.tex:376`) writes matrix factors in right-to-left operator order. Under left-to-right circuit order (`sGateCircuit`), all six displayed identities in eqs. (15)–(17) (`main.tex:399-405`) and eqs. (18)–(19) hold verbatim. If eq. (14) is instead evaluated in right-to-left operator order (`sGateReversedCircuit`, applying `RTOF` first and `CX` second), it maps `|01⟩_j |1⟩_0 ↦ -i |10⟩_j |1⟩_0 ≠ -i |11⟩_j |1⟩_0`, as verified in `Papers.arxiv_2412_03955.sGateReversed_eval_01_1` and `Papers.arxiv_2412_03955.sGateReversed_ne_expected_01_1`.
2. **Row-offset inconsistency between `m = 1, 2, 3` and `m = 4` in Table 1 (`main.tex:432-444`)**: Combining the stated base CNOT counts (`2(2m - 1)` for Givens, `8m - 6` for this work, `main.tex:429`) with a `2^n`-CNOT `n`-controlled rotation (`main.tex:431, 442`) yields additive totals `(4, 14, 42, 142)` for Givens and `(4, 14, 26, 42)` for this work at `m = 1, 2, 3, 4` (`givensExpCNOT_values`, `proposedExpCNOT_values`). Allowing a 1-CNOT boundary cancellation (matching the cited 13 CNOTs for `m = 2` in Nam et al. 2020) gives `(3, 13, 41, 141)` and `(3, 13, 25, 41)` (`table1_one_cnot_cancelled_values`). Table 1 prints `(3, 13, 41, 142)` and `(3, 13, 25, 42)`, applying the `-1` cancellation to rows `m = 1, 2, 3` but not to row `m = 4`. Theorems `Papers.arxiv_2412_03955.table1_givens_no_uniform_offset` and `Papers.arxiv_2412_03955.table1_proposed_no_uniform_offset` prove that no uniform constant offset `c : ℤ` reconciles all four printed rows simultaneously.
3. **Fault-tolerant Toffoli gate-count slope (`main.tex:467`)**: In the fault-tolerant comparison (`main.tex:467`, which also cites eq. (11) instead of eq. (12)), the proposed circuit uses two `C^{m-1}X` gates (contributing `2 (A (m - 1) - B)` Toffoli gates) plus `m - 1` `RTOF` gates in `U_m` and `m - 1` `RTOF` gates in `U_m†` (contributing `2 (m - 1)` `RTOF` gates). Summing these gives `2 (A + 1) m - 2 A - 2 B - 2` (`proposedToffoliCount_eq`), with leading slope `2 (A + 1)` rather than the printed `2 (A + 2)` (`Papers.arxiv_2412_03955.proposedToffoliCount_ne_paper_formula`). The true slope `2 (A + 1)` is strictly better than the printed expression: it matches Givens (`4 A m`) at `A = 1` and strictly reduces total Toffoli/RTOF gates for every `A ≥ 2, m ≥ 2` (`proposedToffoliCount_lt_givensToffoliCount`).

## Upstream Libraries Reused

- **`CslibFrontier`**: `Cslib.Quantum.Qubits`, `unitaryEquiv`, `Gate`, `PlacedGate`, `place`, `splitEquiv`, `Circuit`, `Circuit.matrix`, `Circuit.eval`, `Circuit.run`, `Circuit.measure`, `Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.phaseT`, `ket`, `measure`, `measureProb`, `sum_smul_ket`, `pauliX`, `pauliZ`.
- **`Cslib`**: `Cslib.Probability.PMF.dist`, `Cslib.Probability.PMF.dist_eq`, `Cslib.Probability.PMF.dist_le_one`.
- **`Mathlib`**: `Matrix.unitaryGroup`, `NormedSpace.exp`, `Matrix.exp_conjTranspose`, `Matrix.exp_sum_of_commute`, `finSigmaFinEquiv`, `EuclideanSpace`, `Real.cos`/`Real.sin`, `Filter.Tendsto`.
