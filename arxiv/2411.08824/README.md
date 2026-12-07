# Formalization of *Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, symmetry properties, Algorithm 1 (*Factoring out Semi-Symmetries*), theoretical correctness analysis (Proposition and multi-step iteration), and the 6-qubit Maximum Clique proof-of-concept example (Table I and Figure 2) from `arXiv:2411.08824`, verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical quantum-circuit transpilation plots on randomly sampled graphs (Section V and Appendix Table II) are computational experiments rather than theorems and are outside the formal proof scope.

## Source & Attribution

- **Title**: *Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries*
- **Author(s)**: Jonas Nüßlein, Leo Sünkel, Jonas Stein, Tobias Rohe, Daniëlle Schuman, Claudia Linnhoff-Popien, Sebastian Feld
- **Copyright**: Copyright © 2024 Jonas Nüßlein, Leo Sünkel, Jonas Stein, Tobias Rohe, Daniëlle Schuman, Claudia Linnhoff-Popien, Sebastian Feld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08824 (`arXiv:2411.08824v1`); arXiv:2411.08824
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2411_08824` and are re-exported by `Papers/arxiv_2411_08824.lean`:

- **`Papers/arxiv_2411_08824/Defs.lean`** — QUBO Hamiltonian Eq. (1) (`quboEnergy`, `quboEnergy_eq_dotProduct_upperTri`), global optimality (`IsOptimalSolution`, `exists_optimalSolution`), coupling/CNOT counts (`couplingCount`, `cnotCount`), `ℓ₁` penalty weights (`totalAbsWeight`, `fullAbsWeight`), bit-flip and qubit-permutation symmetries (`HasBitFlipSymmetry`, `IsQubitPermSymmetric`), conflicting qubits (`IsConflicting`, Definition 1), and semi-symmetries (`IsSemiSymmetric`, `commonCouplings`, Definition 2).
- **`Papers/arxiv_2411_08824/Symmetries.lean`** — Max-Cut QUBO bit-flip symmetry and last-qubit reduction preserving the energy spectrum and optima (Section III.A), qubit-permutation energy invariance (Section III.B), and the Maximum Clique QUBO encoding with clique optimality and non-edge conflict theorems (Section II.C).
- **`Papers/arxiv_2411_08824/Algorithm.lean`** — Algorithm 1 components (`negRowSum`, `conflictPairs`, `getMostSymPair`, `enhance`, `factorLoop`, `factorSemiSymmetries`), soundness of `getConflictList` (`mem_conflictPairs_isConflicting`), exact conflict characterization (`isConflicting_iff_exact`), master energy-delta identity (`quboEnergy_enhance`), and exact coupling-count reduction (`couplingCount_enhance`, `couplingCount_enhance_lt`).
- **`Papers/arxiv_2411_08824/Correctness.lean`** — All eight cases of the Proposition proof (`enhance_case1`–`enhance_case8`), general and exact-weight single-step Propositions (`proposition_single_step`, `enhance_preserves_optimal`, `proposition_main`, `proposition_main_fullAbsWeight`), full multi-step correctness of Algorithm 1 (`factorSemiSymmetries_correct`), multi-step valid-solution energy preservation for QUBOs with nonnegative off-diagonal couplings (`factorSemiSymmetries_preserves_valid_of_nonneg_offDiag`), and the counterexample for omitting `k ∉ {i, j}` in `getMostSymQubits` (`literal_syms_including_ij_counterexample`).
- **`Papers/arxiv_2411_08824/ProofOfConcept.lean`** — Complete formal verification of the 6-qubit Maximum Clique graph (Figure 1, `pocGraph`), Table I left (`pocMatrix`, 9 couplings) and right (`pocModMatrix 3`, 8 couplings, `pocModMatrix_three_table1_right`), unique semi-symmetry `(1, 4)` with common couplings `{0, 2, 5}` (`pocMatrix_unique_semiSymmetry`, `pocMatrix_getMostSymPair`), complete `z = 3` and `z = 9` energy-landscape verification (Figure 2 / Section IV.C: `poc_optimal_unique`, `poc_z3_invalid_decreases`, `poc_z3_preserves_global_optimum`, `poc_z9_preserves_all_energies`), joint non-vacuity witness (`headline_nonvacuity_witness`), and the counterexample for literal overwriting `Q_{i,j} = 2 * z` (`literal_overwrite_counterexample`).

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_08824.*`) |
| :--- | :--- |
| Section II.A, Eq. (1) (`main.tex:98`) | `quboEnergy`, `quboEnergy_eq_dotProduct_upperTri` |
| Section II.C, Maximum Clique QUBO (`main.tex:120`) | `maxCliqueQubo`, `quboEnergy_maxCliqueQubo`, `maxCliqueQubo_optimal_isClique` |
| Section III.A, Bit-flip symmetry & Max-Cut (`main.tex:175-187`) | `HasBitFlipSymmetry`, `maxCutQubo`, `hasBitFlipSymmetry_maxCutQubo`, `reduceLastQubit_preserves_spectrum`, `reduceLastQubit_preserves_optimal` |
| Section III.B, Qubit-permutation symmetry (`main.tex:190-195`) | `IsQubitPermSymmetric`, `quboEnergy_swap_of_isQubitPermSymmetric` |
| Section IV, Definition 1 (`main.tex:212-214`) | `IsConflicting`, `isConflicting_iff_exact`, `isConflicting_not_both_true_of_optimal` |
| Section IV, Algorithm 1 (`main.tex:217-280`) | `conflictPairs`, `mem_conflictPairs_isConflicting`, `getMostSymPair`, `enhance`, `quboEnergy_enhance`, `couplingCount_enhance`, `factorSemiSymmetries` |
| Section IV, Definition 2 (`main.tex:283-289`) | `IsSemiSymmetric`, `commonCouplings`, `isSemiSymmetric_iff_card_commonCouplings` |
| Section IV.A & Table I (`main.tex:298-347`) | `pocGraph`, `pocMatrix`, `pocMatrix_couplingCount`, `pocMatrix_unique_semiSymmetry`, `pocModMatrix`, `pocModMatrix_three_table1_right`, `pocModMatrix_three_couplingCount` |
| Section IV.B, Proposition & 8-case proof (`main.tex:355-388`) | `enhance_case1`–`enhance_case8`, `proposition_single_step`, `proposition_main`, `proposition_main_fullAbsWeight`, `factorSemiSymmetries_correct`, `factorSemiSymmetries_preserves_valid_of_nonneg_offDiag` |
| Section IV.C & Figure 2 (`main.tex:321, 391-395`) | `pocOptVec`, `poc_optimal_unique`, `poc_z3_invalid_decreases`, `poc_z3_preserves_global_optimum`, `poc_z9_preserves_all_energies` |

## Formalization Notes

1. **Additive update `Q_{i,j} = Q_{i,j} + 2z` in `enhance` (`main.tex:270` vs. `main.tex:339, 380-383`, `arXiv:2411.08824`)**: Line `main.tex:270` of the Algorithm 1 pseudocode writes `Q_{i,j} = 2 \cdot z` (overwriting the existing coupling `Q_{i,j}`), whereas Table I (right) at `main.tex:339` has entry `(2, 5) = 9 = 3 + 2 \cdot 3 = Q_{2,5} + 2z` (for `Q_{2,5} = 3, z = 3`), and Cases 7 and 8 of the Proposition proof (`main.tex:380, 383`) add `+2z` on top of the original energy `E` (matching the penalty polynomial `z (x_i + x_j - x_a)²`). As verified in `Papers.arxiv_2411_08824.literal_overwrite_counterexample`, literal overwriting produces `(2, 5) = 6 ≠ 9` on `pocMatrix` at `z = 3` and decreases the energy of the invalid vector `(1, 1, 1, 0, 1, 1)` (with `x_a = 1`) from `16` to `13` at `z = 9`, contravening the Figure 2 landscape property (`main.tex:321`) and Case 8 (`main.tex:383`). The formalization implements the additive update `Q_{i,j} + 2z` used in Table I and the proof.
2. **Excluding `k ∈ {i, j}` in `getMostSymQubits` (`main.tex:254` vs. `main.tex:286`, `arXiv:2411.08824`)**: Definition 2 (`main.tex:286`) explicitly restricts the common-coupling set `U` to `\{1..n\} \setminus \{i, j\}`, whereas pseudocode line `main.tex:254` writes `k ∈ [1..n]` without excluding `i` and `j`. As verified in `Papers.arxiv_2411_08824.literal_syms_including_ij_counterexample`, a symmetric `3 × 3` matrix with `Q_{0,0} = Q_{0,1} = Q_{1,1} = 5` has `(0, 1) ∈ conflictPairs Q` and `Q_{0,k} = Q_{1,k} ≠ 0` for all `k ∈ {0, 1, 2}`, so including `k ∈ {i, j}` would misclassify a 1-element common coupling set as size 3 and overwrite the gadget diagonal/pair entries inside `enhance`. The formalization enforces `k ∉ {i, j}` in `commonCouplings` and `getMostSymPair`, matching Definition 2.
3. **Clarified conventions and minor typographic corrections (`arXiv:2411.08824`)**:
   - The QUBO Hamiltonian Eq. (1) (`main.tex:98`) sums over `i ≤ j` for a symmetric matrix `Q` (`quboEnergy Q x = xᵀ (upperTri Q) x`, matching Table I and the algebra of Cases 1–8).
   - Case 6 (`main.tex:377`) is labeled `x_i = 0, x_j = 1, x_a = 0` ("analogous to case 4"), a typographical slip for `x_a = 1`; `enhance_case6` formalizes `x_i = 0, x_j = 1, x_a = 1`.
   - In Cases 2–4 and 7–8 (`main.tex:365-383`), the proof writes `\sum_{k \in syms} Q_{i,k}` suppressing the binary factors `x_k ∈ {0, 1}`; `quboEnergy_enhance` retains the exact factor `boolToReal (x k)`, for which the same bound `|\sum_{k \in syms} Q_{i,k} x_k| ≤ \sum_{k \in syms} |Q_{i,k}| ≤ z` holds.
   - For multi-step execution (`factorSemiSymmetries`), global optimal solutions and global energy non-decrease are preserved unconditionally for every symmetric `Q` (`factorSemiSymmetries_correct`, terminating in at most `min numAncillas (n / 2)` iterations), and all `Q`-valid solutions preserve their exact best-ancilla energy whenever all off-diagonal entries of `Q` are nonnegative (`factorSemiSymmetries_preserves_valid_of_nonneg_offDiag`, covering all five benchmark problems in Section II).
