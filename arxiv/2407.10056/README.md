# Formalization of *A Quantum Automatic Tool for Finding Impossible Differentials*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li, and Li Yang,
*"A Quantum Automatic Tool for Finding Impossible Differentials"* (`arXiv:2407.10056`), built
unconditionally under standard Lean axioms using canonical carriers from `Mathlib`, `Cslib`, and
`CslibFrontier`.

## Source & Attribution

- **Title**: *A Quantum Automatic Tool for Finding Impossible Differentials*
- **Author(s)**: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li, Li Yang
- **Copyright**: Copyright © 2024 Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li, Li Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10056 (`arXiv:2407.10056v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2407_10056` across the six modules in
`Papers/arxiv_2407_10056/`:

- **`Papers/arxiv_2407_10056/Defs.lean`** — Core definitions: coherent XOR query unitaries,
  Simon's promise (`simonPromise`, referencing `Cslib.QueryComplexity.SimonPromise`), relaxed
  parameter `simonEpsilon`, linear structures (`IsLinearStructure`, `linearStructureSpace`,
  `linearStructureSubmodule`), the `FindStruct` quantum state pipeline and sampling distributions
  (`findStructTheta`, `findStructPostState`, `findStructDeferredState`, `findStructOutputDist`),
  iterated and general round-dependent block ciphers (`IteratedBlockCipher`, `RoundBlockCipher`),
  probability-1 and impossible differentials (`IsProbOneDiff`, `IsImpoDiff`), truncated
  differentials (`TruncatedDiff`, referencing `Cslib.BitString.PartialAssignment`), and the
  output distributions of `FindImpoDiff` and `FindImpoDiff2`.
- **`Papers/arxiv_2407_10056/SimonFindStruct.lean`** — Fourier orthogonality (Kaplan et al.
  Lemma 1), exact single-sample orthogonality probabilities (`simon_orth_prob_eq`,
  `findStruct_orth_prob_eq`), Step 5 post-measurement state (Eq. 4) and deferred-measurement
  equivalence (`findStructSubroutineDist_eq_step5_step6`), Theorem 1 (`theorem_1_simon_relaxed`),
  Theorem 2 (`theorem_2_findStruct_subset`, `theorem_2_findStruct_prob`), and the exponential-decay
  condition `c > 3 / (1 - e₀)` (`two_mul_half_one_add_pow_lt_one`).
- **`Papers/arxiv_2407_10056/ImpossibleDiff.lean`** — Exact inversion invariance
  `θ(P⁻¹) = θ(P)` (`findStructTheta_keyedPermInvAsFun`), miss-in-the-middle soundness and
  unconditional completeness, reduced `2n`-unknown linear system equivalence
  (`reduced_linear_system_equiv`), Theorem 3 (`theorem_3_findImpoDiff_split`,
  `theorem_3_findImpoDiff_all_splits`, plus general round-dependent variants), truncated
  differential characterizations (`truncatedContradict_iff_disjoint`, `truncatedDiffProb_eq_one_iff`,
  `isImpoDiff_of_probOneTruncatedDiff`), and repaired Theorem 4 under `cipherBarThetaSym`
  (`theorem_4_findImpoDiff2_iter`, `theorem_4_findImpoDiff2_all`) with completeness
  (`findImpoDiff2_all_complete`).
- **`Papers/arxiv_2407_10056/CircuitComplexity.lean`** — Concrete `Cslib.Quantum.Circuit`
  implementations of Simon's subroutine (`simonCircuit`) and the `FindStruct` subroutine
  (`findStructCircuit`) built from `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`, and
  `Cslib.Quantum.xorQuery`, semantic correctness (`simonCircuit_run_apply`,
  `findStructCircuit_run_apply`), exact per-subroutine Hadamard, elementary CNOT, and oracle query
  counts, and the Section 3.3, Section 4.2, and Table 1 sum identities.
- **`Papers/arxiv_2407_10056/CompositeCircuits.lean`** — Concrete composite multi-split
  `Cslib.Quantum.Circuit` implementations of Simon's full algorithm (`simonAlgorithmCircuit`),
  `FindImpoDiff` (`findImpoDiffCircuit`), and `FindImpoDiff2` (`findImpoDiff2Circuit`), with
  every Section 2.2, Section 3.3, Section 4.2, and Table 1 Hadamard, elementary CNOT, oracle
  query, and oracle gate cost identity proved directly on the composite circuit objects.
- **`Papers/arxiv_2407_10056/ExamplesAndCounterexamples.lean`** — Concrete counterexamples
  supporting the formalization notes on literal Theorem 4 (`theorem_4_literal_counterexample`,
  `theorem_4_all_literal_counterexample`) and simultaneous all-splits Theorem 3
  (`theorem_3_all_splits_counterexample`), together with unconditional non-degenerate witnesses
  for Theorems 1–4 (`witness_theorem_1_simon_relaxed`, `witness_theorem_2_findStruct`,
  `witness_theorem_3_findImpoDiff`, `witness_theorem_4_findImpoDiff2`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2407_10056.*`) |
| --- | --- |
| Eq. (1) Quantum XOR oracle (`main.tex:116`) | `xorOracleUnitary`, `simonOracleGate`, `findStructOracleGate` |
| Simon's promise & subroutine (`main.tex:125-160`, Fig. 1) | `simonPromise`, `simonDeferredState`, `simonCircuit`, `simonAlgorithmCircuit`, `simonCircuit_run_apply`, `simonCircuit_hadamard_count`, `simonCircuit_oracle_count`, `simonAlgorithmCircuit_hadamard_count`, `simonAlgorithmCircuit_oracle_count` |
| Theorem 1 (`main.tex:163-168`) | `simonEpsilon`, `simon_orth_prob_eq`, `theorem_1_simon_relaxed` |
| Definition 1 & linear structure space `L_F` (`main.tex:172-185`) | `IsLinearStructureDuad`, `IsLinearStructure`, `linearStructureSpace`, `linearStructureSubmodule` |
| Algorithm `FindStruct`, Eq. (3)–(6) (`main.tex:193-253`, Fig. 2) | `findStructG`, `findStructPostState_apply`, `findStructSubroutineDist_eq_step5_step6`, `findStructTheta`, `findStructOutputDist`, `findStructCircuit`, `findStructCircuit_run_apply`, `findStructCircuit_hadamard_count`, `findStructCircuit_cnot_count`, `findStructCircuit_oracle_count` |
| Kaplan et al. Lemma 1 & Eq. (A2) (`main.tex:708-727`) | `half_sum_signVal_orthogonal`, `half_sum_signVal_pairDot_orthogonal`, `findStruct_orth_prob_eq` |
| Theorem 2 & exponential decay (`main.tex:255-261`, `main.tex:623-736`) | `theorem_2_findStruct_subset`, `theorem_2_findStruct_prob`, `two_mul_half_one_add_pow_lt_one` |
| Impossible differentials & miss-in-the-middle (`main.tex:267-305`, Fig. 3) | `RoundBlockCipher`, `IteratedBlockCipher`, `IsProbOneDiff`, `IsImpoDiff`, `mem_linearStructureSpace_zero_key_iff`, `isImpoDiff_of_probOneDiff` |
| Algorithm `FindImpoDiff` & Theorem 3 (`main.tex:307-366`) | `cipherTheta`, `cipherSplitTheta`, `findStructTheta_keyedPermInvAsFun`, `findImpoDiffSplitDist`, `findImpoDiffAllDist`, `theorem_3_findImpoDiff_split`, `theorem_3_findImpoDiff_all_splits`, `theorem_3_findImpoDiff_split_general`, `theorem_3_findImpoDiff_all_splits_general`, `findImpoDiff_split_complete`, `findImpoDiff_all_complete` |
| Section 3.3 & Table 1 complexity of `FindImpoDiff` (`main.tex:368-413`, `main.tex:561`) | `reduced_linear_system_equiv`, `findImpoDiff_qubits`, `findImpoDiffCircuit`, `findImpoDiffCircuit_hadamard_count`, `findImpoDiffCircuit_cnot_count`, `findImpoDiffCircuit_oracle_count`, `findImpoDiffCircuit_oracle_cost`, `findImpoDiff_hadamard_count`, `findImpoDiff_cnot_count`, `findImpoDiff_oracle_cost`, `findImpoDiff_classical_cost` |
| Truncated differentials (`main.tex:424-445`, Fig. 4) | `TruncatedDiff`, `truncatedSet`, `TruncatedContradict`, `truncatedContradict_iff_disjoint`, `truncatedDiffProb`, `truncatedDiffProb_eq_one_iff`, `IsProbOneTruncatedDiff`, `isImpoDiff_of_probOneTruncatedDiff`, `isImpoDiff_of_component_probOneDiff` |
| Algorithm `FindImpoDiff2` & repaired Theorem 4 (`main.tex:447-513`) | `componentFun`, `componentInvFun`, `cipherBarTheta`, `cipherBarThetaSym`, `findImpoDiff2IterDist`, `findImpoDiff2AllDist`, `theorem_4_findImpoDiff2_iter`, `theorem_4_findImpoDiff2_all`, `findImpoDiff2_all_complete` |
| Section 4.2 & Table 1 complexity of `FindImpoDiff2` (`main.tex:515-566`) | `findImpoDiff2_qubits`, `findImpoDiff2Circuit`, `findImpoDiff2Circuit_hadamard_count`, `findImpoDiff2Circuit_cnot_count`, `findImpoDiff2Circuit_oracle_count`, `findImpoDiff2Circuit_oracle_cost`, `findImpoDiff2_hadamard_count`, `findImpoDiff2_cnot_count`, `findImpoDiff2_oracle_cost` |

## Formalization Notes

During formalization of `arXiv:2407.10056`, two subtleties emerged in the probability bounds of
Theorems 3 and 4; both admit sharp repairs proved in `ImpossibleDiff.lean` and concrete
counterexamples proved under standard Lean axioms in `ExamplesAndCounterexamples.lean`.

1. **Theorem 4 (`main.tex:501`, `main.tex:510-511`, `arXiv:2407.10056`)**:
   In Algorithm `FindImpoDiff`, the full-block parameter satisfies the exact inversion symmetry
   `θ(P⁻¹) = θ(P)` (proved in `findStructTheta_keyedPermInvAsFun`), so bounding the forward
   subciphers `E⁽ᵗ⁾` automatically bounds their inverses `(E⁽ᵗ⁾)⁻¹`. In Section 4.1, however,
   the parameter `Θ̄(E⁽ʳ⁾) = max_{1 ≤ t ≤ r - 1, 1 ≤ i ≤ n} θ(E⁽ᵗ⁾[i])` (`cipherBarTheta`,
   `main.tex:501`) bounds only the forward 1-bit component functions `E⁽ᵗ⁾[i]`, whereas Algorithm
   `FindImpoDiff2` executes `FindStruct` on the inverse component functions `(E⁽ʳ²⁾)⁻¹[i]`. For
   individual bit components, `max_i θ(P⁻¹[i])` can strictly exceed `max_i θ(P[i])`. Specifically,
   `counterexampleThm4Cipher` is a 2-round, 5-bit, 1-key-bit iterated block cipher whose forward
   components all have degree at most 2 (`cipherBarTheta counterexampleThm4Cipher ≤ 1 / 2`,
   `cipherBarTheta_counterexampleThm4_le`), while inverse component `i = 1` is cubic and attains
   match probability `3 / 4` on a non-linear-structure duad. At `e₀ = 1 / 2` and
   `c = 7 > 3 / (1 - e₀) = 6`, both the single-iteration probability
   (`Papers.arxiv_2407_10056.theorem_4_literal_counterexample`) and the full-algorithm
   probability (`Papers.arxiv_2407_10056.theorem_4_all_literal_counterexample`) are strictly
   smaller than the literal bound `1 - 2(2((1 + e₀)/2)^c)^{n + m + 1}`. Replacing
   `cipherBarTheta` with the symmetric component parameter `cipherBarThetaSym` (bounding both
   forward prefix components `E⁽ʳ¹⁾[i]` and inverse suffix components `(E⁽ʳ²⁾)⁻¹[i]`) yields the
   sharp repaired bounds `theorem_4_findImpoDiff2_iter` (per `(r₁, i)` iteration, exact factor `2`)
   and `theorem_4_findImpoDiff2_all` (simultaneous across all `n(r - 1)` iterations, union-bound
   factor `2n(r - 1)`).

2. **Theorem 3 (`main.tex:359-361`, `arXiv:2407.10056`)**:
   For each fixed split `1 ≤ r₁ ≤ r - 1` of an iterated cipher satisfying `Θ(E⁽ʳ⁾) ≤ e₀` (and in
   particular for all `r = 2` ciphers), the exact probability bound
   `1 - 2(2((1 + e₀)/2)^c)^{2n + m}` holds verbatim (`theorem_3_findImpoDiff_split`, with
   general round-dependent version `theorem_3_findImpoDiff_split_general` under
   `cipherSplitTheta`). When quantifying simultaneously over the union of outputs from all `r - 1`
   independent splits (`findImpoDiffAllDist`), a union-bound factor `(r - 1)` is required:
   `1 - 2(r - 1)(2((1 + e₀)/2)^c)^{2n + m}` (`theorem_3_findImpoDiff_all_splits` and
   `theorem_3_findImpoDiff_all_splits_general`). As proved in
   `Papers.arxiv_2407_10056.theorem_3_all_splits_counterexample`, the `2K`-round 3-bit Toffoli
   involution cipher `involutionCipher3 K` satisfies `cipherTheta (involutionCipher3 K) ≤ 1 / 2`
   for all `K ≥ 1`, yet at `c = 7 > 3 / (1 - 1 / 2) = 6` and sufficiently large `K`, its
   simultaneous soundness probability drops strictly below the unscaled single-split expression
   `1 - 2(2((1 + 1 / 2)/2)^7)^{2 * 3 + 1}`.
