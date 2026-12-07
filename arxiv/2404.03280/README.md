# Faster and Shorter Synthesis of Hamiltonian Simulation Circuits (`arXiv:2404.03280`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timothée Goubault de Brugière and Simon Martiel,
*Faster and shorter synthesis of Hamiltonian simulation circuits* (`arXiv:2404.03280`).

## Overview

The paper introduces greedy heuristics for synthesizing **Pauli networks** and **ordered Pauli
networks** over the Clifford gate set `{CNOT, √X, H}` to compile sequences of multi-qubit Pauli
rotations arising in Hamiltonian simulation circuits:

1. **Background & Pauli Networks (Section 2)**: `n`-qubit Pauli operators `𝒫⁺ₙ`, `𝒫*ₙ`, `𝒫ₙ`,
   binary symplectic vector encoding in `𝔽₂²ⁿ`, Pauli rotations `R_P(θ) = exp(-i (θ / 2) P)`,
   the Clifford group and weak commutation `R_P(θ) U = U R_{U† P U}(θ)`, elementary Clifford
   conjugation rules (`CNOT`, `H`, `√X`, `S`), Definitions 1 and 2 (Pauli networks and ordered
   Pauli networks), diagonal coincidence, and interleaving single-qubit rotations into a Pauli
   network to implement `W_L · ∏ R_{P_i}(θ_i)`.
2. **Clifford Chunks & CLI Score (Section 3)**: the 6 single-qubit Cliffords modulo Paulis,
   co-reducibility with `Z ⊗ Z` (Equations 1–2), all 6 CNOT commutation rules of Figure 1(a–f),
   CNOT reversal `CNOT_{j,i} = (H ⊗ H) CNOT_{i,j} (H ⊗ H)`, the 9-chunk family `𝒟`,
   strict `{CNOT, H, √X}` expansion (`S ∝ H √X H`), completeness over all single-CNOT 2-qubit
   Clifford circuits of both orientations, the leading-identity count `CLI(M, q)`, the signed
   score function `Score(M, D, i, j)`, the No-SWAP lemma, and exclusive CLI increase.
3. **CountSynthesis (Algorithm 1, Section 3)**: computable greedy synthesis minimizing CNOT count,
   unconditional termination and exact CNOT bound `≤ (n - 1) m` (`O(nm)`), worst-case
   `O(n³ m²)` score-evaluation operation bound, and `{CNOT, H, √X}`-Pauli network correctness.
4. **DepthSynthesis (Algorithm 2, Section 4)**: weighted complete graph `A[i, j]`, bridge to
   Mathlib's `SimpleGraph.Subgraph.IsMatching`, computable exact maximum-weight matching solver
   with optimality proof, commutativity of disjoint chunk layers (genuine depth-1 entangling
   layers), unconditional termination via the Order-Statistic Lexicographic Decrease Theorem for
   any positive-weight matching solver, `{CNOT, H, √X}`-Pauli network correctness, and `O(n² m)`
   per-iteration graph construction cost.
5. **Ordered Pauli Network Synthesis (Algorithm 3, Section 5)**: Pauli commutation DAG `D = (V, E)`
   with acyclicity, Clifford invariance, `O(n m²)` construction cost, non-empty pairwise-commuting
   front layers, both count-oriented (with exact `≤ (n - 1) m` CNOT bound) and depth-oriented
   order-preserving synthesis algorithms, and end-to-end Hamiltonian simulation unitary synthesis
   corollaries.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2404_03280` and are re-exported from
`Papers/arxiv_2404_03280.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2404_03280/Pauli.lean` | `PauliVec`, `pauliPlusMatrix`, `IsPauliPlus`/`IsPauliStar`/`IsPauliGroup`, `pauliRotation`, `pauliRotation_eq_cos_sub_sin`, `IsClifford`, weak commutation, symplectic invariance |
| `Papers/arxiv_2404_03280/CliffordGates.lean` | `gateS`, `gateSqrtX`, `H · √X · H ∝ S`, wire embeddings, vectorized conjugation rules, exact `2ⁿ × 2ⁿ` matrix conjugation soundness, Clifford membership |
| `Papers/arxiv_2404_03280/PauliNetwork.lean` | `IsPauliNetwork` (Def. 1), `IsAdjointPauliNetwork` & exact duality, `IsOrderedPauliNetwork` (Def. 2), diagonal coincidence, `interleaveRotations`, `orderedPauliNetwork_synthesizes_rotations` |
| `Papers/arxiv_2404_03280/Chunks.lean` | `IsElementaryCircuit`, `cnotCount`, `SingleQubitClifford` (bijection with `Perm (Fin 3)`), Equations (1)–(2), Figure 1(a–f), `Chunk` (`|𝒟| = 9`), `{CNOT, H, √X}` expansion, completeness over both orientations |
| `Papers/arxiv_2404_03280/CliScore.lean` | `cli`, `cliDelta`, `score`, `chunk_no_swap`, `cliDelta_exclusive_left`/`right`, `score_eq_add_of_pos`, support-size change and positive-score reduction |
| `Papers/arxiv_2404_03280/CountSynthesis.lean` | Algorithm 1 (`countSynthesisSteps`, `countSynthesisNoS`), `countSynthesisNoS_isPauliNetwork`, `countSynthesisNoS_cnotCount_le`, `countSynthesisWork_le_cubic`, `countSynthesis_witness_n4` |
| `Papers/arxiv_2404_03280/DepthSynthesis.lean` | `scoreGraphMatrix`, `matchingSubgraph_isMatching`, `solveMaxWeightMatching_isMaxWeight`, `order_statistic_lex_lt`, Algorithm 2 (`depthSynthesisLayersWith`, `depthSynthesisNoS`), `graphBuildWork_le`, `depthSynthesis_witness_n4` |
| `Papers/arxiv_2404_03280/OrderedSynthesis.lean` | `dagEdge_acyclic`, `dagEdge_clifford_invariant`, `dagBuildWork_le`, `frontLayer_nonempty`, `frontLayer_pairwise_commute`, Algorithm 3 (`orderedCountSynthesisNoS`, `orderedDepthSynthesisNoS`), end-to-end Hamiltonian synthesis corollaries, `orderedSynthesis_witness_n3` |

## Upstream Reuse

This formalization builds directly on canonical upstream carriers and lemmas from `Mathlib` and
`CslibFrontier`:

* `CslibFrontier.Foundations.Quantum.Pauli` (`Cslib.Quantum.pauliX`, `pauliY`, `pauliZ`,
  `pauliString`, `pauliString_isHermitian`, `pauliString_mul_self`, `pauliString_apply`).
* `CslibFrontier.Computability.Circuit.Quantum.Basic` and `GateMatrix` (`Cslib.Quantum.Gate`,
  `PlacedGate`, `Circuit`, `place`, `place_apply`, `Circuit.matrix`, `Gate.hadamard`, `Gate.cnot`,
  `Gate.hadamardMatrix`, `Gate.cnotMatrix`).
* `CslibFrontier.Foundations.Data.BitString.Sign` (`Cslib.BitString.signVal`, `signVal_xor`).
* `Mathlib.Analysis.Normed.Algebra.MatrixExponential` (`NormedSpace.exp`),
  `Mathlib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kroneckerMap`), and
  `Mathlib.Combinatorics.SimpleGraph.Matching` (`SimpleGraph.Subgraph.IsMatching`).

## Formalization Notes

During formalization against `main.tex` (`arXiv:2404.03280`), we
noted and addressed the following minor points in the source text:

1. **Index set of unchanged coordinates in `CNOT` and `S` conjugation (`main.tex:117, 138`)**:
   In the `CNOT` conjugation paragraph (`main.tex:117`), the unchanged-index condition writes
   `∀ k ∉ {j, n + i}` while the next line (`main.tex:118`) updates coordinates `i` and `n + j`.
   Similarly, in the `S` conjugation paragraph (`main.tex:138`), the unchanged-index condition
   writes `∀ k ∉ {n + i}` while the next line (`main.tex:139`) updates coordinate `i`. Our
   formalization uses the mathematically intended update rules (`conjCnot`, `conjS`), verified
   against `2ⁿ × 2ⁿ` matrix conjugation (`cnot_conj_pauliPlusMatrix`, `gateS_conj_pauliPlusMatrix`),
   and records 2-qubit counterexample witnesses to the literal index typography in
   `source_note_cnot_unchanged_indices_counterexample` and
   `source_note_gateS_unchanged_indices_counterexample` (`CliffordGates.lean`).
2. **Cardinality of the reduced chunk family `𝒟` (`main.tex:260-261`)**:
   Line 260 defines `𝒟 = {CNOT · (U₁ ⊗ U₂) | U₁ ∈ {I, H, √X}, U₂ ∈ {I, H, S}}`, whose exact
   cardinality is `3 × 3 = 9` (`card_chunk_eq_nine` in `Chunks.lean`), whereas line 261 writes
   `2 · 3² = 18` (matching either the unreduced `b ∈ {0, 1}` family of line 256 or including both
   CNOT orientations `CNOT_{0,1}` and `CNOT_{1,0}`). Because `CNOT_{1,0} = (H ⊗ H) CNOT_{0,1} (H ⊗ H)`,
   `chunk_completeness_both_orientations` proves that the 9-chunk family already covers every
   single-CNOT 2-qubit Clifford circuit of both orientations up to post-CNOT 1-qubit Cliffords
   (which preserve support size, `CLI`, and `Score`).
3. **Conjugation direction convention (`main.tex:160, 165` vs. `main.tex:199-200, 430`) and `{CNOT, √X, H}` gate set (`main.tex:189, 411, 454`)**:
   Algorithms 1–3 update the table by forward conjugation `M ← D M D†` while appending `D` to `C`,
   matching `Cslib.Quantum.Circuit.matrix` (`W_{p+|D|} P W_{p+|D|}† = D (W_p P W_p†) D†`).
   `source_note_cnot_gateS_conj_asymmetry` (`PauliNetwork.lean`) shows that for `P = Z ⊗ X` and
   `C = [I ⊗ S, CNOT_{0,1}]`, forward conjugation `W_2 P W_2†` has support size `1` whereas
   `W_p† P W_p` has support size `2` for every prefix `p ≤ 2`; `isPauliNetwork_iff_adjoint`
   establishes exact equivalence with the left-to-right adjoint convention `U_p† P U_p` under
   gatewise inversion `C.map placedGateAdjoint`. In addition, `main.tex:260` uses `S` in chunks
   while `main.tex:189, 411, 454` specify `{CNOT, √X, H}`-Pauli networks; we prove
   `hadamardMatrix_mul_sqrtXMatrix_mul_hadamardMatrix` (`H · √X · H = ((1 - i)/√2) S`) and provide
   both direct (`countSynthesis`, `depthSynthesis`, `orderedCountSynthesis`,
   `orderedDepthSynthesis`) and strictly `{CNOT, √X, H}` (`*NoS`, verified via
   `IsElementaryCircuit`) circuits.
4. **Scope & algorithmic complexity notes (`main.tex:227, 437, 469-849`)**:
   For `main.tex:227`, `score_eq_add_of_pos` proves `max(Δ_i, Δ_j) = Δ_i + Δ_j` whenever
   `score > 0`, while `cliDelta_add_lt_max_when_nonpos` records a 2-qubit witness showing that
   when `score = 0` one qubit can decrease `CLI` (`Δ_i + Δ_j = -1 < 0 = max`). For
   `DepthSynthesis` (`main.tex:437`), unconditional termination and soundness are proved via the
   Order-Statistic Lexicographic Decrease Theorem (`order_statistic_lex_lt`) for any
   positive-weight matching solver (instantiated with our computable exact solver
   `solveMaxWeightMatching`, without implementing Gabow's `O(n³)` blossom algorithm or asserting
   an unproved `O(nm)` upper bound on the number of matching iterations). The empirical Rust
   implementation and benchmark tables of Section 6 (`main.tex:469-849`) are experimental
   evaluations rather than mathematical claims and are outside the scope of this formalization.

## Source & Attribution

- **Title**: *Faster and shorter synthesis of Hamiltonian simulation circuits*
- **Author(s)**: Timothée Goubault de Brugière, Simon Martiel
- **Copyright**: Copyright © 2024 Timothée Goubault de Brugière, Simon Martiel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03280 (`arXiv:2404.03280v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
