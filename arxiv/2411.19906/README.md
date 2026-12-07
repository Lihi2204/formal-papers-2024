# A Graph-Based Classical and Quantum Approach to Deterministic L-System Inference

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Graph-Based Classical and Quantum Approach to Deterministic L-System Inference* (`arXiv:2411.19906`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2411_19906`.

## Source & Attribution

- **Title**: *A Graph-Based Classical and Quantum Approach to Deterministic L-System Inference*
- **Author(s)**: Ali Lotfi, Ian McQuillan, Steven Rayan
- **Copyright**: Copyright © 2024 Ali Lotfi, Ian McQuillan, Steven Rayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19906 (`arXiv:2411.19906`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2411_19906` across the six concrete leaf modules under `Papers/arxiv_2411_19906/`. The formalization reuses `Mathlib` simple graphs, matrices, and matrix exponentials together with `CslibFrontier` multi-tape Turing-machine complexity (`Cslib.Complexity.IndependentSet`, `Cslib.Complexity.SAT`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.CookLevin.SAT_npHard`) and multi-qubit Pauli operators (`Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_19906/LSystem.lean` | 1-indexed string slicing `S[i:j]`, 0L-systems, partial and total D0L-systems, direct derivations, explicit derivations `(θ, σ_d)`, trace compatibility (Section 2). |
| `Papers/arxiv_2411_19906/CharacteristicGraph.lean` | Characteristic graph `G_θ`, Theorem 3.1 (`MIS-encoding`), Corollary 3.2 (`MIS-encoding-cor-1`), bijection between compatible D0L-systems and size-`k` MISs, Algorithm 3 (`ClassicalD0LSolver`) soundness and completeness, Fibonacci non-vacuity witness (Sections 3, 5, 6). |
| `Papers/arxiv_2411_19906/GraphBounds.lean` | Vertex count bounds (`|V(G_θ)| ≤ k · (l + 1)(l + 2) / 2`, `≤ k l²` for `l ≥ 4`) and edge count bound (`|E(G_θ)| ≤ 2 v h² (l + 1)⁴`) (Section 5). |
| `Papers/arxiv_2411_19906/Complexity.lean` | Multi-tape Turing-machine polynomial-time reductions `D0LII ≤_p MIS`, `MIS ≤_p SAT`, and `D0LII ≤_p SAT` (Corollary 3.3 `MIS-encoding-cor-2`, Figure 1) plus rule extraction from encoded MIS solutions (Section 3). |
| `Papers/arxiv_2411_19906/QuboMis.lean` | QUBO formulation of MIS (Proposition 4.1 `prop:mis-minimization`, Claims `clm:reduce-nonindependent`, `clm:reduce-to-independent`, `clm:independent-set-comparison`) and cardinality-penalized QUBO optimality (Section 4). |
| `Papers/arxiv_2411_19906/QuantumQaoa.lean` | Multi-qubit Pauli operators `Z_i`, `X_i`, QUBO-to-Ising Hamiltonian expansion, mixing and cost unitary factorizations, `p`-layer QAOA circuit unitarity, state normalization, and Born-rule expectation identity (Section 4). |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2411_19906` |
| :--- | :--- |
| Section 2.1 (`L180–204`): 0L/D0L-systems, derivations, D0LII | `slice`, `LSystem`, `LSystem.IsPartialD0L`, `LSystem.IsD0L`, `LSystem.Derives`, `LSystem.IsCompatible`, `LSystem.Derivation`, `LSystem.isCompatible_iff_nonempty_derivation`, `D0LRule` |
| Section 3 (`L252–294`): Characteristic graph `G_θ` | `CharVertex`, `charGraph`, `targetSize`, `card_le_targetSize_of_isIndepSet` |
| Theorem 3.1 (`MIS-encoding`, `L296–301`) | `exists_d0l_compatible_iff_exists_mis`, `exists_d0lRule_compatible_iff_exists_mis` (see Formalization Notes) |
| Corollary 3.2 (`MIS-encoding-cor-1`, `L373–379`) | `extractedPartialD0L_compatible`, `extractedD0L_compatible_of_alphabet_closed` (see Formalization Notes) |
| Corollary 3.3 (`MIS-encoding-cor-2`, `L381–383`) & Fig. 1 (`L234–249`) | `d0liiToIndependentSet`, `d0liiToIndependentSet_mem_iff`, `computableInPolyTime_d0liiToIndependentSet`, `polyTimeReducible_d0lii_independentSet`, `polyTimeReducible_independentSet_sat`, `polyTimeReducible_d0lii_sat`, `extractD0L_of_encoded_mis` |
| Claim 4.2 (`clm:reduce-nonindependent`, `L410–412`) | `exists_ssubset_quboCost_lt_of_not_isIndepSet` |
| Claim 4.3 (`clm:reduce-to-independent`, `L430–432`) | `exists_ssubset_isIndepSet_quboCost_lt` |
| Claim 4.4 (`clm:independent-set-comparison`, `L438–443`) | `quboCost_lt_of_isIndepSet_of_card_lt` |
| Proposition 4.1 (`prop:mis-minimization`, `L399–401`) | `quboCost_indicatorVec`, `quboCost_le_of_isMaximumIndepSet`, `isMaximumIndepSet_iff_quboCost_min` |
| Modified QUBO (`L472–482`) | `penalizedQuboCost`, `penalizedQuboMatrix`, `penalizedQuboCost_eq_quad_sub_linear`, `penalizedQuboCost_min_iff_of_indepNum_eq` (see Formalization Notes) |
| QAOA Hamiltonians & unitaries (`L483–503`, Eq. (4.3) at `L490–491`, Eq. (4.4) at `L493–494`) | `quboHamiltonian`, `isingHamiltonian`, `quboHamiltonian_eq_const_add_isingHamiltonian`, `penalizedCostHamiltonian_eigenvalue`, `mixingHamiltonian`, `exp_mixingHamiltonian_eq_prod_rotX`, `exp_isingHamiltonian_eq_prod_rotZZ_mul_rotZ`, `qaoaCircuit`, `qaoaCircuit_mem_unitaryGroup`, `qaoaState_norm_sq`, `expectation_quboHamiltonian` |
| Algorithm 3 (`alg:opt-2`, `L575–597`) | `classicalD0LSolver`, `classicalD0LSolver_sound`, `classicalD0LSolver_isSome_iff` |
| Section 5 graph-size bounds (`L602–620`) | `card_charVertex_le`, `card_charVertex_le_sq`, `card_charVertex_le_k_mul_l_sq_of_four_le`, `card_edgeFinset_charGraph_le` (see Formalization Notes) |
| Section 6 recovery remark (`L707–708`) | `d0lCompatEquivMis` |

## Formalization Notes

All statements in `arXiv:2411.19906` (`main.tex`) are formalized with the following clarified hypotheses and verified statement discrepancies:

1. **Empty-word propagation in Theorem 3.1 (`MIS-encoding`, `main.tex:296–301`, `arXiv:2411.19906`)**:
   If `w_i = ε` while `w_{i+1} ≠ ε` for some `0 ≤ i < m`, the range `1 ≤ j ≤ |w_i|` is empty so `G_θ` contains no cliques for step `i`. For `V = Unit` and `θ = (ε, [()])`, `G_θ` is empty and has MIS `∅` of size `k = 0`, yet no 0L-system can derive `[()]` from `ε` (witnessed by `Papers.arxiv_2411_19906.mis_encoding_counterexample_empty_word`). Adding the sharp necessary-and-sufficient condition `∀ i < m, w_i = ε → w_{i+1} = ε` yields the unconditional equivalence `Papers.arxiv_2411_19906.exists_d0l_compatible_iff_exists_mis` (and `Papers.arxiv_2411_19906.exists_d0lRule_compatible_iff_exists_mis`). In `Complexity.lean`, `d0liiToIndependentSet` checks this condition in polynomial time and routes violating inputs to the canonical NO-instance `⟨⟨[], []⟩, 1⟩`, yielding an unconditional polynomial-time reduction for all inputs.

2. **Alphabet closure in Corollary 3.2 (`MIS-encoding-cor-1`, `main.tex:373–379`, `arXiv:2411.19906`)**:
   Beyond the empty-word condition above, defining `V = { w_i[j] | 0 ≤ i < m, 1 ≤ j ≤ |w_i| }` omits characters that occur only in the final word `w_m`. For `θ = ([false], [true])`, `G_θ` has a size-1 MIS yielding production `false → [true]`, while `true ∉ V = {false}`, so `P ⊈ V × V^*` (witnessed by `Papers.arxiv_2411_19906.mis_encoding_cor1_counterexample_new_symbol`). We prove both the general partial-D0L extraction over the ambient alphabet (`Papers.arxiv_2411_19906.extractedPartialD0L_compatible`) and the exact total-D0L restriction to `V` when every symbol of `θ` (including `w_m`) belongs to `V` (`Papers.arxiv_2411_19906.extractedD0L_compatible_of_alphabet_closed`).

3. **Modified QUBO expansion (`main.tex:476–479`, `arXiv:2411.19906`)**:
   In `main.tex:477`, `(∑_{i=1}^n x_i)²` is rewritten as `xᵀ I x` rather than `xᵀ J x` (where `J` is the all-ones matrix), and `main.tex:479` omits the factor of `2` in `-2 λ k ∑_i x_i`. For `x = (1, 1)`, `(1 + 1)² = 4 ≠ 2 = xᵀ I x` (`Papers.arxiv_2411_19906.modified_qubo_identity_counterexample`), and on `G = K₂` with `k = 1`, `λ = 2`, the `Q + λ I` objective strictly favors the non-independent set `{0, 1}` over the MIS `{0}` (`Papers.arxiv_2411_19906.paper_modified_qubo_mis_counterexample`). We formalize the exact expansion using `penalizedQuboMatrix G lam = Q + λ J` (`Papers.arxiv_2411_19906.penalizedQuboCost_eq_quad_sub_linear`) and prove exact MIS optimality when `α(G) = k` and `λ ≥ 0` (`Papers.arxiv_2411_19906.penalizedQuboCost_min_iff_of_indepNum_eq`).

4. **QAOA cost-unitary gate angles (`main.tex:498`, `arXiv:2411.19906`)**:
   Under the Nielsen–Chuang convention `R_P(θ) = exp(-i (θ / 2) P)` used in `main.tex:499` (`exp(-i β H_M) = ∏_i R_{X_i}(2 β)`), the cost unitary `exp(-i γ H_C)` factorizes with angles `γ A_{ij} / 2` on `R_{Z_i Z_j}` and `-γ (∑_j A_{ij} - b_i)` on `R_{Z_i}`. The expression in `main.tex:498` writes `γ (Q_{ij} + λ δ_{ij}) / 4` on `R_{Z_i Z_j}` and omits `γ`, the minus sign, and the factor of `2` in `R_{Z_i}` (witnessed at `γ = 0` on a single-vertex graph by `Papers.arxiv_2411_19906.cost_unitary_formula_counterexample`). We prove the exact factorization `Papers.arxiv_2411_19906.exp_isingHamiltonian_eq_prod_rotZZ_mul_rotZ` alongside the exact mixing factorization `Papers.arxiv_2411_19906.exp_mixingHamiltonian_eq_prod_rotX`.

5. **QAOA circuit layer operator order (`main.tex:502, 525–529`, `arXiv:2411.19906`)**:
   Algorithm 1 (`main.tex:525–529`) prepares `|+⟩^{⊗ n}` and, for `l = 1` to `p`, applies `e^{-i γ_l H_C}` followed by `e^{-i β_l H_M}`. Acting on column vectors, this corresponds to the right-to-left matrix product `∏_{l = p - 1}^0 (e^{-i β_l H_M} e^{-i γ_l H_C})` (`Papers.arxiv_2411_19906.qaoaCircuit`, with layer recurrence `qaoaCircuit_succ` and non-collapse witness `qaoaCircuit_one_nontrivial`). By contrast, interpreting `main.tex:502` (`∏_{i=1}^p (e^{-i γ_i H_C} e^{-i β_i H_M})`) as a literal left-to-right matrix product applies the mixer first to its eigenstate `|+⟩^{⊗ n}` and the diagonal cost operator second, trivializing `p = 1` QAOA to uniform probabilities `2^{-n}` for every `A, b, γ, β` (`Papers.arxiv_2411_19906.qaoaCircuit_reversed_trivial_one`).

6. **Small-`l` vertex count bound (`main.tex:607–610`, `arXiv:2411.19906`)**:
   An internal clique `G_{i,j}` (`1 < j < |w_i|`) has `(|w_{i+1}| + 1)(|w_{i+1}| + 2) / 2` vertices, which exceeds `l²` when `l < 4`. For `θ = ([(), (), ()], [()])`, `k = 3`, `l = 1`, `k l² = 3 < 7 = |V(G_θ)|` (witnessed by `Papers.arxiv_2411_19906.card_charVertex_gt_k_mul_l_sq_counterexample`). We prove the sharp unconditional bounds `|V(G_θ)| ≤ k · (l + 1)(l + 2) / 2 ≤ k · (l + 1)²` (`Papers.arxiv_2411_19906.card_charVertex_le`, `Papers.arxiv_2411_19906.card_charVertex_le_sq`) and the literal inequality `|V(G_θ)| ≤ k · l²` whenever `l ≥ 4` (`Papers.arxiv_2411_19906.card_charVertex_le_k_mul_l_sq_of_four_le`).

7. **Scope of heuristic algorithms (Algorithms 1 & 2, `main.tex:509–572`)**:
   The paper presents Algorithm 1 (`Modified.QAOA.MIS.Solver`) and Algorithm 2 (`QuantInferD0L`) as heuristic approximate procedures using a classical subgradient loop without a formal approximation guarantee. We formalize the underlying exact quantum state preparation, QAOA unitary circuit, unitarity, Born-rule measurement expectation, and rule extraction, together with full soundness and completeness of the exact classical algorithm (Algorithm 3, `ClassicalD0LSolver`).
