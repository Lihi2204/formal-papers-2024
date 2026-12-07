# Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of:

> **Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding**
> Jiaqi Leng, Joseph Li, Yuxiang Peng, and Xiaodi Wu
> *Quantum* 9, 1857 (2025) · `arXiv:2401.08550v2`

## Formalization Notes

This document catalogs discrepancies identified during formal verification of:

> Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi Wu,
> *Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding*,
> *Quantum* 9, 1857 (2025), `arXiv:2401.08550v2`
> (DOI: `10.22331/q-2025-09-11-1857`).

Every mathematical discrepancy below has a machine-checked standard-Lean-axiom witness theorem inside `namespace Papers.arxiv_2401_08550` and a sharp repaired formalization in the corresponding module.

### Verified Mathematical & Formula Discrepancies

### 1. Addition rule requires shared frame `(V, U)` (`main.tex:312`, `thm:rules` part 1)
- **Source statement**: `thm:rules` part 1 informally asserts that if `H₁` embeds `A₁` and `H₂` embeds `A₂` (both with parameter `η_j`), then `H₁ + H₂` embeds `A₁ + A₂`, omitting the shared isometry `V` and shared unitary `U` required in `lem:addition` (`appendix.tex:41`) and writing `ϵ_j` (`main.tex:313`) rather than `ϵ`.
- **Counterexample (`Papers.arxiv_2401_08550.rules_addition_requires_shared_frame_erratum`)**: On `q = 1` qubit, `H₁ = Z₀` `(1, 0, 0)`-embeds `A₁ = [1]` via `V₁ = |0⟩` and `H₂ = Z₀` `(1, 0, 0)`-embeds `A₂ = [-1]` via `V₂ = |1⟩`, yet `H₁ + H₂ = 2 Z₀` has spectrum `{2, -2}` and cannot `(1, 0, 0)`-embed `A₁ + A₂ = [0]` for any `(V, U)`.
- **Formalization**: `embedding_addition_with` and `rules_summary` (`Rules.lean`) explicitly require the shared `(V, U)` frame of `appendix.tex:41`.

### 2. Pauli locality for diagonal (`d = 0`) sparse embeddings (`appendix.tex:401, 492`, `tab:sparse-embedding`)
- **Source statement**: The unary and antiferromagnetic proofs state that for a band matrix of bandwidth `d`, `Q_A` is `d`-local (`\max(d, 2)`-local for `g Hpen + Q_A`).
- **Counterexample (`Papers.arxiv_2401_08550.unaryQ_diag_pauliWeight_one_erratum`)**: When `d = 0` (`A = diag(1, 0)`), `Q_A = I - \hat{n}_0` still contains single-qubit number operators `\hat{n}_j` and has Pauli weight `1`, not `0` (`¬ HasMaxPauliWeight 0 (unaryQ A)` and `¬ HasMaxPauliWeight 0 (antiferroQ A)`).
- **Formalization**: `hasMaxPauliWeight_unaryQ_of_bound` (`SparseEmbeddings/Band.lean`) and `hasMaxPauliWeight_antiferroQ_of_bound` (`SparseEmbeddings/Antiferro.lean`) prove `HasMaxPauliWeight (max d 1)`, so `g Hpen + Q_A` is `max(d, 2)`-local for all `d ≥ 0`.

### 3. Antiferromagnetic imaginary signs, even-`n` diagonal offset `γ`, and penalty label (`appendix.tex:453-454, 464, 493`)
- **Source statement**: `appendix.tex:453-454` claims `⟨a_j | X_{k-1} ⋯ X_{j+1} Y_j | a_k⟩ = -i` for all `1 ≤ j < k ≤ n`, `appendix.tex:464` defines `γ = ∑_{j=1}^n (-1)^{j+1} α_j`, and `appendix.tex:493` prints `\Hpen_{\mathrm{unary}}`.
- **Counterexample (`Papers.arxiv_2401_08550.antiferro_offdiag_sign_and_gamma_erratum`)**:
  1. At `n = 3` and 0-based `j = 1, k = 2` (1-based `a_2, a_3`), bit `j` of `a_k` is `0` rather than `1`, so `⟨a_1 | Y_1 | a_2⟩ = +i` (`≠ -i`), causing the unadjusted operator to embed the negated imaginary part.
  2. At `n = 2` with `A = diag(1, 3)`, `∑_{j=0}^1 (-1)^j α_j = -2` includes the spurious `j = 1` term (beyond the `n - 1 = 1` number operators), compressing to `diag(-2, 0) ≠ A`, whereas the exact offset is `antiferroGamma A = 1`.
  3. `antiferroHpen 3 ≠ unaryHpen 3`.
- **Formalization**: `antiferroQ` uses `-(-1)^j.1 β_{j,k} Y_j` (0-based) and `antiferroGamma A = ∑_{j=0}^{n - 1 - (1 - n % 2)} (-1)^j α_j`, proved exact in `antiferroQ_compress_eq` (`SparseEmbeddings/Antiferro.lean`).

### 4. Circulant `m = 2` (`n = 4`) zero penalty and missing cyclic wrap-around edge (`appendix.tex:554, 574, 625, 645`)
- **Source statements**: The circulant unary (`appendix.tex:554`) and circulant antiferromagnetic (`appendix.tex:625`) propositions assert spectral gap `4` for general `n = 2m`, and `appendix.tex:574, 645` characterize adjacency via `|k - l| = 1`.
- **Counterexamples**:
  - `Papers.arxiv_2401_08550.circUnaryHpen_two_eq_zero` and `Papers.arxiv_2401_08550.circAntiferroHpen_two_eq_zero`: At `m = 2` (`n = 4`), all `2^2 = 4` computational basis strings are valid codewords and the cyclic `Z₁ Z₀` bond cancels the open `-Z₁ Z₀` bond, so `circUnaryHpen 2 = 0` and `circAntiferroHpen 2 = 0` (spectral gap `0`, not `4`).
  - `Papers.arxiv_2401_08550.circulant_cycle_wrap_edge_erratum`: At `m = 3` (`n = 6`), `|0 - 5| = 5 ≠ 1`, yet both `circUnaryQ 3` and `circAntiferroQ 3` produce matrix element `1` at `(0, 5)`, embedding the full cycle graph `cycleGraph (2 * m)` rather than a path graph.
- **Formalization**: `circUnaryHpen_gap_four` (`SparseEmbeddings/Circulant.lean`) and `circAntiferroHpen_gap_four` (`SparseEmbeddings/CirculantAntiferro.lean`) prove exact spectral gap `4` for all `m ≥ 3` (`n ≥ 6` even), while `circUnaryQ_compress_eq` and `circAntiferroQ_compress_eq` prove compression to `(SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ` for all `m ≥ 2` (`m = 2` is an exact `(2, 0, 0)`-embedding).

### 5. One-hot `n = 3` ground states (`appendix.tex:717`), `∑ Z_j` shift (`appendix.tex:732, 739`), and imaginary swap (`appendix.tex:785`)
- **Source statements**: `appendix.tex:717` lists the `E₀ = 0` eigenstates of `\Hpen_{\mathrm{one-hot,g}}` at `n = 3` as `{|011⟩, |101⟩, |110⟩}` (Hamming weight `2`); `appendix.tex:732, 739` uses `\Hpen_{\mathrm{one-hot}} = ∑_{j=1}^n Z_j` and claims `⟨h_j | H_ebd | h_j⟩ = α_j`; and `appendix.tex:785` prints the imaginary swap generator as `X_k ⊗ X_j - Y_k ⊗ Y_j` (rather than `X_k ⊗ Y_j - Y_k ⊗ X_j`).
- **Counterexamples**:
  - `Papers.arxiv_2401_08550.oneHot_three_spectrum`: `{|011⟩, |101⟩, |110⟩}` have `oneHotHpenGround 3` energy `1`, whereas `{|001⟩, |010⟩, |100⟩}` are the true `E₀ = 0` ground states.
  - `Papers.arxiv_2401_08550.oneHot_sumZ_shift_erratum`: At `n = 3`, `oneHotHpenSumZ 3` places the one-hot subspace in the interior `1`-eigenspace (`-3 < -1 < 1 < 3`), and for any `g ≠ 0` and Hermitian `A`, `(g : ℂ) • oneHotHpenSumZ 3 + oneHotQ A` compresses to `A + (g : ℂ) • 1 ≠ A`, whereas `oneHotHpenGround n` vanishes on the one-hot subspace with ground gap `1` and yields an asymptotic embedding of `A` (`oneHot_isEmbeddingWith`).
  - `Papers.arxiv_2401_08550.oneHot_imaginary_swap_sign_erratum`: At `n = 2`, `(1/2)(X₁ X₀ - Y₁ Y₀)` vanishes identically on the one-hot subspace (`Vᴴ H_print V = 0 ≠ A_im`) and couples `|00⟩ ↔ |11⟩` with amplitude `1`, whereas `(1/2)(X₁ Y₀ - Y₁ X₀)` embeds `A_im` exactly with `IsBlockDiag`.

### 6. Five-node chain table (`main.tex:439`, `tab:embedding_tridiagonal`, `appendix.tex:906, 961`)
- **Source statements**: In `tab:embedding_tridiagonal`, the Unary row (`main.tex:439`) omits `-I` from `Q` (contrast `appendix.tex:380, 903`), and `appendix.tex:906, 961` omit the factor `1/2` before `∑ (X_{j+1} X_j + Y_{j+1} Y_j)` in the Penalty-free one-hot formula (contrast `main.tex:445` and `appendix.tex:807`).
- **Counterexamples**:
  - `Papers.arxiv_2401_08550.unary_fiveNodeChain_table_shifted`: The unshifted printed `Q` compresses to `chain5Laplacian + 1 ≠ chain5Laplacian`; `unary_fiveNodeChain_exact` repairs this with `-1`.
  - `Papers.arxiv_2401_08550.oneHotPenFree_fiveNodeChain_unscaled_erratum`: Without `1/2`, the operator in `appendix.tex:906, 961` compresses to `chain5Laplacian + (pathGraph 5).adjMatrix ℂ ≠ chain5Laplacian`; `oneHotPenFree_fiveNodeChain` proves the exact `(5, 0, 0)`-embedding with `1/2`.

### 7. Antiferromagnetic 1D chain offset (`appendix.tex:904`)
- **Source statement**: `appendix.tex:904` prints the scalar identity shift in `Q_L` for the `N`-node chain negated Laplacian `L` as `-2(N - 1)I`.
- **Counterexample (`Papers.arxiv_2401_08550.chainNegLaplacian_antiferro_erratum`)**: For every `N ≥ 2`, the printed `-2(N - 1)I` fails compression onto `antiferroCode N` (entry `(0, 0)` is bounded above by `-2(N - 1)` rather than `-1`).
- **Formalization**: `chainNegLaplacian_antiferro` (`Applications/LatticeWalk.lean`) proves the exact shift is `-I` for even `N` and `0` for odd `N`.

### 8. 14-vertex glued-trees block adjacency (`appendix.tex:1084-1096`)
- **Source statement**: `appendix.tex:1084-1096` writes the 14-vertex glued-trees adjacency matrix as `[[A_tree, W], [W^T, A_tree]]` in the top-to-bottom vertex ordering of `perfectBinaryTree 2`.
- **Counterexample (`Papers.arxiv_2401_08550.gluedTrees14Literal_erratum`)**: Attaching `W` literally in indices `0..6` connects internal/root vertices (including root degree `4`) rather than the `4` outer depth-2 leaves of each tree, producing degree mismatch and failing tree-leaf gluing.
- **Formalization**: `gluedTrees14` (`Applications/GluedTrees.lean`) reverses the right-tree ordering (`[[A_tree, W], [W^T, J A_tree J]]` for reversed right-tree indices `7..13` mapped via `13 - v`), matching `fig:fig_2`A and `tab:glued_trees_gate_counts` (`160` vs `120` two-qubit gates).

### 9. Unary spatial-search endpoints (`appendix.tex:1193-1194`), `4×4` remark (`appendix.tex:1213`), and 6-cycle table caption (`appendix.tex:1227`)
- **Source statements & counterexamples**:
  - `Papers.arxiv_2401_08550.spatialSearch_endpoint_typo_erratum`: `appendix.tex:1193` misprints `H_{v_1}` for the right endpoint `H_{v_N} = \hat{n}_{N-1}`, and `appendix.tex:1194` refers to the `(N-1)`-th and `N`-th bits (rather than `(j-1)`-th and `j`-th bits) on an `(N - 1)`-qubit unary register.
  - `Papers.arxiv_2401_08550.spatialSearch_4by4_remark_erratum`: In `appendix.tex:1213`, the `4 × 4` lattice remark prints `\hat{n}_1 \hat{n}_2 \hat{n}_6` for `v = (2, 4)` and `(I - \hat{n}_2)(I - \hat{n}_3)(I - \hat{n}_5)(I - \hat{n}_6)` for `v = (3, 3)`; both miss the target vertex and have subspace traces `2` and `4` rather than `1`. Repaired 3-local and 4-local projectors are proved in the same theorem.
  - `Papers.arxiv_2401_08550.cycle6TableCode_caption_erratum`: `appendix.tex:1227` captions the 6-row circulant codeword table as the `4`-node cycle graph, whereas the table encodes `6` distinct 3-bit codewords (`cycle6TableCode`, equivalent to `circUnaryCode 3` up to bit reversal and XOR shift).

### 10. Unary and one-hot state preparation (`appendix.tex:1254-1275`) and subspace fidelity (`appendix.tex:1332`)
- **Source statements & counterexamples**:
  - `Papers.arxiv_2401_08550.unaryPrep_printed_denominator_erratum` and `Papers.arxiv_2401_08550.unaryPrep_loop_bounds_erratum`: `algo:unary_state_prep` (`appendix.tex:1254`) loops `k = 1..n` on `n` qubits (`n + 1` amplitudes), referencing non-existent qubit `n + 1` (while `appendix.tex:1255` in v2 uses `∑_{j=k+1}^{n+1} a_j^2`, `unaryPrep_printed_denominator_erratum` records why `∑_{j=k}^{n+1} a_j^2` would fail). Repaired for all `n` in `unaryPrepCircuit_spec` (`Applications/SpatialSearchStatePrep.lean`).
  - `Papers.arxiv_2401_08550.oneHotPrep_printed_erratum`: `algo:one_hot_state_prep` (`appendix.tex:1272`) updates `a'_{k+1}` instead of `a'_k` (and `oneHotPrep_printed_erratum` also records why `∑_{j=k}^{n+1}` / `n+1` output terms would fail, though v2 fixed the output sum and denominator in `appendix.tex:1268-1275`). Repaired for all `n` in `oneHotPrepCircuit_spec`.
  - `Papers.arxiv_2401_08550.subspaceFidelity_printed_denom_erratum`: `appendix.tex:1332` writes the subspace unitary fidelity normalization as `1 / (N * d)` instead of `1 / N^d`, yielding fidelity `4 / 3 > 1` for identity evolution at `N = 2, d = 3`. Amended in `subspaceUnitaryFidelity` (`1 / Fintype.card ι = 1 / N^d`), proved `= 1` for exact embeddings and `≤ 1` for all isometries and unitaries.

### 11. Real-space Fock one-hot position operator (`appendix.tex:1456`) and quadratic potential signs (`main.tex:687`, `appendix.tex:1472`)
- **Source statements & counterexamples**:
  - `Papers.arxiv_2401_08550.oneHotFockX_paper_not_isBlockDiag`: `appendix.tex:1456` uses the single-term `X_{j+1} X_j` for the penalty-free one-hot position operator `Q^{\mathrm{one-hot}}_{\hat{x}}`, which leaks outside the one-hot subspace (`¬ IsBlockDiag`). `oneHotFockX` repairs this using `(X_{j+1} X_j + Y_{j+1} Y_j)/2` (`main.tex:685`, `appendix.tex:1469`).
  - `Papers.arxiv_2401_08550.hRealSpaceText_n5_ne_repaired`: `main.tex:687` and `appendix.tex:1472` print `H_{\mathrm{real-space}} = (1/2) Q_{p^2} - (1/2) Q_{x^2} + (1/2) Q_x` instead of `(1/2) Q_{p^2} + Q_{x^2} - (1/2) Q_x` for `V(x) = x^2 - (1/2)x`. `hRealSpaceRepaired_isEmbeddingWith` embeds the intended Fock Hamiltonian exactly.

### 12. Neutral-atom Rydberg penalty chain detuning limits (`appendix.tex:1566-1567`, `eqn:detuning-chain`, `lem:penalty-chain`)
- **Source statement**: In `eqn:detuning-chain`, the formula for 1-based even sites `j` swaps the upper summation limits and omits `+1` on the odd-distance bound (and `appendix.tex:1566` omits `m = 1` on the second sum).
- **Counterexample (`Papers.arxiv_2401_08550.paperDetuning_n3_not_degenerate`)**: At `N = 3` (`n = 2` atoms), `paperDetuning C6 r 2 1 = 0`, breaking ground-state degeneracy of the antiferromagnetic subspace (`E(|01⟩) = 0 ≠ -(C6 / r^6) = E(|10⟩)`).
- **Formalization**: `repairedDetuning` restores exact `N`-fold ground degeneracy on `antiferroCode N` with spectral gap `≥ (247 / 256) * (C6 / r^6)` for all `N > 1` (`penaltyChain_groundSpace_eq_antiferro`, `Applications/PenaltyChain.lean`).

### Minor Typographical Notes

- `appendix.tex:115`: writes `\kappa < 16` as a typographical slip for `\kappa < 1/16` (used in `appendix.tex:111, 130` and `thm:perturbative-thm`).
- `appendix.tex:674, 690, 743-744, 798`: `appendix.tex:674` captions `tab:one_hot_code` as `$8$-bit antiferromagnetic code` (instead of `one-hot code`), `appendix.tex:690, 798` print subscript `j` instead of `k` on `\hat{n}_j` / `n_j`, and `appendix.tex:743-744` inserts a spurious `1/2` factor on line 744 in the penalty one-hot proof.

## Source & Attribution

- **Title**: *Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding*
- **Author(s)**: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi Wu
- **Copyright**: Copyright © 2025 Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08550 (`arXiv:2401.08550v2`); DOI: https://doi.org/10.22331/q-2025-09-11-1857; Quantum 9, 1857 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Namespace**: All declarations are placed inside `namespace Papers.arxiv_2401_08550`.
- **Conventions**: 1-based paper qubit indices `1..q` correspond to 0-based `Fin q` indices `0..q - 1` (`QubitBasis q := Fin q → ZMod 2`). Target graph Laplacians follow the paper sign convention `graphNegLaplacian G := -(G.lapMatrix ℂ) = A - D`.
- **Formalization notes & Repairs**: All compiled definitions, lemmas, propositions, theorems, algorithms, tables, and concrete examples in `arXiv:2401.08550v2` are formalized. Where a printed formula or table entry in `arXiv:2401.08550v2` differs from the underlying proof or contains a typo, the main formalization proves the sharp amended statement and `Papers.arxiv_2401_08550` provides standard-Lean-axiom counterexamples witnessing each discrepancy; see [Formalization Notes](#formalization-notes).
- **Empirical / Numerical Plots**: Numerical simulation curves and benchmark data plots (such as runtime scaling and variational/TDVP comparison plots) are not mathematical propositions and are outside formal proof scope; all analytical formulas, Hamiltonians, circuits, graphs, tables, and trajectories underlying them are formalized.

## Module Map

| Module | Contents & Key Declarations |
| --- | --- |
| `Papers/arxiv_2401_08550.lean` | Root module re-exporting all submodules |
| `Defs.lean` | `QubitBasis`, `QubitOp`, `TargetOp`, `IsIsometry`, `IsBlockDiag`, `IsEmbeddingWith`, `IsEmbedding`, `pauliXAt`/`YAt`/`ZAt`, `numberOpAt`, `HasMaxPauliWeight`, `IsIonQModelOp`, `IsQuEraModelOp`, `basisLift`, `finSplitEquiv`, `kronQubit`, `kronIsometry` |
| `EvolutionBound.lean` | `self_isEmbeddingWith`, `self_isEmbedding`, Duhamel bound (`l2_opNorm_exp_neg_I_smul_sub_le`), `isometry_conjTranspose_mul_exp_mul`, `hamiltonianSimulation_error_bound_with`, `hamiltonianSimulation_error_bound` (`thm:main`) |
| `Rules.lean` | `embedding_addition_with`, `embedding_multiplication`, `embedding_composition`, `embedding_tensorProduct`, `rules_summary` (`thm:rules`), `adjMatrix_boxProd`, `adjMatrix_tensorProd`, `lapMatrix_boxProd` (`rem:graph_vis`) |
| `Perturbative/SpectralGap.lean` | `isEmbeddingWith_mono`, `weyl_spectral_gap_ge`, `eigenvalues₀_block_gap_ge`, `diagBlock_spectral_data`, `kronQubit_penalty_gap_ge` |
| `Perturbative/SchriefferWolff.lean` | `schriefferWolff_rotation`, `schriefferWolff_direct_rotation`, `schriefferWolff_isEmbeddingWith`, `schriefferWolff_isEmbedding` (`thm:dir-rotation`) |
| `Perturbative/Simulation.lean` | `cross_subspace_evolution_bound` (`lem:cross`), `perturbative_simulation_error_bound` (`thm:perturb`), `interactionHamiltonian`, `interaction_picture_unitary_deriv`, `qdrift_step_identity` (`algo:qDRIFT`), `firstOrder_trotter_error` |
| `Perturbative.lean` | `perturbative_embedding_of_spectral_bounds`, `perturbative_embedding_asymptotic_with`, `perturbative_embedding_arbitrarily_accurate` (`thm:perturbative-thm`), `perturbative_{addition,multiplication,composition,tensorProduct}` |
| `SparseEmbeddings/IsingChain.lean` | `codeBits`, `pauliXRange`, `isingChainEnergy_analysis`, `circIsingEnergy_analysis` |
| `SparseEmbeddings/Band.lean` | `unaryCode`, `unaryIsometry`, `unary_table_n8`, `unaryHpen`, `unaryHpen_four_spectrum`, `unaryHpen_gap_four`, `unaryQ`, `unaryQ_compress_eq`, `hasMaxPauliWeight_unaryQ_of_bound` |
| `SparseEmbeddings/Antiferro.lean` | `antiferroCode`, `antiferroIsometry`, `antiferro_table_n8`, `antiferroHpen`, `antiferro_four_spectrum`, `antiferroHpen_gap_four`, `antiferroGamma`, `antiferroQ`, `antiferroQ_compress_eq`, `hasMaxPauliWeight_antiferroQ_of_bound` |
| `SparseEmbeddings/Circulant.lean` | `circUnaryCode`, `circUnaryIsometry`, `circUnary_table_n8`, `circUnaryHpen`, `circUnaryHpen_two_eq_zero`, `circUnary_eight_spectrum`, `circUnaryHpen_gap_four`, `circUnaryQ`, `circUnaryQ_compress_eq` |
| `SparseEmbeddings/CirculantAntiferro.lean` | `circAntiferroCode`, `circAntiferroIsometry`, `circAntiferro_table_n8`, `circAntiferroHpen`, `circAntiferroHpen_two_eq_zero`, `circAntiferro_eight_spectrum`, `circAntiferroHpen_gap_four`, `circAntiferroQ`, `circAntiferroQ_compress_eq` |
| `SparseEmbeddings/CirculantShift.lean` | `circShiftIdx`, `circUnaryDiffVec`, `circUnaryDiffVec_weight_le`, `circUnaryDiffVec_match` |
| `SparseEmbeddings/CirculantBanded.lean` | `circUnaryBandedQ`, `hasMaxPauliWeight_circUnaryBandedQ_real`, `hasMaxPauliWeight_circUnaryBandedQ`, `circUnaryBandedQ_compress_eq` |
| `SparseEmbeddings/CirculantAntiferroBanded.lean` | `circAntiferroBandedQ`, `hasMaxPauliWeight_circAntiferroBandedQ_real`, `hasMaxPauliWeight_circAntiferroBandedQ`, `circAntiferroBandedQ_compress_eq` |
| `SparseEmbeddings/OneHot.lean` | `oneHotCode`, `oneHotIsometry`, `oneHot_table_n8`, `oneHotHpenSumZ`, `oneHotHpenGround`, `oneHot_three_spectrum`, `oneHotHpenGround_gap_one`, `oneHotQ`, `oneHotQ_compress_eq`, `oneHotPenFreeH`, `isBlockDiag_oneHotPenFreeH`, `oneHotPenFreeH_isEmbeddingWith` |
| `SparseEmbeddings/PenaltyShift.lean` | `unaryHpenShift`, `antiferroHpenShift`, `circUnaryHpenShift`, `circAntiferroHpenShift`, `oneHotHpenGround_data`, `diagonal_penalty_data_of_basisLift` |
| `SparseEmbeddings.lean` | `IsBandMatrix`, `IsBandedCirculant`, `IsSparse`, full `IsEmbeddingWith` & Pauli-weight theorems (`unary_isEmbeddingWith`, `antiferro_isEmbeddingWith`, `circUnary_isEmbeddingWith`, `circUnaryBanded_isEmbeddingWith`, `circAntiferro_isEmbeddingWith`, `circAntiferroBanded_isEmbeddingWith`, `oneHot_isEmbeddingWith`, `sparseEmbeddings_table_summary` for `tab:sparse-embedding`), `chain5Laplacian`, `unary_fiveNodeChain_exact`, `antiferro_fiveNodeChain`, `oneHot_fiveNodeChain`, `oneHotPenFree_fiveNodeChain` (`tab:embedding_tridiagonal`) |
| `Applications/LatticeWalk.lean` | `graphNegLaplacian`, `twoLocalPauliCount`, chain-graph embeddings (`chainNegLaplacian_{unary,antiferro}`, `chainNegLaplacian_antiferro_erratum`) |
| `Applications/GluedTrees.lean` | `isIonQModelOp_oneHotPenFreeH`, `perfectBinaryTree` (`tab:btree_resource`), `gluedTrees14` (`tab:glued_trees_gate_counts`), `gluedTrees14Literal_erratum`, `gluedTrees`, Childs et al. `(2h + 2)`-dimensional invariant layer subspace |
| `Applications/LatticeGraph.lean` | `regLatticeGraph`, `prdLatticeGraph`, `tensorSumQubit`, `regLattice_tab_resources` (`tab:reg_resource`), `prdLattice_tab_resources` (`tab:prd_resource`), `ionq_1d_lattice_r5_gate_counts` |
| `Applications/SpatialSearch.lean` | `markedProj`, `spatialSearchHam`, `basisDiagProj`, `tensorProdQubit`, `unaryVertexOracle`, `unaryLatticeOracle`, `spatialSearch_unary_regLattice_isEmbedding` |
| `Applications/SpatialSearchExamples.lean` | `oneHotVertexOracle`, `oneHotLatticeOracle`, `spatialSearch_oneHotPenFree_regLattice`, `spatialSearch_4by4_unary_corner`, `spatialSearch_5by5_oneHotPenFree_corner`, `spatialSearch_3D_corner_oracle`, `spatialSearch_4by4_remark_erratum`, `circUnaryVertexOracle`, `spatialSearch_circUnary_prdLattice_2d`, `cycle6TableCode_eq_shift`, `cycle6TableCode_caption_erratum` |
| `Applications/SpatialSearchStatePrep.lean` | `ryGateAt`, `ctrlRyGateAt`, `cnotGateAt`, `unaryPrepCircuit_spec`, `oneHotPrepCircuit_spec`, `subspaceUnitaryFidelity`, `subspaceUnitaryFidelity_eq_one`, `subspaceUnitaryFidelity_le_one`, state-prep & fidelity formalization notes |
| `Applications/EhrenfestGaussian.lean` | `ehrenfestExactX`, `ehrenfest_quadratic_expectation` (`eqn:expect_X`), `gaussianWavepacket`, `gaussianWavepacket_schrodinger_pde`, `gaussianWavepacket_l2_norm`, `gaussianWavepacket_kinetic_energy`, `gaussianWavepacket_ionq_vacuum_kinetic_energy` |
| `Applications/PenaltyChain.lean` | `chainAtomPos`, `rydbergChainPenalty`, `paperDetuning`, `repairedDetuning`, `penaltyChain_groundSpace_eq_antiferro` (`lem:penalty-chain`), `paperDetuning_n3_not_degenerate` |
| `Applications/RealSpaceDynamics.lean` | `fockCreate`, `fockAnnihilate`, `fockPos`, `fockMom`, `fockPosSq`, `fockMomSq`, `unaryFock*`, `oneHotFock*`, `hRealSpaceRepaired_isEmbeddingWith`, `fdmDirichletD`, `fdmKinetic2D`, `fdmHamiltonian2D`, `posDef_fdmKinetic2D`, `antiferro_fdmKinetic2D_embedding`, `quera_time_rescaling_exp_eq` |
| `ErrataWitnesses.lean` | Standard-Lean-axiom counterexamples for `thm:rules` part 1, `d = 0` Pauli weight, antiferromagnetic signs & `γ`, circulant wrap edge, one-hot `∑ Z_j` shift and imaginary swap, and spatial-search endpoint typos |

## Source Correspondence

- **Definition 1 (`defn:embedding`, `main.tex:284-294`)**: `IsEmbeddingWith`, `IsEmbedding`, `self_isEmbedding` (`Defs.lean`, `EvolutionBound.lean`).
- **Theorem 1 (`thm:main`, `main.tex:300-305`, `append:proof-main`)**: `hamiltonianSimulation_error_bound_with`, `hamiltonianSimulation_error_bound` (`EvolutionBound.lean`).
- **Theorem 2 & Composition Rules (`thm:rules`, `main.tex:310-317`, `append:building`, `rem:graph_vis`)**: `embedding_addition_with`, `embedding_multiplication`, `embedding_composition`, `embedding_tensorProduct`, `rules_summary`, `adjMatrix_boxProd`, `adjMatrix_tensorProd` (`Rules.lean`).
- **Theorem 3 & Perturbative Theory (`thm:perturbative-thm`, `main.tex:319-356`, `thm:dir-rotation`, `lem:cross`, `thm:perturb`, `algo:qDRIFT`)**: `weyl_spectral_gap_ge`, `schriefferWolff_rotation`, `schriefferWolff_direct_rotation`, `perturbative_embedding_of_spectral_bounds`, `perturbative_embedding_asymptotic_with`, `perturbative_addition/multiplication/composition/tensorProduct`, `cross_subspace_evolution_bound`, `perturbative_simulation_error_bound`, `interaction_picture_unitary_deriv`, `qdrift_step_identity`, `firstOrder_trotter_error` (`Perturbative.lean`, `Perturbative/*.lean`).
- **Section 4 & Tables 1–2 (`sec:sparse-ham`, `tab:sparse-embedding`, `tab:embedding_tridiagonal`, `append:sparse_matrix`)**: `IsBandMatrix`, `IsBandedCirculant`, `IsSparse`, all six sparse embedding schemes, `sparseEmbeddings_table_summary`, and all four rows of `tab:embedding_tridiagonal` (`SparseEmbeddings.lean`, `SparseEmbeddings/*.lean`).
- **Section 5.1 & Appendix F (`append:qwalk`, `tab:btree_resource`, `tab:glued_trees_gate_counts`, `tab:reg_resource`, `tab:prd_resource`)**: `graphNegLaplacian`, `twoLocalPauliCount`, 1D chain embeddings, perfect binary trees, glued trees and `(2h + 2)`-dimensional layer subspace, regular/periodic `d`-D lattices, and IonQ gate counts (`Applications/LatticeWalk.lean`, `Applications/GluedTrees.lean`, `Applications/LatticeGraph.lean`).
- **Section 5.2 & Appendix G (`append:spatial_search`, `algo:unary_state_prep`, `algo:one_hot_state_prep`)**: `spatialSearchHam`, unary/one-hot/circulant `d`-D lattice oracles, `4×4`/`5×5`/3D/6-cycle examples, repaired unary & one-hot state-preparation circuits, and subspace unitary fidelity (`Applications/SpatialSearch.lean`, `Applications/SpatialSearchExamples.lean`, `Applications/SpatialSearchStatePrep.lean`).
- **Section 5.3 & Appendix H (`append:real-space`, `eqn:expect_X`, `lem:penalty-chain`, `append:fock_space_truncation`, `append:finite_difference`, `append:quera-antiferro`)**: Ehrenfest ODE and Gaussian Schrödinger PDE wavepacket, truncated Fock embeddings, repaired `N > 1` neutral-atom Rydberg penalty chain, 2D Dirichlet FDM kinetic/potential Hamiltonian embeddings, and QuEra time rescaling (`Applications/EhrenfestGaussian.lean`, `Applications/PenaltyChain.lean`, `Applications/RealSpaceDynamics.lean`).
