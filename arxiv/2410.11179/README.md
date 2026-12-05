# Interpretability as Compression: Reconsidering SAE Explanations of Neural Activations with MDL-SAEs

Lean 4 formalization of the information-theoretic Sparse Autoencoder (SAE) framework and
theoretical results in Kola Ayonrinde, Michael T. Pearce, and Lee Sharkey,
*Interpretability as Compression: Reconsidering SAE Explanations of Neural Activations with
MDL-SAEs* (`arXiv:2410.11179v1`).

## Formalization Notes

1. **Section 4, one-hot GPT-2 description-length arithmetic (`main.tex`, line 225)**:
   - *Source statement*: For the one-hot extreme with $L_0 = 1$, $D = 50{,}257^{128}$, and
     $B = 7$ bits per nonzero float, the text reports $DL = 13{,}993$ bits per token and orders it
     above the dense representation ($DL = B d = 5{,}376$ bits for $d = 768$).
   - *Discrepancy & counterexample*: Under the paper's sparsity–width upper bound
     $DL = L_0(B + \log_2 D)$ (Equation (1), line 211), substituting $L_0 = 1$, $B = 7$, and
     $D = 50{,}257^{128}$ gives $7 + 128 \log_2(50{,}257) \approx 2{,}005.97 < 5{,}376$
     (`Papers.arxiv_2410_11179.gpt2_onehot_exact_lt_dense`). The figure $13{,}993$ arises from
     multiplying $\log_2 D \approx 1{,}998.97$ by $B = 7$ rather than $L_0 = 1$
     (`Papers.arxiv_2410_11179.gpt2_onehot_unweighted_log_gt`).
   - *Repair*: With the exact formula $L_0(B + \log_2 D)$, the intermediate-sparsity SAE
     ($L_0 = 65$, $D = 25{,}000$, $B = 7$) still achieves strictly smaller description length
     ($\approx 1{,}405$ bits) than both the one-hot extreme (`Papers.arxiv_2410_11179.gpt2_sae_lt_onehot`)
     and the dense representation (`Papers.arxiv_2410_11179.gpt2_sae_lt_dense`).

2. **Section 7, expected $L_0$ sparsity of hierarchical Boolean features (`main.tex`, line 294)**:
   - *Source statement*: For hierarchical Boolean features $A$ ("Animal") and $B \subseteq A$
     ("Bird") with marginal probability $p_A$ and conditional probability $p_{B \mid A}$, the text
     writes $L_0 = p_A + p_{B \mid A}$ for the hierarchical coding scheme.
   - *Discrepancy & counterexample*: Since the child activation $Z_{B \mid A}$ is nonzero only when
     both $A$ and $B$ are active, its unconditional activation probability is
     $\mathbb{P}(A \wedge B) = p_A p_{B \mid A} = p_B$, so the expected number of nonzero
     activations is $\mathbb{E}[L_0] = p_A + p_B$ (`HierarchicalBooleanFeatureLaw.hierarchicalSparsity`).
     Whenever $0 < p_A < 1$ and $0 < p_{B \mid A}$, $p_A + p_B < p_A + p_{B \mid A}$ (for instance,
     at $p_A = 1/2$, $p_{B \mid A} = 1/2$, we have $\mathbb{E}[L_0] = 3/4 < 1 = p_A + p_{B \mid A}$;
     see `hierarchicalBenchmark_hierarchicalDL_lt_separateDL`).
   - *Repair*: Both the exact expected active feature count $L_0^{\mathrm{hier}} = p_A + p_B$ and
     $p_A + p_{B \mid A}$ strictly exceed the separate-feature sparsity $L_0^{\mathrm{sep}} = p_A$
     whenever $0 < p_A$ and $0 < p_{B \mid A}$
     (`HierarchicalBooleanFeatureLaw.separateSparsity_lt_hierarchicalSparsity`), preserving the
     paper's conclusion that hierarchical coding increases $L_0$ while strictly reducing $DL$.

## Source & Attribution

- **Title**: *Interpretability as Compression: Reconsidering SAE Explanations of Neural Activations with MDL-SAEs*
- **Author(s)**: Kola Ayonrinde, Michael T. Pearce, Lee Sharkey
- **Copyright**: Copyright © 2024 Kola Ayonrinde, Michael T. Pearce, Lee Sharkey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11179 (`arXiv:2410.11179v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2410_11179` and compile under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2410_11179.lean`](Papers/arxiv_2410_11179/): Root module re-exporting all submodules.
- [`Papers/arxiv_2410_11179/Framework.lean`](Papers/arxiv_2410_11179/Framework.lean): Formalizes Sections 2–4 of
  `main.tex`:
  - Two-part communication protocol, description length $DL = |z|_{\mathrm{bits}} + |\mathrm{Dec}|_{\mathrm{bits}}$,
    minimal description length $\mathrm{MDL}_\varepsilon(x)$, and $\varepsilon$-MDL-optimality
    (`SparseAutoencoder`, `minimalDescriptionLength`, `IsEpsMDLOptimal`, `isEpsMDLOptimal_iff_le`).
  - Independent additivity (`IsIndependentlyAdditive`, `IsApproxIndependentlyAdditive`) for
    linear decoders (`linearMap_isIndependentlyAdditive`), directed-tree decoders
    (`DirectedTreeDecoder`, `decode_add_of_disjointSupport`, `condCodeLength_le_uncond`), and
    group-sparse linear-subspace decoders (`SubspaceBlockDecoder`), alongside a nonlinear
    entanglement counterexample (`exists_nonlinear_not_independentlyAdditive`) and product
    Shannon entropy additivity (`productPMF_entropyBase2_eq_sum`).
  - Sparsity–width upper bound $L_0(B + \log_2 D)$ (`exactCombinatorialCodeLength_le_sparsityWidthUpperBound`),
    GPT-2 regime bounds (`gpt2_sae_lt_dense`, `gpt2_sae_lt_onehot`), and an explicit Euclidean
    non-vacuity witness (`exampleEuclideanLinearSAE_isEpsMDLOptimal`).
- [`Papers/arxiv_2410_11179/FeatureSplittingAndHierarchy.lean`](Papers/arxiv_2410_11179/FeatureSplittingAndHierarchy.lean):
  Formalizes Sections 6–7 of `main.tex`:
  - Boolean feature-splitting model (`TwoBooleanFeatureLaw`), proving strict $L_0$ reduction
    (`splitSparsity_lt_noSplitSparsity`), non-splitting MDL optimality for non-positive Pearson
    correlation $\rho \le 0$ (`noSplitDL_lt_splitDL_of_nonpos_corr`), splitting MDL optimality at
    high correlation (`splitDL_lt_noSplitDL_of_perfect_corr`, `exists_corr_threshold_splitDL_lt_noSplitDL`),
    and existence and uniqueness of the symmetric phase boundary $c^* \in (p^2, p)$
    (`exists_unique_symmetric_phase_boundary`).
  - Hierarchical Boolean feature model (`HierarchicalBooleanFeatureLaw`), proving universal
    description-length dominance $DL_{\mathrm{hier}} \le DL_{\mathrm{sep}}$
    (`hierarchicalDL_le_separateDL`, strict in `hierarchicalDL_lt_separateDL`) despite strictly
    higher expected sparsity $L_0^{\mathrm{sep}} < L_0^{\mathrm{hier}}$
    (`separateSparsity_lt_hierarchicalSparsity`).
- `## Formalization Notes`: Notes on two minor arithmetic/notation
  discrepancies in Sections 4 and 7 of `arXiv:2410.11179v1`.

## Scope

The formalization covers all mathematical definitions, analytical comparisons, and phase-boundary
theorems in Sections 2–4 and Sections 6–7 of `arXiv:2410.11179v1` under standard Lean axioms.
Empirical MNIST training experiments and empirical visualizations (Section 5 and Appendix C) are
experimental case studies outside the scope of deductive formalization.
