# Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits (`arXiv:2410.18234v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits* by Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, and Christos Louizos (`arXiv:2410.18234v2`).

## Formalization Notes

All citations below refer to the compiled LaTeX source of *Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits* by Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, and Christos Louizos (`arXiv:2410.18234v2`, [https://arxiv.org/abs/2410.18234](https://arxiv.org/abs/2410.18234)).

### Statement Discrepancies (with Lean Counterexamples and Amended Theorems)

#### 1. Appendix G.1 Sorting-Free Truncated-LP Marginal Formula (`appendix/complexity.tex`, Eq. (60))

- **Source location**: `appendix/complexity.tex`, Eq. (60), line 52 (`arXiv:2410.18234v2`).
- **Note**: Under the partition $\Omega = \Omega_1 \cup \Omega_2$ with $\Omega_1 = \{1, \ldots, s\}$ and $\Omega_2 = \{s + 1, \ldots, n\}$, the sorting-free heuristic weight definition in Appendix G.1 fixes $w_{i,j} = 1$ (and hence $w_{j,i} = 0$) for $(i, j) \in \Omega_1 \times \Omega_2$ and $w_{i,j} = 1/2$ for distinct $i, j \in \Omega_2$. In Eq. (60), the first branch ($k \in \Omega_1$) already collects the full cross-block mass $\sum_{i = s+1}^n 2 p_i p_k$, whereas the second branch ($k \in \Omega_2$) prints
  $$p_I(k) = p_k^2 + \sum_{i \neq k}^n p_i p_k$$
  summing over all $i \in \Omega \setminus \{k\}$ rather than $i \in \Omega_2 \setminus \{k\}$. Consequently, as proved universally in `Papers.arxiv_2410_18234.sum_complexityTruncatedFormulaLiteral_eq`,
  $$\sum_{k=1}^n p_I(k) = 1 + \left(\sum_{i \in \Omega_1} p_i\right)\left(\sum_{k \in \Omega_2} p_k\right) > 1$$
  whenever both $\Omega_1$ and $\Omega_2$ carry positive draft mass.
- **Lean counterexample**: `Papers.arxiv_2410_18234.complexityTruncatedFormulaLiteral_counterexample` (`Papers/arxiv_2410_18234/FastApproximations.lean`) instantiates $\Omega = \mathrm{Fin}\ 2$, $s = 1$, $p = (1/2, 1/2)$, $q = (3/4, 1/4)$ (strictly decreasing in $q_i - p_i^2$), and $w_{i,j} = 1/2$ ($i \neq j$), proving `IsProbDist p`, `IsProbDist q`, `p ≠ q`, `StrictAnti (fun i ↦ q i - p i ^ 2)`, `IsSymmPairWeightMatrix w`, `(∑ k : Fin 2, complexityTruncatedFormulaLiteral 1 p w k) = 5 / 4`, and `≠ 1`.
- **Formalization**: `Papers.arxiv_2410_18234.complexityTruncatedFormulaRepaired` restricts the $k \in \Omega_2$ sum to $i \in \Omega_2 \setminus \{k\}$. Theorems `symmPairWeightsMarginal_complexityHeuristicWeights`, `isProbDist_complexityTruncatedFormulaRepaired`, `complexityTruncated_suboptimality_bound`, and `complexityTruncated_algorithm_acceptProb_ge` prove that `complexityTruncatedFormulaRepaired s p w` coincides with `symmPairWeightsMarginal p (complexityHeuristicWeights s w)`, forms a valid probability distribution on `Fin n`, and satisfies the suboptimality lower bound in Section 4 (Eq. (12)).

#### 2. Appendix I Non-Identical Two-Draft Truncated-LP Weights and Marginal Formula (`appendix/noniid_bin.tex`, lines 15–16 and 20)

- **Source location**: `appendix/noniid_bin.tex`, lines 15–16 and 20 (`arXiv:2410.18234v2`).
- **Note**: For two independent non-identical drafts $X_1 \sim p_1$ and $X_2 \sim p_2$, lines 4–7 define for $i < j$:
  $$w_{i,j} = \Pr(Y = i \mid X_1 = i, X_2 = j), \qquad w_{j,i} = \Pr(Y = i \mid X_1 = j, X_2 = i),$$
  so both $w_{i,j}$ and $w_{j,i}$ denote the conditional probability of selecting the smaller index $\min(X_1, X_2)$ when $\{X_1, X_2\} = \{i, j\}$. When specializing line 11 to the truncated LP with $\Omega_1 = \{1, \ldots, s\}$ and $\Omega_2 = \{s+1, \ldots, n\}$:
  1. On line 16, for $i \in \Omega_1$, the upper limit $n$ is retained on the two $j > i$ sums $\sum_{j=i+1}^n p_{1,i} p_{2,j} w_{i,j}$ and $\sum_{j=i+1}^n p_{1,j} p_{2,i} w_{j,i}$ alongside the explicitly added cross-block sum $+\sum_{j=s+1}^n (p_{1,j} p_{2,i} + p_{1,i} p_{2,j})$, counting cross-block pairs $(i, j) \in \Omega_1 \times \Omega_2$ twice (`Papers.arxiv_2410_18234.sum_nonIidTruncatedFormulaLiteral_eq`).
  2. On line 15, the text states that for $i, j \in \Omega_2$ one sets $w_{i,j} = 1$ if $i < j$ and $0$ if $i > j$. Under the convention of lines 4–7 where $w_{a,b}$ for $a > b$ is $\Pr(Y = b \mid X_1 = a, X_2 = b)$ (selecting the smaller index $b$), deterministically preferring $\min(X_1, X_2)$ on $\Omega_2$ requires $w_{a,b} = 1$ for all distinct $a, b \in \Omega_2$, which yields line 20's displayed formula $\tilde{p}_I(i) = p_{1,i} p_{2,i} + \sum_{j=i+1}^n (p_{1,j} p_{2,i} + p_{1,i} p_{2,j})$ for $i \in \Omega_2$ (`Papers.arxiv_2410_18234.nonIidTwoDraftMarginal_tail_of_zero_gt` vs. `Papers.arxiv_2410_18234.nonIidTwoDraftMarginal_nonIidTruncatedWeights`).
- **Lean counterexample**: `Papers.arxiv_2410_18234.nonIidTruncatedFormulaLiteral_counterexample` (`Papers/arxiv_2410_18234/HeterogeneousDraftLp.lean`) instantiates $\Omega = \mathrm{Fin}\ 2$, $s = 1$, distinct draft distributions $p_1 = (1/3, 2/3)$ and $p_2 = (2/3, 1/3)$, and target $q = (3/4, 1/4)$ (strictly decreasing in $q_i - p_{1,i} p_{2,i}$, with $19/36 > 1/36$), proving that every valid ordered-pair weight matrix $w$ setting $w_{0,1} = 1$ satisfies $\sum_{i=1}^2 \tilde{p}_I^{\mathrm{lit}}(i) \ge 10/9 \neq 1$, and that the truncated completion of $1/2$ sums to $14/9$.
- **Formalization**: `Papers.arxiv_2410_18234.nonIidTruncatedFormulaRepaired` restricts the two $j > i$ sums in the $i \in \Omega_1$ branch to $j < s$, and `Papers.arxiv_2410_18234.nonIidTruncatedWeights` sets the truncated weight to $1$ on $(\Omega_1 \times \Omega_2) \cup (\Omega_2 \times \Omega_1) \cup \{(i, j) \in \Omega_2^2 \mid i \neq j\}$. Theorems `nonIidTwoDraftMarginal_nonIidTruncatedWeights`, `isProbDist_nonIidTruncatedFormulaRepaired`, `nonIidTruncated_suboptimality_bound`, and `nonIidTruncated_algorithm_acceptProb_ge` prove that the repaired marginal forms a valid probability distribution on `Fin n` and satisfies the suboptimality lower bound $\tilde{P}(\mathrm{acc}) \ge P^\star(\mathrm{acc}) - \sum_{i \in \Omega_2} (q_i - p_{1,i} p_{2,i})^+$.

### Source Summation-Index and Display-Formula Notes

#### 3. Appendix B Canonical Decomposition and Theorem 4 Summation-Index Typo (`appendix/thm1_proof.tex`, lines 33 and 106)

- **Source location**: `appendix/thm1_proof.tex`, lines 33 and 106 (`arXiv:2410.18234v2`).
- **Note**: In both the proof of Theorem 1 (line 33) and the statement of Theorem 4 (line 106), the normalization constraint on the importance-weighted selection kernel $\beta$ is printed as $\sum_{x_{1:K} \in \Omega^K} \beta_y(x_{1:K}) = 1$ (for each $y \in \Omega$) instead of the conditional distribution constraint $\sum_{y \in \Omega} \beta_y(x_{1:K}) = 1$ for every $x_{1:K} \in \Omega^K$, as stated in Definition 1 (`iclr2025.tex`, line 188), Theorem 1 (`iclr2025.tex`, Eq. (3), line 206), and line 8 of `appendix/thm1_proof.tex`. Whenever $|\Omega| \ge 2$ and $K \ge 2$, summing over $x_{1:K} \in \Omega^K$ to $1$ for each $y \in \Omega$ conflicts with row-stochasticity $\sum_{y \in \Omega} \beta_y(x_{1:K}) = 1$, because total mass cannot equal both $|\Omega|$ and $|\Omega|^K$.
- **Formalization**: `Papers.arxiv_2410_18234.IsImportanceWeightedKernel` (`Papers/arxiv_2410_18234/Defs.lean`) enforces $\sum_{y \in \Omega} \beta_y(x_{1:K}) = 1$ for every candidate tuple $x_{1:K}$, and `optimalAcceptProb_joint_eq_sSup_importance`, `canonicalDecomposition_joint_attains_optimal`, `canonicalDecomposition_nonIid_attains_optimal`, and `canonicalDecomposition_withoutReplacement` (`Papers/arxiv_2410_18234/CanonicalDecomposition.lean`) formalize Theorem 4 under `IsImportanceWeightedKernel`.

#### 4. Appendix D Polyhedral Cone and Three-Draft Flow Display-Formula Notes (`appendix/polyhedral.tex`, lines 85, 94, and 108)

- **Source location**: `appendix/polyhedral.tex`, lines 85, 94, and 108 (`arXiv:2410.18234v2`).
- **Note**: Three minor display-formula typographical slips in Appendix D are formalized in their algebraically consistent forms:
  1. On line 85, the eighth entry of $R^\top b$ is printed with $+(p_1 + p_3)^2$ in place of $-(p_1 + p_3)^2$ (matching the subset constraint $q_1 + q_3 - (p_1 + p_3)^2 \ge 0$).
  2. On line 94 (Appendix D.1), the three-draft single-token condition is printed with strict inequality $q_i > p_i^3$ in place of the non-strict condition $q_i \ge p_i^3$.
  3. On line 108 (Appendix D.1), after adding the two three-draft relaxed marginal inequalities for tokens $1$ and $3$, the display repeats $\alpha_{1,1,3}(1) + \alpha_{1,3,3}(1)$ in place of the remaining terms $\alpha_{1,1,2}(1) + \alpha_{1,2,2}(1)$ (and omits the argument $(3)$ on $\alpha_{1,3,3}$ in the subsequent display).
- **Formalization**: `Papers.arxiv_2410_18234.polyhedralGeneratorMatrixT_mulVec_rhs` (`Papers/arxiv_2410_18234/PolyhedralCone.lean`) establishes the exact product $R^\top b$ with $q_0 + q_2 - (p_0 + p_2)^2$ at index `7` (in 0-based `Fin 9` indexing); `Papers.arxiv_2410_18234.ternaryThreeDraft_unitAccept_iff` proves the non-strict condition `(∀ i : Fin 3, p i ^ 3 ≤ q i) ∧ (∀ i j : Fin 3, i ≠ j → (p i + p j) ^ 3 ≤ q i + q j)`; and `Papers.arxiv_2410_18234.ternaryThreeDraftAugmented_of_relaxed` proves the exact three-draft flow cancellation identities.

## Source & Attribution

- **Title**: *Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits*
- **Author(s)**: Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos
- **Copyright**: Copyright © 2025 Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2410.18234](https://arxiv.org/abs/2410.18234) (`arXiv:2410.18234v2`); arXiv cs.CL (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules in `Papers/arxiv_2410_18234.lean` and `Papers/arxiv_2410_18234/*.lean` and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2410.18234v2`. Two compiled-source truncated-LP marginal formulas in Appendices G.1 and I are paired with explicit finite-alphabet counterexamples and repaired statements, and source summation-index and display-formula notes for Appendices B and D are documented under Formalization Notes above. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given a finite token vocabulary $\Omega$, draft distribution $p$ (or joint, independent heterogeneous, or Plackett–Luce without-replacement draft distributions over $K \ge 1$ drafts), and target distribution $q$, token-level multi-draft speculative sampling seeks a stochastic kernel $P(y \mid x_1, \ldots, x_K)$ maximizing the acceptance probability $\Pr(Y \in \{X_1, \ldots, X_K\})$ subject to target marginal preservation $\sum_{x_1, \ldots, x_K} p_{\mathrm{joint}}(x_1, \ldots, x_K) P(y \mid x_1, \ldots, x_K) = q(y)$.

All formalized theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Reusable single-draft speculative sampling kernels and maximal coupling optimality reside in `PaperLib.Probability.MonteCarlo.SpeculativeSampling`, product distributions and finite total variation distance are imported from `PaperLib.Probability.ProbabilityMassFunction`, bipartite coupling duality is imported from `PaperLib.Combinatorics.Network.BipartiteCoupling`, and all paper-specific declarations live inside `namespace Papers.arxiv_2410_18234` exported via `Papers/arxiv_2410_18234.lean`.

## Scope

Every compiled mathematical definition, problem formulation, lemma, theorem, example, remark, algorithm, mathematical diagram/curve, and mathematical appendix of `arXiv:2410.18234v2` is formalized under standard Lean axioms:
- Appendix A (Algorithm 1) and Section 3 (Problem 1, Definition 1, index-selection parameterization, classical self-normalized importance weights, and i.i.d. / heterogeneous / without-replacement draft models);
- Section 3 (Theorem 1, Figure 1, Remark 1) and Appendix B (Theorem 4, compact attainment, step-2 target preservation, and unit-acceptance intermediate-marginal characterization);
- Section 3 (Theorems 2 and 3, Example 1, Remark 2 algebraic rewrite and general $K \ge 1$ conjecture resolution, and Figure 2 exact acceptance curves), Appendix C (Example 2, Lemma 1, and Lemma 2), and Appendix E (pair-elimination and coordinate-elimination Fourier–Motzkin lemmas);
- Appendix D (polyhedral cone representation, Minkowski–Weyl cone identity, and Farkas equivalence on $\Omega = \mathrm{Fin}\ 3$, plus Appendix D.1 three-draft flow augmentation);
- Section 4, Remark 3, Algorithm 2, and Appendix F (symmetric $K = 2$ LP, truncated LP suboptimality bound, sorted cutoff optimality, truncated-alphabet post-processing, and multi-stage pairwise grouping);
- Appendix G.1 and Appendix I (sorting-free and non-identical two-draft LP variants, explicit finite-alphabet counterexamples, and repaired marginal and suboptimality theorems).

(Section 5 and Appendices H and J report empirical OPT-125M / OPT-13B GPU benchmark evaluations and vocabulary histograms containing no mathematical definitions or theorems; Appendix K is a symbol summary table.)

## Section-to-Module Mapping

| Source Location (`arXiv:2410.18234v2`) | Lean Module | Key Declarations (`Papers.arxiv_2410_18234`) |
|:--- |:--- |:--- |
| Appendix A (`appendix/speculative.tex`, Algorithm 1) | `Defs` | `singleDraftSpeculativeSampling_marginal_eq`, `singleDraftSpeculativeSampling_acceptRate_eq`, `singleDraftSpeculativeSampling_acceptRate_iff`, `singleDraftSpeculativeSampling_optimal_diag` |
| Section 3, Problem 1, Definition 1 & Draft Models (`iclr2025.tex`) | `Defs` | `IsTargetPreservingKernel`, `optimalSelectionAcceptProb`, `IsImportanceWeightedKernel`, `indexWeightsToTokenKernel`, `exists_indexWeights_eq_importanceWeighted`, `classicalImportanceIndexWeights`, `iidDraftDist`, `nonIidProductDraftDist`, `withoutReplacementDraftDist` |
| Section 3, Theorem 1, Figure 1, Remark 1 & Appendix B (`thm1_proof.tex`) | `CanonicalDecomposition` | `optimalAcceptProb_iid_eq_sSup_importance`, `canonicalDecomposition_iid_attains_optimal`, `suboptimalTwoStepScheme_targetPreserving_and_ge`, `optimalAcceptProb_joint_eq_sSup_importance`, `canonicalDecomposition_nonIid_attains_optimal`, `canonicalDecomposition_withoutReplacement`, `optimalSelectionAcceptProb_eq_one_iff_exists_marginal_eq` |
| Appendix C Lemmas 1–2 & Appendix E Pair Elimination (`thm2_proof.tex`, `thm3_proof.tex`) | `PairwiseElimination` | `IsSymmPairFlow`, `exists_isImportanceWeightedKernel_marginal_eq_iff`, `appendixCLemma1_iff`, `appendixCLemma2_invariant_iff`, `appendixCLemma2_iff`, `appendixELemma1_iff` |
| Appendix D (`appendix/polyhedral.tex`) | `PolyhedralCone` | `polyhedralConstraintMatrix`, `polyhedralGeneratorMatrixT`, `polyhedralGeneratorMatrixT_mulVec_rhs`, `polyhedralDualCone_eq_generatorCone`, `exists_nonneg_mulVec_eq_polyhedralRhs_iff`, `ternaryThreeDraftAugmented_of_relaxed`, `ternaryThreeDraft_unitAccept_iff` |
| Section 3 Theorems 2–3, Examples 1–2, Figure 2 & Appendix E Coord. Elim. | `TwoDraftLimits` | `twoDraft_unitAccept_iff_forall_subset`, `example1_binary_unitAccept_iff`, `example2_ternary_systems_equiv`, `appendixECoordElimination_iff`, `twoDraft_optimalAcceptProb_eq_inf_subset`, `twoDraft_optimalAcceptProb_eq_inf_sub_sq`, `figure2_left_panel_optimalAcceptProb`, `figure2_right_panel_optimalAcceptProb` |
| Section 3, Remark 2 General $K \ge 1$ Resolution | `GeneralDraftLimits` | `optimalAcceptProb_joint_eq_inf_subset`, `optimalAcceptProb_nonIid_eq_inf_subset`, `generalDrafts_optimalAcceptProb_eq_inf_sub_pow`, `generalDrafts_unitAccept_iff_forall_subset`, `optimalAcceptProb_iid_mono` |
| Section 4, Appendix F & Appendix G Algorithm 2 (`truncLP.tex`, `complexity.tex`) | `TruncatedLp` | `IsSymmPairWeightMatrix`, `symmPairWeightsLP_sSup_eq_optimalSelectionAcceptProb`, `truncatedLpWeights`, `truncatedLpObjective_split`, `truncatedLp_suboptimality_bound`, `truncatedLp_algorithm_acceptProb_ge`, `truncatedLp_sortDesc_penalty_le` |
| Section 4 Truncated Alphabet, Remark 3 & Appendix G.1 (`complexity.tex`) | `FastApproximations` | `restrictedProbDist`, `truncatedAlphabetPostKernel`, `truncatedAlphabetComposedKernel_targetPreserving_and_acceptProb_ge`, `twoStageThreeDraftKernel`, `sequentialPairwiseKernel_valid_and_targetPreserving`, `complexityHeuristicWeights`, `complexityTruncatedFormulaLiteral_counterexample`, `complexityTruncated_algorithm_acceptProb_ge` |
| Appendix I (`appendix/noniid_bin.tex`) | `HeterogeneousDraftLp` | `IsOrderedPairWeightMatrix`, `nonIidOrderedPairKernel`, `nonIidTwoDraftLP_sSup_eq_optimalSelectionAcceptProb`, `nonIidTruncatedWeights`, `nonIidTruncatedFormulaLiteral_counterexample`, `nonIidTruncated_suboptimality_bound`, `nonIidTruncated_algorithm_acceptProb_ge`, `nonIidTruncated_sortDesc_penalty_le` |
