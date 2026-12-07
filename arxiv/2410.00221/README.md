# Combinatorics of a Dissimilarity Measure for Pairs of Draws from Discrete Probability Vectors on Finite Sets of Objects (`arXiv:2410.00221`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg, *Combinatorics of a dissimilarity measure for pairs of draws from discrete probability vectors on finite sets of objects* (`arXiv:2410.00221v1`, 2024-09-30), verified in `namespace Papers.arxiv_2410_00221` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main-arxivVersion.tex` (`arXiv:2410.00221v1`, submitted 2024-09-30).

### 1. Denominator indicator in Section 3.2, Theorem 3.1, and Corollary 3.2

- **Source location**: `main-arxivVersion.tex`, Section 3.2 (lines 381–388, eq. (7)), Section 3.4 (lines 408–411, eq. (9)), Theorem 3.1 (lines 413–419, eqs. (10)–(11)), and the unnumbered Corollary following Theorem 3.1 (lines 424–429, eq. (12)).
- **Note**: The source derivation defines $\mathbf{g}_1 \sim \mathbf{g}_2$ to mean that there exists a column permutation $\sigma \in S_{N(\hat{\mathbf{g}})}$ such that $\sigma(\mathbf{g}_1) = \mathbf{g}_2$, and places $1 + \mathbbm{1}_{\mathbf{g}_1 \sim \mathbf{g}_2}$ in the denominator of $C_N(\hat{\mathbf{g}})$ and $\mathbb{P}[[\hat{\mathbf{g}}]]$. However, when $\mathbf{g}_1 \ne \mathbf{g}_2$, exchanging the two rows of $\hat{\mathbf{g}}$ lies in the same $S_I$-orbit if and only if there exists a single permutation $\sigma \in S_I$ satisfying *both* $\sigma(\mathbf{g}_1) = \mathbf{g}_2$ and $\sigma(\mathbf{g}_2) = \mathbf{g}_1$—equivalently, if and only if the $(K+1) \times (K+1)$ multiplicity matrix $M(\hat{\mathbf{g}})$ is symmetric ($M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})$). For $K \le 2$, row equivalence $\mathbf{g}_1 \sim \mathbf{g}_2$ implies $M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})$, so the literal formula holds (`rowEquiv_iff_rowSwapEquiv_of_le_two`). For $K \ge 3$, $\mathbf{g}_1 \sim \mathbf{g}_2$ can hold via a permutation $\sigma$ with $\sigma^2(\mathbf{g}_1) \ne \mathbf{g}_1$ while $M(\hat{\mathbf{g}})^T \ne M(\hat{\mathbf{g}})$.
- **Formalized counterexamples** ([Papers/arxiv_2410_00221/StateProbabilities.lean](Papers/arxiv_2410_00221/StateProbabilities.lean)):
  - `Papers.arxiv_2410_00221.erratum_rowEquiv_not_rowSwapEquiv`: for $I = 3, K = 3$, the count vectors $\mathbf{g}_1 = (2, 1, 0)$ and $\mathbf{g}_2 = (1, 0, 2)$ (Table 4, Case 12) satisfy `rowEquiv g₁ g₂` (via the 3-cycle $(0\;1\;2)$) while `¬ rowSwapEquiv (g₁, g₂)` ($M(\hat{\mathbf{g}})^T \ne M(\hat{\mathbf{g}})$).
  - `Papers.arxiv_2410_00221.erratum_thm_prob_counterexample`: for $I = 3, K = 3$, uniform probability distribution $p = q = (1/3, 1/3, 1/3)$, and draws $G_1 = \{0, 0, 1\}, G_2 = \{0, 2, 2\}$, the true identity-state probability is $4/27$, whereas both the literal Theorem 3.1 expression `paperThmProb` and literal Corollary 3.2 expression `paperCoroSelfProb` evaluate to $2/27$ (note that Table 4, Case 12 already lists the true prefactor $9$ rather than $9/2$).
  - `Papers.arxiv_2410_00221.erratum_paper_prob_sum_ne_one`: for $I = 3, K = 3$ and $p = (1/3, 1/3, 1/3)$, summing the literal Corollary 3.2 expression across all 13 identity states in $\mathcal{C}_3^3$ yields $25/27 \ne 1$.
- **Repaired formalization** ([Papers/arxiv_2410_00221/StateProbabilities.lean](Papers/arxiv_2410_00221/StateProbabilities.lean)):
  - `Papers.arxiv_2410_00221.identityStateProb_eq` and `Papers.arxiv_2410_00221.identityStateProb_self_eq` replace $\mathbbm{1}_{\mathbf{g}_1 \sim \mathbf{g}_2}$ by $\mathbbm{1}_{M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})}$, yielding a valid probability distribution (`identityStatePMF`, `sum_identityStateProb_eq_one`) for all $I, K$.
  - `Papers.arxiv_2410_00221.identityStateProb_eq_of_le_two` and `Papers.arxiv_2410_00221.identityStateProb_self_eq_of_le_two` prove the literal source formulas under the sharp hypothesis $K \le 2$.

### 2. Caption of Table 4

- **Source location**: `main-arxivVersion.tex`, Table 4, caption on line 302.
- **Note**: The caption prints `Enumeration of identity states in $\mathcal{C}^K_I$ for $K=2$, $I \geq 4$`, repeating the parameters of Table 3, whereas Table 4 enumerates the 21 identity states for $K = 3, I \ge 6$ (`|\mathcal{C}_4^2| = 7 \ne 21 = |\mathcal{C}_6^3|`).
- **Formalized witness & repaired formalization** ([Papers/arxiv_2410_00221/SmallCases.lean](Papers/arxiv_2410_00221/SmallCases.lean)):
  - `Papers.arxiv_2410_00221.erratum_table4_caption_card` proves `Fintype.card (IdentityState 4 2) = 7`, `Fintype.card (IdentityState 6 3) = 21`, and `Fintype.card (IdentityState 4 2) ≠ Fintype.card (IdentityState 6 3)`.
  - `Papers.arxiv_2410_00221.table4_state_bijective`, `table4_dissimilarities`, `table4_matrices`, and `table4_probabilities` formalize Table 4 under the intended parameters $K = 3$ and $I \ge 6$.

### 3. Probability formula in Table 4, Case 13

- **Source location**: `main-arxivVersion.tex`, Table 4, Case 13 (line 318).
- **Note**: For Case 13 ($G_1 = A_1 A_1 A_2$, $G_2 = A_1 A_3 A_4$, $N(\hat{\mathbf{g}}) = 4$, count vectors $(2, 1, 0, 0)$ and $(1, 0, 1, 1)$), the source prints
  $$9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4}^I \bigl(p_{i_1}^2 p_{i_2} q_{i_2} q_{i_3} q_{i_4} + p_{i_2} p_{i_3} p_{i_4} q_{i_1}^2 q_{i_2}^2\bigr),$$
  which contains index and exponent typographical slips ($q_{i_2}$ instead of $q_{i_1}$ in the first term, and $p_{i_2}$ instead of $p_{i_1}$ and $q_{i_2}^2$ instead of $q_{i_2}$ in the second term).
- **Formalized counterexample & amended formula** ([Papers/arxiv_2410_00221/SmallCases.lean](Papers/arxiv_2410_00221/SmallCases.lean)):
  - `Papers.arxiv_2410_00221.erratum_table4_case13_counterexample`: for $I = 6$ and uniform $p = q = (1/6, \dots, 1/6)$, the true identity-state probability is $5/36$, whereas the literal Table 4 Case 13 expression evaluates to $35/432 \ne 5/36$.
  - Amended formula (13th conjunct of `Papers.arxiv_2410_00221.table4_probabilities`):
    $$9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4}^I \bigl(p_{i_1}^2 p_{i_2} q_{i_1} q_{i_3} q_{i_4} + p_{i_1} p_{i_3} p_{i_4} q_{i_1}^2 q_{i_2}\bigr).$$

### 4. Probability formula in Table 4, Case 20

- **Source location**: `main-arxivVersion.tex`, Table 4, Case 20 (line 325).
- **Note**: For Case 20 ($G_1 = A_1 A_2 A_3$, $G_2 = A_1 A_4 A_5$, $N(\hat{\mathbf{g}}) = 5$, count vectors $(1, 1, 1, 0, 0)$ and $(1, 0, 0, 1, 1)$), the source prints
  $$9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4 \ne i_5}^I p_{i_1} p_{i_2} p_{i_3} q_{i_1} p_{i_4} p_{i_5},$$
  writing $p_{i_4} p_{i_5}$ in place of $q_{i_4} q_{i_5}$ for the two objects occurring exclusively in $G_2$.
- **Formalized counterexample & amended formula** ([Papers/arxiv_2410_00221/SmallCases.lean](Papers/arxiv_2410_00221/SmallCases.lean)):
  - `Papers.arxiv_2410_00221.erratum_table4_case20_counterexample`: for $I = 6$ with $p = (1/3, 1/3, 1/3, 0, 0, 0)$ and $q = (1/3, 0, 0, 1/3, 1/3, 0)$, the true identity-state probability is $4/81$, whereas the literal Table 4 Case 20 expression evaluates to $0 \ne 4/81$.
  - Amended formula (20th conjunct of `Papers.arxiv_2410_00221.table4_probabilities`):
    $$9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4 \ne i_5}^I p_{i_1} p_{i_2} p_{i_3} q_{i_1} q_{i_4} q_{i_5}.$$

## Source & Attribution

- **Title**: *Combinatorics of a dissimilarity measure for pairs of draws from discrete probability vectors on finite sets of objects*
- **Author(s)**: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg
- **Copyright**: Copyright © 2024 Zarif Ahsan, Xiran Liu, Noah A. Rosenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00221 (`arXiv:2410.00221v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, constructions, enumerative algorithms, tables, propositions, lemmas, theorems, and corollaries in `main-arxivVersion.tex` (`arXiv:2410.00221v1`, 2024-09-30), using canonical probability mass functions (`PMF`, `ProbabilityTheory.IsProbDist`), symmetric group actions and quotients (`Equiv.Perm`, `MulAction.orbitRel`, `MulAction.stabilizer`), symmetric tuples (`Sym`), multinomial coefficients (`Nat.multinomial`), and `PaperLib` discrete probability and collision-entropy primitives under standard Lean axioms (with zero custom axioms or open-conjecture hypotheses):

- **Draws and dissimilarity (Section 1.3, Table 1)**: Ordered draws $\mathcal{A}_I^K$, symmetric group $S_K$ action, unordered draws $\mathcal{G}_I^K = \mathcal{A}_I^K / S_K$ identified with count vectors `CountVector I K` and `Sym (Fin I) K`, dissimilarity measure $\mathcal{D} : \mathcal{G}_I^K \times \mathcal{G}_I^K \to [0, 1]$, vector inner-product identity $\mathcal{D}(\mathbf{g}_1, \mathbf{g}_2) = 1 - \frac{1}{K^2}\langle \mathbf{g}_1, \mathbf{g}_2 \rangle$, range grid $\{m/K^2 : 0 \le m \le K^2\}$, failure of the distance-metric axioms for $I, K \ge 2$, characterization of $\mathcal{D} = 0$ and $\mathcal{D} = 1$, $K = 2$ specialization, and Table 1 (`table1_dissimilarities`).
- **Identity states and enumeration (Section 2, Lemma 2.1, Table 5)**: Actions of $S_2$, $S_I$, and $S_2 \times S_I$ on $\mathcal{G}_I^K \times \mathcal{G}_I^K$, quotient $\mathcal{C}_I^K = (\mathcal{G}_I^K \times \mathcal{G}_I^K)/(S_2 \times S_I)$, nonzero column count $N(\hat{\mathbf{g}})$, multiplicity matrices `MultiplicityMatrix K I`, bijection $\mathcal{C}_I^K \simeq \mathcal{M}_{I,K} / {}^T$, stabilization $|\mathcal{C}_I^K| = |\mathcal{C}_{2K}^K|$ for $I \ge 2K$ (`card_identityState_eq_of_two_mul_le`), involution orbit-counting formula, stabilized counts $2, 7, 21, 66, 192, 565$ for $1 \le K \le 6$ (`stabilized_identityState_counts`), and all 42 entries of Table 5 (`table5_counts`).
- **Identity-state probabilities and explicit small-draw tables (Section 3, Theorem 3.1, Corollary 3.2, Tables 3–4)**: Ordered draw probabilities, multinomial unordered draw probabilities (`PMF`), unordered pair probabilities, row equivalence $\mathbf{g}_1 \sim \mathbf{g}_2$ via entry-multiplicity vectors $r(\mathbf{g})$, nonzero-column stabilizer cardinality $\prod_\ell |\{c_\ell\}|!$, general identity-state probability distribution (`identityStatePMF`), amended Theorem 3.1 (`identityStateProb_eq`) and Corollary 3.2 (`identityStateProb_self_eq`) replacing the denominator indicator $\mathbbm{1}_{\mathbf{g}_1 \sim \mathbf{g}_2}$ by transpose invariance $\mathbbm{1}_{M(\hat{\mathbf{g}})^T = M(\hat{\mathbf{g}})}$, conditional recovery of the literal source formulas for $K \le 2$ (`identityStateProb_eq_of_le_two`, `identityStateProb_self_eq_of_le_two`), complete bijections, matrices, dissimilarities, and probabilities for Table 3 ($K = 2, I \ge 4$) and repaired Table 4 ($K = 3, I \ge 6$), and explicit Lean counterexamples for the source statement discrepancies (see `## Formalization Notes`).
- **Expected dissimilarity (Section 4, eq. (13), Theorems 4.1 & 4.3, Corollary 4.2)**: Descent of $\mathcal{D}$ to identity states, expectation over $\mathcal{C}_I^K$ (`expectedDissimilarity_eq_sum_identityState`), proof that $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] = 1 - \langle \mathbf{p}, \mathbf{q} \rangle$ for all $K \ge 2, I \ge 2$ (`expectedDissimilarity_eq`), characterization $\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] \le \mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})] \iff \langle \mathbf{p}, \mathbf{q} \rangle \le \langle \mathbf{p}, \mathbf{p} \rangle$ (`expectedDissimilarity_self_le_iff`) with worked example (`example_self_dissimilarity_gt_cross`), average inequality $\frac{1}{2}(\mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{p})] + \mathbb{E}[\mathcal{D}(\mathbf{q}, \mathbf{q})]) \le \mathbb{E}[\mathcal{D}(\mathbf{p}, \mathbf{q})]$ with equality iff $\mathbf{p} = \mathbf{q}$ (`half_add_expectedDissimilarity_le`, `half_add_expectedDissimilarity_eq_iff`), and a concrete polyploid joint witness (`polyploid_joint_witness`).

## Module Map & Source Correspondence

| Lean Module | Source Section / Table | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2410_00221.lean](Papers/arxiv_2410_00221/) | Full paper export | Re-exports all eight modules of `Papers.arxiv_2410_00221` |
| [Papers/arxiv_2410_00221/Draws.lean](Papers/arxiv_2410_00221/Draws.lean) | Section 1.3, Table 1 | `OrderedDraw`, `UnorderedDraw`, `CountVector`, `unorderedDrawEquivSym`, `dissimilarity`, `dissimilarity_eq_vec`, `dissimilarity_range_grid`, `dissimilarity_not_metric`, `dissimilarity_eq_zero_iff`, `dissimilarity_eq_one_iff`, `table1_dissimilarities` |
| [Papers/arxiv_2410_00221/DrawProbabilities.lean](Papers/arxiv_2410_00221/DrawProbabilities.lean) | Section 3.1, eq. (5) | `orderedDrawProb`, `card_orderedDraw_fiber_eq_multinomial`, `unorderedDrawProb`, `unorderedDrawPMF`, `UnorderedDrawPair`, `unorderedPairProb`, `sum_unorderedPairProb_eq_one` |
| [Papers/arxiv_2410_00221/IdentityStates.lean](Papers/arxiv_2410_00221/IdentityStates.lean) | Section 2, Lemma 2.1 | `IdentityState`, `nonzeroColCount`, `MultiplicityMatrix`, `identityStateEquivMultiplicityMatrixQuot`, `card_identityState_eq_of_two_mul_le`, `two_mul_card_identityState_eq_add_symm` |
| [Papers/arxiv_2410_00221/Enumeration.lean](Papers/arxiv_2410_00221/Enumeration.lean) | Section 2 algorithm, Table 5 | `countMatrix`, `countSymmMatrix`, `card_identityState_eq_count_div_two`, `stabilized_identityState_counts`, `table5_counts` |
| [Papers/arxiv_2410_00221/StateProbabilities.lean](Papers/arxiv_2410_00221/StateProbabilities.lean) | Sections 3.2–3.4, Theorem 3.1 (eqs. (10)–(11)), Corollary 3.2 (eq. (12)) | `rowEquiv`, `entryCountVec`, `nonzeroColStab`, `rowSwapEquiv`, `identityStateProb`, `identityStatePMF`, `identityStateProb_eq`, `identityStateProb_eq_of_le_two`, `identityStateProb_self_eq`, `erratum_rowEquiv_not_rowSwapEquiv`, `erratum_thm_prob_counterexample`, `erratum_paper_prob_sum_ne_one` |
| [Papers/arxiv_2410_00221/CompressedProbabilities.lean](Papers/arxiv_2410_00221/CompressedProbabilities.lean) | Section 3.4 distinct-index sums, small-support lifting | `distinctTupleSum`, `distinctSum1`–`distinctSum6`, `eval_identityStateProb_compressed`, `liftDraw`, `liftDrawPair`, `eval_identityStateProb_liftDraw`, `eq_of_toIdentityState_liftDrawPair` |
| [Papers/arxiv_2410_00221/SmallCases.lean](Papers/arxiv_2410_00221/SmallCases.lean) | Table 3, Table 4 | `table3DrawPair`, `table3_state_bijective`, `table3_dissimilarities`, `table3_matrices`, `table3_probabilities`, `table4DrawPair`, `table4_state_bijective`, `table4_dissimilarities`, `table4_matrices`, `table4_probabilities`, `erratum_table4_caption_card`, `erratum_table4_case13_counterexample`, `erratum_table4_case20_counterexample` |
| [Papers/arxiv_2410_00221/ExpectedDissimilarity.lean](Papers/arxiv_2410_00221/ExpectedDissimilarity.lean) | Section 4 (eq. (13)), Theorem 4.1 (eq. (14)), Corollary 4.2, Theorem 4.3 | `identityStateDissimilarity`, `expectedDissimilarity`, `expectedDissimilarity_eq_sum_identityState`, `expectedDissimilarity_eq`, `expectedDissimilarity_self_le_iff`, `example_self_dissimilarity_gt_cross`, `half_add_expectedDissimilarity_le`, `half_add_expectedDissimilarity_eq_iff`, `polyploid_joint_witness` |
