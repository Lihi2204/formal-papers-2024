# Private Repair of a Single Erasure in Reed-Solomon Codes

Lean 4 formalization of `arXiv:2405.06583v1` (*Private Repair of a Single Erasure in Reed-Solomon Codes*).

## Formalization Notes

The notes below record the mathematical statement discrepancies found while formalizing Stanislav Kruglik, Han Mao Kiah, Son Hoang Dau, and Eitan Yaakobi, *"Private Repair of a Single Erasure in Reed-Solomon Codes"* (`arXiv:2405.06583v1`, compiled source `full_version.tex`), together with compiling counterexamples and the amended hypotheses used in the Lean 4 formalization.

---

### 1. Odd-Characteristic Sign of the Linear Coefficient $l_0$

- **Compiled location**: `arXiv:2405.06583v1`, Section II.B (`full_version.tex`, lines 248–252).
- **Statement in source**: The paper writes $L_W(x) = \prod_{\omega \in W} (x - \omega) = x \prod_{\omega \in W \setminus \{0\}} (x - \omega) = \sum_{j=0}^m l_j x^{|\mathbb{B}|^j}$ with $l_0 = -\prod_{w \in W \setminus \{0\}} w$.
- **Note**: Expanding $P_W(X) = X \prod_{w \in W \setminus \{0\}} (X - w)$ gives $[X^1] L_W(X) = \prod_{w \in W \setminus \{0\}} (-w) = (-1)^{|W| - 1} \prod_{w \in W \setminus \{0\}} w$. Over a finite field $B$ of odd characteristic and any $B$-subspace $W \le K$, $|W| - 1 = |B|^{\dim_B W} - 1$ is even, so $(-1)^{|W| - 1} = +1$ and therefore $l_0 = +\prod_{w \in W \setminus \{0\}} w$ in every characteristic (`InformationTheory.neg_one_pow_card_sub_one_eq_one` and `InformationTheory.subspacePolynomialLinearCoeff_eq_prod`). In odd characteristic with $0 < \dim_B W < [K : B]$, the literal minus sign negates $r_i(\beta)$ and causes trace reconstruction to recover $-f(\beta) \neq f(\beta)$.
- **Compiling counterexample**: [`Papers.arxiv_2405_06583.errata1_odd_char_linear_coeff_sign`](Papers/arxiv_2405_06583/Defs.lean) exhibits $W = \mathrm{span}_{\mathbb{F}_3}\{1\} \le \mathbb{F}_9$ over $\mathbb{F}_3$ where $l_0^{\mathrm{paper}} = 1 \neq -1 = [X^1] L_W(X)$, yielding recovery value $-1 \neq 1$ for $f = 1$.
- **Formalization**: Define $l_0(W) = [X^1] L_W(X) = \prod_{w \in W \setminus \{0\}} w$ across all characteristics (`InformationTheory.subspacePolynomialLinearCoeff`, used in `proposition_subspace_repair`).

---

### 2a. Zero Evaluation $R(\beta) = 0$ Under Unconditioned Construction II

- **Compiled location**: `arXiv:2405.06583v1`, Section III.C, eq. (6)–(9), Theorem 2, and Construction II (`full_version.tex`, lines 404, 413–415, 488, 495).
- **Statement in source**: $R(x) = \sum_{s=0}^{t-1} R_s x^s$ is constructed from $t$ independent uniformly random variables $\{R_s\}_{0 \le s \le t-1}$ from $\mathbb{F}$, while Recovery divides by $l_0 \lambda_\beta R(\beta)$ to rebuild $f(\beta)$ deterministically.
- **Note**: Uniform sampling of $(R_0, \dots, R_{t-1}) \in \mathbb{F}^t$ assigns positive probability $|\mathbb{F}|^{-1}$ to the event $R(\beta) = 0$ (and $|\mathbb{F}|^{-t}$ to $R \equiv 0$). On $R \equiv 0$, all queries and trace responses vanish identically for every codeword, so deterministic recovery (`IsCorrect`) fails on a positive-probability subset of the randomness space.
- **Compiling counterexample**: [`Papers.arxiv_2405_06583.errata2a_unconditioned_zero_eval_failure`](Papers/arxiv_2405_06583/SecretSharing.lean) instantiates the unconditioned scheme on $[4, 2]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ ($m = 1, t = 1$) and proves that $R = 0$ lies in the support and forces zero helper responses across all codewords, so no reconstruction map can achieve `IsCorrect`.
- **Formalization**:
  1. `unconditionedSecretSharing_isTPrivate_and_cond_correct` proves that unconditioned Construction II satisfies exact `IsTPrivate t` and recovers $c_{j^*}$ on the $(1 - |\mathbb{F}|^{-1})$-probability event $R(\beta) \neq 0$.
  2. `secretSharingScheme` and `theorem_secret_sharing_private_repair` restrict $R$ uniformly to `ValidMaskPoly K t β` $= \{R \in \mathbb{F}[X]_{< t} : R(\beta) \neq 0\}$, preserving exact `IsTPrivate t` while achieving 100% deterministic `IsCorrect`.

---

### 2b. Conditioning $R(\beta) \neq 0$ in Private Retrieval Violates Privacy

- **Compiled location**: `arXiv:2405.06583v1`, Section III.D, Corollary 1 (`full_version.tex`, lines 526–556).
- **Statement in source**: Transforms Construction II into a $t$-private retrieval scheme querying all $n$ nodes by additionally uploading $\kappa_0 = R(\beta)$ to node $\beta$.
- **Note**: Because an adversarial coalition $J$ in the retrieval setting can contain the target node $\beta$ itself, conditioning $R$ on $R(\beta) \neq 0$ leaks information whenever a coalition node observes $\kappa_{u_0} = 0$: if $\beta = u_0$, then $\kappa_{u_0} = R(u_0)$ cannot be $0$ (probability $0$), whereas if $\beta \neq u_0$, $\kappa_{u_0} = R(u_0)/(u_0 - \beta)$ can equal $0$ (e.g., via $R(X) = X - u_0$ when $t \ge 2$). (Minor proof text typos also appear on lines 543 and 550: coefficients indexed $R_1, \dots, R_t$ for $R_0, \dots, R_{t-1}$ and $\alpha_t - \alpha_t$ for $\alpha_t - \alpha_1$.)
- **Compiling counterexample**: [`Papers.arxiv_2405_06583.errata2b_retrieval_conditioned_not_private`](Papers/arxiv_2405_06583/Retrieval.lean) instantiates the $R(\beta) \neq 0$-conditioned retrieval scheme `conditionedRetrievalScheme` on $[4, 1]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ ($m = 1, t = 2$) and proves $\neg\mathrm{IsTPrivate}\, 1$ and $\neg\mathrm{IsTPrivate}\, 2$.
- **Formalization**:
  1. `corollary1_private_retrieval_unconditioned` (`secretSharingRetrievalScheme`) keeps $(R_0, \dots, R_{t-1}) \sim \mathrm{Unif}(\mathbb{F}^t)$, yielding exact `IsTPrivate t` across all coalitions $J$ (both $\beta \notin J$ and $\beta \in J$) and exact recovery on the $(1 - |\mathbb{F}|^{-1})$-probability event $R(\beta) \neq 0$.
  2. `corollary1_private_retrieval_t_eq_one` (`nonzeroConstRetrievalScheme`) at $t = 1$ with $n \ge |\mathbb{B}|^m + k$ samples $R_0 \sim \mathrm{Unif}(\mathbb{F}^\times)$, achieving both 100% deterministic `IsCorrect` and exact `IsTPrivate 1`.

---

### 3a. Degenerate Query Shaping $Q^{(j^*)} \equiv 1$ in Definition 5 (CRRS)

- **Compiled location**: `arXiv:2405.06583v1`, Section IV, Definition 5 and mask-degree argument (`full_version.tex`, lines 564–621).
- **Statement in source**: Any $t$-private canonical random linear repair scheme (CRRS) must satisfy $\deg R \ge t - 1$ (and hence the Section IV bandwidth lower bound).
- **Note**: Definition 5 leaves $Q^{(j^*)}(x)$ unconstrained aside from the helper-node factorization $r_i(\alpha_j) = P_i^{(j^*)}(\alpha_j) Q^{(j^*)}(\alpha_j) R(\alpha_j)$ ($j \neq j^*$). If $Q^{(j^*)}$ is independent of $j^*$ (specifically $Q^{(j^*)} \equiv 1$) and $R \equiv 1$ ($\deg R = 0$), then all scalar queries $\mathsf{Q}^{(j^*)}(\alpha_j) = 1$ are independent of $j^*$, making the CRRS $(n - 1)$-private (hence $t$-private for any $t \le n - 1$) while realizing valid evaluation matrices with bandwidth below $b_{\min}$.
- **Compiling counterexample**: [`Papers.arxiv_2405_06583.errata3a_trivial_Q_deg_zero_counterexample`](Papers/arxiv_2405_06583/MaskDegree.lean) exhibits an explicit CRRS on $[4, 2]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ with $Q \equiv 1$, $R \equiv 1$ ($\deg R = 0$), exact `IsTPrivate 3` and `IsTPrivate 2`, and valid evaluation matrices of bandwidth $4 < 6 = b_{\min}(2, 3, L(4, 4, 3))$.
- **Formalization**: Restrict the mask-degree impossibility proof (`crrs_inv_queryQ_deg_lt_not_isTPrivate` and `crrs_inv_queryQ_unif_deg_lt_not_isTPrivate`) to CRRS families carrying a target-separating denominator such as Construction II's $Q^{(j^*)}(\alpha) = (\alpha - \alpha_{j^*})^{-1}$.

---

### 3b. Helper Nonvanishing $R(\alpha_j) \neq 0$ and Parameter Boundary $k + t - 1 \le n - 1$ in Theorem 3

- **Compiled location**: `arXiv:2405.06583v1`, Section IV, eq. (13)–(14) and Theorem 3 (`full_version.tex`, lines 625–654).
- **Statement in source**: The reduction to $\tilde{\mathbb{M}}^{(j^*)}$ asserts
  $\mathrm{rank}_{\mathbb{B}}[\{R(\alpha_j) P_i(\alpha_j) Q(\alpha_j)\}_i] = \mathrm{rank}_{\mathbb{B}}[\{P_i(\alpha_j) Q(\alpha_j)\}_i]$
  for every $j$ (lines 626–629) and states Theorem 3 for an arbitrary $[n, k]_{\mathbb{F}}$ Reed–Solomon code without the boundary hypothesis $k + t - 1 \le n - 1$ (equivalently $k + t \le n$).
- **Note**:
  1. **Helper rank drop when $R(\alpha_j) = 0$**: If a draw $R$ vanishes at a helper point $\alpha_j$ ($j \neq j^*$), row $j$ of the realized Definition 6 evaluation matrix $\mathbb{M}^{(j^*)}$ becomes identically zero and has $\mathbb{B}$-rank $0$, strictly less than the unmasked row rank in $\tilde{\mathbb{M}}^{(j^*)}$. Consequently, the realized evaluation-matrix bandwidth (`rowBandwidth`) can fall below $b_{\min}$ even for Construction II (`secretSharingCRRS`) when $\deg R = t - 1$ and $R(\beta) \neq 0$. (In contrast, the fixed-download trace protocol `secretSharingScheme` downloads $\ell - m$ sub-symbols from every helper node regardless of zeros of $R$.)
  2. **Missing boundary hypothesis $k + t - 1 \le n - 1$**: When $k + t > n$, the unmasked code $\mathrm{RS}(\alpha, k + t - 1)$ has zero-dimensional dual (when $k + t - 1 \ge n$), and $L = \frac{1}{|\mathbb{F}|}((|\mathbb{F}| - 1)(n - k - t) + n - 1)$ can equal $0$ or become negative, making $(n - 1) / L$ undefined or negative inside $\log_{|\mathbb{B}|}((n - 1) / L)$.
- **Compiling counterexamples**:
  - [`Papers.arxiv_2405_06583.errata3b_eval_matrix_rank_drop_counterexample`](Papers/arxiv_2405_06583/LowerBound.lean): on $[4, 1]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ ($m = 1, t = 2$), `secretSharingCRRS` is `IsTPrivate 2`, and the support draw $R(X) = X - \alpha_1$ satisfies $\deg R = 1 = t - 1$ and $R(\alpha_0) \neq 0$, yet $R(\alpha_1) = 0$ drops helper row $1$'s rank to $0$ and yields `IsLinearRepairEvalMatrix (reedSolomonCode α 1) (ZMod 2) 0 (S.evalMatrix 0 R) 2` with `rowBandwidth = 2 < 3 = dauMilenkovicBound 2 3 (dauMilenkovicL 4 4 2)`.
  - [`Papers.arxiv_2405_06583.errata3b_k_add_t_gt_n_zero_L`](Papers/arxiv_2405_06583/LowerBound.lean): on $[4, 3]_{\mathbb{F}_4}$, $t = 2$ yields $L = 0$ and $t = 3$ yields $L < 0$.
- **Formalization**:
  1. `theorem_crrs_lower_bound` and `corollary2_optimal_bandwidth` formalize Theorem 3 and Corollary 2 at the realization level with explicit hypotheses $1 \le t$, $2 \le k + t$, $k + t \le n$, $\deg R \ge t - 1$, polynomial unmasked factorization $r_i = \tilde{r}_i \cdot R$, and helper nonvanishing $R(\alpha_j) \neq 0$ for all $j \in I$.
  2. `theorem_crrs_lower_bound_of_tPrivate` additionally assumes $Q^{(j^*)}(\alpha) = (\alpha - \alpha_{j^*})^{-1}$ and a constant mask degree `hdeg_eq` ($\forall j^*, r \in \mathrm{support},\, \deg R_r = d$) across the support so that `IsTPrivate t` forces $t - 1 \le d = \deg R_r$ for the realized draw `r`. (Note that `secretSharingCRRS` for $t \ge 2$ samples $R$ from all of `ValidMaskPoly K t (α jStar)` and therefore has non-constant mask degrees $0 \le \deg R \le t - 1$ on its support; `theorem_crrs_lower_bound` applies directly to its degree-$(t - 1)$ nonvanishing draws.)

## Source & Attribution

- **Title**: *Private Repair of a Single Erasure in Reed-Solomon Codes*
- **Author(s)**: Stanislav Kruglik, Han Mao Kiah, Son Hoang Dau, Eitan Yaakobi
- **Copyright**: Copyright © 2024 Stanislav Kruglik, Han Mao Kiah, Son Hoang Dau, Eitan Yaakobi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06583 (`arXiv:2405.06583v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, concrete examples, and statement-discrepancy counterexamples in `Papers/arxiv-2405.06583/` and its supporting coding-theory library modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

All compiled mathematical statements of `arXiv:2405.06583v1` (Sections I–V, Definitions 1–6, Lemmas 1–2, Proposition 1, Constructions I–II, Theorems 1–3, Corollaries 1–2, Remarks 1–2, Examples 1–2, Figure 1, and Section V's analytical optimal point over $\mathrm{GF}(2^8)$) are formalized. In Section V, Figure 2 (`Fig2_new.png`) plots empirical minimum-overall-bandwidth curves across swept numbers of available helper nodes (`Theorem 2` and `Theorem 3` curves); those plotted sweep curves are outside the formal theorem scope, while the underlying general theorems (`theorem_secret_sharing_private_repair`, `theorem_crrs_lower_bound`, `corollary2_optimal_bandwidth`) and the highlighted analytical operating point ($n = 256, k = 99, t = 30, m = 7$ achieving $255$ bits in `section5_gf256_optimal_point`) are formally proved. Where compiled claims require amended hypotheses (e.g., characteristic-independent sign of $l_0$, $R(\beta) \neq 0$ conditioning in Construction II vs. unconditioned sampling in Corollary 1, non-trivial denominator shaping $Q^{(j^*)}$, realization-level $\deg R \ge t - 1$ and helper nonvanishing $R(\alpha_j) \neq 0$, constant support mask degree `hdeg_eq` in `theorem_crrs_lower_bound_of_tPrivate`, and $k + t \le n$), both the amended theorems and concrete counterexamples for the literal wording are documented in `## Formalization Notes`.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2405_06583`)

- [`Papers/arxiv-2405.06583.lean`](Papers/arxiv_2405_06583/): Re-exports all seven paper modules.
- [`Defs.lean`](Papers/arxiv_2405_06583/Defs.lean): Section II preliminaries (`reedSolomonCode_eq_grsCode_ones`, `grsNodalUnit_inv_eq_prod_sub`, `parityCheck_sum_eq_zero`, `trace_reconstruction`), subspace-polynomial repair (`subspaceParityCheckPoly`, `subspaceRepairQuery`, `subspaceRepairRecover`, `proposition_subspace_repair`), Formalization notes 1 (`errata1_odd_char_linear_coeff_sign`), discrete probability helpers (`uniformPMF`, `uniformPMFOfFinset`, `discreteCondProb`), and Section III.A Definition 3 (`PrivateRepairScheme`, `IsCorrect`, `IsTPrivate`, `isTPrivate_iff_marginal_eq`, `isTPrivate_iff_uniform_fiber_card_eq`).
- [`HiddenSubspace.lean`](Papers/arxiv_2405_06583/HiddenSubspace.lean): Section III.B Lemma 1 (`subspacePolynomialRange_injective`), Lemma 2 (`subspacePolynomialRangeEquiv`, `existsUnique_subspace_subspacePolynomialRange_eq`), Construction I (`HiddenSubspaceRand`, `hiddenSubspaceRandEquivLinearIndependent`, `hiddenSubspaceRand_twoStage_eq_uniformPMF`, `hiddenSubspaceScheme`), Theorem 1 (`theorem_hidden_subspace_private_repair`), Example 1 & Figure 1 (`example1_systematic_f4`, `example1_hidden_subspace_f4`), and failure of $2$-privacy (`hiddenSubspaceScheme_not_isTPrivate`, `hiddenSubspace_not_two_private`).
- [`SecretSharing.lean`](Papers/arxiv_2405_06583/SecretSharing.lean): Section III.C unconditioned and repaired Construction II (`secretSharingParityCheckPoly`, `unconditionedSecretSharingScheme`, `unconditionedSecretSharing_isTPrivate_and_cond_correct`, `ValidMaskPoly`, `card_validMaskPoly`, `secretSharingScheme`), Theorem 2 (`theorem_secret_sharing_private_repair`), Example 2 (`example2_secret_sharing_f8`), and Formalization notes 2a (`errata2a_unconditioned_zero_eval_failure`).
- [`Retrieval.lean`](Papers/arxiv_2405_06583/Retrieval.lean): Section III.D Definition 4 (`PrivateRetrievalScheme`), Corollary 1 (`secretSharingRetrievalScheme`, `corollary1_private_retrieval_unconditioned`, `nonzeroConstRetrievalScheme`, `corollary1_private_retrieval_t_eq_one`), and Formalization notes 2b (`conditionedRetrievalScheme`, `errata2b_retrieval_conditioned_not_private`).
- [`CanonicalRepair.lean`](Papers/arxiv_2405_06583/CanonicalRepair.lean): Section IV Definition 5 (`CanonicalRandomRepairScheme`), Definition 6 (`evalMatrix`, `rowBandwidth`, `isLinearRepairEvalMatrix`), scalar-query $t$-privacy (`IsTPrivate`, `isTPrivate_iff_marginal_eq`), and Remark 1 (`secretSharingCRRS`, `secretSharingCRRS_isTPrivate`).
- [`MaskDegree.lean`](Papers/arxiv_2405_06583/MaskDegree.lean): Section IV Vandermonde linear system (`vandermonde_crrs_unique_solution`), mask-degree $< t - 1$ impossibility (`crrs_inv_queryQ_deg_lt_not_isTPrivate`, `crrs_inv_queryQ_unif_deg_lt_not_isTPrivate`), and Formalization notes 3a (`errata3a_trivial_Q_deg_zero_counterexample`).
- [`LowerBound.lean`](Papers/arxiv_2405_06583/LowerBound.lean): Unmasked evaluation-matrix reduction (`unmasked_isLinearRepairEvalMatrix`, `unmasked_isLinearRepairEvalMatrix_of_crrs`, `secretSharingCRRS_unmasked_isLinearRepairEvalMatrix`), fractional bound (`fractional_bound_le_of_isLinearRepairEvalMatrix`, `fractional_bound_private_le_of_isLinearRepairEvalMatrix`), Theorem 3 (`theorem_crrs_lower_bound`, `theorem_crrs_lower_bound_of_tPrivate`), Remark 2 (`recover_mul_mask_eval_iff`, `mul_mask_eval_collapse_of_eval_zero`), Corollary 2 (`corollary2_optimal_bandwidth`, `secretSharing_attains_corollary2_bound`), joint non-vacuity (`theorem_crrs_lower_bound_nonvacuity_f8`), Section V $\mathrm{GF}(2^8)$ point (`section5_gf256_optimal_point`), and Formalization notes 3b (`errata3b_eval_matrix_rank_drop_counterexample`, `errata3b_k_add_t_gt_n_zero_L`).

### Reusable Coding-Theory Library Modules (`namespace InformationTheory`)

- [`PaperLib/InformationTheory/Coding/SubspaceRepair.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/SubspaceRepair.lean): General finite-field subspace polynomial linear coefficient (`subspacePolynomialLinearCoeff_eq_prod` across all characteristics), quotient parity-check polynomials (`subspacePolynomialQuot`), image subspace (`subspacePolynomialRange`), trace-dual reconstruction (`subspacePolynomialRepair_reconstruction`), and linear repair evaluation matrices (`IsLinearRepairEvalMatrix`, `isLinearRepairEvalMatrix_subspaceRepair`).
- [`PaperLib/InformationTheory/Coding/DauMilenkovicBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/DauMilenkovicBound.lean): General Dau–Milenkovic exponential-sum inequality (`sum_pow_neg_finrank_le_dauMilenkovicL`), supporting-hyperplane integer-program lower bound (`dauMilenkovicBound_le_sum_of_sum_zpow_le`, `dauMilenkovicBound_le_of_isLinearRepairEvalMatrix`), and full-length power-of-$q$ attainment (`dauMilenkovicBound_eq_of_eq_pow`).

## Paper-to-Lean Result Index

| Source item (`full_version.tex`) | Primary Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Def. 1, eq. (1), eq. (2) | `reedSolomonCode_eq_grsCode_ones`, `grsNodalUnit_inv_eq_prod_sub`, `parityCheck_sum_eq_zero`, `trace_reconstruction` | Exact |
| Def. 2, eqs. (3)–(5), Prop. 1 | `subspaceParityCheckPoly`, `subspace_parityCheck_equation`, `proposition_subspace_repair` | Amended sign (see Formalization notes 1) |
| Def. 3 | `PrivateRepairScheme`, `IsCorrect`, `IsTPrivate` | Exact |
| Lemmas 1–2 | `subspacePolynomialRange_injective`, `subspacePolynomialRangeEquiv`, `existsUnique_subspace_subspacePolynomialRange_eq` | Exact |
| Construction I, Thm. 1 | `hiddenSubspaceScheme`, `theorem_hidden_subspace_private_repair` | Exact |
| Example 1, Fig. 1, $t \ge 2$ remark | `example1_systematic_f4`, `example1_hidden_subspace_f4`, `hiddenSubspaceScheme_not_isTPrivate`, `hiddenSubspace_not_two_private` | Exact |
| Construction II, Thm. 2 | `unconditionedSecretSharing_isTPrivate_and_cond_correct`, `secretSharingScheme`, `theorem_secret_sharing_private_repair` | Repaired conditioning (see Formalization notes 2a) |
| Example 2 | `example2_secret_sharing_f8` | Exact |
| Def. 4, Cor. 1 | `PrivateRetrievalScheme`, `corollary1_private_retrieval_unconditioned`, `corollary1_private_retrieval_t_eq_one` | Repaired conditioning (see Formalization notes 2b) |
| Def. 5, Remark 1, Def. 6 | `CanonicalRandomRepairScheme`, `secretSharingCRRS`, `secretSharingCRRS_isTPrivate`, `evalMatrix`, `isLinearRepairEvalMatrix` | Exact |
| Eqs. (11)–(12), mask degree $\ge t - 1$ | `vandermonde_crrs_unique_solution`, `crrs_inv_queryQ_deg_lt_not_isTPrivate` | Repaired $Q^{(j^*)}$ assumption (see Formalization notes 3a) |
| Eq. (13), Thm. 3, eq. (14), Remark 2, Cor. 2 | `fractional_bound_private_le_of_isLinearRepairEvalMatrix`, `theorem_crrs_lower_bound`, `theorem_crrs_lower_bound_of_tPrivate`, `recover_mul_mask_eval_iff`, `corollary2_optimal_bandwidth` | Amended hypotheses (see Formalization notes 3b) |
| Sec. V analytical point ($[256, 99]_{\mathrm{GF}(2^8)}, t=30, m=7$) | `section5_gf256_optimal_point` | Exact (empirical plot curves excluded) |
