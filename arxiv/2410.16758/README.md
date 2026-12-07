# Polynomial Expressions for the Dimensions of the Representations of Symmetric Groups and Restricted Standard Young Tableaux (`arXiv:2410.16758`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by **Avichai Cohen** and **Shaul Zemel** (`arXiv:2410.16758`, *European Journal of Combinatorics*, 2026).

## Formalization Notes

Source paper: Avichai Cohen and Shaul Zemel, *Polynomial expressions for the dimensions of the representations of symmetric groups and restricted standard Young tableaux*, `arXiv:2410.16758` (`main.tex`), *European Journal of Combinatorics*, 2026, DOI: https://doi.org/10.1016/j.ejc.2025.104242.

Below we record three statement-level discrepancies encountered while formalizing the compiled source in Lean 4, together with their mechanized counterexamples and adjusted formulations inside `namespace Papers.arxiv_2410_16758`.

### 1. Binomial Lower Index in the Tail-Row Self-Expansion (`main.tex`, Section 3, line 371)

- **Compiled statement (`main.tex`, line 371)**: Writing an arbitrary partition $\lambda = (\lambda_1, \dots, \lambda_{\ell(\lambda)}) \vdash k$ as $(\lambda_1, \mu)$ with $\mu := (\lambda_2, \dots, \lambda_{\ell(\lambda)})$, the concluding display of Section 3 states
  $$f^\lambda = f^{(\lambda_1, \mu)} = \sum_{h=0}^{\ell(\lambda)-1} (-1)^h a_{\mu, h} \binom{k}{k - h} = \sum_{h=0}^{\ell(\lambda)-1} (-1)^h f_h^\mu \binom{k}{k - h}.$$
- **Analysis**: Equation (2) (`main.tex`, line 224) expands $f^{(n - k_{\mathrm{tail}}, \mu)} = \sum_{h=0}^{\ell(\mu)} (-1)^h a_{\mu, h} \binom{n}{k_{\mathrm{tail}} - h}$ for a partition $\mu \vdash k_{\mathrm{tail}}$. Specializing to $n = k = |\lambda|$ and $\mu \vdash k - \lambda_1$ (with $k \ge 1$ so the first row $\lambda_1$ is present and $\ell(\mu) = \ell(\lambda) - 1$) substitutes $k_{\mathrm{tail}} = |\mu| = k - \lambda_1$, giving the binomial factor $\binom{k}{|\mu| - h} = \binom{k}{k - \lambda_1 - h}$ rather than $\binom{k}{k - h}$.
- **Mechanized counterexamples (`Papers/arxiv-2410.16758/CoefficientCounting.lean`)**:
  - On $\lambda = (2, 1) \vdash 3$ ($\mu = (1) \vdash 1$, $\ell(\lambda) = 2$), $f^{(2, 1)} = 2$, whereas the printed sum with $\binom{3}{3 - h}$ evaluates to $1 \cdot \binom{3}{3} - 1 \cdot \binom{3}{2} = -2 \ne 2$: `Papers.arxiv_2410_16758.intCast_standardCount_twoOne_ne_printed_tailRows_sum` and universal negation `Papers.arxiv_2410_16758.not_forall_pos_intCast_standardCount_eq_printed_tailRows_sum`.
  - On $\lambda = (3, 2, 1) \vdash 6$ ($\mu = (2, 1) \vdash 3$, $\ell(\lambda) = 3$), $f^{(3, 2, 1)} = 16$, whereas the printed sum with $\binom{6}{6 - h}$ evaluates to $2 \cdot \binom{6}{6} - 2 \cdot \binom{6}{5} + 1 \cdot \binom{6}{4} = 5 \ne 16$: `Papers.arxiv_2410_16758.intCast_standardCount_threeTwoOneDiagram_ne_printed_tailRows_sum`.
- **Adjusted formulation (`Papers/arxiv-2410.16758/CoefficientCounting.lean`)**: Proven for every nonempty Young diagram `0 < μ.card` (`\binom{|\mu|}{|\mathrm{tailRows}(\mu)| - h}`) in `Papers.arxiv_2410_16758.intCast_standardCount_eq_sum_tailRows_restrictedStandardCount`, `Papers.arxiv_2410_16758.cast_standardCount_eq_sum_tailRows_restrictedStandardCount`, `Papers.arxiv_2410_16758.intCast_standardCount_eq_sum_tailRows_altBinomCoeffInt`, and `Papers.arxiv_2410_16758.cast_standardCount_eq_sum_tailRows_altBinomCoeff`, with necessity of `0 < μ.card` characterized in `Papers.arxiv_2410_16758.intCast_standardCount_eq_sum_tailRows_restrictedStandardCount_iff`.

### 2. Nonemptiness Guard (`k ≥ 1`) in Theorem 2.4 (line 234) and Proposition 3.1 (line 294)

- **Compiled statements (`main.tex`, lines 95, 234, 294)**: The Introduction (`main.tex`, line 95) explicitly sets up the paper for "every partition $\lambda$ of a non-negative integer $k$". Theorem 2.4 (line 234) states $f^\lambda = \sum_{v \in \mathrm{IC}(\lambda)} f^{\lambda - v}$ for "any partition $\lambda$", and Proposition 3.1 (line 294) states $a_{\lambda, 0} = a_{\lambda, 1} = f^\lambda$ for "every partition $\lambda$" (starting its inductive proof on line 298 at $k = 1$).
- **Analysis**: For the empty partition $\emptyset \vdash 0$ ($k = 0$, $\ell(\emptyset) = 0$), there is a unique empty standard Young tableau ($f^\emptyset = 1$) and $p_\emptyset(x) = 1$, so $a_{\emptyset, 0} = 1 = f^\emptyset$ holds unconditionally (`Papers.arxiv_2410_16758.altBinomCoeff_zero`). However, $\mathrm{IC}(\emptyset) = \emptyset$ has empty corner sum $0 \ne 1 = f^\emptyset$, and $a_{\emptyset, 1} = 0 \ne 1 = f^\emptyset$ because $1 > 0 = \ell(\emptyset)$.
- **Mechanized counterexamples & sharp characterizations (`RasalaPolynomial.lean`, `CoefficientCounting.lean`)**:
  - Corner branching at $k = 0$: `Papers.arxiv_2410_16758.not_forall_standardCount_eq_sum_corners`, with sharp equivalence `0 < μ.card` in `Papers.arxiv_2410_16758.standardCount_eq_sum_corners_iff` (extending `TauCeti.standardCount_eq_sum_corners`).
  - Coefficient $a_{\lambda, 1}$ at $k = 0$: `Papers.arxiv_2410_16758.altBinomCoeff_bot_one_ne_standardCount`, `Papers.arxiv_2410_16758.not_forall_altBinomCoeff_one_eq_standardCount`, and `Papers.arxiv_2410_16758.not_forall_partition_altBinomCoeff_one_eq_standardCount`, paired with the adjusted formulations `Papers.arxiv_2410_16758.altBinomCoeff_one`, `Papers.arxiv_2410_16758.altBinomCoeff_ofPartition_one`, and `Papers.arxiv_2410_16758.altBinomCoeff_one_eq_standardCount_iff`.

### 3. Sign Exponent in Prose Definition Preceding Equation (2) (`main.tex`, Section 2, line 222)

- **Compiled text (`main.tex`, lines 222–225)**: Line 222 writes "By setting $a_{\lambda, h} \coloneqq (-1)^{k - h} b_{\lambda, k - h}$, the latter expression becomes $f^{(n - k, \lambda)} = \sum_{h=0}^{\ell(\lambda)} (-1)^h a_{\lambda, h} \binom{n}{k - h}$."
- **Analysis**: Substituting $a_{\lambda, h} = (-1)^{k - h} b_{\lambda, k - h}$ into $\sum_{h=0}^{\ell(\lambda)} (-1)^h a_{\lambda, h} \binom{n}{k - h}$ introduces an overall factor $(-1)^k$, which equals $-1$ whenever $k$ is odd. For example, on $\lambda = (1) \vdash 1$ at $h = 0$, $b_{(1), 1} = 1$ gives $(-1)^{1 - 0} b_{(1), 1} = -1 < 0$ (`Papers.arxiv_2410_16758.neg_one_pow_sub_mul_rasalaBinomCoeff_vertical_one`). Equation (2) (`main.tex`, line 224) and all subsequent results (Lemma 2.6, Proposition 2.7, Proposition 3.1, Theorem 3.7) consistently use $a_{\lambda, h} \coloneqq (-1)^h b_{\lambda, k - h}$, formalized in `Papers.arxiv_2410_16758.altBinomCoeff` and `Papers.arxiv_2410_16758.altBinomCoeffInt`.

### Minor Typographical Notes in Prose and Proofs

Several local typographical slips in prose or intermediate displays do not affect the mathematical statements once standard notation is restored: line 135 writes $p_k(n)$ for $p_h(n)$ in Lemma 1.1; line 190 writes "$n \ge \lambda_1$" in parenthetical prose for the valid first-row threshold $n - k \ge \lambda_1$; line 208 includes an extra $+\lambda_1$ in $h_{1, j} = n - k + \lambda_1 - j + \mu_j$ that is immediately omitted on line 209; line 375 writes $0 \le \alpha < h - k$ in introductory prose for $1 \le \alpha \le k - h$; line 490 cites Corollary 4.9 (actually Theorem 4.9) in place of Corollary 4.8; and the example diagram on lines 514–516 labels the four bijection columns with subscripts $\alpha = 0, 1, 2, 3$ in place of $\alpha = 1, 2, 3, 4$ (while all 40 displayed tableaux follow $\varphi_{\lambda, 2, \alpha}$ and $\phi_{\lambda, 2, \alpha}$ for $\alpha = 1, 2, 3, 4$).

## Source & Attribution

- **Title**: *Polynomial expressions for the dimensions of the representations of symmetric groups and restricted standard Young tableaux*
- **Author(s)**: Avichai Cohen, Shaul Zemel
- **Copyright**: Copyright © 2026 Avichai Cohen, Shaul Zemel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16758 (`arXiv:2410.16758v1`; formalized from `main.tex`, where `NOTICE` records the unversioned arXiv identifier `2410.16758`); DOI: https://doi.org/10.1016/j.ejc.2025.104242; *European Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, mathematical remark, and concrete example in `main.tex` is proved inside `namespace Papers.arxiv_2410_16758` (exported via `Papers/arxiv-2410.16758.lean`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture or preprint hypotheses.

Canonical shared carriers reused from `Mathlib`, `TauCeti`, and `PaperLib`:
- Rational binomial polynomials `Ring.choose (Polynomial.X : ℚ[X]) h`, rational basis `TauCeti.binomialPolynomialBasis ℚ`, and integer-valued polynomial subalgebra `Polynomial.intValued ℤ ℚ` with Pólya `ℤ`-basis `Polynomial.intValuedIntBasis ℚ`.
- Young diagrams `YoungDiagram`, integer partitions `Nat.Partition`, top-row prepending `YoungDiagram.consRow`, standard Young tableaux `TauCeti.StandardYoungTableau`, and counts `TauCeti.standardCount` (together with the Frame–Robinson–Thrall hook-length formula and corner branching rule in `TauCeti`).
- Symmetric-group Specht representations `TauCeti.spechtModule` (over `ℚ`) and `TauCeti.spechtModuleℂ` (over `ℂ`).

Cells of a Young diagram `μ` are 0-indexed pairs `(i, j) : ℕ × ℕ` in English notation and tableau labels live in `Fin μ.card` (`0, …, μ.card - 1`), corresponding by subtracting `1` to the paper's 1-indexed entries `1, …, k` on a partition `λ ⊢ k`.

## Module Map & Main Results

| Module | Paper Section | Key Declarations in `namespace Papers.arxiv_2410_16758` |
|:--- |:--- |:--- |
| `BinomialBasis.lean` | Section 1 | `ringChoose_X_rat_eq_inv_factorial_mul_prod`, `comp_sub_X_ringChoose_X_rat`, `binomialPolynomialDegreeLEBasis`, `eval_intCast_ringChoose_X_mem_range` (Lemma 1.1), `mem_range_intCast_of_eventually_eval_mem` (Proposition 1.2), `forall_le_eq_zero_iff_forall_eval_natCast_eq_zero` (Lemma 1.3) |
| `RasalaPolynomial.lean` | Section 2, Part I | `prod_hookLength_consRow`, `cast_standardCount_consRow_eq_div` (Eq. (1)), `rasalaPoly`, `degree_rasalaPoly`, `eval_natCast_rasalaPoly`, `prod_X_sub_C_dvd_rasalaPoly` (Proposition 2.2), `standardCount_eq_sum_corners_iff` (Theorem 2.4), `comp_X_add_one_sub_rasalaPoly` (Eq. (3)) |
| `PartitionPolynomial.lean` | Section 2, Part II | `rasalaBinomCoeff`, `rasalaBinomCoeff_mem_range_intCast`, `rasalaBinomCoeff_eq_zero_of_add_colLen_lt` (Proposition 2.3), `altBinomCoeff`, `altBinomCoeffInt`, `cast_standardCount_consRow_eq_sum_altBinomCoeff` (Eq. (2)), `altBinomCoeff_eq_sum_corners` (Lemma 2.5), `altBinomCoeff_vertical` (Lemma 2.6), `altBinomCoeff_pos` (Proposition 2.7) |
| `RestrictedTableaux.lean` | Section 3, Part I | `rowIndex`, `colIndex`, `cellOf`, `ofTableau`, `rowIndex_lt_succ_iff_colIndex_le`, `IsRowIncreasing`, `restrictedSYT`, `restrictedStandardCount` (Definition 3.2), `mem_restrictedSYT_zero_iff_apply_first_col` |
| `TransposeBranching.lean` | Section 3, Part II | `restrictedSYTTwoComplEquivTranspose`, `restrictedStandardCount_two_add_transpose` (Proposition 3.3), `transposeSelf`, `xor_mem_restrictedSYT_two_transposeSelf`, `even_standardCount_of_transpose_eq` (Corollary 3.4), `restrictedCornerFiberEquiv` (Remark 3.5), `restrictedStandardCount_eq_sum_corners` (Lemma 3.6), `threeThreeTwoTwoDiagram`, `threeTwoOneDiagram` |
| `CoefficientCounting.lean` | Introduction & Section 3, Part III | `altBinomCoeff_zero`, `altBinomCoeff_one` (Proposition 3.1), `altBinomCoeff_eq_restrictedStandardCount` (Theorem 3.7 & first main theorem), `intCast_finrank_spechtModuleℂ_consRow_eq_sum_restrictedStandardCount`, `tailRows`, `intCast_standardCount_eq_sum_tailRows_restrictedStandardCount` |
| `AlphaBijection.lean` | Section 4, Part I | `decreaseAlphaParam`, `increaseAlphaParam`, `isCorner_cellOf_decreaseAlphaParam` (Lemma 4.2), `decreaseAlphaBase` (Definition 4.1, Proposition 4.3), `increaseAlphaBase` (Definition 4.4, Proposition 4.5), `increaseAlphaParam_decreaseAlphaBase` (Lemma 4.6), `alphaShiftBaseEquiv` (Proposition 4.7), `restrictedStandardCount_eq_pred_of_card_eq` (Corollary 4.8), `restrictedStandardCount_eq_of_add_le_card` (Theorem 4.9) |
| `GeneralizedAlphaBijection.lean` | Introduction & Section 4, Part II | `altBinomCoeff_eq_restrictedStandardCount_of_add_le`, `decreaseAlpha`, `increaseAlpha`, `alphaShiftEquiv`, `decreaseAlpha_extend`, `restrict_decreaseAlpha`, `restrictedCornerFiberEquiv_alphaShiftEquiv`, `alphaShiftOfPartition_summary` (Remark 4.10 & second main theorem), `threeTwoOneAlphaTable`, `increaseAlpha_threeTwoOneAlphaTable`, `restrictedSYT_threeTwoOneDiagram_two_eq_image` |
