# Confluent Vandermonde Matrix and Related Topics (`arXiv:2403.01474`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All four items below concern minor typographical or display discrepancies in `vch.tex` (`arXiv:2403.01474`, dated 2025-08-25). Each discrepancy has an explicit counterexample witness in Lean under standard Lean axioms together with the exact corrected formulation.

### 1. Last column of $V_{\lambda^{(m)}}^{(d)}$ (Eq. (5) and Definition 2.1, `vch.tex:221–246`)

- **Source text**: Both Eq. (5) (`vch.tex:221–227`) and Definition 2.1 (`vch.tex:239–247`) display the final column (corresponding to the $c_{d-1} x^{d-1}$ coefficient, i.e., column index $j = d - 1$ in $0$-based indexing) in row $r$ ($1 \le r \le m - 1$) as $\binom{d}{r} \lambda^{d - 1 - r}$ rather than $\binom{d - 1}{r} \lambda^{d - 1 - r}$.
- **Context**: The formula $\mathcal{D}^{(r)} p(x) = \sum_{i = r}^{d - 1} c_i \binom{i}{r} x^{i - r}$ immediately preceding Eq. (5) (`vch.tex:215–217`) and the $d = 5$ Example 2.2 (`vch.tex:267–273`, whose last column entries in rows $r = 1$ are $4 \lambda_2^3 = \binom{4}{1} \lambda_2^3$ and $4 \lambda_3^3 = \binom{4}{1} \lambda_3^3$) both give $\binom{j}{r} \lambda^{j - r}$ for $0 \le j < d$.
- **Lean witness**: `Papers.arxiv_2403_01474.errata_def_vlamd_last_col_counterexample` (`ConfluentVandermonde.lean`) verifies over $\mathbb{R}$ for $d = 3$, $m = 2$, $\lambda = 1$, and $p(x) = x^2$ that $(\mathcal{D}^{(1)} p)(1) = 2$ matches $\binom{2}{1} \cdot 1^1 = 2$, while $\binom{3}{1} \cdot 1^{3 - 2} = 3 \neq 2$.
- **Formalized statement**: `Papers.arxiv_2403_01474.confluentVandermondeBlock` defines entry $(r, j)$ as $\binom{j}{r} \lambda^{j - r}$, yielding `Papers.arxiv_2403_01474.confluentVandermondeBlock_mulVec_polyCoeffVec`.

### 2. Factoring $V_\Lambda^{-1}$ in Section 6 prose (`vch.tex:660`)

- **Source text**: Line 660 writes $V_\Lambda^{-1} = \hat{H}_\Lambda^{-1} T_\Lambda^{-1}$.
- **Context**: Since $T_\Lambda = V_\Lambda \hat{H}_\Lambda$ (`vch.tex:551`), inverting gives $V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$, which is stated and used nine lines later in Example 6.1 (`vch.tex:669`: $H_\Lambda = V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$).
- **Lean witness**: `Papers.arxiv_2403_01474.errata_sec6_hermite_inv_formula_counterexample` (`PartialFractionsAndHermite.lean`) verifies for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ over $\mathbb{Q}$ that $V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$ holds whereas $\hat{H}_\Lambda^{-1} T_\Lambda^{-1} \neq V_\Lambda^{-1}$.
- **Formalized statement**: `Papers.arxiv_2403_01474.hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv`.

### 3. Missing hat on $\hat{h}_{2,1}(x)$ in Example 6.1 (`vch.tex:673`)

- **Source text**: Line 673 writes $h_{2,0}(x) = \frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}h_{2,1}(x)$ in the middle expression, omitting the hat on $\hat{h}_{2,1}(x)$ (the rightmost factored expression $(x - 1)\left(\frac{1}{18} + \frac{1}{108}(x - 3)\right)(x - 6)^2$ matches $\frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}\hat{h}_{2,1}(x)$).
- **Lean witness**: `Papers.arxiv_2403_01474.errata_sec6_example_h20_counterexample` (`PartialFractionsAndHermite.lean`) verifies over $\mathbb{Q}$ that $\frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}\hat{h}_{2,1}(x) = h_{2,0}(x)$, while $\frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}h_{2,1}(x) \neq h_{2,0}(x)$.
- **Formalized statement**: `Papers.arxiv_2403_01474.hermiteBasisPoly_example` and `hermiteBasisPoly_eq_sum_partialFracBasisPoly`.

### 4. Real-case product rule display in proof of Proposition 7.2 (`vch.tex:757`)

- **Source text**: Inside the proof of Proposition 7.2 (`vch.tex:757`), the real-case illustration writes
  $$\frac{1}{r!}\cdot \frac{d^r}{dx^r} (xf(x))\Big|_{x = \lambda} = \frac{1}{r!}\left( \binom{r}{1}\frac{d^{r-1}}{dx^{r-1}} (f(x)) + x\cdot \frac{d^r}{dx^r} (xf(x)) \right)\Big|_{x = \lambda},$$
  including an extra factor of $x$ inside $\frac{d^r}{dx^r}(xf(x))$ on the right-hand side instead of $\frac{d^r}{dx^r}(f(x))$.
- **Lean witness**: `Papers.arxiv_2403_01474.errata_sec7_prodrule_real_proof_counterexample` (`CompanionAndJordan.lean`) verifies over $\mathbb{R}$ for $r = 1$, $f(x) = x$, and $\lambda = 1$ that the left-hand side and corrected right-hand side equal $2$, whereas the printed right-hand side evaluates to $3 \neq 2$.
- **Formalized statement**: The statement of Proposition 7.2 (`vch.tex:748`) itself is exact and is formalized in `Papers.arxiv_2403_01474.eval_hasseDeriv_X_mul_of_pos` and `confluentEval_X_mul`.

## Source & Attribution

- **Title**: *Confluent Vandermonde matrix and related topics*
- **Author(s)**: Chi-Kwong Li, Jephian C. -H. Lin
- **Copyright**: Copyright © 2025 Chi-Kwong Li, Jephian C. -H. Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01474 (`arXiv:2403.01474v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This Lean 4 formalization covers the entire compiled source `vch.tex` (`arXiv:2403.01474`, dated 2025-08-25), Sections 1–7, inside `namespace Papers.arxiv_2403_01474`. All theorems and examples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Four local typographical/display discrepancies in `vch.tex` (at lines 221–246, 660, 673, and 757) are documented in `## Formalization Notes`, accompanied by explicit Lean counterexample theorems and exact amended statements.

## Module Map

- **`Papers.arxiv_2403_01474.ConfluentVandermonde`** ([`ConfluentVandermonde.lean`](Papers/arxiv_2403_01474/ConfluentVandermonde.lean)) — Sections 1–3:
  - Coefficient-vector correspondence `polyCoeffVec`, `polyOfCoeffVec`, and `Polynomial.degreeLTEquiv`; classical Vandermonde evaluation `vandermonde_mulVec_polyCoeffVec` and interpolation uniqueness (`existsUnique_degreeLT_eval_eq`, `existsUnique_degreeLT_real_eval_eq`).
  - Hasse derivatives $\mathcal{D}^{(r)}$ over arbitrary commutative semirings and fields: explicit sum `hasseDeriv_eq_sum_Ico`, characteristic-zero and real comparison `(r!)⁻¹ • derivative^[r]`, bivariate shift `[y^r] p(x + y)`, Taylor expansion around $\lambda$ (`sum_hasseDeriv_X_sub_C_pow_eq`), and root-shift formula `eval_hasseDeriv_X_sub_C_pow_mul`.
  - Confluent Vandermonde blocks `confluentVandermondeBlock`, flattened block index equivalence `confluentIndexEquiv`, square confluent Vandermonde matrices `confluentVandermonde` ($V_\Lambda$), confluent evaluation `confluentEval` ($\mathrm{eval}_\Lambda$), $V_\Lambda [p(x)] = \mathrm{eval}_\Lambda(p(x))$, the $5 \times 5$ example `confluentVandermonde_example_basic`, and the monic nodal polynomial `nodalPoly`.
- **`Papers.arxiv_2403_01474.LUFactorization`** ([`LUFactorization.lean`](Papers/arxiv_2403_01474/LUFactorization.lean)) — Section 4:
  - Newton-type prefix polynomials `newtonPrefixPoly`, upper-unitriangular factors `luUpperInv` ($U^{-1}$) and `luUpper` ($U$), lower-triangular factor `luLower` ($L$), $V_\Lambda U^{-1} = L$, and LU factorization `confluentVandermonde_eq_luLower_mul_luUpper` ($V_\Lambda = L U$).
  - Determinant formula `det_confluentVandermonde` ($\prod_{i < j} (\lambda_j - \lambda_i)^{m_i m_j}$) and invertibility over integral domains, commutative rings (`isUnit_confluentVandermonde_of_pairwise_isUnit_sub`), and fields (`isUnit_confluentVandermonde`).
  - Worked $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ computation including `injective_example_nodes_iff` ($\mathrm{char}(\mathbb{F}) \notin \{2, 3, 5\}$) and Chinese Remainder Theorem equivalence (`nodalQuotientEquivPi`, `isUnit_confluentVandermonde_iff_forall_existsUnique_smodEq`).
- **`Papers.arxiv_2403_01474.PartialFractionsAndHermite`** ([`PartialFractionsAndHermite.lean`](Papers/arxiv_2403_01474/PartialFractionsAndHermite.lean)) — Sections 5–6:
  - Partial fraction basis polynomials `partialFracBasisPoly` ($\hat{h}_{j, r}$), coefficient matrix `partialFracMatrix` ($\hat{H}_\Lambda$), and Toeplitz transition matrix `toeplitzTransitionMatrix` ($T_\Lambda = V_\Lambda \hat{H}_\Lambda$).
  - Block-diagonal lower-triangular Toeplitz decomposition (`toeplitzBlock`, `isToeplitz_toeplitzBlock`, `toeplitzTransitionMatrix_eq_sigmaBlockDiag`), invertibility, unique basis expansion `existsUnique_sum_partialFracBasisPoly`, rational-function partial fraction expansions (`ratFunc_partialFraction_grouped`, `ratFunc_partialFraction_poles`), and worked examples for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$.
  - Hermite matrix `hermiteMatrix` ($H_\Lambda = V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$), Hermite basis polynomials `hermiteBasisPoly`, commutative relation triangle `partialFrac_hermite_triangle`, Lagrange specialization `hermiteBasisPoly_ones_eq_lagrangeBasis`, and Example 6.1 (`hermiteBasisPoly_example`, `hermite_interpolation_example_136`).
- **`Papers.arxiv_2403_01474.CompanionAndJordan`** ([`CompanionAndJordan.lean`](Papers/arxiv_2403_01474/CompanionAndJordan.lean)) — Section 7:
  - Lower-triangular Jordan blocks `lowerJordanBlock`, block-diagonal Jordan normal matrix `lowerJordanNormalMatrix`, similarity to `Matrix.jordanNormalMatrix`, and nodal companion matrix `nodalCompanion` (`Matrix.companion`) with characteristic and minimal polynomials.
  - Hasse-derivative multiplication rule (`eval_hasseDeriv_zero_X_mul`, `eval_hasseDeriv_X_mul_of_pos`, `confluentEval_X_mul`), intertwining $V_\Lambda C_\Lambda = J_\Lambda V_\Lambda$, Jordan canonical form $V_\Lambda C_\Lambda V_\Lambda^{-1} = J_\Lambda$, distinct-root diagonalization, algebraically closed field specialization, and the $5 \times 5$ example `jordan_example_five`.
  - Endomorphism `mulXModNodalEnd` ($f(x) \mapsto x f(x) \bmod p(x)$) on `Polynomial.degreeLT F d` with `monomialBasis`, `hermiteBasis`, and change-of-basis matrices `V_\Lambda` and `H_\Lambda`.
  - Gilbert's unimodular integer companion matrices (`det_confluentVandermonde_int_single`, `det_confluentVandermonde_int_consecutive`, `gilbert_int_companion_conjugation_single`, `gilbert_int_companion_conjugation`, `gilbert_int_witness_23`) and rational witness `companion_jordan_witness_136`.
- **`Papers.arxiv_2403_01474`** ([`../arxiv_2403_01474.lean`](Papers/arxiv_2403_01474/)): top-level module importing all four sub-modules.

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2403_01474`
- `lake exe axioms --module Papers.arxiv_2403_01474`
