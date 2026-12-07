# Polynomial Similarity of Pairs of Matrices (`arxiv-2408.04244`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **Vitaliy M. Bondarenko, Anatoliy P. Petravchuk, and Maryna V. Styopochkina**,
*Polynomial similarity of pairs of matrices*, Linear Algebra and its Applications (2025),
[arXiv:2408.04244](https://arxiv.org/abs/2408.04244).

## Formalization Notes

### Note 1: Unguarded Section 3 Special-Quadratic Reduction (Section 3, Equation (3))

1. **Exact source location**: `main.tex`, Section 3, lines 183–195
   (Section 3, Equation (3)).
   The source states that for any nonzero pair $P = (A, B) \neq 0$ in $\mathcal{N}_{23}(K)$ and any
   pair $\widetilde{P} = (\widetilde{A}, \widetilde{B}) \in \mathcal{N}_{23}(K)$, $\widetilde{P}$ is
   polynomially similar to $P$ if and only if $\widetilde{P}$ is similar to
   $P_{f,g} := (f(A, B), g(A, B))$ for polynomials of the form
   $$f(x, y) = \alpha x + \alpha_1 y^2 + \alpha_2 x y, \qquad
     g(x, y) = \gamma x + \beta y + \beta_1 y^2 + \beta_2 x y$$
   with $\alpha, \beta \neq 0$, asserting on line 194 that the coefficient at $y$ in $f(x, y)$ must
   equal zero because $[f(A, B)]^2 = 0$.

2. **Mathematical counterexample**: For an admissible quadratic polynomial
   $f(x, y) = \alpha x + \delta y + \alpha_1 y^2 + \alpha_2 x y$ evaluated at $(A, B) \in
   \mathcal{N}_{23}(K)$, expanding the square gives
   $$f(A, B)^2 = \delta^2 B^2 + 2 \alpha \delta A B.$$
   This vanishes with $\delta \neq 0$ whenever $B^2$ is a scalar multiple of $A B$
   (Specifically, $B^2 = -(2 \alpha / \delta) A B$). In particular, over every field $K$, take the
   $2 \times 2$ elementary matrix $E_{01}$ (`E_{01}^2 = 0`) and set
   $$P = (0, E_{01}) \neq 0, \qquad Q = (E_{01}, E_{01}).$$
   Both $P$ and $Q$ belong to $\mathcal{N}_{23}(K)$, and $Q = (f_0(0, E_{01}), g_0(0, E_{01}))$ for
   the admissible linear pair $f_0(x, y) = x + y$, $g_0(x, y) = y$ ($\det J(f_0, g_0)(0, 0) = 1
   \neq 0$), so $P$ and $Q$ are polynomially similar (in both directions). However, for every
   special quadratic $f(x, y) = \alpha x + \alpha_1 y^2 + \alpha_2 x y$, evaluating at
   $P = (0, E_{01})$ gives $f(0, E_{01}) = \alpha \cdot 0 + \alpha_1 E_{01}^2 + \alpha_2 (0 \cdot
   E_{01}) = 0$, which cannot be conjugate to $E_{01} \neq 0$.

3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2408_04244.exists_counterexample_specialQuad_reduction` in
   `Papers/arxiv_2408_04244/PolynomialSimilarity.lean` proves over every field `K` that
   $P = (0, E_{01})$ and $Q = (E_{01}, E_{01})$ satisfy `IsN23Pair P`, `IsN23Pair Q`, `P ≠ 0`,
   `IsPolynomiallySimilar P Q`, and `IsPolynomiallySimilar Q P`, while for all scalars
   `α, β, α₁, α₂, γ, β₁, β₂ : K` with `α ≠ 0` and `β ≠ 0`,
   `¬ IsSimilarPair (bivarEval P.1 P.2 (specialQuadF α α₁ α₂), bivarEval P.1 P.2 (specialQuadG γ β β₁ β₂)) Q`.

4. **Sharp amended theorem and zero downstream impact on the Main Theorem**:
   `Papers.arxiv_2408_04244.isPolynomiallySimilar_iff_exists_specialQuad` in
   `Papers/arxiv_2408_04244/PolynomialSimilarity.lean` proves the exact equivalence over every field
   `K` (of arbitrary characteristic) under the sharp non-proportionality condition
   `∀ c : K, P.2 ^ 2 ≠ c • (P.1 * P.2)`. Furthermore, `Papers.arxiv_2408_04244.evalFreeAlgIn_n23WDefB₀_sq_ne_smul`
   in `Papers/arxiv_2408_04244/BlockNormalForm.lean` proves that the paper's $13 \times 13$
   wildness-defining pair $P_0(M, N) = (A_0(M, N), B_0(M, N))$ satisfies
   `∀ c : K, B₀(M, N) ^ 2 ≠ c • (A₀(M, N) * B₀(M, N))` unconditionally for every nonempty matrix
   size `n` and all `M, N : Matrix n n K`. Consequently, Lemma 1 and the Main
   Theorem hold unconditionally over every field `K` with zero added hypotheses.

## Source & Attribution

- **Title**: *Polynomial similarity of pairs of matrices*
- **Author(s)**: Vitaliy Bondarenko, Anatoliy Petravchuk, Maryna Styopochkina
- **Copyright**: Copyright © 2024 Vitaliy Bondarenko, Anatoliy Petravchuk, Maryna Styopochkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04244 (`arXiv:2408.04244v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Over an arbitrary field $K$ (of any characteristic), two pairs $P = (A, B)$ and
$\overline{P} = (\overline{A}, \overline{B})$ of commuting nilpotent $n \times n$ matrices in
$\mathcal{N}(K)$ are *polynomially equivalent* ($P \sim_{K[x,y]} \overline{P}$) if
$\overline{A} = f(A, B)$ and $\overline{B} = g(A, B)$ for bivariate polynomials $f, g \in K[x, y]$
vanishing at $(0, 0)$ with $\det J(f, g)(0, 0) \neq 0$, and *polynomially similar* if $P$ is
polynomially equivalent to a pair $\overline{P} \in \mathcal{N}(K)$ simultaneously conjugate to
$\widetilde{P}$. The paper proves that classifying pairs $(A, B) \in \mathcal{N}_{23}(K)$
(commuting pairs satisfying $A^2 = 0$, $B^3 = 0$, and $A B^2 = 0$) up to polynomial similarity —
both for quadratic polynomials and for arbitrary polynomials — is *wild* in the matrix sense over
$F_2 = K\langle X, Y\rangle$.

## Module Structure

- `Papers/arxiv_2408_04244/PolynomialSimilarity.lean`:
  - Noncommutative bivariate evaluation `Papers.arxiv_2408_04244.bivarEval` and commuting
    algebra-homomorphism packaging `Papers.arxiv_2408_04244.bivarEvalAlgHom`.
  - Admissible polynomial pairs `Papers.arxiv_2408_04244.IsAdmissiblePolyPair` via
    `TauCeti.jacobiMatrixAt`, closure under composition, and formal local polynomial inversion
    modulo arbitrary degree bounds
    (`Papers.arxiv_2408_04244.exists_admissiblePolyPair_aeval_sub_X_support_ge`).
  - Simultaneous matrix similarity `Papers.arxiv_2408_04244.IsSimilarPair`, commuting nilpotent
    pairs `Papers.arxiv_2408_04244.IsCommutingNilpotentPair`, polynomial equivalence
    `Papers.arxiv_2408_04244.IsPolynomiallyEquivalent`
    (`Papers.arxiv_2408_04244.isEquivalence_isPolynomiallyEquivalent`), polynomial similarity
    `Papers.arxiv_2408_04244.IsPolynomiallySimilar`
    (`Papers.arxiv_2408_04244.isEquivalence_isPolynomiallySimilar`), quadratic polynomial
    similarity `Papers.arxiv_2408_04244.IsQuadraticallyPolynomiallySimilar`, and the subset
    $\mathcal{N}_{23}(R)$ (`Papers.arxiv_2408_04244.IsN23Pair`).
  - Coincidence of quadratic and full polynomial similarity on $\mathcal{N}_{23}(K)$
    (`Papers.arxiv_2408_04244.isQuadraticallyPolynomiallySimilar_iff_of_isN23Pair`),
    counterexample to the unguarded Section 3 special-quadratic reduction
    (`Papers.arxiv_2408_04244.exists_counterexample_specialQuad_reduction`), and its adjusted
    formulation (`Papers.arxiv_2408_04244.isPolynomiallySimilar_iff_exists_specialQuad`).
- `Papers/arxiv_2408_04244/FreeMatrixEval.lean`:
  - Block matrix evaluation over `FreeAlgebra K (Fin 2)` (`Papers.arxiv_2408_04244.evalFreeAlgIn`,
    `Papers.arxiv_2408_04244.evalFreeAlgRect`, `Papers.arxiv_2408_04244.evalFreeAlgFin`) and nested
    composition associativity (`Papers.arxiv_2408_04244.evalFreeAlgIn_comp`).
  - The eigenvalue-one class $E_1(K)$ (`Papers.arxiv_2408_04244.HasAllEigenvaluesOne`,
    `Papers.arxiv_2408_04244.IsEigenvalueOnePair`), unipotent and algebraic-closure root
    characterizations, scalar-conjugation rigidity
    (`Papers.arxiv_2408_04244.eq_one_of_hasAllEigenvaluesOne_smul_conj`), and the $3 \times 3$
    unipotent wildness-defining pair (`Papers.arxiv_2408_04244.unipotentWDefP`,
    `Papers.arxiv_2408_04244.unipotentWDefQ`,
    `Papers.arxiv_2408_04244.isEigenvalueOnePair_evalFreeAlgIn_unipotentWDef`,
    `Papers.arxiv_2408_04244.exists_conj_of_conj_evalFreeAlgIn_unipotentWDef`).
- `Papers/arxiv_2408_04244/BlockNormalForm.lean`:
  - The $7$-stripe ($13 \times 13$, stripe sizes $(2, 2, 2 \mid 1 \mid 2, 2, 2)$) parameterized
    matrices `Papers.arxiv_2408_04244.n23ParamA₀` and `Papers.arxiv_2408_04244.n23ParamB₀`, the
    free-algebra pair `Papers.arxiv_2408_04244.n23WDefPair` in
    $\mathcal{N}_{23}(\mathrm{FreeAlgebra}\ K\ (\mathrm{Fin}\ 2))$
    (`Papers.arxiv_2408_04244.isN23Pair_n23WDefPair`), and non-proportionality
    `Papers.arxiv_2408_04244.evalFreeAlgIn_n23WDefB₀_sq_ne_smul`.
  - The normal form `Papers.arxiv_2408_04244.n23HatForm` and Lemma 1
    (`Papers.arxiv_2408_04244.exists_n23HatForm_isSimilarPair_specialQuad` and
    `Papers.arxiv_2408_04244.exists_n23HatForm_isSimilarPair_bivarEval_evalFreeAlgIn`).
- `Papers/arxiv_2408_04244/MainTheorem.lean`:
  - Block commutant equivalences for $A_0$ and $B'_0$
    (`Papers.arxiv_2408_04244.n23ParamA₀_mul_eq_mul_n23ParamA₀_iff`,
    `Papers.arxiv_2408_04244.n23SubB₀_mul_eq_mul_n23SubB₀_iff`) and block-intertwiner extraction
    (`Papers.arxiv_2408_04244.exists_smul_conj_of_isSimilarPair_evalFreeAlgIn_n23HatForm`).
  - Wildness-defining property of `Papers.arxiv_2408_04244.n23WDefPair` relative to $E_1(K)$
    (`Papers.arxiv_2408_04244.isSimilarPair_of_isPolynomiallySimilar_evalFreeAlgIn_n23WDefPair`).
  - Wildness definitions (`Papers.arxiv_2408_04244.IsWDefiningPolySim`,
    `Papers.arxiv_2408_04244.IsWDefiningN23PolySim`,
    `Papers.arxiv_2408_04244.IsWDefiningN23QuadPolySim`,
    `Papers.arxiv_2408_04244.IsWildPolySim`, `Papers.arxiv_2408_04244.IsWildN23PolySim`,
    `Papers.arxiv_2408_04244.IsWildN23QuadPolySim`), the explicit $39 \times 39$ composed
    $w$-defining pair `Papers.arxiv_2408_04244.n23FullWDefPair`, and the Main Theorem
    (`Papers.arxiv_2408_04244.isWildN23PolySim`, `Papers.arxiv_2408_04244.isWildN23QuadPolySim`,
    `Papers.arxiv_2408_04244.isWildPolySim`).
  - Intended-domain non-vacuity and separation witnesses
    (`Papers.arxiv_2408_04244.exists_nonlinear_polySim_evalFreeAlgIn_n23WDefPair`,
    `Papers.arxiv_2408_04244.exists_noncommuting_not_polySim_evalFreeAlgIn_n23FullWDefPair`).
