# Expansion Properties of Polynomials over Finite Fields (`arXiv:2403.03732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nuno Arala and Sam Chow, *"Expansion properties of polynomials over finite
fields"*, `arXiv:2403.03732v1`.

## Formalization Notes

Source: Nuno Arala and Sam Chow, *"Expansion properties of polynomials over finite fields"*,
`arXiv:2403.03732v1` (https://arxiv.org/abs/2403.03732).

### 1. Degree Hypothesis $d \ge 2$ in Theorem 1.2 and Corollaries 1.3–1.4

#### Location in compiled source
- Theorem 1.2 (`main.tex`, lines 367–373) and its proof (`main.tex`, lines
  577–621, specifically line 614).
- Corollary 1.3 (`main.tex`, lines 377–381).
- Corollary 1.4 (`main.tex`, lines 385–389).

#### Note
In `arXiv:2403.03732v1`, Theorem 1.2 and Corollaries 1.3–1.4 quantify over $d \in \mathbb{N}$
without requiring $d \ge 2$ (throughout `main.tex`, $\mathbb{N}$ denotes positive integers
$\{1, 2, \ldots\}$, as seen in Theorem 2.1, where $n \in \mathbb{N}$ is paired with
$\mathbb{F}_q^{n-1}$ and degree-$n$ polynomials $a_n x^n + \cdots + a_2 x^2 + a_1 x + a_0$ having
$n \ge 1$).

In the proof of Theorem 1.2 (`main.tex`, line 614), Theorem 2.1 is applied to
curves $\mathfrak{q}_{\mathbf{a}} = \{(s, t) \in \mathbb{F}_q^2 : t = a_1 s^{d-1} + \cdots + a_d\}$
of degree $n = d - 1$, which requires $n = d - 1 \ge 1$, i.e., $d \ge 2$.

At $d = 1$ ($d + 1 = 2$ variables), the statements do not hold:
1. The binary linear polynomial $P(x_1, x_2) = x_1 + x_2 \in \mathbb{F}_p[x_1, x_2]$ has total
   degree $d = 1$ in $n = 2 \ge 2$ variables, depends on both variables, and satisfies Definition
   1.1 (`main.tex`, lines 346–350): writing $P(x_1, x_2) = 1 \cdot x_2^1 + P_1(x_1) x_2^0$ with
   $P_1(x_1) = x_1$ of degree $1 \le 1$, the singleton family $\{x_1\}$ is algebraically
   independent over $\mathbb{F}_p$. (Indeed, lines 417–418 of `main.tex` separately note that
   expansion of binary polynomials is a distinct and delicate problem.)
2. For any prime $p$ and the interval $A_p = \{0, 1, \ldots, \lfloor p / 4 \rfloor\} \subseteq
   \mathbb{F}_p$, one has $|A_p| = \lfloor p / 4 \rfloor + 1 \ge p / 4$, whereas
   $$P(A_p, A_p) = \{0, 1, \ldots, 2 \lfloor p / 4 \rfloor\} \subseteq \mathbb{F}_p$$
   satisfies $|P(A_p, A_p)| \le 2 \lfloor p / 4 \rfloor + 1 \le p / 2 + 1$.
3. Consequently, $\bigl|p - |P(A_p, A_p)|\bigr| \ge p / 2 - 1$, whereas the claimed upper bound in
   Theorem 1.2 is $O_1(p^2 / |A_p|^2) = O(1)$, the claimed lower bound in Corollary 1.3 (for e.g.
   $C = 1/4$, $\varepsilon = 1/2$, where $(1 + \varepsilon) d / (d + 1) = 3/4 \le 1$) is
   $p - O(p^{1/2})$, and the claimed lower bound in Corollary 1.4 (for $\delta = 1/4$) is
   $p - O(1)$ — all of which fail for sufficiently large primes $p$.

Note also that at $n = 0$, Theorem 2.1 itself fails (`main.tex`, lines 502–517):
over $\mathbb{F}_5$, taking $\mathcal{P} = \{(x, 0) : x \in \mathbb{F}_5\}$ and $\mathcal{Q} =
\{\{(x, 0): x \in \mathbb{F}_5\}\}$ gives $|I(\mathcal{P}, \mathcal{Q}) - |\mathcal{P}||\mathcal{Q}|/5|
= |5 - 1| = 4 > \sqrt{5} = 5^{0/2}\sqrt{5 \cdot 1}$.

#### Verified counterexamples and amended statements in Lean
- **Counterexamples**:
  - `Papers.arxiv_2403_03732.totalDegree_add_X_fin2`,
    `Papers.arxiv_2403_03732.isNice_add_X_fin2`, and
    `Papers.arxiv_2403_03732.dependsOnAllVars_add_X_fin2` (`Expansion.lean`) verify that
    $x_1 + x_2 \in \mathbb{F}_p[x_1, x_2]$ has total degree $1$, is nice, and depends on all
    variables for every prime $p$.
  - `Papers.arxiv_2403_03732.not_maingen_at_degree_one`,
    `Papers.arxiv_2403_03732.not_modgen_at_degree_one`, and
    `Papers.arxiv_2403_03732.not_notstronggen_at_degree_one` (`Expansion.lean`) prove that
    Theorem 1.2, Corollary 1.3, and Corollary 1.4 are false at $d = 1$.
  - `Papers.arxiv_2403_03732.exists_counterexample_planarIncidences_polyGraph_zero`
    (`IncidenceGeometry.lean`) proves that Theorem 2.1 fails at $n = 0$ over
    `ZMod 5`.
- **Amended theorems**:
  - `Papers.arxiv_2403_03732.exists_const_card_evalImage_sub_le_of_isNice` (`2 ≤ d`),
  - `Papers.arxiv_2403_03732.exists_const_card_evalImage_ge_sub_rpow_of_isNice` (`2 ≤ d`),
  - `Papers.arxiv_2403_03732.isAlmostStrongAsymmetricExpander_of_isNice` (`2 ≤ d`),
  - `Papers.arxiv_2403_03732.exists_const_card_evalImage_ge_sub_const_of_isNice` (`2 ≤ d`), and
  - `Papers.arxiv_2403_03732.abs_planarIncidences_polyGraph_sub_le` (`1 ≤ n`, matching positive
    integer $n \in \mathbb{N}$).

## Source & Attribution

- **Title**: *Expansion properties of polynomials over finite fields*
- **Author(s)**: Nuno Arala, Sam Chow
- **Copyright**: Copyright © 2024 Nuno Arala, Sam Chow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03732 (`arXiv:2403.03732v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, and necessity counterexample in `arXiv:2403.03732v1`
is formalized inside `namespace Papers.arxiv_2403_03732` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no
open-conjecture or preprint hypotheses.

In Theorem 1.2 and Corollaries 1.3–1.4, the hypothesis $d \ge 2$ required where the paper's proof
applies Theorem 2.1 to polynomial graphs of degree $n = d - 1 \ge 1$ is made explicit; prime-field
counterexamples at $d = 1$ using $P(x_1, x_2) = x_1 + x_2$ are formalized alongside the amended
theorems (see `## Formalization Notes`).

## Module & Source Correspondence

| Module | Contents & Source Correspondence (`arXiv:2403.03732v1`) |
|:--- |:--- |
| `Papers/arxiv-2403.03732/Defs.lean` | Polynomial image sets (`evalImage`, `evalImageFinset`), unique last-variable expansion (`existsUnique_last_expansion`, `last_expansion_unique`), nice polynomials (`IsNice`, Definition 1.1), `DependsOnAllVars`, and `IsUnivariateSumComp`. |
| `Papers/arxiv-2403.03732/HierarchyAndJacobian.lean` | Tao's five-level asymmetric expansion hierarchy (`IsWeakAsymmetricExpander` through `IsVeryStrongAsymmetricExpander`) with `(v) → (iv) → (iii) → (ii) → (i)` implications, and the formal Jacobian sufficiency criterion for algebraic independence and `IsNice` (`algebraicIndependent_of_jacobianDet_ne_zero`, `isNice_of_jacobianDet_ne_zero`). |
| `Papers/arxiv-2403.03732/IncidenceGeometry.lean` | Vinh's point–line incidence bound (`abs_pointLineIncidences_sub_le_sqrt`, `abs_planarIncidences_lines_sub_le_vinh`, Theorem 1.7), higher-degree point–polynomial-graph discrepancy bound (`abs_planarIncidences_polyGraph_sub_le`, `abs_planarIncidences_natDegree_le_sub_le`, Theorem 2.1), zero-incidence product bounds, and sharpness at $n = 0$. |
| `Papers/arxiv-2403.03732/DominantFibres.lean` | Elimination-polynomial degree bounds, equivalence between affine-space dominance and algebraic independence (`isComponentwiseDominant_aeval_iff`), bounded-degree proper subvariety outside which all fibres are zero-dimensional (`exists_proper_subvariety_zeroDim_fibers_of_dominant`, Lemma 3.1), and uniform finite-field box-image lower bounds (`prod_card_le_add_card_image_of_algebraicIndependent`). |
| `Papers/arxiv-2403.03732/QuadraticAlgDep.lean` | Algebraic dependence criterion for a nonzero bivariate linear form and a quadratic polynomial vanishing at the origin (`exists_eq_C_mul_sq_add_C_mul_of_not_algebraicIndependent`, `not_algebraicIndependent_linearForm_iff`, Lemma 3.3). |
| `Papers/arxiv-2403.03732/NiceQuadratics.lean` | Characterizations of `IsNice` for homogeneous ternary quadratic forms (`isNice_iff_of_isHomogeneous_two`, `isNice_iff_of_isHomogeneous_two_odd_card`, Lemma 3.2) and general ternary quadratic polynomials (`isNice_iff_of_totalDegree_eq_two`, `isNice_iff_forall_univariate_sum_comp_ne_odd_card`, Lemma 1.5). |
| `Papers/arxiv-2403.03732/Expansion.lean` | Quantitative expansion for nice polynomials of degree $d \ge 2$ (`exists_const_card_evalImage_sub_le_of_isNice`, Theorem 1.2), power-saving and dense-set corollaries (`exists_const_card_evalImage_ge_sub_rpow_of_isNice`, `isAlmostStrongAsymmetricExpander_of_isNice`, `exists_const_card_evalImage_ge_sub_const_of_isNice`, Corollaries 1.3–1.4), $d = 1$ counterexamples, and higher-degree ternary expansion (`exists_const_card_evalImage_sub_le_ternary_higher`, Theorem 1.6). |
| `Papers/arxiv-2403.03732/DiagonalNecessity.lean` | Pólya–Vinogradov bound for the quadratic character (`abs_sum_quadraticChar_Icc_le`), quarter-interval preimage estimates (`abs_card_quadResQuarterSet_sub_le`), and failure of dense-set expansion for non-degenerate diagonal ternary quadratic forms $a x^2 + b y^2 + c z^2$ over large primes (`exists_prime_counterexample_notstronggen_diagQuad`, Section 1). |
| `Papers/arxiv-2403.03732.lean` | Top-level umbrella re-exporting all modules of the formalization. |
