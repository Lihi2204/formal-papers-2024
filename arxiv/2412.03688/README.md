# Decomposition of Matrices from $\mathrm{SL}_2(\mathbb{K}[x, y])$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Y. Chapovskyi, O. Kozachok, and A. Petravchuk, *Decomposition of matrices from $SL_ 2(K[x, y])$* (`arXiv:2412.03688v1`).

## Formalization Notes

Source: Y. Chapovskyi, O. Kozachok, A. Petravchuk, *Decomposition of matrices from $SL_ 2(K[x, y])$*, `arXiv:2412.03688v1` (submitted 2024-12-04).

All module and declaration references below live in `Papers.arxiv_2412_03688` and are proved under standard Lean axioms.

### 1. Nonzero scalar factor in Lemma 7 (`main.tex`, lines 197–200 and 211)

- **Compiled text (`main.tex`, lines 197–200, Lemma 7)**:
  States that any unimodular row $(f, g)$ over $\mathbb{K}[x, y]$ with $f(x, y) = xy + \gamma$ ($\gamma \in \mathbb{K}$) can be reduced by elementary transformations (right multiplication by products of matrices of the form $\begin{pmatrix} 1 & h \\ 0 & 1 \end{pmatrix}$ or $\begin{pmatrix} 1 & 0 \\ h & 1 \end{pmatrix}$, $h \in \mathbb{K}[x, y]$, defined on line 91) to $(xy + \gamma, x^k)$ or $(xy + \gamma, (-\gamma^{-1} y)^k)$ with $k \ge 2$, or to $(1, 0)$.
- **Origin in the compiled proof (`main.tex`, lines 210–211)**:
  For $\gamma \ne 0$, substituting $y = -\gamma / x$ into $P(x, y)(xy + \gamma) + Q(x, y)(\varphi(x) + \psi(y)) = 1$ in $\mathbb{K}[x, x^{-1}]$ gives $\varphi(x) + \psi(-\gamma / x) = \alpha x^k$ for some $k \in \mathbb{Z}$ and $\alpha \in \mathbb{K}^*$. The next sentence on line 211 omits the unit scalar $\alpha \in \mathbb{K}^*$, writing $g(x, y) = x^k$ or $g(x, y) = (-\gamma^{-1} y)^k$.
- **Counterexample under all standing assumptions**:
  Over any field $\mathbb{K}$ of characteristic zero (in particular, any algebraically closed field of characteristic zero), let $\gamma = -1$ and $(f, g) = (xy - 1, 2 x^2)$. Then $(f, g)$ is unimodular over $\mathbb{K}[x, y]$ since
  $$-(xy + 1)(xy - 1) + \frac{1}{2} y^2 (2 x^2) = 1.$$
  Theorem `Papers.arxiv_2412_03688.errata_not_elementaryRowEquiv_X_mul_Y_sub_one_two_X_sq` in `Papers/arxiv-2412.03688/CohnObstruction.lean` proves (via P. M. Cohn's top-homogeneous divisibility obstruction `homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero`) that $(xy - 1, 2 x^2)$ is not elementarily row-equivalent to $(1, 0)$, to $(xy - 1, x^k)$ for any $k \ge 2$, or to $(xy - 1, y^k)$ for any $k \ge 2$.
- **Amended statement and downstream effect on Theorem 1**:
  Retaining the unit factor $\alpha \in \mathbb{K}^*$ gives the repaired reduction to $(1, 0)$, $(xy + \gamma, \alpha x^k)$, or $(xy + \gamma, \alpha (-\gamma^{-1} y)^k)$ with $\gamma \ne 0$, $\alpha \ne 0$, and $k \ge 2$, proved as `Papers.arxiv_2412_03688.elementaryRowEquiv_X_mul_Y_add_C` (and list form `exists_list_isSl2Elementary_X_mul_Y_add_C`) in `Papers/arxiv-2412.03688/MainTheorem.lean`. Theorem 1 (lines 223–259) holds verbatim without modification: over an algebraically closed field $\mathbb{K}$, choosing $s \in \mathbb{K}^*$ with $s^2 = \alpha^{-1}$ and conjugating the hyperbolic core matrix by $\mathrm{diag}(s, s^{-1}) \in E_2(\mathbb{K}[x, y])$ replaces the $(1, 2)$ entry $x^k$ by $s^{-2} x^k = \alpha x^k$ while keeping the $(1, 1)$ entry $xy + \gamma$ unchanged, absorbing $\alpha$ into the two-sided elementary factors $B_1 \cdots B_s C B_{s+1} \cdots B_k$.

### 2. Typographical shift in Section 4 prose (`main.tex`, line 265)

- **Compiled text (`main.tex`, lines 264–268)**:
  Line 265 states that for a unimodular row $(f, g)$ with $Pf + Qg = 1$, the associated row $(-Q, P)$ is unique up to a row $(-\lambda Q, \lambda P)$ for $\lambda \in \mathbb{K}[x, y]$. Immediately afterwards on lines 266–268, the authors derive from $(P - P') f + (Q - Q') g = 0$ that $(P', Q') = (P, Q) + (-\lambda g, \lambda f)$, corresponding to $(-Q', P') = (-Q, P) + (-\lambda f, -\lambda g)$.
- **Counterexample and formalization**:
  For the nonconstant degree-$2$ polynomials $f = x^2$, $g = xy + 1$, $P = y^2$, $Q = 1 - xy$, $P' = y^2 - xy - 1$, and $Q' = 1 - xy + x^2$ over $\mathbb{K}[x, y]$ for any field $\mathbb{K}$, both $(P, Q)$ and $(P', Q')$ satisfy $Pf + Qg = 1$, yet `Papers.arxiv_2412_03688.errata_not_associated_pair_eq_add_PQ` in `Papers/arxiv-2412.03688/AssociatedRows.lean` proves that no $\lambda \in \mathbb{K}[x, y]$ satisfies $(-Q', P') = (-Q - \lambda Q, P + \lambda P)$. The parameterization $(P', Q') = (P, Q) + (-\lambda g, \lambda f)$ from line 268 is proved over any commutative ring as `Papers.arxiv_2412_03688.exists_associated_pair_eq_add`.

## Source & Attribution

- **Title**: *Decomposition of matrices from $SL_ 2(K[x, y])$*
- **Author(s)**: Y. Chapovskyi, O. Kozachok, A. Petravchuk
- **Copyright**: Copyright © 2024 Y. Chapovskyi, O. Kozachok, A. Petravchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03688 (`arXiv:2412.03688v1`, submitted 2024-12-04); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, corollary, and theorem of `arXiv:2412.03688v1` (Sections 1–4) is formalized in `namespace Papers.arxiv_2412_03688` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars or unproved hypotheses.

For Theorem 1, the abstract (line 78), introduction (line 89), and proof (line 237) state the hypothesis $\deg a_{ij} \le 2$, whereas the displayed theorem statement (line 224) writes $\deg a_{ij} = 2$; `MainTheorem.lean` provides both the $\deg a_{ij} \le 2$ theorem and the $\deg a_{ij} = 2$ specialization (producing integer exponents $k \in \mathbb{N}$ with $k \ge 2$ so all core matrix entries lie in $\mathbb{K}[x, y]$). Two minor statement discrepancies in `arXiv:2412.03688v1` (an omitted unit scalar $\alpha \in \mathbb{K}^*$ in Lemma 7 that is absorbed by diagonal elementary conjugation in Theorem 1, and a typographical shift in Section 4's introductory prose) are documented with counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2412.03688/Defs.lean` | Section 1 elementary generators `IsSl2Elementary` and subgroup `sl2ElementarySubgroup` of $\mathrm{SL}_2(R)$, compatibility with `TauCeti.elementarySubgroup`, Weyl and unit-diagonal matrices, Bézout completions `ofBezoutRow`, Lemma 1 (`isUnimodular_bezout_rows`, `isUnimodular_map_ringHom_pair`), and bivariate affine automorphisms `IsBivariateAffineAut` / `bivariateAffineAut`. |
| `Papers/arxiv-2412.03688/UnimodularRows.lean` | Section 2 syzygy factorizations (Lemma 2), non-coprimality of top homogeneous components (Lemma 3), degree-$\le 1$ unimodular row reduction (Corollary 1), quadratic normal forms under bivariate affine automorphisms over algebraically closed fields of characteristic zero (Lemma 4), and elementary row reductions for $(x^2 + y, g)$ and $(x^2 + \gamma, g)$ (Lemmas 5 and 6). |
| `Papers/arxiv-2412.03688/CohnObstruction.lean` | P. M. Cohn's word-reduction obstruction `homogeneousComponent_dvd_of_elementaryRowEquiv_one_zero` on $\mathrm{SL}_2(\mathbb{K}[x, y])$, non-elementarity of Cohn's matrix $\begin{pmatrix} x^2 & xy - 1 \\ xy + 1 & y^2 \end{pmatrix}$ (`cohnMatrix_notMem_sl2ElementarySubgroup`), and the Lemma 7 counterexample `errata_not_elementaryRowEquiv_X_mul_Y_sub_one_two_X_sq`. |
| `Papers/arxiv-2412.03688/MainTheorem.lean` | Section 3 elementary row reduction for $(xy + \gamma, g)$ (Lemma 7, `elementaryRowEquiv_X_mul_Y_add_C`), canonical parabolic and hyperbolic core matrices, Theorem 1 in subgroup and nonempty elementary-matrix list forms (`exists_aut_sl2_decomposition_of_totalDegree_le_two`, `exists_aut_sl2_decomposition_of_totalDegree_eq_two`, `exists_aut_list_sl2_decomposition_of_totalDegree_le_two`, `exists_aut_list_sl2_decomposition_of_totalDegree_eq_two`), and concrete joint non-vacuity over `AlgebraicClosure ℚ` (`cohnMatrix_algebraicClosure_rat_decomposition_witness`). |
| `Papers/arxiv-2412.03688/AssociatedRows.lean` | Section 4 uniqueness of associated Bézout rows (`exists_associated_pair_eq_add`), counterexample `errata_not_associated_pair_eq_add_PQ`, Cauchy convolution of homogeneous components (`homogeneousComponent_mul`), degree equality (`totalDegree_eq_of_mul_add_mul_eq_one`), Theorem 2 (`exists_homogeneous_associated_row_formula_of_isGCD`, `exists_homogeneous_associated_row_formula`), and concrete witness `associated_row_formula_witness`. |
| `Papers/arxiv-2412.03688.lean` | Umbrella module re-exporting all five modules. |
