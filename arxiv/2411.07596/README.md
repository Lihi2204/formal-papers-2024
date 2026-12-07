# Formalization of *The analytic criterion of strict copositivity for a 4th-order 3-dimensional tensor*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mingjun Sheng and Yisheng Song, *The analytic criterion of strict copositivity for a 4th-order 3-dimensional tensor*, `arXiv:2411.07596` (`v1`, submitted 2024-11-12).

## Formalization Notes

Source inspected: Mingjun Sheng and Yisheng Song, *The analytic criterion of strict copositivity for a 4th-order 3-dimensional tensor*, `arXiv:2411.07596` (`v1`, submitted 2024-11-12; `main.tex`).

All theorems and corollaries of Section 3 (Theorem 3.1, Theorem 3.2, Theorem 3.3, Corollary 3.4, Corollary 3.5, and Theorem 3.6), as well as Lemma 2.1, Lemma 2.2, Lemma 2.3, the strict copositivity characterization of Lemma 2.5, and Lemma 2.6, hold as stated. Below we record two statement discrepancies in the auxiliary copositivity lemmas of Section 2 in `arXiv:2411.07596` (`v1`), neither of which affects the strict copositivity results of the paper.

---

### 1. Lemma 2.4 (`main.tex`, lines 101–105): Boundary Case When One Diagonal Entry Vanishes

#### Compiled source statement (`arXiv:2411.07596`, `v1`)
Lemma 2.4 states that a 3rd-order 2-dimensional symmetric tensor $\mathcal{T} = (t_{ijk})$ is copositive if and only if $t_{111} \ge 0$, $t_{222} \ge 0$, and either
- $t_{112} \ge 0$ and $t_{122} \ge 0$, or
- $\max\{t_{111}, t_{222}\} > 0$ and
  $$4 t_{111} t_{122}^3 + 4 t_{112}^3 t_{222} + t_{111}^2 t_{222}^2 - 6 t_{111} t_{112} t_{122} t_{222} - 3 t_{112}^2 t_{122}^2 \ge 0.$$

#### Discrepancy and counterexample
When both diagonal entries are strictly positive ($t_{111} > 0$ and $t_{222} > 0$), the stated condition is both necessary and sufficient (formalized verbatim in `Papers.arxiv_2411_07596.isCopositive_three_two_of_diag_pos_iff`). However, on the boundary where one diagonal entry vanishes alongside its adjacent off-diagonal entry — for example, the symmetric 3rd-order 2-dimensional tensor $\mathcal{T}$ with
$$t_{111} = 0, \qquad t_{112} = 0, \qquad t_{122} = -1, \qquad t_{222} = 1$$
— we have $t_{111} \ge 0$, $t_{222} \ge 0$, $\max\{t_{111}, t_{222}\} = 1 > 0$, and the cubic discriminant invariant evaluates to $0 \ge 0$ because every term contains either $t_{111}$ or $t_{112}$. Yet for $x = (1, 1)^\top \in \mathbb{R}_+^2$,
$$\mathcal{T} x^3 = -3 x_1 x_2^2 + x_2^3 = -2 < 0,$$
so $\mathcal{T}$ is not copositive. This counterexample is formalized in `Papers.arxiv_2411_07596.not_isCopositive_three_two_paper_counterexample`.

#### Repaired characterization
Replacing $\max\{t_{111}, t_{222}\} > 0$ in the second branch by the pair of positivity conditions
$$\max\{t_{111}, t_{112}\} > 0 \quad \text{and} \quad \max\{t_{122}, t_{222}\} > 0$$
rules out the degenerate vanishing-$t_{112}$ (respectively vanishing-$t_{122}$) boundary with negative $t_{122}$ (respectively negative $t_{112}$) while leaving the $t_{111} > 0, t_{222} > 0$ case unchanged. The resulting necessary and sufficient condition for all symmetric 3rd-order 2-dimensional real tensors is formalized in `Papers.arxiv_2411_07596.isCopositive_three_two_iff`.

---

### 2. Lemma 2.5 (`main.tex`, lines 109–117 & 138–141): Copositivity Subcases for $t_{1111} + t_{2222} = 1$

#### Compiled source statement (`arXiv:2411.07596`, `v1`)
For a 4th-order 2-dimensional symmetric tensor $\mathcal{T}$ with $t_{ijkl} \in \{-1, 0, 1\}$, the first display of Lemma 2.5 lists for $(t_{1111}, t_{2222}) = (0, 1)$ (`main.tex`, line 113) the three subcases:
1. $t_{1112} \in \{0, 1\}$, $t_{1122} \in \{0, 1\}$, $t_{1222} \in \{0, 1\}$;
2. $t_{1112} = 0$, $t_{1122} = -t_{1222} = 1$;
3. $t_{1112} = 1$, $t_{1122} = -1$, $t_{1222} \in \{0, 1\}$;

and symmetrically for $(t_{1111}, t_{2222}) = (1, 0)$ (`main.tex`, line 112).

#### Discrepancy and counterexamples
In the proof of Case 1 ($t_{1111} = 0, t_{2222} = 1$) at $t_{1112} = 1$, `main.tex` line 135 writes the cubic discriminant condition with final term
$$-6 \times \frac{4}{3} \times 2 \times 4 \, t_{1112} t_{1122} t_{1222},$$
which after scaling by $\frac{27}{16}$ at $t_{1112} = 1$ equals $-108 \, t_{1122} t_{1222}$. On `main.tex` line 139, the factor $t_{1222}$ was omitted, giving $-108 \, t_{1122}$ instead of $-108 \, t_{1122} t_{1222}$:
- **Sufficiency counterexample**: For the symmetric $\{-1, 0, 1\}$-tensor $\mathcal{T}$ with $(t_{1111}, t_{1112}, t_{1122}, t_{1222}, t_{2222}) = (0, 1, -1, 0, 1)$ (which satisfies subcase 3 of line 113), evaluating at $x = (1, 1)^\top \in \mathbb{R}_+^2$ gives
  $$\mathcal{T} x^4 = 4 x_1^3 x_2 - 6 x_1^2 x_2^2 + x_2^4 = -1 < 0,$$
  so $\mathcal{T}$ is not copositive (`Papers.arxiv_2411_07596.not_isCopositive_four_two_trinary_paper_false_pos`; symmetrically $(1, 0, -1, 1, 0)$ in line 112 also evaluates to $-1$ at $(1, 1)^\top$).
- **Necessity counterexample**: For the symmetric $\{-1, 0, 1\}$-tensor $\mathcal{T}$ with $(t_{1111}, t_{1112}, t_{1122}, t_{1222}, t_{2222}) = (0, 1, 1, -1, 1)$, we have for every $x = (x_1, x_2)^\top \in \mathbb{R}_+^2$:
  $$\mathcal{T} x^4 = 4 x_1^3 x_2 + 6 x_1^2 x_2^2 - 4 x_1 x_2^3 + x_2^4 = 4 x_1^3 x_2 + 2 x_1^2 x_2^2 + x_2^2 (2 x_1 - x_2)^2 \ge 0,$$
  so $\mathcal{T}$ is copositive, yet it is omitted from all three subcases of line 113 (`Papers.arxiv_2411_07596.isCopositive_four_two_trinary_paper_false_neg`; symmetrically $(1, -1, 1, 1, 0)$ is copositive yet omitted from line 112).

#### Repaired characterization
Restoring $-108 \, t_{1122} t_{1222}$ in Case 1 ($t_{1111} = 0, t_{2222} = 1$) yields the three subcases:
1. $t_{1112}, t_{1122}, t_{1222} \in \{0, 1\}$;
2. $t_{1122} = 1$, $t_{1222} = -1$, $t_{1112} \in \{0, 1\}$;
3. $t_{1112} = 1$, $t_{1122} = -1$, $t_{1222} = 1$;

and symmetrically for $(t_{1111}, t_{2222}) = (1, 0)$, while the $(0, 0)$ and $(1, 1)$ cases and the entire strict copositivity characterization of Lemma 2.5 (`main.tex`, lines 118–123) remain unchanged. Both `Papers.arxiv_2411_07596.isCopositive_four_two_trinary_iff` and the unmodified `Papers.arxiv_2411_07596.isStrictlyCopositive_four_two_trinary_iff` are proved in `Preliminaries.lean`.

## Source & Attribution

- **Title**: *The analytic criterion of strict copositivity for a 4th-order 3-dimensional tensor*
- **Author(s)**: Mingjun Sheng, Yisheng Song
- **Copyright**: Copyright © 2024 Mingjun Sheng, Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07596 (`arXiv:2411.07596v1`, `v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, and corollaries of the preprint (Sections 2 and 3) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axiom assumptions. Symmetric $m$th-order $n$-dimensional real tensors $\mathcal{T} = (t_{i_1 \dots i_m})$ are represented by `CubicTensor m n ℝ := (Fin m → Fin n) → ℝ` with symmetry predicate `CubicTensor.IsSymmetric`, homogeneous form `CubicTensor.homogForm`, and positivity predicates `CubicTensor.IsCopositive`, `CubicTensor.IsStrictlyCopositive`, `CubicTensor.IsPosSemidef`, and `CubicTensor.IsPosDef`; $2 \times 2$ real matrices are represented by `Matrix (Fin 2) (Fin 2) ℝ`. All paper-specific declarations reside in `namespace Papers.arxiv_2411_07596`.

## Section-to-Module Mapping

| Preprint section | Lean module(s) | Main formalized results |
|:--- |:--- |:--- |
| Section 2 (Definition 2.1, Lemmas 2.1–2.2) | `Papers/arxiv_2411_07596/LowDimDefs.lean` | `isPosSemidef_iff_forall_ne_zero`, `mkSymmThreeTwo`, `mkSymmFourTwo`, `adj_diag_nonneg_of_isCopositive` (Lemma 2.1), `isCopositive_matrix_fin_two_iff` & `isStrictlyCopositive_ofMatrix_fin_two_iff` (Lemma 2.2) |
| Section 2 (Lemma 2.3) | `Papers/arxiv_2411_07596/BinaryQuartic.lean` | `quarticBinaryDiscriminant`, `isCopositive_four_two_iff` (analytic discriminant characterization of copositive 4th-order 2-dimensional symmetric tensors with positive diagonal entries) |
| Section 2 (Lemmas 2.4–2.6) | `Papers/arxiv_2411_07596/Preliminaries.lean` | `cubicBinaryDiscriminant`, `isCopositive_three_two_of_diag_pos_iff` & `isCopositive_three_two_iff` (Lemma 2.4), `isCopositive_four_two_trinary_iff` & `isStrictlyCopositive_four_two_trinary_iff` (Lemma 2.5), `isStrictlyCopositive_four_two_unit_iff` (Lemma 2.6) |
| Section 3 (Theorems 3.1–3.3, Corollaries 3.4–3.5, Theorem 3.6) | `Papers/arxiv_2411_07596/StrictCopositivity.lean` | `mkSymmFourThree`, `homogForm_four_three_of_isSymmetric`, `isStrictlyCopositive_iff_eq_zero_and_exists_pos` (Theorem 3.1), `isStrictlyCopositive_four_three_unit_iff` (Theorem 3.2), `isStrictlyCopositive_four_three_neg_pair_iff` (Theorem 3.3), `isStrictlyCopositive_four_three_of_sum_nonneg` (Corollary 3.4), `isStrictlyCopositive_four_three_of_entry_bounds` (Corollary 3.5), `isStrictlyCopositive_four_three_neg_triple_iff` (Theorem 3.6) |
| Paper umbrella | `Papers/arxiv_2411_07596.lean` | Re-exports `Preliminaries` and `StrictCopositivity` |
