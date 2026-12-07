# Hausdorff Dimension of the Parameters for $(\alpha,\beta)$-Transformations with the Specification Property

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3, Hausdorff dimension of $\varphi(E_N)$ (`240321alpha_beta_Hausdorff.tex`, lines 418–420 and 433 of `arXiv:2403.14230v1`)**:
   - **Source text**: Line 416 states that $\dim_H \varphi(E_N) = s$, where $s$ satisfies the similarity-dimension equation $\sum_{i=1}^{N-2} (1/N)^s = 1$ for the homogeneous iterated function system $\Psi = \{\psi_i(x) = \frac{x + i}{N}\}_{i=1}^{N-2}$, and lines 419 and 433 write $\dim_H \varphi(E_N) = \frac{\log(N - 3)}{\log N}$.
   - **Mathematical note**: Because the index $i \in \{1, \dots, N - 2\}$ runs over $N - 2$ contractions, the equation $\sum_{i=1}^{N-2} (1/N)^s = 1$ simplifies to $(N - 2) N^{-s} = 1$, whose solution is $s = \frac{\log(N - 2)}{\log N}$ rather than $\frac{\log(N - 3)}{\log N}$. In particular, when $K = 1$ and $N = 4 \ge K + 3$ (for example $\underline{u} = 0 1^\infty$), $\varphi(E_4)$ is the Cantor-like attractor of $\{\frac{x+1}{4}, \frac{x+2}{4}\}$, which has Hausdorff dimension $\frac{\log 2}{\log 4} = \frac{1}{2}$, whereas $\frac{\log(4 - 3)}{\log 4} = 0$. Since both $\frac{\log(N - 2)}{\log N}$ and $\frac{\log(N - 3)}{\log N}$ converge to $1$ as $N \to \infty$, the conclusion of Theorem 1 is unaffected.
   - **Counterexample in Lean**: `Papers.arxiv_2403_14230.dimH_image_digitMap_paramSliceSet_four_ne` in `Papers/arxiv_2403_14230/MainTheorem.lean` verifies all Section 3 standing hypotheses on $\underline{u} = 0 1^\infty$ (`erratumSeq`, $K = 1$, $N = 4$) and proves $\dim_H \varphi(E_4) = 1 / 2 \ne \frac{\log(4 - 3)}{\log 4}$.
   - **Amended statements in Lean**: `Papers.arxiv_2403_14230.dimH_image_digitMap_paramSliceSet` and `Papers.arxiv_2403_14230.le_dimH_paramSliceSet` in `Papers/arxiv_2403_14230/MainTheorem.lean` establish $\dim_H \varphi(E_N) = \frac{\log(N - 2)}{\log N}$ and $\frac{\log(N - 2)}{\log N} \le \dim_H E_N$ for all $N \ge K + 3$ under standard Lean axioms.

2. **Sections 1–2.2, minor typographical conventions (`240321alpha_beta_Hausdorff.tex`)**:
   - In Section 1 (Eq. (1)) and Section 2.2, the source defines $T_{\alpha,\beta} : [0, 1) \to [0, 1)$ and $i_{\alpha,\beta} : [0, 1) \to A^{\mathbb{N}_0}$ on $[0, 1)$, while two subsequent phrases write $x \in (0, 1]$; the formalization uses the intended domain $[0, 1)$ throughout.
   - In Section 2.1, sequences are 0-indexed in $A^{\mathbb{N}_0}$, while the cylinder set notation writes $x_1 \cdots x_{|w|} = w$ and the topological entropy formula omits the length subscript on $\mathcal{L}_n(X)$; the formalization uses consistent 0-based indexing and the length-$n$ word count $\#\mathcal{L}_n(X)$.
   - In Section 2.2, the last partition interval $I_{k-1} = \bigl[\frac{k-1-\alpha}{\beta}, 1\bigr)$ omits the upper endpoint $1$ in print, and the closed-form sum for $x = \sum_{n=0}^{\infty} \frac{i_{\alpha,\beta}(x)_n - \alpha}{\beta^{n+1}}$ prints $\beta^n$ in the denominator (following the expanded terms with $\beta, \beta^2, \dots$); the formalization uses the standard upper endpoint $1$ and denominator $\beta^{n+1}$.

## Source & Attribution

- **Title**: *Hausdorff dimension of the parameters for $(\alpha,\beta)$-transformations with the specification property*
- **Author(s)**: Mai Oguchi, Mao Shinoda
- **Copyright**: Copyright © 2024 Mai Oguchi, Mao Shinoda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14230 (`arXiv:2403.14230v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2403.14230v1` (Sections 1, 2.1, 2.2, and 3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every definition, lemma, and theorem in the preprint is formalized without `sorry` and without conditional or open-conjecture hypotheses, including full proofs of the lexicographic characterization of $(\alpha,\beta)$-shifts, the endpoint match-length criterion for Bowen's periodic specification property on $(\alpha,\beta)$-shifts, the analytic inverse realization along the parameter curve $\alpha(\beta)$, the Mass Distribution Principle and Hausdorff dimension of homogeneous one-dimensional affine iterated function system attractors, and the main full-dimension theorem.

## Mathematical Summary

For $0 \le \alpha < 1$ and $\beta > 1$, the $(\alpha,\beta)$-transformation $T_{\alpha,\beta} : [0, 1) \to [0, 1)$ is given by

$$T_{\alpha,\beta}(x) = \beta x + \alpha - \lfloor \beta x + \alpha \rfloor,$$

and the associated $(\alpha,\beta)$-shift $\Sigma_{\alpha,\beta}$ is the closure in $\{0, 1, \dots, \lceil \alpha + \beta \rceil - 1\}^{\mathbb{N}_0}$ of the itinerary codings $i_{\alpha,\beta}(x)$. Given any bounded sequence $\underline{u} \in \mathbb{N}_0^{\mathbb{N}_0}$ with $u_0 = 0$, $\underline{u} \preceq \sigma^n \underline{u}$ for all $n \ge 0$, and $K = \max_{i \ge 0} u_i < \infty$, define

$$\alpha(\beta) = (\beta - 1) \sum_{j=0}^{\infty} \frac{u_j}{\beta^{j+1}}.$$

The main theorem (`Papers.arxiv_2403_14230.dimH_specification_params_eq_one`) establishes that

$$\dim_H \bigl\{\beta > K + 2 : \Sigma_{\alpha(\beta), \beta}\text{ has the specification property}\bigr\} = 1.$$

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1) | $(\alpha,\beta)$-transformation $T_{\alpha,\beta}$ | `Papers/arxiv_2403_14230/AlphaBetaShift.lean` (`alphaBetaTransform`, `alphaBetaTransform_eq_sub_floor`) |
| Section 1, Theorem 1 | Main Hausdorff dimension theorem | `Papers/arxiv_2403_14230/MainTheorem.lean` (`dimH_specification_params_eq_one`, `dimH_specification_params_sSup_eq_one`, `nonvacuous_dimH_specification_params_erratumSeq`) |
| Section 2.1 | One-sided subshifts, word cylinders $[w]$, language $\mathcal{L}(X)$, topological entropy $h_{\mathrm{top}}(X)$, and Bowen periodic specification (Definition 2.1) | `Papers/arxiv_2403_14230/AlphaBetaShift.lean` (`subshiftWordCylinder`, `subshiftLanguage`, `tendsto_log_natCard_subshiftLanguage_div_coverEntropy`, `HasSubshiftSpecificationWith`, `HasSubshiftSpecification`) |
| Section 2.2, Eq. (2) | Coding map $i_{\alpha,\beta}$, $(\alpha,\beta)$-shift $\Sigma_{\alpha,\beta}$, endpoint expansions $\underline{u}^{\alpha,\beta} = i_{\alpha,\beta}(0)$ and $\underline{v}^{\alpha,\beta} = \lim_{x \uparrow 1} i_{\alpha,\beta}(x)$, and lexicographic interval characterization | `Papers/arxiv_2403_14230/AlphaBetaShift.lean` (`alphaBetaAlphabetSize`, `alphaBetaInterval`, `alphaBetaCoding`, `alphaBetaShift`, `lowerExpansion`, `upperExpansion`, `tendsto_alphaBetaCoding_nhdsWithin_one`, `carrier_alphaBetaShift_eq_lex_interval`) |
| Section 2.2, Theorem 2.2 | Prefix match-length sets $D(\underline{u}^{\alpha,\beta})$ and $D(\underline{v}^{\alpha,\beta})$ and specification characterization for $0 \le \alpha < 1$, $\beta > 2$ | `Papers/arxiv_2403_14230/SpecificationCriterion.lean` (`upperMatchLengths`, `lowerMatchLengths`, `hasSubshiftSpecification_alphaBetaShift_iff`, `hasSubshiftSpecification_alphaBetaShift_of_eq_empty`) |
| Section 3, Lemma 3.1 | Parameter curve $\alpha(\beta)$, derivative and strict antitonicity on $(2, \infty)$, and endpoint realization $(\underline{u}, \underline{v}) \mapsto (\alpha(\beta), \beta)$ | `Papers/arxiv_2403_14230/ParameterSeries.lean` (`alphaParam`, `hasDerivAt_alphaParam`, `deriv_alphaParam_lt_zero`, `strictAntiOn_alphaParam`, `existsUnique_beta_realizing_series`); `Papers/arxiv_2403_14230/MainTheorem.lean` (`exists_alpha_beta_realizing_expansions`) |
| Section 3, Lemma 3.2 | Parameter slice $E_N \subset (N - 1 - \alpha_N, N]$, specification on $E_N$, base-$N$ coding map $\varphi : E_N \to [0, 1]$, homogeneous IFS attractor $\Lambda_N$, separation gap $\Delta_N(x, y)$, and Lipschitz estimate | `PaperLib/Dynamics/IntervalMap/AffineCantorSet.lean` (`Dynamics.le_dimH_of_forall_ediam_le`, `Dynamics.le_dimH_of_affine_ifs_add_mul`); `Papers/arxiv_2403_14230/ParameterGapAndIFS.lean` (`deltaGap`, `iterPoly`, `abs_iterPoly_sub_le`, `ifsAttractorSet`, `dimH_ifsAttractorSet`); `Papers/arxiv_2403_14230/MainTheorem.lean` (`paramSliceSet`, `digitMap`, `dimH_image_digitMap_paramSliceSet`, `exists_lipschitz_digitMap_paramSliceSet`, `le_dimH_paramSliceSet`) |

See `## Formalization Notes` for notes on minor typographical conventions in Sections 1–2.2 and an intermediate similarity-dimension formula in Section 3.
