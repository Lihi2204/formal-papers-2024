# Convex Ternary Quartics Are SOS-Convex (`arXiv:2404.14440`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

> Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo,
> *Convex Ternary Quartics Are SOS-Convex*,
> `arXiv:2404.14440`, DOI [`10.1137/24m1655834`](https://doi.org/10.1137/24m1655834),
> SIAM Journal on Optimization (2025).

## Source & Attribution

- **Title**: *Convex Ternary Quartics Are SOS-Convex*
- **Author(s)**: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo
- **Copyright**: Copyright © 2025 Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14440 (`arXiv:2404.14440v1`); DOI: https://doi.org/10.1137/24m1655834; SIAM Journal on Optimization (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and proof in `ternary_quartics_sosconvex.tex` (`arXiv:2404.14440`) is formalized inside `namespace Papers.arxiv_2404_14440` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero `megatheorem` axioms. Five source-text discrepancies verified against the compiled LaTeX are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples.

## Module Map

### Paper Modules (`Papers.arxiv_2404_14440`)

- [`Papers/arxiv_2404_14440.lean`](Papers/arxiv_2404_14440/): Root umbrella exporting all seven paper modules.
- [`Papers/arxiv_2404_14440/BiquadraticTypes.lean`](Papers/arxiv_2404_14440/BiquadraticTypes.lean): Section 2 — three families of biquadratic forms, general-$n$ and ternary ($n = 3$) real dimension counts (`36`, `21`, `15`), Hessian symmetry, Euler recovery, Segre bilinear coordinate expansion, and Choi's nonnegative non-SOS ternary biquadratic form.
- [`Papers/arxiv_2404_14440/BiquadraticCounterexample.lean`](Papers/arxiv_2404_14440/BiquadraticCounterexample.lean): Section 2 & Appendix — explicit nonnegative non-SOS symmetric ternary biquadratic form, certified via shifted Cholesky factorization and an explicit separating linear functional.
- [`Papers/arxiv_2404_14440/FaceDimension.lean`](Papers/arxiv_2404_14440/FaceDimension.lean): Section 3.1 — face $F_{\mathbf{u}_1}$ (`dim = 10`), four-kernel subspace $L_{a,b}$ (`dim = 5`), exposed faces $T_{a,b}$, and compiling errata counterexamples for lines 895 and 906.
- [`Papers/arxiv_2404_14440/ConeDescription.lean`](Papers/arxiv_2404_14440/ConeDescription.lean): Section 3.2 — characterization of $T_{a,b}$, explicit SOS-convexity certificate for $S_{a,b}$, existence of a nontrivial Hessian zero, and compiling errata counterexamples for matrix $M$ (lines 1120/1124) and the omitted denominator/discriminant hypotheses (lines 1164–1201).
- [`Papers/arxiv_2404_14440/BoundaryPerturbation.lean`](Papers/arxiv_2404_14440/BoundaryPerturbation.lean): Section 3.1 — boundary zero reduction to $F_{\mathbf{u}_1}$, global `polyF0` Hessian domination on $\mathbb{R}^3 \times \mathbb{R}^3$, and uniform boundary pushing in direction $-x_3^4$.
- [`Papers/arxiv_2404_14440/Reduction.lean`](Papers/arxiv_2404_14440/Reduction.lean): Section 3.1 — $C^1$ parameterizations ($\mathbb{R}^8 \to \mathbb{R}^9$) of the axis-degenerate loci and the Reduction Lemma via Quantitative Sard–Federer.
- [`Papers/arxiv_2404_14440/MainTheorem.lean`](Papers/arxiv_2404_14440/MainTheorem.lean): Section 3 — equivalence $\Sigma C_{3,4} = C_{3,4}$, nonnegative Hessian biquadratic and SOS consequences, Section 3.2 Corollary for 4-variable quartic forms and 3-variable forms vanishing at a nonzero point, and the degree-1 erratum witness.

### Supporting Paper-Independent `PaperLib` Modules

- [`PaperLib/Optimization/SumOfSquares/Biquadratic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/Biquadratic.lean): Bihomogeneous, biquadratic, and symmetric biquadratic forms, Segre/diagonal maps, ranks, and degree-exact bidegree SOS decomposition.
- [`PaperLib/Optimization/SumOfSquares/HessianForm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/HessianForm.lean): Hessian matrix and biquadratic form `yᵀ H_p(x) y`, Euler recovery, `convexFormCone` and `sosConvexFormCone`, closedness in the module topology, and Euler's SOS implication.
- [`PaperLib/Optimization/SumOfSquares/LawrencePrism.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/LawrencePrism.lean): Four-square Lawrence prism factorization of real univariate quadratic pencils $A(t) + 2 B(t) u + C(t) u^2 \ge 0$ into a $4 \times 2$ polynomial matrix factor with exact half-degree bounds.
- [`PaperLib/Optimization/SumOfSquares/ZeroReduction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/ZeroReduction.lean): Rectangular and invertible linear substitutions preserving convexity, SOS-convexity, and SOS, and coordinate reduction for convex forms vanishing at a nonzero point.
- [`PaperLib/Optimization/SumOfSquares/BivariateConvex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SumOfSquares/BivariateConvex.lean): Equivalence of convexity and SOS-convexity for univariate forms and bivariate homogeneous forms, plus 3-variable forms vanishing at a nonzero point.

## Statement-to-Declaration Correspondence

| Source Reference | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2, `def:3.types.of.biquadratics` (L382–396) | $n$-ary, symmetric, and Hessian biquadratic forms and dimensions | [`finrank_biquadraticSubmodule_real`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L102-L105), [`finrank_symBiquadraticSubmodule_real`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L108-L113), [`finrank_hessianQuarticSubmodule_real`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L115-L117) |
| Section 2, `eq:Euler.Hessian` (L394–396) | Euler recovery $p(\mathbf{x}) = \frac{1}{12} \mathbf{x}^T H_p(\mathbf{x})\mathbf{x}$ | [`euler_hessian_recovery`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L162-L164) |
| Section 2, `lem:Hessian.biqauad.sym` (L403–412) | Hessian biquadratic forms are symmetric | [`factorSwapAlgEquiv_hessianForm_fin_three`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L147-L150) |
| Section 2, `eq:choi.matrix` (L364–376) | Choi matrix, third-derivative obstruction, nonnegative non-SOS form | [`choiMatrix_third_pderiv_ne`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L307-L316), [`not_isSumSq_choiBiquadratic`](Papers/arxiv_2404_14440/BiquadraticTypes.lean#L555-L558) |
| Section 2 & Appendix, `thm:sym.biquad.psd.not.sos` (L454–485, L713–790) | Nonnegative non-SOS symmetric ternary biquadratic form | [`exists_symBiquadratic_nonneg_not_isSumSq`](Papers/arxiv_2404_14440/BiquadraticCounterexample.lean#L1002-L1012) |
| Section 3, `thm:convex=sos.covex.ternary.quartics` (L862–864) | $\Sigma C_{3,4} = C_{3,4}$ and equivalent formulations | [`sosConvexFormCone_eq_convexFormCone_ternary_quartics`](Papers/arxiv_2404_14440/MainTheorem.lean#L94-L98), [`isSOSConvex_iff_convexOn_of_isHomogeneous_four_fin_three`](Papers/arxiv_2404_14440/MainTheorem.lean#L101-L107), [`isSumSq_hessianForm_iff_nonneg_of_isHomogeneous_four_fin_three`](Papers/arxiv_2404_14440/MainTheorem.lean#L111-L117) |
| Section 3.1, `lem:dimFu1` (L899–910) | $\dim F_{\mathbf{u}_1} = 10$ | [`finrank_span_faceU1`](Papers/arxiv_2404_14440/FaceDimension.lean#L738-L742) |
| Section 3.1, `lem:dimcount` (L912–934) | $\dim L_{a,b} = 5$ when $(a, b) \neq (0, 0)$ | [`finrank_subspaceL`](Papers/arxiv_2404_14440/FaceDimension.lean#L1236-L1353) |
| Section 3.1, `lem:reduction` (L941–1021) | Reduction to $p \in T_{a,b}$ with $a \neq 0, b \neq 0$ | [`reduction_lemma`](Papers/arxiv_2404_14440/Reduction.lean#L406-L731) |
| Section 3.2, `THM Cone Desc` (L1076–1083, L1205–1261) | Exact description $T_{a,b} = S_{a,b}$ and SOS-convexity of $T_{a,b}$ | [`faceTab_eq_coneSab`](Papers/arxiv_2404_14440/ConeDescription.lean#L1355-L1385), [`isSOSConvex_of_mem_faceTab`](Papers/arxiv_2404_14440/ConeDescription.lean#L1388-L1391) |
| Section 3.2, `lem:Sa,b.sos-convex` (L1096–1154) | Every form in $S_{a,b}$ is SOS-convex | [`isSOSConvex_of_mem_coneSab`](Papers/arxiv_2404_14440/ConeDescription.lean#L792-L798) |
| Section 3.2, `LEMMA Nontrivial Zero` (L1164–1201) | Nontrivial zero of $h_p$ on the curved lower boundary of $S_{a,b}$ | [`exists_nontrivial_zero_hessianForm`](Papers/arxiv_2404_14440/ConeDescription.lean#L985-L1008) |
| Section 3.2, Corollary (L1264–1274) | Convex 4-var quartics and 3-var forms vanishing at a nonzero point | [`convex_quaternary_quartic_zero_sosConvex_and_sos`](Papers/arxiv_2404_14440/MainTheorem.lean#L150-L161), [`convex_ternary_zero_sosConvex_and_sos`](Papers/arxiv_2404_14440/MainTheorem.lean#L166-L171) |

## Formalization Notes

This file documents mathematical discrepancies identified during the Lean 4 formalization of Amir Ali Ahmadi, Grigoriy Blekherman, and Pablo A. Parrilo, *Convex Ternary Quartics Are SOS-Convex* (`arXiv:2404.14440`, compiled source `ternary_quartics_sosconvex.tex`), along with their compiling counterexamples and sharp repairs.

---

### 1. Section 3.1, Definition of $L_{a,b}$ (`ternary_quartics_sosconvex.tex`, line 895)

* **Source claim**: Line 895 defines $L_{a,b}$ as the linear subspace of ternary quartics $g$ satisfying only the two kernel equations $H_g(\mathbf{e}_1)\mathbf{e}_2 = 0$ and $H_g(\mathbf{e}_3)\mathbf{d} = 0$, omitting the symmetric transpose conditions $H_g(\mathbf{e}_2)\mathbf{e}_1 = 0$ and $H_g(\mathbf{d})\mathbf{e}_3 = 0$ (which are used in the proof of Lemma `\label{lem:dimcount}` on lines 922–933). Because $H_g(\mathbf{u})$ depends quadratically on $\mathbf{u}$, the two-equation subspace strictly contains the four-equation subspace for every $(a, b) \in \mathbb{R}^2$ (hence has dimension strictly greater than $5$ whenever $(a, b) \neq (0, 0)$).
* **Counterexample**: [`erratum_subspaceL_two_conditions_counterexample`](Papers/arxiv_2404_14440/FaceDimension.lean#L1373-L1415) exhibits $g = x_1 x_2^3$ (`X 0 * X 1 ^ 3`): for every $a, b \in \mathbb{R}$, $g$ satisfies both literal line-895 kernel equations $H_g(\mathbf{e}_1)\mathbf{e}_2 = 0$ and $H_g(\mathbf{e}_3)\mathbf{d} = 0$, yet fails $H_g(\mathbf{e}_2)\mathbf{e}_1 = 0$ and lies outside `subspaceL a b`.
* **Repair**: Define `subspaceL a b` by all four kernel conditions $H_g(\mathbf{e}_1)\mathbf{e}_2 = 0$, $H_g(\mathbf{e}_2)\mathbf{e}_1 = 0$, $H_g(\mathbf{e}_3)\mathbf{d} = 0$, and $H_g(\mathbf{d})\mathbf{e}_3 = 0$, which yields $\dim L_{a,b} = 5$ for all $(a, b) \neq (0, 0)$ (`finrank_subspaceL`). These four conditions follow automatically from convexity and vanishing at $\mathbf{u}_1, \mathbf{u}_2$ (via positive semidefiniteness of $H_g(\mathbf{u})$ and $H_g(\mathbf{v})$ and quartic Hessian symmetry).

---

### 2. Section 3.1, Proof of Lemma `\label{lem:dimFu1}` (`ternary_quartics_sosconvex.tex`, lines 905–908)

* **Source claim**: To prove $\dim F_{\mathbf{u}_1} = 10$ (and later in the Reduction Lemma to dominate nearby forms in $F_{\mathbf{u}_1}$), the proof introduces
  $$f(\mathbf{x}) = (x_1 + x_3)^4 + (x_2 + x_3)^4 + (2 x_1 + x_3)^4 + (2 x_2 + x_3)^4$$
  and claims that $h_f(\mathbf{x}, \mathbf{y}) = 0$ on $\mathbb{S}^2 \times \mathbb{S}^2$ only at $(\mathbf{x}, \mathbf{y}) = \pm \mathbf{u}_1 = (\pm \mathbf{e}_1, \pm \mathbf{e}_2)$ (up to swapping). In fact, choosing $\mathbf{x} \in (1, 0, 1)^\perp \cap (0, 1, 1)^\perp$ and $\mathbf{y} \in (2, 0, 1)^\perp \cap (0, 2, 1)^\perp$ yields zeros outside $\mathrm{span}\{\mathbf{e}_1, \mathbf{e}_2\}$.
* **Counterexample**: [`erratum_dimFu1_f_extra_zero_counterexample`](Papers/arxiv_2404_14440/FaceDimension.lean#L1422-L1472) verifies that for the printed polynomial $f$, the normalized pair $\mathbf{x} = \frac{1}{\sqrt{3}}(-1, -1, 1), \mathbf{y} = \frac{1}{\sqrt{6}}(-1, -1, 2) \in \mathbb{S}^2$ satisfies $h_f(\mathbf{x}, \mathbf{y}) = 0$ even though $\mathbf{x}$ is not a scalar multiple of $\mathbf{e}_1$ or $\mathbf{e}_2$.
* **Repair**: Symmetrize the binomial fourth powers by using
  $$f_0(\mathbf{x}) = x_1^4 + x_2^4 + x_3^4 + (x_1 + x_3)^4 + (x_1 - x_3)^4 + (x_2 + x_3)^4 + (x_2 - x_3)^4$$
  (`polyF0` in `FaceDimension.lean`), which lies in $F_{\mathbf{u}_1}$, gives $\dim F_{\mathbf{u}_1} = 10$ via $\mathrm{span}(F_{\mathbf{u}_1}) = \mathrm{subspaceU}_1$, and dominates every basis monomial in `monSub9` globally on $\mathbb{R}^3 \times \mathbb{R}^3$ (`abs_eval_hessianForm_monSub9_le`).

---

### 3. Section 3.2, Matrix $M$ in Proof of Lemma `\label{lem:Sa,b.sos-convex}` (`ternary_quartics_sosconvex.tex`, lines 1120 and 1124)

* **Source claim**: For $p = \alpha_1 q_1 + \cdots + \alpha_5 q_5 \in S_{a,b}$ with $\alpha_1, \dots, \alpha_4 > 0$, the proof writes $h_p(\mathbf{x}, \mathbf{y}) = \mathbf{s}^T M \mathbf{s}$ in the basis $\mathbf{s} = (s_1, s_2, s_3, s_4, s_5)^T$ with $s_5 = x_3 (b y_1 - a y_2)$ and $c = a / b$, and displays the $(1,5)$ and $(5,1)$ entries of $M$ as $2\alpha_5 c$.
* **Counterexample**: [`erratum_matrix_M_counterexample`](Papers/arxiv_2404_14440/ConeDescription.lean#L565-L606) evaluates the printed matrix identity at $a = 2, b = 1$ ($c = 2$), $\alpha = (0, 0, 0, 0, 1)$ (showing $\mathbf{s}^T M_{\text{printed}} \mathbf{s} \neq h_p(\mathbf{x}, \mathbf{y})$ at $\mathbf{x} = (1, 0, 1), \mathbf{y} = (1, 0, 0)$) and at $\alpha = (1, 1, 1, 1, -16/34)$ (showing $M_{\text{printed}} \mathbf{v} \neq 0$ while the corrected matrix satisfies `sabGramMatrix 2 1 α₂ *ᵥ v = 0`).
* **Repair**: Replace the $(1,5)$ and $(5,1)$ entries $2\alpha_5 c$ with $2\alpha_5 c^{-1}$. Note that the determinant formula on line 1141 and the PSD conclusion both hold for the corrected matrix; [`sabGramMatrix`](Papers/arxiv_2404_14440/ConeDescription.lean#L480-L491) implements the exact Gram matrix in the symmetric basis `sabBilin` and proves $p \in S_{a,b} \implies p$ is SOS-convex (`isSOSConvex_of_mem_coneSab`).

---

### 4. Section 3.2, Proof of Lemma `\label{LEMMA Nontrivial Zero}` (`ternary_quartics_sosconvex.tex`, lines 1164–1201)

* **Source claim**: Lemma `\label{LEMMA Nontrivial Zero}` states that for $p \in S_{a,b}$ with $\alpha_1, \dots, \alpha_4 > 0$ and $\alpha_5 = -4 a^2 b^2 / \bigl(\frac{b^4}{\alpha_1} + \frac{a^4}{\alpha_2} + \frac{b^4}{\alpha_3} + \frac{a^4}{\alpha_4}\bigr)$, $h_p(\mathbf{x}, \mathbf{y})$ has an additional zero with $x_1, x_2, y_1, y_2 \neq 0$. The proof sets $\mathbf{s}(\mathbf{x}, \mathbf{y}) = \mathbf{v}$ (where $\mathbf{v} \in \ker M$ is the null vector on line 1176) and reduces to a homogeneous quadratic in $(x_1, x_2)$ whose $x_1^2$ and $x_2^2$ coefficients share the factor $D = a^4 \alpha_1 \alpha_2 \alpha_3 + a^4 \alpha_1 \alpha_3 \alpha_4 - b^4 \alpha_1 \alpha_2 \alpha_4 - b^4 \alpha_2 \alpha_3 \alpha_4$. In fact, when $b^4/\alpha_1 + b^4/\alpha_3 = a^4/\alpha_2 + a^4/\alpha_4$ (so $D = 0$, e.g. $\alpha = (1, 1, 2, 2, -4/3)$ at $a = b = 1$) or when $b^4/\alpha_1 + a^4/\alpha_2 = b^4/\alpha_3 + a^4/\alpha_4$ (e.g. $\alpha = (1, 2, 1, 2, -4/3)$ at $a = b = 1$), $h_p(\mathbf{x}, \mathbf{y}) > 0$ holds for **all** $(\mathbf{x}, \mathbf{y})$ with $x_1, x_2, y_1, y_2 \neq 0$ (the boundary zero lies on the $x_2 = 0$ or $y_2 = 0$ subspace instead).
* **Counterexamples**: [`erratum_nontrivial_zero_counterexample_D_zero`](Papers/arxiv_2404_14440/ConeDescription.lean#L1137-L1156) exhibits $a = b = 1$, $\alpha = (1, 1, 2, 2, -4/3)$ (where $b^4/\alpha_1 + a^4/\alpha_2 \neq b^4/\alpha_3 + a^4/\alpha_4$ yet $b^4/\alpha_1 + b^4/\alpha_3 = a^4/\alpha_2 + a^4/\alpha_4$) and proves $h_p(\mathbf{x}, \mathbf{y}) > 0$ for all $x_1, x_2, y_1, y_2 \neq 0$; [`erratum_nontrivial_zero_counterexample_denom_zero`](Papers/arxiv_2404_14440/ConeDescription.lean#L1162-L1190) exhibits $a = b = 1$, $\alpha = (1, 2, 1, 2, -4/3)$ (where $b^4/\alpha_1 + b^4/\alpha_3 \neq a^4/\alpha_2 + a^4/\alpha_4$ yet $b^4/\alpha_1 + a^4/\alpha_2 = b^4/\alpha_3 + a^4/\alpha_4$) and again proves $h_p(\mathbf{x}, \mathbf{y}) > 0$ for all $x_1, x_2, y_1, y_2 \neq 0$.
* **Repair**: Adding the two sharp non-degeneracy hypotheses $b^4/\alpha_1 + a^4/\alpha_2 \neq b^4/\alpha_3 + a^4/\alpha_4$ and $b^4/\alpha_1 + b^4/\alpha_3 \neq a^4/\alpha_2 + a^4/\alpha_4$ makes Lemma `\label{LEMMA Nontrivial Zero}` hold in full ([`exists_nontrivial_zero_hessianForm`](Papers/arxiv_2404_14440/ConeDescription.lean#L985-L1008)). Moreover, `THM Cone Desc` (`faceTab_eq_coneSab`) does not depend on the lemma's full-support zero condition and is proved unconditionally for all $a, b \neq 0$ and $\alpha_1, \dots, \alpha_4 > 0$ via tangent/limit vectors (`nonneg_of_eval_sab_limit`).

---

### 5. Section 3.2, Final Corollary (`ternary_quartics_sosconvex.tex`, lines 1264–1266, and footnote line 393)

* **Source claim**: The Corollary at lines 1264–1266 states:
  > *Let $p$ be a convex form in 4 variables of degree 4, or a convex form in 3 variables (of any degree). If $p$ vanishes at a nonzero point, then $p$ is sos-convex (and sos).*
  (Similarly, the footnote on line 393 states without restriction to $d \ge 2$ that Euler's identity shows that convex forms are nonnegative and sos-convex forms are sos.) At degree $d = 1$ (and for odd or constant forms in general; here specifically $d = 1$ since even/constant convex forms vanishing at a point are $\ge 0$ or $0$), a linear form can be convex, SOS-convex, and vanish at a nonzero point without being nonnegative or SOS.
* **Counterexample**: [`erratum_corollary_degree_one_counterexample`](Papers/arxiv_2404_14440/MainTheorem.lean#L176-L184) exhibits the degree-$1$ ternary linear form $p(\mathbf{x}) = x_1$ (`X 0`) and $\mathbf{z} = (0, 1, 0) \neq 0$: $p$ is homogeneous of degree $1$, convex, SOS-convex, and satisfies $p(\mathbf{z}) = 0$, yet $p(-1, 0, 0) = -1 < 0$, so $p$ is not a sum of squares.
* **Repair**: Every convex ternary form $p$ of arbitrary degree $d \in \mathbb{N}$ vanishing at a nonzero point is SOS-convex, and is a sum of squares for every $d \neq 1$ (`convex_ternary_zero_sosConvex_and_sos` in `MainTheorem.lean`, backed by `BivariateConvex.isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero`).
