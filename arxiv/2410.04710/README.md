# Formalization of arXiv:2410.04710v1 — *Approximate optimality conditions and sensitivity analysis in nearly convex optimization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with zero `sorry` or custom axioms) of Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan, and Duong Thi Viet An, *Approximate optimality conditions and sensitivity analysis in nearly convex optimization*, [arXiv:2410.04710v1](https://arxiv.org/abs/2410.04710), built on `Mathlib`, `TauCeti`, and `PaperLib` (`lake build`).

**Scope**: All definitions, propositions, theorems, corollaries, and illustrative examples from Sections 2–4 of `arXiv:2410.04710v1` are formalized in Lean 4, including self-contained proofs of the auxiliary near-convexity and Fenchel-conjugate sum rules cited from the literature, sharp boundary-regime refinements for Examples 2.1, 2.2, 3.1, 4.1, and 4.2, and counterexamples and an amended statement for Theorem 3.2 (see `## Formalization Notes`).

## Formalization Notes

The following statement discrepancies were identified in Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan, and Duong Thi Viet An, *Approximate optimality conditions and sensitivity analysis in nearly convex optimization* (`arXiv:2410.04710v1`, `main.tex`). Each item is accompanied by a compiling Lean 4 counterexample or exact regime characterization.

1. **Missing slice near-convexity hypotheses in Theorem 3.2 (Eq. (19), `main.tex:551, 569–583`)**:
   - **Source statement**: Section 3 assumes that $f : \mathbb{R}^n \times \mathbb{R}^p \to \overline{\mathbb{R}}$ is nearly convex and $G : \mathbb{R}^n \rightrightarrows \mathbb{R}^p$ is a nearly convex set-valued mapping (so $\mathrm{gph}\,G$ is nearly convex in $\mathbb{R}^n \times \mathbb{R}^p$), and in the proof of Theorem 3.2 (`main.tex:582`) invokes Theorem 3.1 on the fixed-parameter slice $f(\bar x, \cdot)$ and $G(\bar x)$, treating $G(\bar x)$ as a nearly convex subset of $\mathbb{R}^p$.
   - **Note**: Joint near convexity of $f$ on $\mathbb{R}^n \times \mathbb{R}^p$ and of $\mathrm{gph}\,G \subset \mathbb{R}^n \times \mathbb{R}^p$ does not imply that the slice $G(\bar x)$ (or $f(\bar x, \cdot)$) is nearly convex. For $n = 1$, $p = 2$, $G(x) = B((3, 0); 4)$ for $x > 0$, $G(0) = \{(0, 0)\} \cup B((3, 0); 1/2)$, $G(x) = \emptyset$ for $x < 0$, and $f(x, y_1, y_2) = (y_1 - 1)^2 + y_2^2$, both $f$ and $\mathrm{gph}\,G$ are nearly convex (with $G$ proper and $f(0, \cdot)$ bounded below on $G(0)$) and $\mathrm{ri}(\mathrm{dom}\,f(0, \cdot)) \cap \mathrm{ri}(G(0)) \neq \emptyset$, and $(0, 0)$ is an $\varepsilon$-solution of $(P_0)$ for all $\varepsilon \ge 0$, yet $0 \notin \partial_{\varepsilon_1} f(0, \cdot)(0, 0) + N_{\varepsilon_2}((0, 0); G(0))$ for all $\varepsilon_1, \varepsilon_2 \ge 0$ with $\varepsilon_1 + \varepsilon_2 = \varepsilon$ whenever $0 \le \varepsilon \le 1/2$ (in particular both at $\varepsilon = 0$ and for $\varepsilon = 1/2 > 0$).
   - **Formalization**: `counterexample_parametric_optimality_without_slice_nearConvexity` (for $\varepsilon = 0$) and `counterexample_parametric_optimality_without_slice_nearConvexity_pos` (for $\varepsilon = 1/2 > 0$) prove this counterexample in `Papers/arxiv_2410_04710/Optimality.lean`, and `isEpsSolution_parametric_iff` proves Theorem 3.2 under the explicit slice near-convexity hypotheses on $f(\bar x, \cdot)$ and $G(\bar x)$ (without requiring unused joint near convexity of $f$ and $G$).

2. **Upper boundary regime for $\varepsilon > 1/2$ in Example 2.1 (`main.tex:150–172`)**:
   - **Source statement**: For $\varphi(x) = -\sqrt{x}$ on $[0, 1)$, $\varphi(1) = 1$, and $+\infty$ elsewhere, the paper states $\partial_\varepsilon \varphi(0) = (-\infty, -1/(4\varepsilon)]$ for every $\varepsilon > 0$.
   - **Note**: Letting $x \to 1^-$ in $\xi x - \varepsilon \le -\sqrt{x}$ imposes the boundary inequality $\xi \le \varepsilon - 1$. Thus $\partial_\varepsilon \varphi(0) = (-\infty, -1/(4\varepsilon)]$ holds for $0 < \varepsilon \le 1/2$, whereas for $\varepsilon > 1/2$ one has $-1/(4\varepsilon) < \varepsilon - 1$ (since the unconstrained minimizer $x = 4\varepsilon^2 > 1$ lies outside $[0, 1)$) and $\partial_\varepsilon \varphi(0) = (-\infty, \varepsilon - 1]$.
   - **Formalization**: Proved in both regimes in `Papers/arxiv_2410_04710/Examples.lean` (`epsSubdifferential_ex21Phi_zero_small` and `epsSubdifferential_ex21Phi_zero_large`).

3. **Upper boundary regime for $\varepsilon > 1$ in Example 2.2 (`main.tex:359–391`)**:
   - **Source statement**: For $(\varphi_1 + \varphi_2)(x) = -2\sqrt{x}$ on $[0, 1)$, $(\varphi_1 + \varphi_2)(1) = 0$, and $+\infty$ elsewhere, the paper states $\partial_\varepsilon(\varphi_1 + \varphi_2)(0) = (-\infty, -1/\varepsilon]$ for every $\varepsilon > 0$.
   - **Note**: Letting $x \to 1^-$ in $\xi x - \varepsilon \le -2\sqrt{x}$ requires $\xi \le \varepsilon - 2$. Thus $\partial_\varepsilon(\varphi_1 + \varphi_2)(0) = (-\infty, -1/\varepsilon]$ holds for $0 < \varepsilon \le 1$, whereas for $\varepsilon > 1$ one has $-1/\varepsilon < \varepsilon - 2$ (since the unconstrained minimizer $x = \varepsilon^2 > 1$ lies outside $[0, 1)$) and $\partial_\varepsilon(\varphi_1 + \varphi_2)(0) = (-\infty, \varepsilon - 2]$.
   - **Formalization**: Proved in both regimes in `Papers/arxiv_2410_04710/Examples.lean` (`epsSubdifferential_ex22_sum_small` and `epsSubdifferential_ex22_sum_large`).

4. **$\varepsilon_1$-dependence of $\partial_{\varepsilon_1}\varphi(0)$ in Example 3.1 (`main.tex:538–548`)**:
   - **Source statement**: For $\varphi(x) = |x|$ on $[-1, 1)$, $\varphi(1) = 2$, and $+\infty$ elsewhere, the paper writes $\partial_{\varepsilon_1} \varphi(0) = [-1, 1]$ for all $\varepsilon_1 \ge 0$.
   - **Note**: The interval $[-1, 1]$ is $\partial_0 \varphi(0)$; for general $\varepsilon_1 \ge 0$, $\partial_{\varepsilon_1} \varphi(0) = [-(1 + \varepsilon_1), 1 + \varepsilon_1]$, which still contains $0$ so $0 \in \partial_{\varepsilon_1} \varphi(0) + N_{\varepsilon_2}(0; S)$ holds.
   - **Formalization**: Proved in `Papers/arxiv_2410_04710/Examples.lean` (`epsSubdifferential_ex31Phi_zero`, `subdifferential_ex31Phi_zero`, and `zero_mem_epsSubdifferential_add_epsNormalSet_ex31`).

5. **Domain restriction of $m(x)$ and boundary regime for $\varepsilon > 1$ in Example 4.1 (`main.tex:704–731`)**:
   - **Source statement**: The paper writes $m(x) = x^2$ (implicitly for $x \in [-1, 1]$, with $m(x) = +\infty$ for $x \notin [-1, 1]$) and states $\partial_\varepsilon m(0) = [-2\sqrt{\varepsilon}, 2\sqrt{\varepsilon}]$ for every $\varepsilon \ge 0$.
   - **Note**: Evaluating at $x = \pm 1 \in \mathrm{dom}\,m$ forces $|\xi| \le \varepsilon + 1$. Thus $\partial_\varepsilon m(0) = [-2\sqrt{\varepsilon}, 2\sqrt{\varepsilon}]$ holds for $0 \le \varepsilon \le 1$, whereas for $\varepsilon > 1$ one has $\partial_\varepsilon m(0) = [-\varepsilon - 1, \varepsilon + 1]$.
   - **Formalization**: Proved in `Papers/arxiv_2410_04710/Examples.lean` (`iInf_ex41F_eq`, `epsSubdifferential_ex41Value_zero_small`, and `epsSubdifferential_ex41Value_zero_large`).

6. **Domain restriction of $m(x)$, $\varepsilon$-shift, and sign typo in Example 4.2 (`main.tex:820–880`)**:
   - **Source statement**: For $G(x) = \{y \in \mathbb{R} \mid y \ge |x|\}$ and $f(x, y) = \tfrac{1}{2}|x| + \tfrac{3}{2}|y|$ on $[-1, 1]^2 \setminus \{(1/2, 1)\}$ ($+\infty$ elsewhere), the paper writes $m(x) = 2|x|$ for all $x \in \mathbb{R}$, $\partial_\varepsilon m(0) = [-2, 2]$ for every $\varepsilon \ge 0$, and $\partial_{\gamma_1} f(0, 0) = [-\tfrac{1}{2}, -\tfrac{1}{2}] \times [-\tfrac{3}{2}, -\tfrac{3}{2}]$.
   - **Note**: Outside $[-1, 1]$ one has $G(x) \cap \mathrm{dom}\,f(x, \cdot) = \emptyset$, so $m(x) = 2|x|$ on $[-1, 1]$ and $+\infty$ outside $[-1, 1]$; consequently $\partial_\varepsilon m(0) = [-(2 + \varepsilon), 2 + \varepsilon]$ for $\varepsilon \ge 0$ (specializing to $[-2, 2]$ at $\varepsilon = 0$). In addition, $[-\tfrac{1}{2}, -\tfrac{1}{2}] \times [-\tfrac{3}{2}, -\tfrac{3}{2}]$ omits the positive endpoints of $[-\tfrac{1}{2}, \tfrac{1}{2}] \times [-\tfrac{3}{2}, \tfrac{3}{2}]$ (at $\gamma_1 = 0$, and widens further for $\gamma_1 > 0$).
   - **Formalization**: Proved in `Papers/arxiv_2410_04710/Examples.lean` (`iInf_ex42F_eq`, `epsSubdifferential_ex42Value_zero`, `subdifferential_ex42Value_zero`, `theorem42_rhs_ex42_zero`, and `theorem42_rhs_ex42_zero_exact`).

## Source & Attribution

- **Title**: *Approximate optimality conditions and sensitivity analysis in nearly convex optimization*
- **Author(s)**: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan, Duong Thi Viet An
- **Copyright**: Copyright © 2024 Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan, Duong Thi Viet An (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04710 (`arXiv:2410.04710v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules

1. **Core Definitions and Elementary Properties (`Papers.arxiv_2410_04710.Basic`)**:
   - Nearly convex sets, extended-real functions, and set-valued mappings (`IsNearlyConvex`, `effDom`, `epigraph`, `IsNearlyConvexFn`, `setDom`, `setGraph`, `IsProperSetMap`, `IsNearlyConvexSetMap`, `setMapAdd`, `setMapInter`), including convexity of nearly convex subsets of `ℝ` (`IsNearlyConvex.convex_of_real`) and closure under Cartesian products (`IsNearlyConvex.prod`).
   - Approximate subdifferentials $\partial_\varepsilon \varphi(\bar x)$ (`epsSubdifferential`), $\varepsilon$-normal sets $N_\varepsilon(\bar x; \Omega)$ (`epsNormalSet`), and $\varepsilon$-coderivatives $D^*_\varepsilon F(\bar x, \bar y)(v)$ (`epsCoderivative`), together with indicator characterizations, epigraphical coderivative identity (`epsSubdifferential_eq_epsCoderivative_epigraph`), closedness, convexity, $\varepsilon \downarrow 0$ intersection (`subdifferential_eq_iInter_epsSubdifferential`), and positive scalar multiplication (`epsSubdifferential_smul_pos`).

2. **Relative Interiors, Separation, and Finite Intersections (`Papers.arxiv_2410_04710.RelativeInterior`)**:
   - Invariance of `intrinsicInterior ℝ` under closures and nearly convex sandwiches (`intrinsicInterior_closure_eq_of_convex`, `IsNearlyConvex.intrinsicInterior_eq_core`), commutation with continuous linear images (`IsNearlyConvex.intrinsicInterior_linear_image`), epigraph relative-interior characterization (`IsNearlyConvexFn.mem_intrinsicInterior_epigraph_iff`), proper hyperplane separation (`IsNearlyConvex.exists_proper_sep_point`), and binary/finite intersection preservation (`IsNearlyConvex.inter`, `IsNearlyConvex.iInter_fin`).

3. **Near Convexity under Sums and Parametric Infimization (`Papers.arxiv_2410_04710.SumAndValue`)**:
   - Preservation of near convexity under function sums (`IsNearlyConvexFn.add`), Minkowski sums of set-valued mappings (`IsNearlyConvexSetMap.add`), and parametric infimization (`IsNearlyConvexFn.isNearlyConvexFn_iInf`).

4. **Fenchel Conjugate of a Sum (`Papers.arxiv_2410_04710.Conjugate`)**:
   - Exact infimal convolution attainment $(\varphi_1 + \varphi_2)^*(\xi) = \varphi_1^*(\xi_1) + \varphi_2^*(\xi_2)$ for proper nearly convex functions under relative-interior domain qualification (`exists_fenchelConjugate_add_eq`).

5. **$\varepsilon$-Subdifferential and $\varepsilon$-Coderivative Calculus (`Papers.arxiv_2410_04710.Calculus`)**:
   - Nonemptiness of $\partial_\varepsilon \varphi(\bar x)$ on $\mathrm{ri}(\mathrm{dom}\,\varphi)$ (`epsSubdifferential_nonempty`), the $\varepsilon$-subdifferential sum rule (`epsSubdifferential_add_eq`, Theorem 2.1), exact Moreau–Rockafellar sum rule (`subdifferential_add_eq_of_nearlyConvex`, Corollary 2.1), binary and finite $\varepsilon$-normal intersection rules (`epsNormalSet_inter_eq`, `epsNormalSet_iInter_fin_eq`, Corollary 2.2), $\varepsilon$-coderivative sum rule (`epsCoderivative_add_eq`, Corollary 2.3), and finite $\varepsilon$-coderivative intersection rule (`epsCoderivative_iInter_fin_eq`, Theorem 2.2).

6. **Approximate Optimality Conditions (`Papers.arxiv_2410_04710.Optimality`)**:
   - $\varepsilon$-solutions (`IsEpsSolution`, Definition 3.1), unconstrained optimality (`isEpsSolution_univ_iff_zero_mem_epsSubdifferential`, Remark 3.1), constrained optimality (`isEpsSolution_iff_exists_epsSubdifferential_add_epsNormalSet`, Theorem 3.1), parametric optimality under slice near convexity (`isEpsSolution_parametric_iff`, Theorem 3.2), and counterexamples without slice near convexity (`counterexample_parametric_optimality_without_slice_nearConvexity`, `counterexample_parametric_optimality_without_slice_nearConvexity_pos`).

7. **Sensitivity Analysis (`Papers.arxiv_2410_04710.Sensitivity`)**:
   - Unconstrained optimal value function, solution sets, near convexity, and $\varepsilon$-subdifferential / subdifferential formulas (`unconstrainedValue`, `isNearlyConvexFn_unconstrainedValue`, `epsSubdifferential_unconstrainedValue_eq`, `subdifferential_unconstrainedValue_eq`, `epsSubdifferential_unconstrainedValue_eq_of_mem_solSet`, Proposition 4.1 & Theorem 4.1).
   - Constrained optimal value function, solution map, near convexity, and $\varepsilon$-subdifferential formula (`constrainedValue`, `isNearlyConvexFn_constrainedValue`, `epsSubdifferential_constrainedValue_eq`, Proposition 4.2 & Theorem 4.2).

8. **Worked Examples (`Papers.arxiv_2410_04710.Examples`)**:
   - Formalized calculations and regime analyses for Examples 2.1, 2.2, 2.3, 3.1, 4.1, and 4.2 (`ex21Phi`, `ex22Phi₂`, `ex23Phi₁`, `ex23Phi₂`, `ex31Phi`, `ex31S`, `ex41F`, `ex42G`, `ex42F`).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2410.04710v1`) | Section | Lean Declaration |
|:--- |:--- |:--- |
| Definition 2.1 (nearly convex sets) | Sec. 2 | `IsNearlyConvex`, `IsNearlyConvex.convex_of_real`, `IsNearlyConvex.prod` |
| Effective domain, epigraph, set-valued maps | Sec. 2 | `effDom`, `epigraph`, `IsNearlyConvexFn`, `setDom`, `setGraph`, `IsNearlyConvexSetMap` |
| Definition 2.2 ($\varepsilon$-subdifferential) | Sec. 2 | `epsSubdifferential`, `epsSubdifferential_zero_eq_subdifferential` |
| Example 2.1 | Sec. 2 | `ex21Phi`, `isNearlyConvexFn_ex21Phi`, `subdifferential_ex21Phi_zero`, `epsSubdifferential_ex21Phi_zero_small`, `epsSubdifferential_ex21Phi_zero_large` |
| Definition 2.3 ($\varepsilon$-normal set) | Sec. 2 | `epsNormalSet`, `epsNormalSet_eq_epsSubdifferential_erealIndicator`, `epsNormalSet_zero_eq_normalCone` |
| Definition 2.4 & Proposition 2.1 ($\varepsilon$-coderivative) | Sec. 2 | `epsCoderivative`, `epigraphMap`, `epsSubdifferential_eq_epsCoderivative_epigraph` |
| Proposition 2.2 (Eq. (2)) | Sec. 2 | `epsSubdifferential_nonempty`, `isClosed_epsSubdifferential`, `convex_epsSubdifferential`, `subdifferential_eq_iInter_epsSubdifferential` |
| Proposition 2.3 | Sec. 2 | `epsSubdifferential_smul_pos` |
| Theorem 2.1 | Sec. 2 | `IsNearlyConvexFn.add`, `exists_fenchelConjugate_add_eq`, `epsSubdifferential_add_eq` |
| Example 2.2 | Sec. 2 | `ex22Phi₂`, `isNearlyConvexFn_ex22Phi₂`, `epsSubdifferential_ex22_sum_small`, `epsSubdifferential_ex22_sum_large` |
| Corollary 2.1 (Eq. (8)) | Sec. 2 | `subdifferential_add_eq_of_nearlyConvex` |
| Example 2.3 | Sec. 2 | `ex23Phi₁`, `ex23Phi₂`, `subdifferential_ex23_sum_rule_fails` |
| Corollary 2.2 | Sec. 2 | `epsNormalSet_inter_eq`, `epsNormalSet_iInter_fin_eq` |
| Corollary 2.3 (Eq. (10)) | Sec. 2 | `IsNearlyConvexSetMap.add`, `epsCoderivative_add_eq` |
| Theorem 2.2 (Eq. (13)) | Sec. 2 | `IsNearlyConvex.iInter_fin`, `epsCoderivative_iInter_fin_eq` |
| Definition 3.1 & Remark 3.1 ($\varepsilon$-solutions) | Sec. 3 | `IsEpsSolution`, `isEpsSolution_univ_iff_zero_mem_epsSubdifferential` |
| Theorem 3.1 | Sec. 3 | `isEpsSolution_iff_exists_epsSubdifferential_add_epsNormalSet` |
| Example 3.1 | Sec. 3 | `ex31Phi`, `ex31S`, `epsSubdifferential_ex31Phi_zero`, `zero_mem_epsSubdifferential_add_epsNormalSet_ex31` |
| Theorem 3.2 (Eq. (19)) | Sec. 3 | `isEpsSolution_parametric_iff`, `counterexample_parametric_optimality_without_slice_nearConvexity`, `counterexample_parametric_optimality_without_slice_nearConvexity_pos` |
| Proposition 4.1 | Sec. 4.1 | `unconstrainedValue`, `isNearlyConvexFn_unconstrainedValue` |
| Theorem 4.1 | Sec. 4.1 | `epsSubdifferential_unconstrainedValue_eq`, `subdifferential_unconstrainedValue_eq`, `epsSubdifferential_unconstrainedValue_eq_of_mem_solSet` |
| Example 4.1 | Sec. 4.1 | `ex41F`, `iInf_ex41F_eq`, `epsSubdifferential_ex41Value_zero_small`, `epsSubdifferential_ex41Value_zero_large`, `epsSubdifferential_ex41F_slice_zero_small` |
| Proposition 4.2 | Sec. 4.2 | `constrainedValue`, `isNearlyConvexFn_constrainedValue` |
| Theorem 4.2 | Sec. 4.2 | `epsSubdifferential_constrainedValue_eq` |
| Example 4.2 | Sec. 4.2 | `ex42G`, `ex42F`, `iInf_ex42F_eq`, `epsNormalSet_ex42G_zero`, `epsSubdifferential_ex42Value_zero`, `theorem42_rhs_ex42_zero` |
