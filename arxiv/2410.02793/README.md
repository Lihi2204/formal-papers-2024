# Boundary Interpolation on Triangles via Neural Network Operators (`arXiv:2410.02793v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Boundary Interpolation on Triangles via Neural Network Operators* by Aaqib Ayoub Bhat and Asif Khan (`arXiv:2410.02793v1`, `Triangle_arXiv_1.tex`).

## Formalization Notes

The notes below record statement discrepancies and typographical slips encountered in the compiled LaTeX source `Triangle_arXiv_1.tex` of Aaqib Ayoub Bhat and Asif Khan, *Boundary Interpolation on Triangles via Neural Network Operators* (`arXiv:2410.02793v1` / `arXiv:2410.02793`), together with the corresponding Lean 4 counterexample witnesses and amended statements in `namespace Papers.arxiv_2410_02793`.

---

### 1. Lemma 1, Item P1 (`Triangle_arXiv_1.tex`, lines 131–134)

- **Compiled statement**: For $\xi \in \mathcal{A}(m)$ ($m > 0$) and $\Psi(x) = \xi(x + m) - \xi(x - m)$, item P1 of Lemma 1 reads *"$\Psi$ is non-decreasing"*.
- **Note**: For every $m > 0$ and every $\xi \in \mathcal{A}(m)$, Definition 2 gives $\Psi(0) = \xi(m) - \xi(-m) = 1 - 0 = 1$ whereas $\Psi(2m) = \xi(3m) - \xi(m) = 1 - 1 = 0$, so $\Psi$ decreases strictly between $0$ and $2m$ (consistent with item P2 right below it, which states that $\Psi$ is non-decreasing for $x \le 0$ and non-increasing for $x \ge 0$). In Lemma 2.1 of the cited source Y. Qian and D. Yu (*Appl. Math. Comput.* 418 (2022), 126781), the first property is *"$\Psi(x) \ge 0$"* (non-negativity), which is also the property used when taking absolute values inside sums in Sections 3–5.
- **Counterexample witness**: `Papers.arxiv_2410_02793.not_monotone_psiKernel` (universal refutation for all $\xi \in \mathcal{A}(m)$, specialized to Costarelli's ramp $\sigma_R \in \mathcal{A}(1/2)$ in `Papers.arxiv_2410_02793.not_monotone_psiR`).
- **Formalized statement**: `Papers.arxiv_2410_02793.psiKernel_nonneg` (`0 ≤ psiKernel m ξ x` for all $\xi \in \mathcal{A}(m)$ and $x \in \mathbb{R}$).

---

### 2. Section 3, Edge Display for $\Gamma_1$ and $\Gamma_2$ (`Triangle_arXiv_1.tex`, lines 190–191 vs. Fig. 1, line 193, and Theorems 1, 2, 5, 7)

- **Compiled statement**: Lines 190–191 display $\Gamma_1 = \{(x, y) \in \Delta : x = 0\}$ and $\Gamma_2 = \{(x, y) \in \Delta : y = 0\}$.
- **Note**: The equations $x = 0$ and $y = 0$ in lines 190–191 are transposed relative to every other occurrence in the paper:
  1. Fig. 1 (lines 180–183) places $\Gamma_1$ below the horizontal axis $y = 0$ and $\Gamma_2$ to the left of the vertical axis $x = 0$;
  2. Line 193 states that $A_y = (0, y)$ lies on $\Gamma_2$ and $C_x = (x, 0)$ lies on $\Gamma_1$;
  3. Theorem 1 (lines 236, 240–241) states $\mathcal{S}_{n_1, \xi}^x F = F$ on $\Gamma_2 \cup \Gamma_3$ and begins its proof with *"Let $(\tilde{x}, \tilde{y}) \in \Gamma_2$ be arbitrary, we have $\tilde{x} = 0$"*;
  4. Theorem 5(ii)–(iii) (lines 316, 319) identifies $(x, 0)$ with $\Gamma_1$ and $(0, y)$ with $\Gamma_2$, and Theorem 7 (lines 416–417) writes *"Let $(x, y) \in \Gamma_1$ be arbitrary, we have $y = 0$"*.
  Under the literal display $\Gamma_2 = \{y = 0\}$, $\mathcal{S}_{n_1, \xi}^x F$ does not interpolate $F$ on $\Gamma_2$: for $a > 0$, $n_1 = 1$, and smooth $F(x, y) = x(a - x)$, $(\mathcal{S}_{1, \xi}^x F)(a/2, 0) = 0 \neq a^2/4 = F(a/2, 0)$.
- **Counterexample witness**: `Papers.arxiv_2410_02793.exists_mem_gamma1_paramOpX_ne` (`Papers/arxiv_2410_02793/ParametricOperators.lean`).
- **Amended convention**: Following Fig. 1, line 193, and all proofs in Sections 3–5, `gamma1 a` is defined as `{p ∈ triangle a | p.2 = 0}` and `gamma2 a` as `{p ∈ triangle a | p.1 = 0}`, with `frontier_triangle` proving `frontier (triangle a) = gamma1 a ∪ gamma2 a ∪ gamma3 a`.

---

### 3. Section 3, Slice Uniform Norm and Subscript in Theorems 3 and 4 (Eqs. (3.7) and (3.9), `Triangle_arXiv_1.tex`, lines 275–300)

- **Compiled statement**: Theorem 3 (Eq. (3.7), lines 275–279) states *"If $F(\cdot, y) \in C[0, a - y]$, then $\|(\mathcal{S}_{n_1, \xi}^x F) - F\| \le \omega(F(\cdot, y), h_1)$, where $h_1 = \frac{a - y}{n_1}$"*, and Theorem 4 (Eq. (3.9), lines 295–299) states *"If $F(\cdot, y) \in C[0, a - x]$, then $\|(\mathcal{S}_{n_1, \xi}^y F) - F\| \le \omega(F(x, \cdot), h_2)$, where $h_2 = \frac{a - x}{n_2}$"*.
- **Note**:
  1. In Theorem 3 (Eq. (3.7)), only slice continuity $F(\cdot, y) \in C[0, a - y]$ at a fixed $y \in [0, a]$ is assumed, and $y$ remains free on the right-hand side. If $\|\cdot\|$ on the left-hand side is read as the global supremum norm over $\Delta$ rather than the slice supremum norm over $x \in [0, a - y]$, specializing $y = a$ makes the right-hand side $\omega_{[0, 0]}(F(\cdot, a), 0) = 0$ while $\sup_{(x', y') \in \Delta} |(\mathcal{S}_{1, \xi}^x F)(x', y') - F(x', y')| \ge a^2/4 > 0$ for $F(x', y') = x'(a - x')$.
  2. In Theorem 4 (Eq. (3.9)), $F(\cdot, y) \in C[0, a - x]$ (cf. line 294, which writes $F(x, \cdot) \in C[0, a - x]$) and the subscript $n_1$ in $\mathcal{S}_{n_1, \xi}^y F$ are typographical slips for $F(x, \cdot) \in C[0, a - x]$ and $\mathcal{S}_{n_2, \xi}^y F$: for $n_1 = 1$, $n_2 = 5$, and $F(x, y) = y(a - y)$ along $x = 0$, $\omega_{[0, a]}(F(0, \cdot), a/5) \le a^2/5 < a^2/4 \le \sup_{y \in [0, a]} |(\mathcal{S}_{1, \xi}^y F)(0, y) - F(0, y)|$.
- **Counterexample witnesses**: `Papers.arxiv_2410_02793.exists_supNormOn_triangle_paramOpX_gt_rhs_at_top` and `Papers.arxiv_2410_02793.exists_paramOpY_n1_gt_modulus_n2` (`Papers/arxiv_2410_02793/ParametricOperators.lean`).
- **Amended statements**: Pointwise and slice-uniform bounds `Papers.arxiv_2410_02793.abs_paramOpX_sub_le`, `Papers.arxiv_2410_02793.supNormOn_slice_paramOpX_sub_le`, `Papers.arxiv_2410_02793.abs_paramOpY_sub_le`, and `Papers.arxiv_2410_02793.supNormOn_slice_paramOpY_sub_le`.

---

### 4. Sections 4 and 5, Domain of $F$ and Moduli in Theorems 6 and 8 (Eqs. (4.1), (4.4), and Theorem 8, `Triangle_arXiv_1.tex`, lines 307, 363–369, and 437–442)

- **Compiled statement**: Theorem 6 (Eq. (4.4), lines 363–369) states $\|F - (\mathcal{P}_{n_1, n_2, \xi} F)\| \le \omega(F, h_1, h_2)$ ($h_1 = a/n_1, h_2 = a/n_2$) for $F \in C(\Delta)$, and Theorem 8 (lines 437–442) states $\|\mathcal{B}_{n_1, n_2, \xi} F - F\| \le \omega_{\mathrm{mixed}}(F, h_1, h_2)$ for $F \in C_B(\Delta)$ (writing `\|\mathcal{B}_{n_1, n_2, \xi} - F\| \le \omega_{mixed}(f, h_1, h_2)` on line 440).
- **Note**: Unlike composed blending operators $(\mathcal{S}^x \circ \mathcal{S}^y) F$, Eq. (4.1) (line 307) defines $\mathcal{P}_{n_1, n_2, \xi} F$ at $(x, y) \in \Delta$ using independent chord nodes $x_k = \frac{k}{n_1}(a - y)$ and $y_l = \frac{l}{n_2}(a - x)$. These sample pairs $(x_k, y_l)$ range over the enclosing square $[0, a] \times [0, a]$ rather than remaining inside $\Delta$; for instance, at $(0, 0) \in \Delta$, $(x_{n_1}, y_{n_2}) = (a, a) \notin \Delta$ (`top_right_node_not_mem_triangle`). Consequently, for $a = 1$, $\xi = \sigma_R \in \mathcal{A}(1/2)$, $n_1 = n_2 = 1$, and the globally continuous function $F(x, y) = \max(0, x + y - 1)$, $F$ vanishes identically on $\Delta$ so both $\omega_\Delta(F, 1, 1) = 0$ and $\omega_{\mathrm{mixed}, \Delta}(F, 1, 1) = 0$, yet at $(2/5, 2/5) \in \Delta$ the off-triangle node $(x_1, y_1) = (3/5, 3/5)$ enters with weight $\Psi_R(-1/3)^2 = 4/9$, yielding $|F(2/5, 2/5) - (\mathcal{P}_{1, 1, \sigma_R} F)(2/5, 2/5)| = 4/45 > 0$ and $|(\mathcal{B}_{1, 1, \sigma_R} F)(2/5, 2/5) - F(2/5, 2/5)| = 4/45 > 0$.
- **Counterexample witnesses**: `Papers.arxiv_2410_02793.top_right_node_not_mem_triangle`, `Papers.arxiv_2410_02793.exists_continuousOn_triangle_bivariateOp_gt_modulus`, and `Papers.arxiv_2410_02793.exists_bogelContinuousOn_triangle_gbsOp_gt_mixedModulus` (`Papers/arxiv_2410_02793/BooleanSum.lean`).
- **Amended statements**: Because $(x_k, y_l) \in [0, a] \times [0, a]$ for all $(x, y) \in \Delta$ and $0 \le k \le n_1$, $0 \le l \le n_2$, assuming continuity (respectively Bögel continuity) and evaluating $\omega$ (respectively $\omega_{\mathrm{mixed}}$) on `boundingSquare a = [0, a] × [0, a]` yields the sharp bounds `Papers.arxiv_2410_02793.supNormOn_sub_bivariateOp_le` and `Papers.arxiv_2410_02793.supNormOn_gbsOp_sub_le` (consistent with both target functions studied in Sections 6–7, which are smooth on $\mathbb{R}^2$).

---

### 5. Section 6, Example 3, Piecewise Formula in Eq. (6.6) (`Triangle_arXiv_1.tex`, lines 516–526)

- **Compiled statement**: For $\sigma \in \mathcal{A}(1)$ in Eq. (6.5) and $\varphi(\varkappa) = \sigma(\varkappa + 1) - \sigma(\varkappa - 1)$, Eq. (6.6) writes $\varphi(\varkappa) = -\frac{1}{2}\varkappa + 1$ for $-2 \le \varkappa \le 0$ and $\varphi(\varkappa) = \frac{1}{2}\varkappa + 1$ for $0 \le \varkappa \le 2$.
- **Note**: Direct evaluation gives $\varphi(-1) = \sigma(0) - \sigma(-2) = \frac{1}{2} - 0 = \frac{1}{2}$ (whereas $-\frac{1}{2}(-1) + 1 = \frac{3}{2}$) and $\varphi(1) = \sigma(2) - \sigma(0) = 1 - \frac{1}{2} = \frac{1}{2}$ (whereas $\frac{1}{2}(1) + 1 = \frac{3}{2}$); the signs of $\frac{1}{2}\varkappa$ on $[-2, 0]$ and $[0, 2]$ are transposed.
- **Counterexample witness**: `Papers.arxiv_2410_02793.phiUnit_ne_swapped_formula` (`Papers/arxiv_2410_02793/Activation.lean`).
- **Formalized statement**: `Papers.arxiv_2410_02793.phiUnit_eq_piecewise` ($\varphi(\varkappa) = \frac{1}{2}\varkappa + 1$ on $[-2, 0]$ and $\varphi(\varkappa) = -\frac{1}{2}\varkappa + 1$ on $[0, 2]$).

## Source & Attribution

- **Title**: *Boundary Interpolation on Triangles via Neural Network Operators*
- **Author(s)**: Aaqib Ayoub Bhat, Asif Khan
- **Copyright**: Copyright © 2024 Aaqib Ayoub Bhat, Asif Khan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02793 (`arXiv:2410.02793v1` / `arXiv:2410.02793`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2410_02793` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external theorem assumptions.

- **Analytical theory (Sections 1–5)**: Every definition, lemma, and theorem in Sections 1–5 of `arXiv:2410.02793v1` is formalized on standard real and Euclidean spaces (`ℝ`, `ℝ × ℝ`, `EuclideanSpace ℝ (Fin d)`), including the topological interior and boundary (`frontier (triangle a)`) of the right triangular domain $\Delta$.
- **Concrete activations and target functions (Sections 6–7)**: All three concrete ramp activation functions ($\rho_R, \sigma_R \in \mathcal{A}(1/2)$ and $\sigma \in \mathcal{A}(1)$), their associated difference kernels ($\varphi_R, \Psi_R, \varphi$), exact reproduction of the Section 6 trigonometric target $F(x, y) = \sin(10x) + \cos(5y)$ by the Generalized Boolean Sum (GBS) operator (explaining the $\approx 1.5 \times 10^{-15}$ IEEE-754 floating-point residuals in Tables 1–2), and the boundary-interpolation, modulus-of-continuity, and uniform-convergence properties for the Section 7 Gaussian target $F(x, y) = -\frac{1}{7}\exp(-\frac{81}{16}((x - 0.2)^2 + (y - 0.3)^2))$ are proved analytically. Floating-point MATLAB error tables and plotted surfaces in Sections 6–7 are empirical illustrations and are not separately recomputed as numerical tables.
- **Statement discrepancies**: Five typographical and domain-specification items in `arXiv:2410.02793v1` are documented in `## Formalization Notes`, each accompanied by a Lean counterexample satisfying the standing assumptions of the paper and the corresponding amended theorem.

## Module Overview

| Module | Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_02793/Activation.lean` | Sections 1, 2, 3 (1D), 6 | `feedForwardNN`, `IsSigmoidal` (Def. 1), `InActivationClass` / `activationClass` (Def. 2), `psiKernel` and Lemma 1 (`psiKernel_nonneg`, `psiKernel_monoOn_Iic`, `psiKernel_antiOn_Ici`, `support_psiKernel_subset`, `tsupport_psiKernel_subset`, `psiKernel_add_sub_two_mul`, `sum_psiKernel_sub_natCast`), `univariateOp` and `modulusOfContinuity` (Def. 3), and concrete ramp activations `rhoR`, `phiR`, `sigmaR`, `psiR`, `sigmaUnit`, `phiUnit` (Section 6, Examples 1–3). |
| `Papers/arxiv_2410_02793/BogelContinuity.lean` | Sections 4, 5 | `bivariateModulus` (Def. 4), Bögel mixed difference `mixedDiff` and `IsBogelContinuousOn` (Def. 5), Bögel's uniform B-continuity and mixed-difference boundedness theorems on compact rectangles (`uniform_mixedDiff_of_isBogelContinuousOn_rect`, `bddAbove_mixedDiff_of_isBogelContinuousOn_rect`), and `mixedModulus` / `mixedModulusDiag` (Def. 6). |
| `Papers/arxiv_2410_02793/ParametricOperators.lean` | Section 3 | Standard triangle `triangle`, enclosing square `boundingSquare`, edges `gamma1`, `gamma2`, `gamma3`, chord endpoints `ptAy`, `ptBy`, `ptCx`, `ptDx` (Fig. 1), topological characterizations `interior_triangle` and `frontier_triangle`, parametric operators `paramOpX` and `paramOpY`, Lemma 2 (`paramOpX_const_one`, `paramOpY_const_one`), Theorems 1–2 (`paramOpX_eq_on_gamma2_union_gamma3`, `paramOpY_eq_on_gamma1_union_gamma3`), and Theorems 3–4 (`supNormOn_slice_paramOpX_sub_le`, `supNormOn_slice_paramOpY_sub_le`). |
| `Papers/arxiv_2410_02793/BooleanSum.lean` | Sections 4, 5, 6, 7 | Product operator `bivariateOp`, Theorem 5 (`bivariateOp_eq_on_gamma3`, `bivariateOp_eq_paramOpX_on_gamma1`, `bivariateOp_eq_paramOpY_on_gamma2`), Lemma 3 (`sum_mul_psiKernel_eq_one`, `bivariateOp_const_one`), Theorem 6 (`supNormOn_sub_bivariateOp_le`), GBS operator `gbsOp`, Theorem 7 (`gbsOp_eq_on_frontier`), Theorem 8 (`supNormOn_gbsOp_sub_le`), uniform convergence (`tendsto_supNormOn_gbsOp_sub_zero`), and Section 6–7 targets `targetTrig` and `targetGauss` (`targetGauss_rhoR_summary`). |
| `Papers/arxiv_2410_02793.lean` | Umbrella | Public re-export of all modules for `arXiv:2410.02793v1`. |
