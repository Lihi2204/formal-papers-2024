# Formalization of *A Liouville type theorem for ancient Lagrangian Mean Curvature flows* (`arXiv:2407.12733`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All compiled mathematical statements in `arXiv:2407.12733` (Section 2 Eq. (2.1) $L u_k = 0$ and Lemma 2.1 / Eq. (2.2), Section 3 Proposition 3.1 / Eq. (3.1) and Corollary 3.1, Section 4 Propositions 4.1–4.2, and Section 1/5 Theorem 1.1) hold as formalized under standard standing assumptions: classical smoothness ($C^\infty$), positive dimension $n \ge 1$ on forward parabolic cylinders of duration $\frac{1}{n}$ (with Theorem 1.1 formalized for all dimensions $n \ge 0$), and $R_0 > 0$ in the antiquity growth denominator $\lVert x \rVert^2 + R_0$.

A few minor typographical slips appear in intermediate proof displays of `arxiv.tex`; none of these affect any theorem, lemma, proposition, or corollary statement, and the Lean proofs use the corrected expressions directly:

- **Section 2, proof of Lemma 2.1 (Eq. (2.2))**: In the intermediate display for $L g_{kl}$, the last term is printed as $+ 2 g^{ii} Du_{ik} \cdot Du_{il}$ rather than $- 2 g^{ii} Du_{ik} \cdot Du_{il}$ (the correct minus sign is restored in the immediately following display for $\mathrm{tr}(g^{-1} L g)$), and the subsequent display for $\mathrm{tr}(g^{-1} L g)$ includes a stray $L$ in $-2 g^{ii} g^{jj} g^{kk} (\lambda_i + \lambda_j) \lambda_k L u_{ijk}^2$ (dropped when substituted into $L b$).
- **Section 4, proofs of Propositions 4.1 and 4.2**: In the proof of Proposition 4.1, the cutoff is written $f = e^{K\phi} - 1$ and $\eta = f \circ \phi$, where $f(s) = e^{Ks} - 1$ (so $\eta = e^{K\phi} - 1$) is intended. In the proof of Proposition 4.2, substituting $K = 1$ and $\alpha = 1.6n$ into Proposition 4.1 yields $e^{2n} 16^n$ in the numerator rather than $e(16)^n$; the dimensional constant $C(n)$ in the proposition statement is unaffected.
- **Section 5, proof of Theorem 1.1**: The rescaled blowdown potential is written $\tilde{u}_\lambda(x, t) = \lambda^{-2} u(\lambda(x - x_0), \lambda^2 t)$ and described as solving Eq. (1.1), whereas centering at $x_0 + \lambda x$ (and $t_0 + \lambda^2 t$) solves Eq. (1.2) and gives $D^2 \tilde{u}_\lambda(0, 0) = D^2 u(x_0, 0)$. In the ensuing antiquity estimate, $\lvert (6\sqrt{n} + 1)^2 (\lambda + \lvert x_0 \rvert) \rvert^2$ is written where $(6\sqrt{n} + 1)^2 (\lambda + \lvert x_0 \rvert)^2$ is intended.

## Source & Attribution

- **Title**: *A Liouville type theorem for ancient Lagrangian mean curvature flows*
- **Author(s)**: Arunima Bhattacharya, Micah Warren, Daniel Weser
- **Copyright**: Copyright © 2024 Arunima Bhattacharya, Micah Warren, Daniel Weser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12733 (`arXiv:2407.12733v1`); DOI: https://doi.org/10.1080/03605302.2024.2439351; *Communications in Partial Differential Equations*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2407_12733` and its supporting `CurvatureFlow` modules are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms. In particular, the Nguyen–Yuan ancient Liouville rigidity theorem for bounded convex potentials (`CurvatureFlow.nguyen_yuan_ancient_lagrangian_liouville`) is proved from an explicit scale-invariant Evans–Krylov oscillation contraction (`CurvatureFlow.exists_homogeneous_lagrangian_osc_contraction`).

All compiled claims in `arxiv.tex` (Section 2 Eq. (2.1) and Lemma 2.1 / Eq. (2.2), Section 3 Proposition 3.1 / Eq. (3.1) and Corollary 3.1, Section 4 Propositions 4.1–4.2, and Section 1/5 Theorem 1.1) are formalized faithfully on canonical `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ` carriers, including all dimensions $n \ge 0$ for the main Liouville theorem (and $n \ge 1$ for forward-in-time estimates on cylinders $\overline{B}_R(0) \times [0, \frac{1}{n}]$) and explicit $R_0 > 0$ in the antiquity growth denominator $\lVert x \rVert^2 + R_0$.

## Module Map

| Module | Contents | Source location (`arxiv.tex`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2407_12733.LinearizedOperator` | Graphical volume element $V, b$, linearized operator $L_u$, and $L_u u_k = 0$ | Section 2, Eq. (2.1) (`lines 213–231`) |
| `Papers.arxiv_2407_12733.JacobiInequality` | Algebraic spectral inequality and parabolic Jacobi inequality $L_u b + 2\lvert\nabla_g b\rvert^2 / b \le 0$ | Section 2, Lemma 2.1, Eq. (2.2) (`lines 232–328`) |
| `Papers.arxiv_2407_12733.HeightBound` | Quadratic-arctangent supersolution barrier and interior height bound | Section 3, Proposition 3.1, Eq. (3.1) (`lines 333–374`) |
| `Papers.arxiv_2407_12733.GradientBound` | Convexity–Hessian equivalence and oscillation-to-gradient bound | Section 3, Corollary 3.1 (`lines 376–400`) |
| `Papers.arxiv_2407_12733.HessianBound` | Korevaar–Evans–Spruck interior Hessian bounds from small gradient and initial oscillation | Section 4, Propositions 4.1–4.2 (`lines 402–596`) |
| `Papers.arxiv_2407_12733.ParabolicBlowdown` | Parabolic blowdown scaling, `EReal` `limsup` antiquity extraction, stationary rigidity | Section 5 (`lines 599–640`) |
| `Papers.arxiv_2407_12733.LiouvilleTheorem` | Global uniform Hessian bound, Theorem 1.1 (`ancient_lagrangian_mcf_liouville`), unique/eternal/real-sup variants, `Fin 2` witnesses | Section 1, Theorem 1.1 & Section 5 (`lines 174–182, 599–640`) |

Supporting paper-independent curvature flow foundations reside in `PaperLib/Geometry/CurvatureFlow/` (`LagrangianMetric`, `LagrangianPotential`, `LagrangianConcavity`, `LagrangianQuadraticPotential`, `LagrangianOscillation`, `LagrangianPotentialRigidity`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_12733
lake exe axioms --module Papers.arxiv_2407_12733
```
