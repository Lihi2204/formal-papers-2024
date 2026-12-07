# Minimum Nonlinearity for Pattern-Forming Turing Instability (`arXiv:2412.13783v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Javier López-Pedrares, Marcos Suárez-Vázquez, Juan Pérez-Mercader, and Alberto P. Muñuzuri, *"Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic model"* (`arXiv:2412.13783v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes on formula and sign discrepancies in `main.tex` (`arXiv:2412.13783v2`, Javier López-Pedrares, Marcos Suárez-Vázquez, Juan Pérez-Mercader, and Alberto P. Muñuzuri, *Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic model*). None of these affect the validity of the paper's main analytical conclusions, which are proved in full.

1. **Off-diagonal term omitted in Condition 3 (`main.tex:113`, Section 2.1)**
   - **Source statement**: Condition 3 is written as $\Delta(m^2) = (f_u(u_0, v_0) - m^2 D_u)(g_v(u_0, v_0) - m^2 D_v) < 0$, omitting the off-diagonal Jacobian term $-f_v(u_0, v_0) g_u(u_0, v_0)$ from $\det(A - m^2\,\mathrm{diag}(D_u, D_v))$.
   - **Clarification & repair**: The full dispersion determinant is $\det(A - m^2\,\mathrm{diag}(D_u, D_v)) = (f_u - m^2 D_u)(g_v - m^2 D_v) - f_v g_u$ (`dispersionDetFull` in `Defs.lean`). The two expressions coincide whenever $f_v g_u = 0$ (which holds in Section 3.1, in Section 3.2(i) at $(1, 0)$, and in Section 3.3 at $(1, 0)$), and the authors themselves restore $-f_v g_u$ in Section 3.2(ii) (`main.tex:404`). For a general $2 \times 2$ Jacobian with $f_v g_u \neq 0$, `erratum_cond3_offdiag_counterexample` (`ErrataCounterexamples.lean`) exhibits $A = \begin{pmatrix} 1 & 1 \\ -4 & -2 \end{pmatrix}$ ($\mathrm{tr}(A) = -1 < 0$, $\det(A) = 2 > 0$), $D_u = 1$, $D_v = 10$, and $m = 1/2$, where $(f_u - m^2 D_u)(g_v - m^2 D_v) = -27/8 < 0$ while $\det(A - m^2\,\mathrm{diag}(D_u, D_v)) = 5/8 > 0$.

2. **Factor-of-$2$ and copy-paste Jacobian typos in Eqs. `(8)` and `(11)` (`main.tex:283`, `main.tex:387`)**
   - **Source statement**: In Section 3.1 Eq. `(8)` (`main.tex:283`), the partial derivatives $\partial_u(-\lambda u^\alpha)$ and $\partial_u(\lambda u^\alpha)$ are printed as $-2\lambda \alpha u_0^{\alpha - 1}$ and $2\lambda \alpha u_0^{\alpha - 1}$ instead of $-\lambda \alpha u_0^{\alpha - 1}$ and $\lambda \alpha u_0^{\alpha - 1}$. In Section 3.2 Eq. `(11)` (`main.tex:387`), the Jacobian matrix for $\beta = 1$ repeats the $\beta = 0$ matrix from Eq. `(8)` rather than $\begin{pmatrix} -\lambda v_0 - F & -\lambda u_0 \\ \lambda v_0 & \lambda u_0 - (F + k) \end{pmatrix}$.
   - **Clarification & repair**: Both are typographical slips; the subsequent derivations in `main.tex:288–311` (for $\beta = 0$, where positivity of $\lambda \alpha u_0^{\alpha - 1}$ gives the exact same sign bounds) and `main.tex:395–405` (for $\beta = 1$, where the true $\beta = 1$ Jacobian entries are used explicitly) use the true derivatives. Verified in `erratum_eq5_eq8_jacobian_counterexample` (`ErrataCounterexamples.lean`).

3. **Strict inequality $V_y > 0$ at the parabola vertex in Eq. `(9)` (`main.tex:306`, Section 3.1)**
   - **Source statement**: For $\beta = 0$, Eq. `(9)` writes $V_y = \Delta(V_x) > 0$ at the vertex $V_x = \frac{D_v f_u + D_u g_v}{2 D_u D_v} < 0$.
   - **Clarification & repair**: Evaluating the quadratic at its global minimum $V_x$ gives $V_y = f_u g_v - \frac{(D_v f_u + D_u g_v)^2}{4 D_u D_v} = -\frac{(D_v f_u - D_u g_v)^2}{4 D_u D_v} \le 0$ (`betaZeroVertexY_eq` in `SubcubicImpossibility.lean`), which vanishes when $D_v f_u = D_u g_v$ (`erratum_eq6_vertexY_counterexample` in `ErrataCounterexamples.lean`). For all physical wavenumbers $m \in \mathbb{R}$ ($m^2 \ge 0$), however, $\Delta(m^2) \ge \Delta(0) = f_u g_v > 0$ holds strictly (`dispersionDetFull_betaZero_pos`), so Condition 3 still never holds.

4. **Sign of $\det(A)$ in the Condition 3 vertex expression in Section 3.2(ii) (`main.tex:404`)**
   - **Source statement**: At the nontrivial steady state $(u_0, v_0) = \left(\frac{F + k}{\lambda}, \frac{F}{\lambda}\frac{\lambda - F - k}{F + k}\right)$ for $\beta = 1$ with $\lambda > F + k > 0$, `main.tex:404` writes $-\frac{(-D_v \frac{F\lambda}{F+k})^2}{4 D_u D_v} - F(\lambda - F - k) < 0 \Rightarrow \lambda < F + k$.
   - **Clarification & repair**: Because $\det(A) = +F(\lambda - F - k) > 0$, the vertex ordinate of $\det(A - m^2\,\mathrm{diag}(D_u, D_v))$ is $V_y = -\frac{(D_v F \lambda / (F + k))^2}{4 D_u D_v} + F(\lambda - F - k)$, which can be either positive or negative when $\lambda > F + k$ depending on the ratio $D_u / D_v$ (`erratum_betaOne_nontrivial_vertexY_counterexample` in `ErrataCounterexamples.lean`). What rules out Condition 3 for all real wavenumbers $m \in \mathbb{R}$ ($m^2 \ge 0$) is that the parabola's vertex abscissa is strictly negative, $V_x = -\frac{F\lambda}{2 D_u (F + k)} < 0$ (`betaOne_nontrivial_vertexX_neg`), so $\det(A - m^2\,\mathrm{diag}(D_u, D_v)) \ge \det(A) = F(\lambda - F - k) > 0$ for every $m \in \mathbb{R}$ (`not_turingCond3_betaOne_nontrivial_of_cond2`).

## Source & Attribution

- **Title**: *Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic model*
- **Author(s)**: Javier López-Pedrares, Marcos Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri
- **Copyright**: Copyright © 2024 Javier López-Pedrares, Marcos Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.13783 (`arXiv:2412.13783v2`); arXiv nlin.PS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes the analytical results of `arXiv:2412.13783v2` under standard Lean axioms, building on `PaperLib.Analysis.PDE.TuringInstability` (`TauCeti.PDE`) and Mathlib calculus, matrix, and multivariate polynomial libraries:

1. **General Turing instability and autocatalytic kinetics (`Defs.lean`)**: Formalizes the two-species reaction-diffusion Jacobian, Turing stability and diffusion-driven instability criteria (Conditions 1–3), equivalence with `TauCeti.PDE.IsTuringUnstable` under diffusion ratio `d = D_v / D_u`, mass-action autocatalytic reaction rates, Fréchet differentiability (`hasFDerivAt_autocatalytic`), and homogeneous steady-state equivalence with constant reaction-diffusion PDE solutions (`TauCeti.PDE.IsTwoSpeciesRDSol`).
2. **Impossibility of Turing instability for sub-cubic nonlinearities (`SubcubicImpossibility.lean`)**:
   - **Case $\beta = 0$ ($u^\alpha$)**: Proves homogeneous linear stability (Conditions 1 and 2), parabola vertex abscissa $V_x < 0$, strict positivity of the dispersion determinant for all real wavenumbers $m \in \mathbb{R}$, and impossibility of Turing instability (`not_hasTuringInstability_betaZero`, `not_hasTuringInstability_autocatalytic_zero`).
   - **Case $\beta = 1$ ($u v$)**: Exhaustively classifies all steady states into $(1, 0)$ and $\left(\frac{F+k}{\lambda}, \frac{F}{\lambda}\frac{\lambda - F - k}{F+k}\right)$, establishes the transcritical bifurcation at $\lambda = F + k$, proves that Conditions 2 and 3 cannot simultaneously hold at either fixed point (`not_hasTuringInstability_betaOne`, `not_isTuringUnstable_tauCeti_betaOne`), and rules out Turing instability for all $\lambda, F, k, D_u, D_v > 0$.
3. **Cubic and higher nonlinearity threshold $\beta \ge 2$ (`CubicAndHigherThreshold.lean`)**:
   - Proves that the trivial steady state $(1, 0)$ never satisfies Condition 3 for any $\beta \ge 2$ (`not_hasTuringInstability_betaGeTwo_trivial`).
   - Characterizes nontrivial steady states ($v_0 \neq 0$) and Conditions 1–3 in terms of $X = \lambda v_0^\beta$, and proves constructively that for **every** integer $\beta \ge 2$ there exist positive parameters $(\lambda, F, k, D_u, D_v)$ and a positive homogeneous steady state $(u_0, v_0)$ exhibiting Turing instability (`exists_turingInstability_of_two_le_beta`), yielding the sharp threshold equivalence `minimum_nonlinearity_threshold_iff` ($\beta \ge 2$, i.e., cubic or higher total reaction order $1 + \beta \ge 3$).
4. **Cross-diffusion degree elevation and $\beta = 1$ instability (`CrossDiffusion.lean`)**:
   - Formalizes state-dependent diffusion coefficients $D_i(u, v) = D_i^0 + D_{iu}^0 u + D_{iv}^0 v$, the Fréchet derivative and spatial Laplacian expansion $\Delta(D_u(u, v) u)$ on `EuclideanSpace ℝ (Fin N)`, the multivariate polynomial degree increase from $2$ to $3$ under the explicit Euler cross-diffusion coupling (`totalDegree_crossDiffCouplingPolyU_eq_three`), and an explicit example showing that cross-diffusion induces Turing instability in the quadratic $\beta = 1$ autocatalytic system (`exists_crossDiff_turingInstability_betaOne`).
5. **Source discrepancy counterexamples (`ErrataCounterexamples.lean`)**: Mechanically verified counterexamples on genuine carriers for the four formula and sign discrepancies noted in `## Formalization Notes`.

*(Note: Direct finite-difference PDE lattice plots in Figures 2 and 3 of `arXiv:2412.13783v2` are numerical visualizations supporting the analytical results formalized above.)*

## Module Map

- `Papers/arxiv-2412.13783.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv-2412.13783/Defs.lean` — Section 2 (`sec:turing_formulation`): Jacobian matrix, Turing Conditions 1–3, `TauCeti.PDE` bridges, and autocatalytic reaction definitions.
- `Papers/arxiv-2412.13783/SubcubicImpossibility.lean` — Sections 3.1 ($\beta = 0$) and 3.2 ($\beta = 1$): fixed-point classification and Turing instability impossibility proofs.
- `Papers/arxiv-2412.13783/CubicAndHigherThreshold.lean` — Sections 3.3 ($\beta \ge 2$) and 4 (`sec:conclusions`): trivial-state impossibility, constructive existence for every $\beta \ge 2$, and sharp threshold theorem.
- `Papers/arxiv-2412.13783/CrossDiffusion.lean` — Section 3.4: state-dependent cross-diffusion Laplacian expansion, polynomial degree elevation, and cross-diffusion Turing instability at $\beta = 1$.
- `Papers/arxiv-2412.13783/ErrataCounterexamples.lean` — Compiling counterexamples for the compiled-source discrepancies recorded in `## Formalization Notes`.
