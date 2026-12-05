# Orthogonal Polynomials on Bubble-Diamond Fractals (`arXiv:2411.16881v1`)

## Formalization Notes

The following mathematical discrepancies between the compiled text of `arXiv:2411.16881v1`
(`ops-bubble-d-submission.tex`) and the definitions on $K_b$ were
identified during formalization. Each item includes a compiling Lean counterexample in
[`NonvacuityErrata.lean`](Papers/arxiv_2411_16881/NonvacuityErrata.lean) and the sharp amended statement proved
in the corresponding module.

### 1. Pointwise Laplacian Prefactor (Section 2.2, Proposition 2.7, Equation (2.13))

- **Source statement**: For $p \in V_m \setminus V_0$,
  $\Delta u(p) = \frac{2}{b+1} \lim_{m \to \infty} \left(\frac{r}{b+2}\right)^{-m} \Delta_m u(p)$.
- **Note**: At an interior vertex $p \in V_m \setminus V_0$, the graph degree is
  $\deg_{\Gamma_m}(p) = b + 1$ and the $L^2(\mu)$-mass of the tent function $\psi_p^{(m)}$ is
  $\int_{K_b} \psi_p^{(m)}\,d\mu = \frac{b+1}{2(b+2)^m}$. In the weak Laplacian pairing
  $-\int_{K_b} (\Delta u)\psi_p^{(m)}\,d\mu = \mathcal{E}(u, \psi_p^{(m)}) =
  -r^{-m}(b+1)\Delta_m u(p)$, the degree factor $b+1$ cancels completely, leaving prefactor $2$
  rather than $\frac{2}{b+1}$.
- **Counterexample**: [`erratum_prop2_7_prefactor`](Papers/arxiv_2411_16881/NonvacuityErrata.lean) evaluates $u = P_{11}$
  (`monomialPoly 2 1 0`, with $\Delta u = P_{01} \equiv 1$) at the interior junction vertex
  $p_1 = F_3(q_2) \in V_1 \setminus V_0$ (`innerLeftVertex 2 0`) on $K_2$ ($b = 2$) and refutes the
  printed pointwise limit ($\frac{2}{2+1}\lim_{m\to\infty}(r/(b+2))^{-m}\Delta_m u(p_1) =
  \frac{1}{3} \ne 1 = \Delta u(p_1)$).
- **Formalized statement**: [`weakLaplacian_pointwise`](Papers/arxiv_2411_16881/LaplacianGreen.lean) proves
  $f(p) = 2 \lim_{k \to \infty} \left(\frac{r}{b+2}\right)^{-(m_0 + k)} \Delta_{m_0 + k} u(p)$.

### 2. Scaling Factor and Summation Index in the Inner-Product Recurrence (Section 3.2, Theorem 3.3, Equation (3.9))

- **Source statement**: In Theorem 3.3 (Equation (3.9)), the source omits the
  scaling factor $\left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}$ inside the sum over
  $\ell = 0, \dots, j-1$, and in the second equation writes $(a_j + b_j)$ inside the $\ell$-sum
  instead of $(a_\ell + b_\ell)$.
- **Note**: Expanding $f_{j1} \circ F_i$ via Proposition 3.2(b) introduces
  $\lambda_L^{j-\ell}$ from the $(j-\ell)$-th basis term in $f_{j1} \circ F_i$ and $\lambda_L^{\ell}$
  from the $\ell$-th inner product $a_\ell, b_\ell$, where $\lambda_L = \frac{r}{b+2} =
  \frac{b}{(b+2)(2b+1)}$. Dividing both sides by $\lambda_L^j$ produces
  $\lambda_L^{-2(j-\ell)} = \left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}$ on each $\ell$-summand
  (for $\ell = 0$ this is $\lambda_L^{-2j}$, not $1$), and the summand depends on $(a_\ell + b_\ell)$.
- **Counterexample**: [`erratum_thm3_3_scaling_factor`](Papers/arxiv_2411_16881/NonvacuityErrata.lean) refutes both
  printed equations of Equation (3.9) on $K_1$ ($b = 1$) at $j = 1$ using `polyInnerA 1 1 =
  -1/45` and `polyInnerB 1 1 = -7/360`.
- **Formalized statement**: [`polyInnerAB_recurrence`](Papers/arxiv_2411_16881/MultiharmonicRecurrences.lean) proves the exact
  recurrence with $\left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}$ and $(a_\ell + b_\ell)$.

### 3. Cell Evaluation Points and Scaling Powers in the Junction Recurrence (Section 3.2, Equation (3.5) and Theorem 3.4, Equation (3.10))

- **Source statement**: Equation (3.5) writes $p_\ell = \lambda_L^\ell f_{\ell 1}(F_k q_1)$
  and $q_\ell = \lambda_L^\ell f_{\ell 1}(F_k q_2)$ for $k \in \{1, \dots, b\}$, and Theorem
  3.4 (Equation (3.10)) omits the powers of $\lambda_L = \frac{r}{b+2}$ on the
  right-hand side.
- **Note**: In the cell graph $\Gamma_1$, the interior junction vertices are
  $p_1 = F_k(q_1)$ and $p_2 = F_k(q_2)$ for the $b$ middle diamond cells ($k \in \{1, \dots, b\}$),
  so $q_\ell$ evaluates $f_{\ell 1}$ at $F_k(q_2) = p_2$. Furthermore, pairing $f_{(j-1)1}$ with the
  level-$1$ tent functions $\psi_{p_1}^{(1)}, \psi_{p_2}^{(1)}$ yields factors $\lambda_L^{2(\ell+1)}$
  on each $\ell$-summand and $\lambda_L^{2j}$ on the $b_{j-1}$ boundary term.
- **Counterexample**: [`erratum_thm3_4_junction_eval`](Papers/arxiv_2411_16881/NonvacuityErrata.lean) refutes both printed
  equations of Equation (3.10) on $K_1$ ($b = 1$) at $j = 1$ using `polyCellP 1 1 = -5/729` and
  `polyCellQ 1 1 = -4/729`.
- **Formalized statement**: [`polyCellP`](Papers/arxiv_2411_16881/Multiharmonic.lean), [`polyCellQ`](Papers/arxiv_2411_16881/Multiharmonic.lean), and
  [`polyCellPQ_recurrence`](Papers/arxiv_2411_16881/JunctionRecurrences.lean) formalize the exact definitions and recurrence.

### 4. Cell Restriction, Initial Boundary Values, and Boundary Constant Recurrences (Section 4, Proposition 4.2, Equation (4.2), and Theorem 4.3)

- **Source statement**: Proposition 4.2 (Equation (4.1)) states $P_{jk} \circ F_i =
  \lambda_L^j P_{j1}$ (for $k=1$) and $r\lambda_L^j P_{j2}$ (for $k=2$) for all
  $i \in \{1, \dots, b+2\}$; Equation (4.2) states initial values $\alpha_0 = 1,
  \alpha_1 = 1/2, \beta_0 = -1, \eta_0 = -1, \gamma_0 = 1$; and Theorem 4.3 writes quadratic
  convolutions with undefined $\alpha_{-1}$ (such as $\alpha_j = \sum_{r=0}^{j-2} \alpha_r
  \alpha_{j-2-r}$).
- **Note**:
  1. The monomials $P_{jk}$ are defined by Cauchy data at $q_1$, and only the corner contraction
     $F_{b+1}$ (`i = ⟨b, _⟩`) fixes $q_1$. On any other cell $F_i$, $F_i(q_1) \ne q_1$, so for
     $j = 0, k = 2$ (0-based `k = 1`), $P_{02}(F_i(q_1)) = -f_{02}(F_i(q_1)) \ne 0 = r P_{02}(q_1)$.
  2. With $P_{01} = f_{01} + f_{02} \equiv 1$ and $P_{02} = -f_{02}$, the normal derivatives at
     $q_2$ are $\eta_0 = \partial_n P_{01}(q_2) = 0$ and $\gamma_0 = \partial_n P_{02}(q_2) = -1$.
  3. Expanding $P_{j1} = f_{j1} + f_{j2} + \sum_{r=1}^j \alpha_r f_{(j-r)2}$ and
     $P_{j2} = -f_{j2} + \sum_{r=1}^j \beta_r f_{(j-r)2}$ against $f_{01}$ and $f_{02}$ yields
     linear convolutions with the inner products $a_{j-r}, b_{j-r}$:
     $\alpha_{j+1} = a_j + b_j + \sum_{r=1}^j \alpha_r b_{j-r}$,
     $\beta_{j+1} = -b_j + \sum_{r=1}^j \beta_r b_{j-r}$,
     $\eta_{j+1} = 2(a_j + b_j) + \sum_{r=1}^j \alpha_r (a_{j-r} + b_{j-r})$, and
     $\gamma_{j+1} = -(a_j + b_j) + \sum_{r=1}^j \beta_r (a_{j-r} + b_{j-r})$.
     In particular, at $j = 1$, $\alpha_1 = a_0 + b_0 = 1/2$, whereas the source's empty sum
     $\sum_{r=0}^{-1} \alpha_r \alpha_{-1-r}$ evaluates to $0$.
- **Counterexamples**: [`erratum_prop4_2_noncorner_cell`](Papers/arxiv_2411_16881/NonvacuityErrata.lean),
  [`erratum_sec4_initial_consts`](Papers/arxiv_2411_16881/NonvacuityErrata.lean), and
  [`erratum_thm4_3_alpha_recurrence`](Papers/arxiv_2411_16881/NonvacuityErrata.lean).
- **Amended statements**: [`monomialPoly_corner_scaling`](Papers/arxiv_2411_16881/Monomials.lean),
  [`monoConst_zero`](Papers/arxiv_2411_16881/Monomials.lean), and [`monoConst_recurrence`](Papers/arxiv_2411_16881/Monomials.lean).

### 5. Degree Shift of the Laplacian on Linearly Indexed Polynomials (Section 4, Theorem 4.7, Corollary 4.8, Corollary 4.9)

- **Source statement**: Under the reindexing $P_{2j+k} = P_{jk} \in \mathcal{H}_j$, Theorem
  4.7 states that $g_{j+1}(x) = -\int_{K_b} G(x, y) p_j(y)\,d\mu(y)$ lies in
  $\mathcal{H}_{j+1}$ and satisfies a three-term recursion $g_{j+1} = p_{j+1} + s_j p_j + t_j p_{j-1}$
  with $t_j = d_{j-1}^2 d_j^{-2}$, $d_j^{-2} = d_0^{-2} t_1 \cdots t_j$, and
  $\|p_j\|_2 = d_j^{-1} \le d_0^{-1} \|G\|_2^j$ (with corresponding orthonormal recursion in
  Corollary 4.8 and bounds in Corollary 4.9).
- **Note**: Since $\Delta P_{(m+1)k} = P_{mk}$ lowers the pair index $m$ by $1$, on the
  linearly indexed sequence $P_n = P_{\lfloor n/2\rfloor, n \bmod 2}$ we have $\Delta P_{n+2} = P_n$
  (a shift of $2$, not $1$). Consequently, $g_{j+1} = G_{\mathrm{op}}(p_j)$ satisfies
  $\Delta g_{j+1} = p_j$, has leading monomial $+P_{j+2}$ (so $g_{\ell+1}$ is orthogonal to $p_j$
  for $\ell + 2 < j$), and satisfies a five-term recursion
  $g_{j+1} = p_{j+2} + c_{j,j+1} p_{j+1} + c_{j,j} p_j + c_{j,j-1} p_{j-1} + t_j p_{j-2}$ with
  positive bottom coefficient $t_j = d_{j-2}^2 d_j^{-2} \in [0, \|G\|_2^2]$ ($j \ge 2$) and
  diagonal coefficient $s_j = c_{j,j} = d_j^2 \langle g_{j+1}, p_j \rangle \in [-\|G\|_2, 0]$.
  Correspondingly, the normalization constants factor into even and odd stride-$2$ products
  $d_{2m}^{-2} = d_0^{-2} \prod_{r=1}^m t_{2r}$ and
  $d_{2m+1}^{-2} = d_1^{-2} \prod_{r=1}^m t_{2r+1}$, yielding the $L^2$ norm bounds
  $\|p_{2m}\|_2 = d_{2m}^{-1} \le d_0^{-1} \|G\|_2^m$ and
  $\|p_{2m+1}\|_2 = d_{2m+1}^{-1} \le d_1^{-1} \|G\|_2^m$ (unified for all $j \ge 0$ as
  $\|p_j\|_2 \le d_{j \bmod 2}^{-1} \|G\|_2^{\lfloor j/2 \rfloor}$).
- **Counterexample**: [`erratum_thm4_7_laplacian_degree_shift`](Papers/arxiv_2411_16881/NonvacuityErrata.lean) proves
  $\Delta P_2 = P_0$ with $P_0(q_1) = 1 \ne 0 = P_1(q_1)$, and directly refutes the printed
  three-term recursion at $j = 0$ by proving $\forall s_0 \in \mathbb{R},\ g_1 \ne p_1 + s_0 p_0$.
- **Amended statements**: [`greenIterPoly_recursion`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean),
  [`orthoNormConst_even_prod`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean),
  [`orthoNormConst_odd_prod`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean),
  [`orthoNormConst_stride2_prod`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean),
  [`greenIterLegendre_recursion`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean),
  [`greenIterCoeff_bounds`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean), and
  [`orthoPoly_norm_stride2_le`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean).

## Source & Attribution

- **Source paper (adapted work)**: Elena Axinn, Calvin Osborne, Kasso A. Okoudjou, Olivia Rigatti,
  Helen Shi, *"Orthogonal Polynomials on Bubble-Diamond Fractals"*, `arXiv:2411.16881v1`
  (<https://arxiv.org/abs/2411.16881>).
- **Copyright & License**: Copyright © 2024 Elena Axinn, Calvin Osborne, Kasso A. Okoudjou, Olivia
  Rigatti, Helen Shi, licensed under the Creative Commons Attribution 4.0 International License
  (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>), provided without warranties
  (Section 5 of CC BY 4.0; <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation notice**: AI-generated Lean 4 formalization; mathematical definitions, statements,
  and proofs have been translated and formalized in Lean 4; no endorsement by the original authors
  is implied.
- **Namespace**: `Papers.arxiv_2411_16881`
- **Root Module**: [`Papers/arxiv_2411_16881.lean`](Papers/arxiv_2411_16881/)
- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers the mathematical definitions, constructions, propositions, theorems, and
corollaries in Sections 2, 3, and 4 of `arXiv:2411.16881v1` for arbitrary branching parameter
$b \ge 1$:

- **Section 2 (Analysis on the Bubble-Diamond Fractals $K_b$)**: Approximating finite graphs
  $\Gamma_m$, resistance renormalization constant $r = \frac{b}{2b+1}$, discrete graph energies
  $\mathcal{E}_m$ and graph Laplacians $\Delta_m$, harmonic extension matrices $A_i$ and
  subdivision algorithm, limit metric space $K_b$ as the uniform completion of $V_*$, iterated
  function system $\{F_i\}_{i=1}^{b+2}$, self-similar Borel probability measure $\mu$,
  piecewise harmonic tent functions $\psi_x^{(m)}$, weak Laplacian $\Delta$, pointwise Laplacian
  limit formula and its uniform-convergence converse, self-similar Laplacian scaling, normal
  derivatives $\partial_n u(q_1), \partial_n u(q_2)$, Gauss-Green formula, Green's function
  $G(x, y)$, and existence and uniqueness for the Dirichlet problem.
- **Section 3 (Multiharmonic Basis $\{f_{jk}\}$)**: Iterated weak Laplacians $\Delta^m$,
  multiharmonic spaces $\mathcal{H}_j$, recursive basis $\{f_{jk}\}$, basis expansion and
  self-similar cell scaling, reflection symmetry, and the coupled recurrences for the basis inner
  products $a_j, b_j$ and scaled junction evaluations $p_j, q_j$.
- **Section 4 (Monomials $\{P_{jk}\}$ and Orthogonal / Legendre Polynomials $\{p_j\}, \{\pi_j\}$)**:
  Monomial basis $\{P_{jk}\}$ defined by Cauchy data at $q_1$, corner-cell scaling on $F_{b+1}$,
  boundary constants $\alpha_j, \beta_j, \eta_j, \gamma_j$ and their exact recurrences, monomial
  $L^2(K_b, \mu)$ inner products, linear independence, Gram-Schmidt orthogonal polynomials $\{p_j\}$,
  orthonormal Legendre polynomials $\{\pi_j\}$, Green-iterated recursion formulas, and $L^2$ bounds
  on the recursion coefficients and norms.

Section 5 (*Numerics*) describes external Python visualization scripts and contains no
mathematical theorems. Several formulas in `arXiv:2411.16881v1` contain typographical or scaling
omissions that are documented with compiling Lean counterexamples in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Sec. 2.1 (Def. 2.1, Eqs. (2.3)–(2.4)) | [`GraphApprox.lean`](Papers/arxiv_2411_16881/GraphApprox.lean) | `BDVertex`, `BDEdge`, `renormConst`, `graphEnergyLevel`, `graphLaplacian`, `graphLaplacian_interior_eq_zero_iff` |
| Sec. 2.1 & 3.1 (Prop. 2.2, Eq. (3.3)) | [`HarmonicExt.lean`](Papers/arxiv_2411_16881/HarmonicExt.lean) | `harmonicExtMatrix`, `cellHarmonicExt`, `harmonicExtLe`, `harmonic_cell_matrix`, `graphEnergyLevel_harmonicExt_eq` |
| Sec. 2.1–2.2 (Def. 2.3, Prop. 2.4, Def. 2.5, Eqs. (2.7)–(2.9)) | [`Fractal.lean`](Papers/arxiv_2411_16881/Fractal.lean) | `BDVertexStar`, `BubbleDiamondFractal`, `fractalCellMap`, `graphEnergy`, `energyForm`, `vertex_abs_sub_le_energy` |
| Sec. 2.2 (Eqs. (2.10)–(2.11), $\psi_x^{(m)}$) | [`SelfSimilarMeasure.lean`](Papers/arxiv_2411_16881/SelfSimilarMeasure.lean) | `codingMap`, `compactSpace_bubbleDiamondFractal`, `selfSimilarMeasure`, `selfSimilarMeasure_word_integral`, `extendFractal`, `tentFunction` |
| Sec. 2.2 (Tent function integrals & energy pairing) | [`TentFunctions.lean`](Papers/arxiv_2411_16881/TentFunctions.lean) | `integral_tentFunction_eq_deg`, `energyForm_tentFunction`, `tentFunction_wordMap_eq_zero` |
| Sec. 2.2 (Def. 2.6, Prop. 2.7, Eq. (2.13)) | [`LaplacianGreen.lean`](Papers/arxiv_2411_16881/LaplacianGreen.lean) | `InEnergyDom`, `HasWeakLaplacian`, `weakLaplacian`, `weakLaplacian_pointwise`, `HasWeakLaplacian.unique` |
| Sec. 2.2 (Eq. (2.14), Def. 2.8, Prop. 2.9 Gauss-Green) | [`GreenDirichlet.lean`](Papers/arxiv_2411_16881/GreenDirichlet.lean) | `hasWeakLaplacian_cellMap`, `normalDerivQ1`, `normalDerivQ2`, `gauss_green` |
| Sec. 2.2 (Def. 2.10, Prop. 2.11 uniqueness) | [`DirichletSolver.lean`](Papers/arxiv_2411_16881/DirichletSolver.lean) | `greenFunction`, `greenOperator`, `greenOperator_l2_bound`, `dirichlet_unique` |
| Sec. 2.2 (Piecewise harmonic interpolants) | [`HarmonicInterpolant.lean`](Papers/arxiv_2411_16881/HarmonicInterpolant.lean) | `piecewiseHarmonicInterp`, `piecewiseHarmonicInterp_tendsto` |
| Sec. 2.2 (Prop. 2.7 converse) | [`PointwiseLaplacianConverse.lean`](Papers/arxiv_2411_16881/PointwiseLaplacianConverse.lean) | `hasWeakLaplacian_of_tendsto_graphLaplacian` |
| Sec. 2.2 (Prop. 2.11 Dirichlet existence) | [`DirichletExistence.lean`](Papers/arxiv_2411_16881/DirichletExistence.lean) | `dirichlet_solver`, `hasWeakLaplacian_greenOperator` |
| Sec. 3 & 3.2 (Def. 3.1, Prop. 3.2, Eqs. (3.1)–(3.2), Eq. (3.5)) | [`Multiharmonic.lean`](Papers/arxiv_2411_16881/Multiharmonic.lean) | `HasIteratedWeakLaplacian`, `InMultiharmonicSpace`, `multiharmonicBasis`, `multiharmonic_expansion`, `multiharmonicBasis_cell_scaling`, `polyInnerA`, `polyInnerB`, `polyCellP`, `polyCellQ` |
| Sec. 3.2 (Thm. 3.3, Eq. (3.9)) | [`MultiharmonicRecurrences.lean`](Papers/arxiv_2411_16881/MultiharmonicRecurrences.lean) | `greenOperator_reflect`, `multiharmonicBasis_reflect`, `multiharmonicInner_swap`, `polyInner_selfSimilar_expand`, `polyInnerAB_recurrence` |
| Sec. 3.2 (Thm. 3.4, Eq. (3.10)) | [`JunctionRecurrences.lean`](Papers/arxiv_2411_16881/JunctionRecurrences.lean) | `multiharmonicBasis_inner_tent1`, `multiharmonicBasis_inner_tent1_expand`, `polyCellPQ_recurrence` |
| Sec. 4 (Def. 4.1, Prop. 4.2, Eqs. (4.1)–(4.2), Thm. 4.3, Thm. 4.4, Eq. (4.4)) | [`Monomials.lean`](Papers/arxiv_2411_16881/Monomials.lean) | `gauss_green_symmetric`, `monomialPoly`, `monomialPoly_boundary_delta`, `monomialPoly_corner_scaling`, `monoAlpha`, `monoBeta`, `monoEta`, `monoGamma`, `monoConst_recurrence`, `monomialPoly_inner` |
| Sec. 4 (Def. 4.5, Def. 4.6, Thm. 4.7, Cor. 4.8, Cor. 4.9) | [`OrthogonalPolynomials.lean`](Papers/arxiv_2411_16881/OrthogonalPolynomials.lean) | `l2Inner`, `monoSeq`, `monoSeq_linearIndependent`, `orthoPoly`, `orthoNormConst`, `legendrePoly`, `legendrePoly_orthonormal`, `greenIterPoly_recursion`, `orthoNormConst_even_prod`, `orthoNormConst_odd_prod`, `orthoNormConst_stride2_prod`, `greenIterLegendre_recursion`, `greenIterCoeff_bounds`, `orthoPoly_norm_stride2_le` |
| Non-vacuity ($b = 1$) & formalization notes counterexamples | [`NonvacuityErrata.lean`](Papers/arxiv_2411_16881/NonvacuityErrata.lean) | `nonvacuity_bubbleDiamond_b1`, `erratum_prop2_7_prefactor`, `erratum_thm3_3_scaling_factor`, `erratum_thm3_4_junction_eval`, `erratum_prop4_2_noncorner_cell`, `erratum_sec4_initial_consts`, `erratum_thm4_3_alpha_recurrence`, `erratum_thm4_7_laplacian_degree_shift` |
