# Formalization of *Generalized Loci on Real Inner Product Vector Spaces* (`arXiv:2402.17884v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of
Luis Chiner Carrillo, *Generalized Loci on Real Inner Product Vector Spaces* (manuscript title:
*Geometry of Loci in Real Inner Product Spaces*), `arXiv:2402.17884v1` (2024-02-27).

---

### 1. Reversed Inequality Sign in Part (4) of Theorem 3 / Theorem 13

- **Source location (`arXiv:2402.17884v1`)**: `main.tex`,
  Section 1, Theorem 3(4) (lines 230–242) and Section 3.2, Theorem 13,
  part (4) (lines 1219–1231). *(In `main.tex:22–28`, remark and example environments share the
  `theorem` counter with `theorem`, so the preview theorem at line 176 compiles as Theorem 3 and
  the Section 3.2 theorem at line 1164 compiles as Theorem 13.)*
- **Note**: Under the hypothesis
  $$\sum_{\alpha_j > 0} \alpha_j \sqrt{\|w - x_j\|^2 + \frac{(\|v - x_j\|^2 + \langle v - x_j, w - x_j \rangle)^2}{\|v - x_j\|^2}} + \sum_{\alpha_k < 0} \alpha_k \frac{\|v - x_k\|^2 + \langle v - x_k, w - x_k \rangle}{\|v - x_k\|} < 0,$$
  both Theorem 3(4) and Theorem 13(4) state the conclusion
  $$g(\|v + w - 2x_1\|, \dots, \|v + w - 2x_n\|) \ge 0.$$
  Because the left-hand side of the hypothesis is an upper bound for
  $g(\|v + w - 2x_1\|, \dots, \|v + w - 2x_n\|)$, the inequality $< 0$ implies
  $g(\|v + w - 2x_1\|, \dots, \|v + w - 2x_n\|) < 0$, contradicting the printed $\ge 0$.
  (Compare Theorem 15(4) at lines 1389–1397, which correctly states
  $g(\|\gamma v + \beta w - (\gamma + \beta) x_1\|, \dots) \le (\gamma - \beta) c$, specializing
  at $\gamma = \beta = 1$ to $\le 0$.)
- **Counterexample in Lean**: `Papers.arxiv_2402_17884.counterexample_theorem8_part4` in
  `Papers/arxiv_2402_17884/LocusBounds.lean`. On $V = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`)
  with distinct foci $x_0 = (0, 0)$ and $x_1 = (18, 0)$, mixed-sign weights $\alpha = (1, -2)$,
  $c = -15$, and distinct locus points $v = (7, 0)$ and $w = (9, 12)$ in $L_{-15}(x_0, x_1)$
  (satisfying $v \ne x_i$ and $w \ne x_i$ for all $i$), the hypothesis expression equals
  $\sqrt{481} - 40 < 0$, while
  $g(\|v + w - 2x_0\|, \|v + w - 2x_1\|) = 20 - 2\sqrt{544} < 0$.
- **Amended theorem in Lean**: `Papers.arxiv_2402_17884.focalNormSum_add_two_le_zero_of_lt` in
  `Papers/arxiv_2402_17884/LocusBounds.lean` proves the sharp conclusion
  $g(\|v + w - 2x_1\|, \dots, \|v + w - 2x_n\|) \le 0$.

---

### 2. Copy-Pasted Hypotheses and Missing Square in $\Upsilon$ in Section 3.2 Theorem 17 (Unlabelled Multi-Vector Theorem)

- **Source location (`arXiv:2402.17884v1`)**: `main.tex`,
  Section 3.2, Theorem 17 (unlabelled multi-vector theorem; statement at lines 1500–1538, proof at
  lines 1659–1706).
- **Note**:
  1. In the theorem statement (lines 1508–1511 and 1524–1527), the hypotheses for $m$ vectors
     $v_1, \dots, v_m$ and scalars $\beta_1, \dots, \beta_m > 0$ inadvertently retain the
     two-vector terms $\gamma(v - x_j)$ and $\beta(w - x_j)$ from Theorem 15.
     The intended $m$-vector hypotheses appear at the end of the proof (lines 1674–1705) in terms
     of an upper bound $\Upsilon$ on $\|\sum_{r=1}^m \beta_r (v_r - x_i)\|^2$.
  2. In the proof's definition of $\Upsilon$ (lines 1663–1670), the final term is printed without
     its square:
     $$\|\beta_1(v_1 - x_i) + \dots + \beta_m(v_m - x_i)\|^2 \le \sum_{j=1}^{m-1} \frac{\left(\|\beta_j(v_j - x_i)\|^2 + \left\langle \sum_{k=j+1}^m \beta_k(v_k - x_i), \beta_j(v_j - x_i) \right\rangle\right)^2}{\|\beta_j(v_j - x_i)\|^2} + \|\beta_m(v_m - x_i)\| = \Upsilon.$$
     Iterating Theorem 8 yields $+\|\beta_m(v_m - x_i)\|^2$, not
     $+\|\beta_m(v_m - x_i)\|$. Omitting the exponent $2$ leaves a discrepancy in both the squared-norm
     inequality (lines 1663–1670) and the resulting part (2) locus bound (lines 1695–1705).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2402_17884.counterexample_upsilon_missing_square` in
    `Papers/arxiv_2402_17884/LocusBounds.lean`: on $V = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`)
    with $m = 2$ and orthogonal nonzero vectors $u_0 = (3, 0)$, $u_1 = (0, 3)$, the un-squared
    $\Upsilon$ evaluates to $9 + 3 = 12 < 18 = \|u_0 + u_1\|^2$.
  - `Papers.arxiv_2402_17884.counterexample_multivector_part2_printed` in
    `Papers/arxiv_2402_17884/LocusBounds.lean`: on $V = \mathbb{R}^2$ with distinct foci
    $x_0 = (0, 0)$ and $x_1 = (4, 10)$, weights $\alpha = (13, -11)$, $c = 78$, scalars
    $\beta = (1, 1)$, and locus vectors $v_0 = (28, 0)$, $v_1 = (-8, 15)$ in $L_{78}(x_0, x_1)$
    (satisfying $\beta_r > 0$ and $v_r \ne x_i$ for all $r, i$), the part (2) hypothesis computed
    with the un-squared $\Upsilon$ equals $299 - 13\sqrt{417} > 0$, whereas
    $g(\|v_0 + v_1 - 2x_0\|, \|v_0 + v_1 - 2x_1\|) = 182 > 156 = (\beta_0 + \beta_1) c$.
- **Amended theorems in Lean**: `Papers.arxiv_2402_17884.norm_sum_sq_le_iteratedNormSqUpper` in
  `Papers/arxiv_2402_17884/TriangleGeometry.lean` (using the squared final term
  $+\|u_m\|^2$ in `iteratedNormSqUpper`) and
  `Papers.arxiv_2402_17884.focalNormSum_sum_smul_ge_of_lt`,
  `Papers.arxiv_2402_17884.focalNormSum_sum_smul_le_of_gt` (together with the arbitrary-sign variants
  `focalNormSum_sum_smul_ge_abs_of_lt` and `focalNormSum_sum_smul_le_abs_of_gt` matching the
  Remark at lines 1709–1714) in `Papers/arxiv_2402_17884/LocusBounds.lean`.

## Source & Attribution

- **Title**: *Generalized Loci on Real Inner Product Vector Spaces* (manuscript title: *Geometry of Loci in Real Inner Product Spaces*)
- **Author**: Luis Chiner Carrillo
- **Source**: https://arxiv.org/abs/2402.17884v1 (`arXiv:2402.17884v1`, submitted 2024-02-27)
- **Copyright**: Copyright © 2024 Luis Chiner Carrillo, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is licensed "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2402_17884.lean` and `Papers/arxiv_2402_17884/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the `arXiv:2402.17884v1` LaTeX manuscript (`main.tex`).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original author or licensor.

---

## Scope

Every declaration in `Papers.arxiv_2402_17884` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional
conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 2**: Generalized focal norm sums
    $g(\|z - x_1\|, \dots, \|z - x_n\|) = \sum_{i=1}^n \alpha_i \|z - x_i\|$ and locus sets
    $L_c(x_1, \dots, x_n) \subseteq V$ on arbitrary real inner product spaces $V$ (without
    finite-dimensionality assumptions), classical characterizations of circles, perpendicular
    bisectors, ellipses, and hyperbolas, and signed-weight partial sums.
  - **Section 2.1 (Theorems 6, 7, and 8)**:
    The Law of Cosines for $x + y$, the Law of Sines for non-degenerate triangles with sides
    $x, y, x + y$, the orthogonal-projection squared-norm identity, the resulting two-vector lower
    and upper norm bounds, and the iterated $(m + 1)$-vector projection norm bounds.
  - **Section 3 (Theorems 9, 13, 15, and unlabelled Theorem 17)**: Non-subspace counterexamples;
    all four vector translation bounds for $z + y$; the zero-weight-sum case $\sum \alpha_i = 0$
    and focus translation equivalence; all four two-vector addition bounds for $v + w$ (with part
    (4)'s reversed inequality repaired); all four two-vector linear-combination bounds for
    $\gamma v + \beta w$; the $(m + 1)$-vector positive and signed linear-combination bounds
    (with the proof's upper bound $\Upsilon$ repaired by restoring the square on its final term);
    compiling counterexamples to the two printed statement discrepancies; and joint non-vacuity
    witnesses on non-degenerate loci.
  - **Section 4 (Theorem 20 and worked examples)**: Transport of a real inner product
    along an ordered basis $\beta = \{s_1, \dots, s_d\}$ onto $\mathbb{R}^d$ via the Gram matrix
    inner product, the resulting coordinate linear isometry equivalence and equivalence of
    generalized loci, and concrete instantiations on $\mathbb{R}^2$, the column-matrix Frobenius
    space $M_{2 \times 1}(\mathbb{R})$, and the polynomial $L^2$ spaces $P_1(\mathbb{R})$ on
    $[0, 1]$ and $[0, 2\pi]$ and $P_2(\mathbb{R})$ on $[0, 1]$, including explicit separation
    between the $P_1(\mathbb{R})$ and Euclidean perpendicular bisectors.
- **Statement discrepancies**: Two statement discrepancies in `arXiv:2402.17884v1` are documented
  with compiling Lean counterexamples and amended theorems in
  `## Formalization Notes`.

---

## Module Map

| Module | Paper Sections | Key Declarations (`Papers.arxiv_2402_17884.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_17884/Defs.lean` | §2, §3.1, §3.1.1 | `linearWeight`, `focalNormSum`, `generalizedLocus`, `posWeightSum`, `negWeightSum`, `generalizedLocus_circle_eq_sphere`, `mem_generalizedLocus_perpBisector_iff`, `mem_generalizedLocus_ellipse_iff`, `mem_generalizedLocus_hyperbola_iff`, `exists_zero_mem_generalizedLocus_not_add_closed` |
| `Papers/arxiv_2402_17884/TriangleGeometry.lean` | §2.1, §3.1, §3.2 | `norm_add_sq_eq_norm_sq_add_norm_sq_add_two_mul_cos_angle` (Theorem 6), `law_of_sines_add` (Theorem 7), `norm_add_sq_eq_norm_sq_mul_sin_angle_sq_add` (Theorem 8), `normAddLower`, `normAddUpper`, `iteratedNormLower`, `iteratedNormSqUpper`, `norm_sum_sq_le_iteratedNormSqUpper` |
| `Papers/arxiv_2402_17884/LocusBounds.lean` | §1, §3.1, §3.1.1, §3.2 | `focalNormSum_add_ge_add_of_lt`..`focalNormSum_add_le_sub_of_lt` (Theorems 2 & 9), `focalNormSum_add_two_ge_two_mul_of_lt`..`focalNormSum_add_two_le_zero_of_lt` (Theorems 3 & 13), `focalNormSum_linearComb_ge_add_of_lt`..`focalNormSum_linearComb_le_sub_of_lt` (Theorems 4 & 15), `focalNormSum_sum_smul_ge_of_lt`, `focalNormSum_sum_smul_le_of_gt`, `counterexample_theorem8_part4`, `counterexample_upsilon_missing_square`, `counterexample_multivector_part2_printed`, `exists_theorem10_nonvacuous_witness`, `exists_theorem16_nonvacuous_witness` |
| `Papers/arxiv_2402_17884/BasisIsomorphism.lean` | §1, §4.1 | `WithBasisInner`, `basisGramInner`, `basisGramNorm`, `basisCoordEquiv`, `image_generalizedLocus_basisCoordEquiv` (Theorems 5 & 20), `image_generalizedLocus_equivFun`, `image_generalizedLocus_orthonormalBasis` |
| `Papers/arxiv_2402_17884/Examples.lean` | §1, §3.1, §3.1.1, §4, §4.2 | `ColMatrix2`, `colMatrix2Basis`, `image_generalizedLocus_colMatrix2_ellipse`, `PolyL2Space`, `polyL2MonomialBasis`, `basisGramInner_poly1Unit`, `basisGramInner_poly1TwoPi`, `poly1Unit_perpBisector_ne_euclidean`, `poly2UnitPoint_mem_generalizedLocus`, `poly2UnitPoint_add_shift_ge` |
| `Papers/arxiv_2402_17884.lean` | Umbrella | Re-exports all five modules above. |
