# Optimal One-Sided Approximants of Circular Arc (`arXiv:2401.09129v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
paper *Optimal one-sided approximants of circular arc* by Ada Šadl Praprotnik, Aleš Vavpetič, and
Emil Žagar (`arXiv:2401.09129v1`).

## Formalization Notes

The notes below record mathematical discrepancies and implicit domain conventions encountered in the
compiled LaTeX source `one_sides_circular_approx.tex` (`arXiv:2401.09129v1`) under the
paper's standing angle range $0 < \varphi \le \pi / 2$ (equivalently $0 \le c < 1$ where
$c = \cos\varphi$), together with Lean counterexamples and amended statements.

---

### 1. Subsection 6.2 (line 578): Optimal Outer Cubic $G^0$ Approximant Is $G^1$ Rather Than $G^2$

- **Source statement**: Subsection 6.2 (line 578) opens with:
  > *"We will show that the optimal outer approximant is $G^2$ approximant. From the equations
  > $\psi(0,\xi^\land,\eta^\land)=0$ and $\psi'(1,\xi^\land,\eta^\land)=0$ we get
  > $\xi^\land=\tfrac{4-c}3$ and $\eta^\land=\tfrac{3-4 c+c^2}{3 \sqrt{1-c^2}}$."*
  In addition, the algebraic elimination in lines 584–594 divides by $c = \cos\varphi$, which
  vanishes at the semicircle endpoint $\varphi = \pi / 2$ ($c = 0$).
- **Note**: The pair $(\xi^\land, \eta^\land)$ yields a $G^1$ circular arc approximant
  (in fact coinciding with the optimal outer cubic $G^1$ approximant of Section 4), **not** a $G^2$
  approximant: for every $0 < \varphi \le \pi / 2$, the planar signed curvature of the induced
  cubic Bézier curve at both endpoints $t = \mp 1$ equals
  $$\kappa_s(\mathbf{p})(\mp 1) = 1 - \frac{(1 - \cos\varphi)^2}{4} < 1,$$
  whereas the unit circular arc has constant signed curvature $1$. (At $\varphi = \pi / 3$,
  $c = 1 / 2$, so $\kappa_s(\mathbf{p})(\mp 1) = 15 / 16 \ne 1$.)
- **Formalization repair**: `CubicG0.lean` proves $G^1$ geometric continuity
  (`Papers.arxiv_2401_09129.isG1ArcApprox_cubicG0Outer`), computes the exact endpoint signed
  curvature (`Papers.arxiv_2401_09129.planarSignedCurvature_cubicG0Outer_endpoints`), refutes
  $G^2$ continuity for all $0 < \varphi \le \pi / 2$
  (`Papers.arxiv_2401_09129.not_isG2ArcApprox_cubicG0Outer`), and proves strict global optimality
  of $(\xi^\land, \eta^\land)$ across all $0 < \varphi \le \pi / 2$, treating $\varphi = \pi / 2$
  ($c = 0$) directly without dividing by $c$
  (`Papers.arxiv_2401_09129.cubicG0Outer_unique_optimal_curve_hausdorff`).

---

### 2. Section 3 (lines 214–225): Semicircle Boundary $\varphi = \pi / 2$ for Outer Quadratic $G^0$ Approximants

- **Source statement**: Under the standing range $0 \le c < 1$ ($0 < \varphi \le \pi / 2$, line 193),
  Section 3 (lines 215–225) states that $\psi(\cdot, \xi)$ increases on $(0, \infty)$ for all
  $t \in (-1, 1)$ and $0 \le c < 1$, and that the optimal outer quadratic $G^0$ approximant is
  uniquely given by $\xi^\land = \tfrac{1}{c}$.
- **Note**: At $\varphi = \pi / 2$ ($c = \cos\varphi = 0$), $1 / c$ is undefined in $\mathbb{R}$
  and $\psi(t, \xi) = \frac{1}{4}(1 - t^2)((1 - t^2)\xi^2 - 4)$ satisfies $\psi'(1, \xi) = 2 > 0$
  for every $\xi \in \mathbb{R}$, so $\psi(t, \xi) < 0$ near $t = \pm 1$; no abscissa-symmetric
  quadratic $G^0$ outer approximant exists (matching Table 1, line 996, which notes
  `"no approximant"` at $\varphi = \pi / 2$).
- **Formalization repair**: `QuadraticG0.lean` proves non-existence at $\varphi = \pi / 2$ both
  in parameter space (`Papers.arxiv_2401_09129.not_exists_isOuterApprox_quadraticG0Curve_pi_div_two`)
  and across all abscissa-symmetric quadratic $G^0$ curves
  (`Papers.arxiv_2401_09129.not_exists_quadraticG0_outer_curve_pi_div_two`), and proves existence,
  uniqueness, and strict global optimality of $\xi^\land = 1 / \cos\varphi$ for all
  $0 < \varphi < \pi / 2$ (`Papers.arxiv_2401_09129.quadraticG0Outer_unique_optimal_curve`).

---

### 3. Section 7.2, Lemma 5 (lines 756–760) & Theorem 7 (lines 865–869): Open vs. Half-Open Interval at $\varphi = \pi / 2$

- **Source statement**: Under the standing range $0 < \varphi \le \pi / 2$ ($0 \le c < 1$), Lemma 5
  (lines 756–760) states that $p_1$ has a unique zero $u^\land$ on the open
  interval $I = (3c, \tilde{u})$ and that the system (10) has a unique
  solution $(u^\land, v^\land)$ in $\mathcal{D} = (3c, \tilde{u}) \times [8 - 5c, \infty)$.
- **Note**: At the semicircle boundary $\varphi = \pi / 2$ ($c = \cos\varphi = 0$),
  $p_1(u) = -4(65 + 46\sqrt{2})(u^2 - k^2)$ vanishes at the right endpoint $\tilde{u} = k$, so
  $p_1$ has no zero in the open interval $(3c, \tilde{u})$ and the nonlinear system has no solution
  in $\mathcal{D} = (3c, \tilde{u}) \times [8 - 5c, \infty)$.
- **Formalization repair**: `QuarticG1OuterExistence.lean` proves non-existence on the open
  domain at $\varphi = \pi / 2$ (`Papers.arxiv_2401_09129.not_exists_root_quarticG1P1_Ioo_pi_div_two`,
  `Papers.arxiv_2401_09129.not_exists_sol_system_quartic1_uv_domainD_pi_div_two`), proves the
  open-interval statement verbatim for $0 < \varphi < \pi / 2$
  (`Papers.arxiv_2401_09129.existsUnique_sol_system_quartic1_uv_domainD`), and proves existence,
  uniqueness, and strict global optimality on $(3c, \tilde{u}] \times [8 - 5c, \infty)$ across the
  entire standing range $0 < \varphi \le \pi / 2$
  (`Papers.arxiv_2401_09129.existsUnique_sol_system_quartic1_uv_Ioc`,
  `Papers.arxiv_2401_09129.quarticG1Outer_unique_optimal_curve`).

---

### 4. Section 7.2, Lemma 6 (lines 819–859): Explicit Ambient Domain Bound $8 - 5\cos\varphi \le v$

- **Source statement**: Lemma 6 (Section 7.2, lines 819–859) states that if $\bar{v} \le v^\land$,
  $\bar{u} \le u^\land$, and $\psi_{uv}''(1, u^\land, v^\land) > \psi_{uv}''(1, \bar{u}, \bar{v})$,
  then $\psi_{uv}(\sqrt{2} - 1, \bar{u}, \bar{v}) < 0$.
- **Note**: In the surrounding optimality argument of Section 7.2 (line 780), the competing pair
  $(\bar{u}, \bar{v})$ is taken in $\mathcal{D} = (3c, \tilde{u}) \times [8 - 5c, \infty)$, so the
  lower bound $8 - 5\cos\varphi \le \bar{v}$ is implicitly in force (while the complementary branch
  $\bar{v} \le -8 - 5\cos\varphi$ is handled separately immediately after Lemma 6).
- **Formalization note**: `QuarticG1Outer.lean`
  (`Papers.arxiv_2401_09129.quarticG1PsiUV_sqrt_two_sub_one_neg_of_deriv_two_lt`) makes the ambient
  domain lower bound $8 - 5\cos\varphi \le \bar{v}$ explicit in the statement of Lemma 6 and proves
  the inequality rigorously via explicit Taylor/Hessian bounds without computer-algebra appeals.

---

### Compiling Lean Counterexamples

The following snippet compiles against `Papers.arxiv_2401_09129` under standard Lean axioms and
instantiates each of the three counterexamples on concrete circular arcs:

```lean
import Papers.arxiv_2401_09129

open Papers.arxiv_2401_09129

-- 1. Optimal outer cubic G^0 approximant at φ = π / 3 is not G^2 (signed curvature = 15 / 16):
example : ¬ IsG2ArcApprox (Real.pi / 3)
    (cubicG0Curve (Real.pi / 3)
      (cubicG0OuterXi (Real.pi / 3)) (cubicG0OuterEta (Real.pi / 3))) :=
  not_isG2ArcApprox_cubicG0Outer (by positivity)
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num))

-- 2. No outer quadratic G^0 approximant exists at the semicircle φ = π / 2:
example : ¬ ∃ ξ : ℝ, IsOuterApprox (quadraticG0Curve (Real.pi / 2) ξ) :=
  not_exists_isOuterApprox_quadraticG0Curve_pi_div_two

-- 3. No solution of equation (10) (Section 7.2) exists in the open domain D = (3c, u_tilde) × [8 - 5c, ∞) at φ = π / 2:
example : ¬ ∃ q ∈ Set.Ioo (3 * Real.cos (Real.pi / 2))
    (quarticG1UTilde (Real.cos (Real.pi / 2))) ×ˢ Set.Ici (8 - 5 * Real.cos (Real.pi / 2)),
    quarticG1PsiUV (Real.pi / 2) q.1 q.2 (√2 - 1) = 0 ∧
    deriv (quarticG1PsiUV (Real.pi / 2) q.1 q.2) (√2 - 1) = 0 :=
  not_exists_sol_system_quartic1_uv_domainD_pi_div_two
```

## Source & Attribution

- **Title**: *Optimal one-sided approximants of circular arc*
- **Author(s)**: Ada Šadl Praprotnik, Aleš Vavpetič, Emil Žagar
- **Copyright**: Copyright © 2024 Ada Šadl Praprotnik, Aleš Vavpetič, Emil Žagar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09129 (`arXiv:2401.09129v1`); DOI: https://doi.org/10.1016/j.cagd.2024.102401; *Computer Aided Geometric Design* (Elsevier)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2401_09129` and are re-exported by
`Papers/arxiv_2401_09129.lean`. Every theorem is proved unconditionally under standard Lean axioms.

The formalization covers all definitions, algebraic reductions, root-localization lemmas, geometric
continuity characterizations, error-profile formulas, Hausdorff-distance coincidences, and strict
global optimality theorems across all six low-degree one-sided circular arc approximation families
studied in Sections 2–7 of `one_sides_circular_approx.tex`, including
the semicircle boundary $\varphi = \pi / 2$ ($c = \cos\varphi = 0$) and the exact boundary phenomena
recorded in Section 8. Three boundary/continuity discrepancies in the preprint are refuted on
concrete curves and repaired uniformly across $0 < \varphi \le \pi / 2$ (see `## Formalization Notes`).

## Module Map

| Module | Role |
|:--- |:--- |
| `Papers.arxiv_2401_09129.PolyBounds` | Chebyshev extremal profiles on $[-1, 1]$, biquadratic sign-definiteness criteria, and strict-monotonicity root localization helpers |
| `Papers.arxiv_2401_09129.BezierCurve` | Reparameterized Bernstein polynomials $B_i^n$ on $[-1, 1]$, planar Bézier curves in `EuclideanSpace ℝ (Fin 2)`, planar signed curvature, endpoint derivatives, and abscissa symmetry |
| `Papers.arxiv_2401_09129.CircularArc` | Canonical unit circular arc $\mathbf{c}(\alpha) = (\cos\alpha, \sin\alpha)$, planar similarity invariance, $G^0/G^1/G^2$ continuity, simplified radial error $\psi$, radial error $\psi_r$, inner/outer predicates, and Hausdorff distance coincidence |
| `Papers.arxiv_2401_09129.QuadraticG0` | Section 3: optimal inner ($\xi^\lor = 2 - c$) and outer ($\xi^\land = 1 / c$ for $0 < \varphi < \pi / 2$) quadratic $G^0$ approximants and non-existence of outer approximants at $\varphi = \pi / 2$ |
| `Papers.arxiv_2401_09129.CubicG1` | Section 4: optimal outer ($\xi^\land = \frac{4\sqrt{1 - c^2}}{3(1 + c)}$) and inner ($\xi^\lor = \frac{2}{3}\sqrt{1 - c^2}(\sqrt{3 + c^2} - c)$) cubic $G^1$ approximants |
| `Papers.arxiv_2401_09129.QuarticG2Family` | Section 5 setup: quartic $G^2$ control polygon, characteristic roots $\alpha_{1,2}, \beta_{1,2,3,4}, \gamma_{1,2,3}, \delta_{1,2}$, boundary third derivative $\mathrm{td}(c, \xi)$, and root ordering |
| `Papers.arxiv_2401_09129.QuarticG2` | Subsections 5.1–5.2: optimal inner ($\xi^\lor = \beta_3$) and outer ($\xi^\land \in (\delta_2, \beta_3)$) quartic $G^2$ approximants and $c \to 0^+$ quarter-turn limits |
| `Papers.arxiv_2401_09129.CubicG0Family` | Section 6.1 setup: cubic $G^0$ family, Gröbner basis polynomials $p_1(\xi) = (\xi - c) g_1(\xi)$ and $g_2(\xi, \eta)$, and unique root localization on $I \times J$ (Lemmas 1–2) |
| `Papers.arxiv_2401_09129.CubicG0` | Subsections 6.1–6.2: slope comparison (Lemma 3), optimal inner cubic $G^0$ approximant (Theorem 4), and optimal outer cubic $G^0$ approximant (`isG1ArcApprox_cubicG0Outer`, `not_isG2ArcApprox_cubicG0Outer`) |
| `Papers.arxiv_2401_09129.QuarticG1Family` | Section 7.0 & 7.2 setup: quartic $G^1$ family, $(u, v)$ coordinates, and Gröbner basis reduction $p_1(u)$ and $p_2(u, v)$ |
| `Papers.arxiv_2401_09129.QuarticG1Inner` | Subsection 7.1: optimal inner quartic $G^1$ approximant, exact coincidence with optimal inner quartic $G^2$ approximant, and uniform error bound |
| `Papers.arxiv_2401_09129.QuarticG1OuterExistence` | Subsection 7.2 existence: unique root localization of $p_1$ on $(3c, \tilde{u})$ for $0 < \varphi < \pi / 2$ (Lemma 5) and on $(3c, \tilde{u}]$ for $0 < \varphi \le \pi / 2$ |
| `Papers.arxiv_2401_09129.QuarticG1Outer` | Subsection 7.2 optimality: curvature comparison (Lemma 6) and strict global optimality of the outer quartic $G^1$ approximant (Theorem 7) |

## Source Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2401_09129`.

| Compiled Source Item (`one_sides_circular_approx.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2 (L135–140): canonical unit circular arc & similarity invariance | `unitCircularArc`, `norm_unitCircularArc`, `planarSignedCurvature_unitCircularArc`, `planarSimilarity`, `hausdorffDist_image_planarSimilarity` |
| Section 2 (L141–157): simplified radial error $\psi$, radial error $\psi_r$, inner/outer predicates, order-equivalence, Hausdorff distance | `simplifiedRadialError`, `radialError`, `IsInnerApprox`, `IsOuterApprox`, `maxSimplifiedError`, `maxRadialError`, `maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox`, `maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox`, `arcHausdorffDist`, `arcHausdorffDist_eq_maxRadialError_of_in_sector` |
| Section 2 (L158–194): reparameterized Bernstein basis $B_i^n$ on $[-1, 1]$, Bézier curves, $G^0/G^1/G^2$ continuity, abscissa symmetry | `symBernsteinPoly`, `symBernsteinBasis`, `bezierCurve`, `IsPlanarPolyCurveDeg`, `IsG0ArcApprox`, `IsG1ArcApprox`, `IsG2ArcApprox`, `IsAbscissaSymmetric`, `isAbscissaSymmetric_bezierCurve_iff` |
| Section 3 (L196–225): optimal quadratic $G^0$ inner ($\xi^\lor = 2 - c$) and outer ($\xi^\land = 1 / c$) approximants | `quadraticG0Curve`, `quadraticG0InnerXi`, `quadraticG0Inner_strictly_optimal_hausdorff`, `quadraticG0Inner_unique_optimal_curve`, `quadraticG0OuterXi`, `isG1ArcApprox_quadraticG0Outer`, `quadraticG0Outer_unique_optimal_curve`, `not_exists_isOuterApprox_quadraticG0Curve_pi_div_two` |
| Section 4 (L227–251): optimal cubic $G^1$ outer ($\xi^\land = \frac{4\sqrt{1 - c^2}}{3(1 + c)}$) and inner ($\xi^\lor = \frac{2}{3}\sqrt{1 - c^2}(\sqrt{3 + c^2} - c)$) approximants | `cubicG1Curve`, `cubicG1OuterXi`, `cubicG1Outer_strictly_optimal_hausdorff`, `cubicG1Outer_unique_optimal_curve`, `cubicG1InnerXi`, `cubicG1Inner_strictly_optimal_hausdorff`, `cubicG1Inner_unique_optimal_curve` |
| Section 5 (L253–306): quartic $G^2$ family, $\alpha_{1,2}, \beta_{1,2,3,4}, \gamma_{1,2,3}, \delta_{1,2}$, $\mathrm{td}(\xi) = \psi'''(1, \xi)$, root ordering, $\beta_2 \ge 0 \iff c \ge 3 / 5$ | `quarticG2Curve`, `quarticG2Alpha1`, `quarticG2Alpha2`, `quarticG2Beta1`, `quarticG2Beta2`, `quarticG2Beta3`, `quarticG2Beta4`, `quarticG2Gamma1`, `quarticG2Gamma2`, `quarticG2Gamma3`, `quarticG2Delta1`, `quarticG2Delta2`, `quarticG2Td`, `quarticG2_root_chain_le`, `quarticG2Beta2_nonneg_iff` |
| Subsection 5.1 (L307–315): optimal inner quartic $G^2$ approximant $\xi^\lor = \beta_3$ and limit $c \to 0^+$ | `quarticG2InnerXi`, `quarticG2InnerEta`, `tendsto_quarticG2Eta_beta3_zero_right`, `quarticG2Inner_strictly_optimal_hausdorff_param`, `quarticG2Inner_unique_optimal_curve` |
| Subsection 5.2 (L316–325): optimal outer quartic $G^2$ approximant $\xi^\land \in (\delta_2, \beta_3)$ and limit $c \to 0^+$ | `quarticG2XiHat`, `quarticG2OuterXi`, `quarticG2OuterEta`, `tendsto_quarticG2XiHat_zero_right`, `tendsto_quarticG2Eta_xiHat_zero_right`, `quarticG2Outer_strictly_optimal_hausdorff_param`, `quarticG2Outer_unique_optimal_curve` |
| Section 6.0 (L328–349): cubic $G^0$ family and error polynomial (2) | `cubicG0Curve`, `cubicG0CoeffA2`, `cubicG0CoeffA1`, `cubicG0CoeffA0`, `simplifiedRadialError_cubicG0Curve` |
| Subsection 6.1, Lemma 1 (L384–396): unique positive zero of $g_1$ in $I = (\xi_{\min}, \xi_{\max})$ | `cubicG0G1`, `cubicG0P1`, `cubicG0XiMin`, `cubicG0XiMax`, `existsUnique_pos_root_cubicG0G1`, `cubicG0InnerXi` |
| Subsection 6.1, Lemma 2 (L411–426): $\eta^\lor \in J = (\eta_{\min}, \eta_{\max})$ | `cubicG0G2`, `cubicG0EtaMin`, `cubicG0EtaMax`, `cubicG0InnerEta`, `cubicG0InnerEta_mem_Ioo`, `existsUnique_cubicG0_system_mem_box` |
| Subsection 6.1, Lemma 3 (L495–551): slope comparison and $\psi(1 / 2, \bar{\xi}, \bar{\eta}) > 0$ | `cubicG0_box_slope_pos`, `simplifiedRadialError_cubicG0Curve_half_pos_of_deriv_lt` |
| Subsection 6.1, Theorem 4 (L570–575): optimal inner cubic $G^0$ approximant | `cubicG0Inner_strictly_optimal_simplified`, `cubicG0Inner_strictly_optimal_radial`, `cubicG0Inner_strictly_optimal_hausdorff`, `cubicG0Inner_unique_optimal_curve_lt_pi_div_two`, `cubicG0Inner_unique_optimal_curve_hausdorff` |
| Subsection 6.2 (L577–596): optimal outer cubic $G^0$ approximant $(\xi^\land, \eta^\land)$ | `cubicG0OuterXi`, `cubicG0OuterEta`, `isG1ArcApprox_cubicG0Outer`, `planarSignedCurvature_cubicG0Outer_endpoints`, `not_isG2ArcApprox_cubicG0Outer`, `cubicG0Outer_strictly_optimal_hausdorff`, `cubicG0Outer_unique_optimal_curve_hausdorff` |
| Section 7.0 (L597–618): quartic $G^1$ family and error polynomial | `quarticG1Curve`, `quarticG1CoeffA2`, `quarticG1CoeffA1`, `quarticG1CoeffA0`, `simplifiedRadialError_quarticG1Curve` |
| Subsection 7.1 (L619–648): optimal inner quartic $G^1$ approximant and coincidence with $G^2$ | `quarticG1InnerXi`, `quarticG1InnerEta`, `quarticG1InnerXi_eq_quarticG2InnerXi`, `quarticG1InnerEta_eq_quarticG2InnerEta`, `maxSimplifiedError_quarticG1Inner_le`, `quarticG1Inner_strictly_optimal_hausdorff`, `quarticG1Inner_unique_optimal_curve` |
| Subsection 7.2, Lemma 5 (L756–777): unique zero $u^\land$ of $p_1$ and unique solution in $\mathcal{D}$ (and semicircle boundary $(3c, \tilde{u}]$) | `quarticG1P1`, `quarticG1P2`, `quarticG1UTilde`, `existsUnique_quarticG1P1_root_Ioo`, `existsUnique_sol_system_quartic1_uv_domainD`, `existsUnique_quarticG1UHat_Ioc`, `existsUnique_sol_system_quartic1_uv_Ioc`, `quarticG1UHat`, `quarticG1VHat`, `quarticG1OuterXi`, `quarticG1OuterEta` |
| Subsection 7.2, Lemma 6 (L819–859): curvature comparison and $\psi_{uv}(\sqrt{2} - 1, \bar{u}, \bar{v}) < 0$ | `quarticG1PsiUV_sqrt_two_sub_one_neg_of_deriv_two_lt` |
| Subsection 7.2, Theorem 7 & Remark 8 (L865–876): optimal outer quartic $G^1$ approximant | `quarticG1Outer_strictly_optimal_simplified_uv_domainD`, `quarticG1Outer_strictly_optimal_simplified`, `quarticG1Outer_strictly_optimal_radial`, `quarticG1Outer_strictly_optimal_hausdorff`, `quarticG1Outer_unique_optimal_curve` |
| Section 8 (Tables 1–5, L948–1113): numerical benchmark tables and semicircle entries | `not_exists_isOuterApprox_quadraticG0Curve_pi_div_two` (Table 1 at $\varphi = \pi / 2$), `tendsto_quarticG2XiHat_zero_right` (Table 5 at $\varphi = \pi / 2$) |
