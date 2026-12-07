# Formalization of `arXiv:2401.14638v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Héctor A. Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations* (`arXiv:2401.14638v2`).

## Scope & Verification

This formalization covers all 23 formal theorem, lemma, and corollary statements across Sections 2–4 of the source preprint (`arXiv:2401.14638v2`), including the Section 2 Laplacian estimates across the full exponent range $p \in [1, \infty] \cap (n/2, \infty]$ (both finite $p$ and $p = \infty$), weighted Hölder equivalence (Lemma 2.2), gradient interpolation (Lemma 2.3), higher-order interior estimates (Corollary 2.11), the Aleksandrov and sliding-paraboloid ABP measure estimates, barrier localization, dyadic cube decomposition, the Growing Ink-Spots lemma, the Krylov–Safonov interior Hölder estimates for uniformly elliptic equations, Mooney's dyadic selection measure estimate for equations elliptic only where $|\nabla u| > \gamma$, and the degenerate interior Hölder estimate.

Note on generality and constants:
- For Lemma 2.3 (`lem:inter`), the Lean theorem `gradient_interpolation` requires only `0 < α` (the upper hypothesis `α ≤ 1` in the preprint is not needed).
- For Lemma 3.13 (`lem:grow_ink`), `growing_ink_spots` proves the stronger bound with base constant $5^{-n}$ on measurable sets, which immediately implies the $10^{-n}$ constant on closed sets formalized in `growing_ink_spots_closed`.
- Pedagogical reader exercises (`exercise` environments and Section 6 hints) and the informal open-problem discussions in Section 5 remain outside the formalized theorem scope.

Three statements in Section 4 admit counterexamples under their literal wording while holding under the intended mathematical hypotheses; both the counterexamples and the sharp intended results are formalized (see [Formalization Notes](#formalization-notes)):
- Theorem 4.1 (`thm:int_hold_est_deg`, `main.tex:1622–1634` in `arXiv:2401.14638v2`): the literal inequality omits an additive $\gamma$ term on the right-hand side (`interior_holder_deg_counterexample`, repaired in `interior_holder_deg`).
- Lemmas 4.3 (`lem:abp_deg2`, `main.tex:1667–1672`) and 4.4 (`lem:abp_deg3`, `main.tex:1701–1707`): the literal formulas state $u \ge \varphi_0^1$ and $A_{\{0\}}^1 \cap R \neq \emptyset$ (resp. $A_{\{0\}}^1 \cap \overline{B_\mu} \neq \emptyset$), whereas exact touching $u(x_0) = \varphi_0^1(x_0)$ (i.e. $\inf(u - \varphi_0^1) = 0$) is intended (`measure_estimate_deg_large_grad_literal_counterexample`, `localization_deg_small_grad_literal_counterexample`; intended estimates proved in `measure_estimate_deg_large_grad`, `localization_deg_small_grad`, `localization_deg_small_grad_explicit`).

## Module Structure

The top-level entry point [`Papers/arxiv-2401.14638.lean`](Papers/arxiv_2401_14638/) exports eleven modules inside `namespace Papers.arxiv_2401_14638`:

- [`Defs.lean`](Papers/arxiv_2401_14638/Defs.lean): Oscillation (`osc`), Hölder and interior weighted seminorms (`holderSeminorm`, `weightedHolderSeminorm`, `weightedLpNorm`, `weightedLpNormENN`), axis-aligned cubes (`openCube`, `closedCube`), concave paraboloids (`paraboloid`), contact sets (`contactSet`), uniformly elliptic operators (`IsUniformlyEllipticOp`), Hessian/Pucci helpers, Lemma 2.1 (`diminish_osc_holder`, `diminish_osc_holder_pow`), and Lemma 2.2 (`holder_weight_equiv`).
- [`MeanValue.lean`](Papers/arxiv_2401_14638/MeanValue.lean): Lemma 2.5 (`mean_value_property`, `mean_value_property_ball`, `mean_value_property_ennreal`, `mean_value_property_ball_ennreal`) for the Laplacian via radial Green's identity.
- [`Laplacian.lean`](Papers/arxiv_2401_14638/Laplacian.lean): Lemma 2.6 (`weak_harnack_laplacian`, `weak_harnack_laplacian_ennreal`), Lemma 2.7 (`diminish_osc_laplacian`, `diminish_osc_laplacian_ennreal`), Lemma 2.8 (`holder_modulus_laplacian`, `holder_modulus_laplacian_ennreal`), and Theorem 2.4 (`interior_holder_laplacian`, `interior_holder_laplacian_ennreal`).
- [`HigherOrder.lean`](Papers/arxiv_2401_14638/HigherOrder.lean): Multidimensional Rolle interpolation via concave paraboloids (`paraboloid_rolle_interpolation`) and Corollary 2.11 (`interior_higher_order_laplacian` for finite $p$).
- [`LaplacianInterpolation.lean`](Papers/arxiv_2401_14638/LaplacianInterpolation.lean): Lemma 2.3 (`gradient_interpolation`, `gradient_interpolation_sup`) and `p ∈ [1, ∞] ∩ (n/2, ∞]` Corollary 2.11 (`interior_higher_order_laplacian_ennreal`).
- [`Aleksandrov.lean`](Papers/arxiv_2401_14638/Aleksandrov.lean): Lemma 3.7 (`aleksandrov_convex_estimate`, Section 3.2.2) and Lemma 3.8 (`measure_estimate_abp`, sliding-paraboloid ABP measure estimate).
- [`MeasureEstimates.lean`](Papers/arxiv_2401_14638/MeasureEstimates.lean): Lemma 3.9 (`localization_estimate`, `localization_estimate_large_grad`) and Corollary 3.10 (`localized_measure_estimate`).
- [`Covering.lean`](Papers/arxiv_2401_14638/Covering.lean): Dyadic cube decomposition of open subsets of the unit cube (`dyadic_decomposition_open_subset`) and Lemma 3.13 (`growing_ink_spots`, `growing_ink_spots_closed`).
- [`UniformlyElliptic.lean`](Papers/arxiv_2401_14638/UniformlyElliptic.lean): Lemma 3.11 (`diminish_distribution`), Lemma 3.12 (`weak_harnack_elliptic`), Lemma 3.6 (`diminish_osc_elliptic`), Lemma 3.5 (`holder_modulus_elliptic`), and Theorem 3.4 (`interior_holder_elliptic`).
- [`DegenerateMeasure.lean`](Papers/arxiv_2401_14638/DegenerateMeasure.lean): Lemma 4.3 (`measure_estimate_deg_large_grad`, `measure_estimate_deg_large_grad_literal_counterexample`), Lemma 4.4 (`localization_deg_small_grad`, `localization_deg_small_grad_explicit`, `localization_deg_small_grad_literal_counterexample`), and Lemma 4.2 (`measure_estimate_deg_one_twelfth`, `measure_estimate_deg`).
- [`Degenerate.lean`](Papers/arxiv_2401_14638/Degenerate.lean): Counterexample to the literal inequality in Theorem 4.1 (`interior_holder_deg_counterexample`) and the sharp repaired interior Hölder estimate (`interior_holder_deg`).

## Paper-to-Lean Index (`arXiv:2401.14638v2`)

| Paper Item | Source Label | Lean Declaration (`Papers.arxiv_2401_14638.*`) |
| --- | --- | --- |
| Lemma 2.1 | `lem:dim_osc0` | `diminish_osc_holder`, `diminish_osc_holder_pow` |
| Lemma 2.2 | `lem:holder_weight` | `holder_weight_equiv` |
| Lemma 2.3 | `lem:inter` | `gradient_interpolation`, `gradient_interpolation_sup` |
| Theorem 2.4 | `thm:int_hold_est` | `interior_holder_laplacian_ennreal`, `interior_holder_laplacian` |
| Lemma 2.5 | `thm:mvf` | `mean_value_property_ennreal`, `mean_value_property_ball_ennreal`, `mean_value_property`, `mean_value_property_ball` |
| Lemma 2.6 | `cor:wharnack` | `weak_harnack_laplacian_ennreal`, `weak_harnack_laplacian` |
| Lemma 2.7 | `lem:dim_osc` | `diminish_osc_laplacian_ennreal`, `diminish_osc_laplacian` |
| Lemma 2.8 | `cor:dim_osc` | `holder_modulus_laplacian_ennreal`, `holder_modulus_laplacian` |
| Corollary 2.11 | `cor:high_ord_est` | `interior_higher_order_laplacian_ennreal`, `interior_higher_order_laplacian` |
| Theorem 3.4 | `thm:ihe` | `interior_holder_elliptic` |
| Lemma 3.5 | `thm:h` | `holder_modulus_elliptic` |
| Lemma 3.6 | `lem:dim_osc2` | `diminish_osc_elliptic` |
| Lemma 3.7 | Section 3.2.2 (`main.tex:934`) | `aleksandrov_convex_estimate` |
| Lemma 3.8 | `lem:abp` | `measure_estimate_abp` |
| Lemma 3.9 | `lem:loc` | `localization_estimate` |
| Corollary 3.10 | `cor:mest` | `localized_measure_estimate` |
| Lemma 3.11 | `lem:dimdist` | `diminish_distribution` |
| Lemma 3.12 | `lem:wharnack` | `weak_harnack_elliptic` |
| Lemma 3.13 | `lem:grow_ink` | `growing_ink_spots`, `growing_ink_spots_closed` |
| Theorem 4.1 | `thm:int_hold_est_deg` | `interior_holder_deg_counterexample`, `interior_holder_deg` |
| Lemma 4.2 | `lem:abp_deg1` | `measure_estimate_deg_one_twelfth`, `measure_estimate_deg` |
| Lemma 4.3 | `lem:abp_deg2` | `measure_estimate_deg_large_grad_literal_counterexample`, `measure_estimate_deg_large_grad` |
| Lemma 4.4 | `lem:abp_deg3` | `localization_deg_small_grad_literal_counterexample`, `localization_deg_small_grad`, `localization_deg_small_grad_explicit` |

## Source & Attribution

- **Title**: *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations*
- **Author(s)**: Héctor A. Chang-Lara
- **Copyright**: Copyright © 2024 Héctor A. Chang-Lara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14638 (`arXiv:2401.14638v2`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Héctor A. Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations* (`arXiv:2401.14638v2`, `main.tex`).

### Theorem 4.1 (`thm:int_hold_est_deg`, `main.tex:1622–1634`)

#### Literal statement in the preprint

For $[\lambda, \Lambda] \subseteq (0, \infty)$ and $\gamma \ge 0$, Theorem 4.1 asserts the existence of $\alpha \in (0, 1)$ and $C \ge 1$ such that for every $u \in C^1(B_1) \cap C^2(\{|Du| > \gamma\} \cap B_1)$ and non-negative $f \in C(B_1)$ satisfying
$$
\mathcal{M}^-_{\lambda, \Lambda}(D^2 u) \le f \quad \text{and} \quad \mathcal{M}^+_{\lambda, \Lambda}(D^2 u) \ge -f \qquad \text{in } \{|Du| > \gamma\} \cap B_1,
$$
one has
$$
\sup_{r \in (0, 1)} r^{-\alpha} \operatorname{osc}_{B_r} u \le C \bigl(\operatorname{osc}_{B_1} u + \|f\|_{L^n(\{|Du| > \gamma\} \cap B_1)}\bigr).
$$

#### Counterexample

As stated without a $\gamma$ term on the right-hand side, the inequality fails for every $\gamma > 0$, $\alpha \in (0, 1)$, and $C \ge 1$. Fix $r_0 = \min(1/2, (2C)^{-1/\alpha}) \in (0, 1)$ and $\varepsilon = r_0 / (2\pi) > 0$, and take the smooth function
$$
u(x) = \gamma \varepsilon \sin(x_0 / \varepsilon), \qquad f \equiv 0.
$$
Then $|Du(x)| = \gamma |\cos(x_0 / \varepsilon)| \le \gamma$ everywhere on $B_1$, so $\{|Du| > \gamma\} \cap B_1 = \emptyset$ and the PDE inequalities hold vacuously, with $\|f\|_{L^n(\{|Du| > \gamma\} \cap B_1)} = 0$. Meanwhile $\operatorname{osc}_{B_1} u \le 2\gamma\varepsilon$ whereas $\operatorname{osc}_{B_{r_0}} u \ge 2\gamma\varepsilon$ (attained at $\pm (r_0 / 4) e_0 \in B_{r_0}$), yielding
$$
C \bigl(\operatorname{osc}_{B_1} u + \|f\|_{L^n(\{|Du| > \gamma\} \cap B_1)}\bigr) \le C \cdot 2\gamma\varepsilon < 2C \cdot 2\gamma\varepsilon \le r_0^{-\alpha} \operatorname{osc}_{B_{r_0}} u.
$$
This counterexample is formalized in `Papers.arxiv_2401_14638.interior_holder_deg_counterexample` ([`Degenerate.lean`](Papers/arxiv_2401_14638/Degenerate.lean)).

#### Sharp repair

Adding the gradient threshold $\gamma$ to the right-hand side restores the scale-invariant Imbert–Silvestre estimate [MR3500837]: there exist $\alpha \in (0, 1)$ and $C \ge 1$ (depending only on $n, \lambda, \Lambda$) such that for all $\gamma \ge 0$ and all $u, f$ as above,
$$
\sup_{r \in (0, 1)} r^{-\alpha} \operatorname{osc}_{B_r} u \le C \bigl(\operatorname{osc}_{B_1} u + \|f\|_{L^n(\{|Du| > \gamma\} \cap B_1)} + \gamma\bigr).
$$
This repaired theorem is proved in `Papers.arxiv_2401_14638.interior_holder_deg` ([`Degenerate.lean`](Papers/arxiv_2401_14638/Degenerate.lean)).

### Lemmas 4.3 (`lem:abp_deg2`, `main.tex:1667–1672`) and 4.4 (`lem:abp_deg3`, `main.tex:1701–1707`)

#### Literal statement vs. intended exact-touching condition

In both Lemma 4.3 and Lemma 4.4, the contact set is defined as $A^M_B = \bigcup_{y_0 \in B} \operatorname{argmin}(u - \varphi_{y_0}^M)$ (`main.tex:1663`), and the literal hypotheses assume $u \ge \varphi_0^1$ on $B_1$ together with $A_{\{0\}}^1 \cap R \neq \emptyset$ (for Lemma 4.3, where $R = \overline{B_{1-\mu}} \setminus B_\mu$) or $A_{\{0\}}^1 \cap \overline{B_\mu} \neq \emptyset$ (for Lemma 4.4, $\mu = 1/6$). However, because $\operatorname{argmin}(u - \varphi_0^1)$ is shift-invariant under adding constants to $u$, merely having $u \ge \varphi_0^1$ does not force the touching height $\inf_{B_1}(u - \varphi_0^1)$ to be $0$, as used in the proofs (`main.tex:1681–1683` and `1717–1722`) and when invoking these lemmas inside the proof of Lemma 4.2 (`main.tex:1665`).

#### Counterexamples to the literal wording

Taking $u(x) = \varphi_0^1(x) + 2 = -\tfrac{1}{2}|x|^2 + 2$ and $f \equiv 0$ on $B_1$ satisfies every literal hypothesis of both lemmas:
- $u \ge \varphi_0^1$ everywhere, and $u - \varphi_0^1 \equiv 2$ is constant on $B_1$, so $A_{\{0\}}^1 = B_1$, making both $A_{\{0\}}^1 \cap R$ (for any $\mu \in (0, 1/2)$) and $A_{\{0\}}^1 \cap \overline{B_{1/6}}$ nonempty.
- Since $D^2 u = -I$, $\mathcal{M}^-_{\lambda, \Lambda}(D^2 u) = -n\Lambda \le 0 = f$.
- Yet $u(x) > 3/2 > 1$ for all $x \in B_1$, so $\{u \le 1\} \cap B_1 = \emptyset$ has measure $0$ (violating Lemma 4.3), and for any $x_0 \in \partial B_{1/12}$, $2x_0 \in A_{\{x_0\}}^2$ satisfies $u(2x_0) = 2 - \tfrac{1}{72} > 1$, so $A_{\{x_0\}}^2 \not\subseteq \{u \le 1\} \cap \overline{B_{(1-\mu)/2}(x_0)}$ (violating Lemma 4.4).

These literal counterexamples are formalized under standard Lean axioms in `Papers.arxiv_2401_14638.measure_estimate_deg_large_grad_literal_counterexample` and `Papers.arxiv_2401_14638.localization_deg_small_grad_literal_counterexample` ([`DegenerateMeasure.lean`](Papers/arxiv_2401_14638/DegenerateMeasure.lean)).

#### Sharp repair

Adding the intended exact-touching condition $u(x_0) = \varphi_0^1(x_0)$ at the contact point $x_0 \in A_{\{0\}}^1$ (i.e., $\varphi_0^1$ touches $u$ from below at $x_0$ with zero gap) makes both lemmas valid as used in the proof of Lemma 4.2 (`measure_estimate_deg_one_twelfth`). These sharp repaired statements are proved in `Papers.arxiv_2401_14638.measure_estimate_deg_large_grad`, `Papers.arxiv_2401_14638.localization_deg_small_grad`, and `Papers.arxiv_2401_14638.localization_deg_small_grad_explicit` ([`DegenerateMeasure.lean`](Papers/arxiv_2401_14638/DegenerateMeasure.lean)).
