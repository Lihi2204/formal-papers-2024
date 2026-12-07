# Formalization of *Lorentzian anti-de Sitter plane* (`arXiv:2407.07172v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lorentzian anti-de Sitter plane* (`Лоренцева плоскость анти-де Ситтера`, Russian original)
- **Author(s)**: A. Z. Ali, Yu. L. Sachkov
- **Copyright**: Copyright © 2024 A. Z. Ali, Yu. L. Sachkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07172 (`arXiv:2407.07172v1`); arXiv math.DG (compiled source: `variantAli.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes A. Z. Ali and Yu. L. Sachkov, *"Lorentzian anti-de Sitter plane"* (`Лоренцева плоскость анти-де Ситтера`, Russian original, `arXiv:2407.07172v1`). Every mathematical definition, construction, calculation, classification, and theorem in Sections 1.1–1.18 and 2.1–2.18 of `variantAli.tex` is proved inside `namespace Papers.arxiv_2407_07172` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and zero unproved conjecture binders.

Four minor local discrepancies in the compiled preprint (missing absolute value in $C'$, non-invariance under $\theta_0$-translation and unnormalized arrival time in §1.10/§2.10, $\arcsin$ for $\arctan$ on $\partial_- C'$ in §1.11, and a sign slip in the $\theta_1 < 0$ length calculation in §2.14) are formally disproved by explicit counterexample theorems under standard Lean axioms and replaced by their exact repaired statements; see [Formalization Notes](#formalization-notes).

Visual plot sections (§1.13/§2.13 Wolfram Mathematica `Manipulate` script and figures, and §1.17/§2.17 `StreamPlot` phase portraits) have their underlying trajectory formulas and Killing vector fields formally verified (`math_formulas_eq_optCurve`, `hasDerivAt_adsTranslatePhi`, `hasDerivAt_adsBoost`), while rendering graphics carries no additional theorem obligation. Notably, the global flow of the Killing field $\hat{X}_3$—left open as an uncomputed trajectory in §1.18—is also constructed explicitly (`adsBoost`) as a future-causal Lorentzian isometry lifted from hyperbolic boosts on the ambient hyperboloid $H_1^2 \subset \mathbb{R}^3_2$.

### Coordinate Convention

Throughout the formalization, a point `q : ℝ × ℝ` represents $(\theta, \varphi)$, where $\theta = q.1$ is the spacelike coordinate and $\varphi = q.2$ is the timelike coordinate, matching the metric $d\theta^2 - \cosh^2\theta\,d\varphi^2$ and future time orientation $\partial_\varphi = (0, 1)$.

## Module Map & Section Correspondence

All declarations live in `namespace Papers.arxiv_2407_07172`, re-exported by `Papers/arxiv_2407_07172.lean`, and are stated on canonical Lorentzian and pseudo-Riemannian manifold carriers (`PaperLib.Geometry.Lorentzian.Distance`, `PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric`, `PaperLib.Geometry.PseudoRiemannian.Curvature`, and `TauCeti.Algebra.Lie.Sl2.Basic`):

| Module | Original Russian Sections (`variantAli.tex`) | Main Formalized Results |
| :--- | :--- | :--- |
| `Basic.lean` | §§1.1–1.4, §§2.1–2.4 (`Двумерное пространство анти-де Ситтера`, `Выражение метрики...`, `Постановка лоренцевой задачи...`, `Условия принципа максимума Понтрягина...`) | Hyperboloid covering `adsHyperboloidCoord` onto $H_1^2$, induced Lorentzian metric `adsMetric`, time orientation `adsTimeOrientation`, causality (`isLipCausalSpacetime_adsTimeOrientation`), orthonormal frame `adsFrame1`/`adsFrame2`, optimal control equivalence (`isLipFutureCausalCurveOn_iff_exists_admissibleControl`, `curveELength_eq_objectiveELength`), PMP Hamiltonian `pmpHam` and `IsPMPExtremalOn`. |
| `Extremals.lean` | §§1.5–1.7, §§2.5–2.7 (`Анормальные траектории`, `Нормальные траектории`, `Продолжение решения при t > π/2`) | Complete abnormal ($\nu = 0$) and normal ($\nu = -1$) maximality classifications, abnormal null curves `abnormalCurveNeg`/`abnormalCurvePos` and classification, first integral $\cosh\psi\cosh\theta = D \ge 1$, $D = 1$ case, global $C^\infty$ normal extremals `normalCurve`, piecewise $\arctan(\cosh\psi_0\tan t)$ continuation for all $t$, and unit-speed / reparametrized uniqueness (`normal_extremal_unique_unit_speed`, `normal_extremal_unique_reparam`). |
| `GeneralExtremals.lean` | §§1.6, 2.6 (`Нормальные траектории`, Case $D > 1$) | General Case $D > 1$ unit-speed normal extremal family (`generalNormalTheta`, `generalNormalPsi`, `generalNormalPhi`, `generalNormalCurve`) with arbitrary constants $(C_0, E_0)$ and sign $\varepsilon \in \{1, -1\}$, explicit $\arctan(D\tan(t + C_0)) + E_0$ formula (`generalNormalPhi_eq_arctan_tan`), PMP verification (`isPMPExtremalOn_generalNormalCurve`), and complete classification (`normal_extremal_case_D_gt_one`). |
| `ExponentialMap.lean` | §§1.8, 2.8 (`Экспоненциальное отображение и его свойства`) | Intermediate diffeomorphism `adsHalfXYDiffeomorph` ($A \simeq^\infty B$), global $C^\infty$ diffeomorphism `adsExpDiffeomorph` ($A' \simeq^\infty C'$), analytic inverse `adsExpInv` matching the piecewise $\tan$/$\arcsin$ formulas and L'Hôpital limits at $\varphi = \pi/2$, and Erratum 1 (`erratum_paperExpImage_counterexample`). |
| `Reachability.lean` | §§1.9–1.10, §§2.9–2.10 (`Множество достижимости из точки θ = 0, φ = 0`, `Область существования оптимальных траекторий`) | Constant-control trajectories, 1-form monotonicity barriers, exact reachable sets `reachableSet0` and `reachableSet q₀`, causal diamond compactness (`isCompact_lipCausalSegment_of_lt`) and sharp non-compactness at $(0, \pi)$, and Erratum 2 counterexamples and sharp repairs (`erratum_constControl_translation`, `erratum_paperReachableSet_counterexample`, `erratum_paperOptimalSet_omits_conj_and_shifted`, `erratum_sup_final_time_unnormalized`, `sup_final_time_lt_top_of_lower_bound`). |
| `KillingAndIsometry.lean` | §§1.16–1.18, §§2.16–2.18 (`Поля Киллинга`, `Фазовые портреты полей Киллинга`, `Как посчитать лоренцево расстояние между произвольными двумя точками`) | Equivalence of `adsMetric.IsKillingField` with the Lie-bracket equation and 3-equation frame PDE system, complete 3D classification (`isKillingField_iff_exists_unique_coords`, `finrank_adsKillingSubalgebra`), brackets of `killingX1`/`killingX2`/`killingX3`, explicit Lie algebra isomorphism `adsKillingEquivSl2` with $\mathfrak{sl}(2, \mathbb{R})$, global flows `adsTranslatePhi` and `adsBoost` as future-causal isometries, homogeneity (`isHomogeneousPseudoRiemannian_adsMetric`), and 4-case Killing-field isometry reduction `adsReduceToOrigin` (`adsReduceToOrigin_four_cases`, `dist_eq_dist_origin_adsReduceToOrigin`). |
| `OptimalSynthesis.lean` | §§1.11–1.13, §§2.11–2.13 (`Оптимальный синтез на нижней границе области C'`, `Оптимальный синтез в области C'`, `Программа для Wolfram Mathematica...`) | Lower boundary $\partial_- C'$ zero-length synthesis (`dist_lowerBoundary`), Erratum 3 (`erratum_lowerBoundary_arcsin_false`), global reverse Cauchy–Schwarz barrier $T(\theta, \varphi) = \arccos(\cosh\theta\cos\varphi)$ (`curveELength_le_of_le_upperBoundary`), exact distance and optimal synthesis in $C'$ (`dist_eq_of_mem_expImage`), Mathematica formula verification (`math_formulas_eq_optCurve`), and unit-speed uniqueness (`optCurve_unique_unit_speed`). |
| `GlobalDistance.lean` | §§1.10–1.11, 1.14–1.15, 2.10–2.11, 2.14–2.15 (`Точки выше верхней границы C'`, `Точки верхней границы C'`, global synthesis) | 3-segment diverging-length curves and infinite distance above $\partial_+ C'$ (`dist_eq_top_of_above_upperBoundary`, `not_exists_optimal_curve_above_upperBoundary`), Erratum 4 (`erratum_aboveUpper_neg_theta_length`), distance $\pi$ on $\partial_+ C'$ (`dist_eq_pi_of_upperBoundary`), continuum of maximizers to $(0, \pi)$ (`optimal_continuum_zero_pi`), non-existence of PMP extremals and optimal causal curves on $\partial_+ C' \setminus \{(0, \pi)\}$ (`not_exists_pmpExtremal_upperBoundary_ne_zero`, `not_exists_optimal_curve_upperBoundary_ne_zero`), unified 5-region distance classifications (`dist_ads_classification_origin`, `dist_ads_classification`), repaired §1.10 optimal existence characterization (`adsReduceToOrigin_mem_expImage_iff`, `exists_optimal_curve_iff_mem_optimalExistenceSet`, `erratum_paperOptimalSet_optimal_curve_counterexample`), and §1.11 lower-boundary confinement (`trajectory_mem_lowerBoundarySet_of_endpoint`). |

## Formalization Notes

This file records four minor mathematical discrepancies identified in the compiled LaTeX source `variantAli.tex` of A. Z. Ali and Yu. L. Sachkov, *"Lorentzian anti-de Sitter plane"* (`arXiv:2407.07172v1`). Each item is paired with a compiling counterexample theorem under standard Lean axioms and a sharp repaired formalization in `Papers/arxiv_2407_07172/`.

---

### 1. Missing absolute value $|\theta|$ in the exponential image $C'$ (§1.8, §2.8)

- **Source location**: `variantAli.tex:299`, `variantAli.tex:1288`, `variantAli.tex:1329` (`arXiv:2407.07172v1`).
- **Compiled statement**: The image of $A' = \mathbb{R} \times (0, \pi)$ under the exponential map $\operatorname{Exp}$ is written as
  $$C' = \{(\theta, \varphi) \in \mathbb{R}^2 : \arctan(\sinh \theta) < \varphi < \pi - \arctan(\sinh \theta)\},$$
  omitting the absolute value $|\theta|$ (whereas later sections such as §1.9, §1.14, §1.15, and the §2.13 Mathematica script use $\arctan(\sinh|\theta|)$ and $\pi - \arctan(\sinh|\theta|)$).
- **Discrepancy**: For negative $\theta$, $\arctan(\sinh \theta) < 0$, so points with $\varphi \le 0$ such as $(-1, 0)$ satisfy the literal inequality $\arctan(\sinh(-1)) < 0 < \pi - \arctan(\sinh(-1))$, yet every point in $\operatorname{Exp}(A')$ has $\varphi > \arctan(\sinh|\theta|) \ge 0$.
- **Counterexample theorem**: `Papers.arxiv_2407_07172.erratum_paperExpImage_counterexample` (`Papers/arxiv_2407_07172/ExponentialMap.lean`) proves `(-1, 0) ∈ paperExpImage`, `(-1, 0) ∉ expImage`, and `∀ p ∈ expParamDomain, normalCurve p.1 p.2 ≠ (-1, 0)`.
- **Sharp repair**: `Papers.arxiv_2407_07172.expImage` uses $|\theta|$:
  $$C' = \{(\theta, \varphi) \in \mathbb{R}^2 : \arctan(\sinh|\theta|) < \varphi < \pi - \arctan(\sinh|\theta|)\},$$
  and `Papers.arxiv_2407_07172.adsExpDiffeomorph` proves that $\operatorname{Exp} : A' \to C'$ is a smooth diffeomorphism onto this corrected domain.

---

### 2. Non-invariance under $\theta_0$-translation, omission of $(0, \pi)$, and unnormalized arrival times (§1.10, §2.10)

- **Source location**: `variantAli.tex:310–313`, `variantAli.tex:1448–1492` (`arXiv:2407.07172v1`).
- **Compiled statements**:
  1. For constant controls $(u_1, u_2) \in U$ with $u_2 \ne 0$ starting from $q_0 = (\theta_0, \varphi_0)$, line 1453 gives $\varphi(t) = \frac{u_1}{u_2}\arctan(\sinh(u_2 t)) + \varphi_0$, and lines 1458–1474 deduce by translation invariance in $\theta_0$ that the reachable set is $V_{q_0} = \{(\theta, \varphi) : \varphi \ge \varphi_0 + \arctan(\sinh|\theta - \theta_0|)\}$ and the optimal existence region is
     $$\mathcal{B}_{q_0} = \{(\theta, \varphi) : \varphi_0 + \arctan(\sinh|\theta - \theta_0|) \le \varphi < \varphi_0 + \pi - \arctan(\sinh|\theta - \theta_0|)\}.$$
  2. Even for $q_0 = (0, 0)$, the strict upper inequality omits the conjugate point $(0, \pi)$, which admits a continuum of optimal trajectories (§1.15).
  3. Line 1490 asserts $\sup\{t_1 > 0 : \exists \text{ trajectory of (1)–(2) from } q_0 \text{ to } q_1\} < +\infty$ over all admissible controls $u \in U$ without fixing a positive lower bound on $u_1$ (line 1492 also contains the coordinate typo $\dot\theta = u_1 / \cosh\theta$ for $\dot\varphi = u_1 / \cosh\theta$).
- **Discrepancy**: Because the metric $d\theta^2 - \cosh^2\theta\,d\varphi^2$ depends on $\theta$, translations in $\theta$ are not isometries. Integrating $\dot\varphi = u_1 / \cosh(\theta_0 + u_2 t)$ gives $\varphi_0 + \frac{u_1}{u_2}(\arctan(\sinh(\theta_0 + u_2 t)) - \arctan(\sinh \theta_0))$. Consequently, both inclusions between the literal $V_{q_0}$ and the true causal future fail when $\theta_0 \ne 0$. Furthermore, because the control cone $U$ is positively homogeneous ($u \in U \implies \lambda u \in U$ for every $\lambda > 0$), reparametrizing any curve stretches $t_1$ arbitrarily without bound unless $u_1$ is bounded below (for instance, $u_1 = 1$ or unit-speed $u_1^2 - u_2^2 = 1$).
- **Counterexample theorems** (`Papers/arxiv_2407_07172/Reachability.lean` and `Papers/arxiv_2407_07172/GlobalDistance.lean`):
  - `Papers.arxiv_2407_07172.erratum_constControl_translation` (at $q_0 = (1, 0)$, $u = (1, 1)$, $t = 1$);
  - `Papers.arxiv_2407_07172.erratum_paperReachableSet_counterexample` (showing at $q_0 = (1, 0)$ that $q_1 = (2, \arctan(\sinh 2) - \arctan(\sinh 1))$ is causally reachable yet outside `paperReachableSet (1, 0)`, while $q_2 = (-1, \arctan(\sinh 2))$ lies in `paperReachableSet (1, 0)` yet is not causally reachable);
  - `Papers.arxiv_2407_07172.erratum_paperOptimalSet_omits_conj_and_shifted` and `Papers.arxiv_2407_07172.erratum_paperOptimalSet_optimal_curve_counterexample` (showing directly at the level of optimal future-causal curves that $q_1 \notin \text{paperOptimalSet}(1, 0)$ admits an optimal curve, $q_2 \in \text{paperOptimalSet}(1, 0)$ admits no optimal curve, and $(0, \pi) \notin \text{paperOptimalSet}(0, 0)$ admits an optimal curve);
  - `Papers.arxiv_2407_07172.erratum_sup_final_time_unnormalized` (showing $\sup t_1 = +\infty$ from $(0, 0)$ to $(0, 1)$ over unnormalized $u \in U$).
- **Sharp repairs**:
  - `Papers.arxiv_2407_07172.mem_reachableSet_iff_lipCausalLe` proves the exact reachable set
    $$V_{q_0} = \{(\theta, \varphi) \in \mathbb{R}^2 : \varphi - \varphi_0 \ge |\arctan(\sinh\theta) - \arctan(\sinh\theta_0)|\};$$
  - `Papers.arxiv_2407_07172.adsReduceToOrigin_mem_expImage_iff`, `Papers.arxiv_2407_07172.adsReduceToOrigin_mem_optimalExistenceSet_iff`, and `Papers.arxiv_2407_07172.exists_optimal_curve_iff_mem_optimalExistenceSet` (`GlobalDistance.lean`) prove that for every $q_0 \ne q_1$, an optimal locally Lipschitz future-causal trajectory from $q_0$ to $q_1$ exists if and only if $q_1 \in \text{optimalExistenceSet}(q_0)$ (with upper boundary $\varphi_0 + \pi - |\arctan(\sinh\theta) + \arctan(\sinh\theta_0)|$ together with the conjugate point $(-\theta_0, \varphi_0 + \pi)$);
  - `Papers.arxiv_2407_07172.isCompact_lipCausalSegment_of_lt` proves compactness of $V_{q_0} \cap V_{q_1}^-$ strictly below this upper boundary (and `not_isCompact_lipCausalSegment_zero_pi` shows non-compactness at $(0, \pi)$);
  - `Papers.arxiv_2407_07172.sup_final_time_lt_top_of_lower_bound` proves finiteness of $\sup (t_1 - t_0)$ under any uniform lower bound $u_1 \ge c > 0$ on compact diamonds.

---

### 3. $\arcsin(\sinh\theta)$ in place of $\arctan(\sinh|\theta|)$ on the lower boundary $\partial_- C'$ (§1.11)

- **Source location**: `variantAli.tex:317`, `variantAli.tex:320`, `variantAli.tex:324` (`arXiv:2407.07172v1`).
- **Compiled statement**: The lower boundary of $C'$ and its abnormal trajectories are written with $\varphi_1 = \arcsin(\sinh\theta_1)$ and $\varphi(t) = \pm\arcsin(\sinh(\pm t))$, with claimed Lorentzian length $0$ (line 327).
- **Discrepancy**: The abnormal trajectories computed in §1.5/§2.5 satisfy $\varphi(t) = \arctan(\sinh|t|)$, not $\arcsin(\sinh t)$. Even inside the domain $|\sinh\theta_1| < 1$ where $\arcsin(\sinh\theta_1)$ is real-valued, for $\theta_1 = 1/2$ we have $0 < \arctan(\sinh(1/2)) < \arcsin(\sinh(1/2)) < \pi - \arctan(\sinh(1/2))$, so $(1/2, \arcsin(\sinh(1/2)))$ lies strictly in the interior of $C'$, has strictly positive Lorentzian distance from $(0, 0)$, and the curve $t \mapsto (t, \arcsin(\sinh t))$ on $[0, 1/2]$ has strictly positive Lorentzian length.
- **Counterexample theorem**: `Papers.arxiv_2407_07172.erratum_lowerBoundary_arcsin_false` (`Papers/arxiv_2407_07172/OptimalSynthesis.lean`).
- **Sharp repair**: `Papers.arxiv_2407_07172.lowerBoundarySet` uses $\varphi = \arctan(\sinh|\theta|)$, and `Papers.arxiv_2407_07172.dist_lowerBoundary`, `Papers.arxiv_2407_07172.exists_abnormal_lowerBoundary`, and `Papers.arxiv_2407_07172.trajectory_mem_lowerBoundarySet_of_endpoint` prove that the Lorentzian distance on $\partial_- C'$ is $0$, attained by the abnormal curves `lowerBoundaryCurvePos` / `lowerBoundaryCurveNeg`, and every causal trajectory to $\partial_- C'$ remains confined to $\partial_- C'$.

---

### 4. Sign error in the $\theta_1 < 0$ three-segment length formula above $\partial_+ C'$ (§2.14)

- **Source location**: `variantAli.tex:1652`, `variantAli.tex:1661–1673` (and minor typo `+ \arctg(\sh(\theta_1))` for $\theta_1 = 0$ at `variantAli.tex:1700`) (`arXiv:2407.07172v1`).
- **Compiled statement**: For $\theta_1 < 0$, line 1652 writes the vertical segment ($t \in [\alpha, t_2]$, starting from $\varphi(\alpha) = -\arctan(\sinh(-\alpha))$) as $\varphi(t) = \frac{t}{\cosh(-\alpha)} + \frac{\alpha}{\cosh(-\alpha)} - \arctan(\sinh(-\alpha))$, which fails to match the initial value at $t = \alpha$ by $+\frac{2\alpha}{\cosh\alpha}$ and propagates into lines 1661–1673 as a spurious $-2\alpha/\cosh\alpha$ term in
  $$L(\alpha) = \Bigl[-2\frac{\alpha}{\cosh\alpha} - 2\arctan(\sinh\alpha) + \varphi_1 - \arctan(\sinh\theta_1)\Bigr]\cosh\alpha.$$
- **Discrepancy**: Integrating $\dot\varphi = 1/\cosh(-\alpha)$ from $t = \alpha$ gives $\varphi(t) = \frac{t - \alpha}{\cosh\alpha} + \arctan(\sinh\alpha)$, so the true duration $t_2 - \alpha$ of the vertical segment is
  $$L(\alpha) = \bigl(-2\arctan(\sinh\alpha) + \varphi_1 - \arctan(\sinh\theta_1)\bigr)\cosh\alpha$$
  (without the $-2\alpha/\cosh\alpha$ term; the limit as $\alpha \to +\infty$ remains $+\infty$).
- **Counterexample theorem**: `Papers.arxiv_2407_07172.erratum_aboveUpper_neg_theta_length` (`Papers/arxiv_2407_07172/GlobalDistance.lean`) exhibits the initial-value mismatch and strict inequality `paperAboveUpperLength (-1/2, 4) 1 < aboveUpperLength (-1/2, 4) 1` together with the repaired identity for all $\theta_1 < 0$.
- **Sharp repair**: `Papers.arxiv_2407_07172.aboveUpperLength`, `Papers.arxiv_2407_07172.curveELength_aboveUpperCurve`, and `Papers.arxiv_2407_07172.dist_eq_top_of_above_upperBoundary` establish the exact length formula and infinite Lorentzian distance for all points strictly above $\partial_+ C'$.
