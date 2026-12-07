# `arxiv-2405.01123` — Global Implicit Function Theorems for Set-Valued Inclusions and Parametric Vector Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amos Uderzo, *"On some global implicit function theorems for set-valued
inclusions with applications to parametric vector optimization"* (`arXiv:2405.01123v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems or conditional conjecture hypotheses. Every declaration resides inside
`namespace Papers.arxiv_2405_01123`.

## Formalization Notes

Source formalized: Amos Uderzo, *"On some global implicit function theorems for set-valued
inclusions with applications to parametric vector optimization"*, `arXiv:2405.01123v1`
(`Zasl65b.tex`).

All items below concern minor edge-case hypotheses or display formulas in `arXiv:2405.01123v1` and
are accompanied by compiling Lean 4 counterexamples and sharp amended statements in
`namespace Papers.arxiv_2405_01123` under standard Lean axioms.

---

### 1. Finite-Excess Requirement in Remark 4

- **Source location**: `Zasl65b.tex`, Section 2, Remark 4
  (`\label{rem:unexCincrprop}`, lines 459–479).
- **Note**: Remark 4 observes that if $\mathcal{G} : X \rightrightarrows Y$ is
  metrically $C$-increasing at $x_0$ with parameters $(\alpha, \delta)$ ($\alpha > 1$) and
  $\mathcal{G}(x_0) \not\subseteq C$, then for every $r \in (0, \delta]$ a witness $u \in
  \mathrm{B}[x_0; r]$ satisfying $\mathrm{B}[\mathcal{G}(u); \alpha r] \subseteq
  \mathrm{B}[\mathcal{G}(x_0) + C; r]$ must satisfy $u \neq x_0$. The proof on lines 472–477 deduces
  $\alpha \le 1$ by cancelling $\mathrm{exc}(\mathcal{G}(x_0); C)$ from both sides of
  $$\mathrm{exc}(\mathcal{G}(x_0); C) + \alpha r \le \mathrm{exc}(\mathcal{G}(x_0); C) + r.$$
  When $\mathrm{exc}(\mathcal{G}(x_0); C) = +\infty$, this cancellation is invalid: on $X = Y =
  \mathbb{R}^2$ with $C = \mathbb{R}^2_+$ and constant nonempty closed-valued $\mathcal{G}(x) =
  -\mathbb{R}^2_+$, one has $\mathcal{G}(x_0) \not\subseteq C$ and $\mathcal{G}(x_0) + C =
  \mathbb{R}^2$, so $u = x_0$ satisfies $\mathrm{B}[\mathcal{G}(x_0); \alpha r] = \mathrm{B}[
  -\mathbb{R}^2_+; \alpha r] \subseteq \mathbb{R}^2 = \mathrm{B}[\mathcal{G}(x_0) + C; r]$ for every
  $\alpha > 1$ and $r > 0$.
- **Compiling counterexample**: `Papers.arxiv_2405_01123.exists_self_witness_coneIncreasing_of_excess_eq_top`
  in `Papers/arxiv_2405_01123/ConeIncrease.lean`.
- **Adjusted formulation and downstream impact**: Adding `Metric.hausdorffESemidist (G x₀) C ≠ ⊤` restores
  strict witness displacement (`Papers.arxiv_2405_01123.ne_of_isConeIncreasingWithAt_of_not_subset`
  in `ConeIncrease.lean`). Because Ekeland's variational principle only requires the Caristi step at
  points of finite merit (`exists_eq_zero_and_edist_le_of_forall_lt_top` in `Preliminaries.lean`),
  all global solvability propositions in Sections 3 and 4 hold without any extra hypotheses.

---

### 2. Separation Axiom in Paracompactness for Theorems 3.4 and 3.8

- **Source location**: `Zasl65b.tex`, Section 3.1, lines
  877–881 and Theorem 3.4 (`\label{thm:gloimpfun}`, lines 891–920); Section 3.2, Theorem 3.8
  (`\label{thm:congloimpfun}`, lines 1442–1476).
- **Note**: Lines 877–881 define a topological space $(P, \tau)$ to be paracompact
  solely via locally finite open refinements of open covers, without requiring Hausdorff or $R_1$
  separation (`ParacompactSpace P` in `Mathlib`). Both Theorem 3.4 and Theorem 3.8 then invoke
  Michael's continuous selection theorem (`[15, Mich56]`, Theorem $3.2''$), which defines
  paracompact spaces to be Hausdorff (and holds more generally whenever `[ParacompactSpace P]` is
  paired with `[R1Space P]`, yielding `NormalSpace P` via Dieudonné's theorem). On the finite
  three-point space $P = \{\mathrm{left}, \mathrm{right}, \mathrm{apex}\}$ with open sets
  $\varnothing, \{\mathrm{apex}\}, \{\mathrm{left}, \mathrm{apex}\}, \{\mathrm{right},
  \mathrm{apex}\}, P$ (compact, hence cover-paracompact, but not $R_1$), setting $X = Y =
  \mathbb{R}$, $C = [0, \infty)$, $\mathcal{R}(p) = \mathbb{R}$, $\mathcal{F}(\mathrm{left}, x) =
  \{\min(2(x - 1), 0)\}$, $\mathcal{F}(\mathrm{right}, x) = \{\min(2(-x - 1), 0)\}$, and
  $\mathcal{F}(\mathrm{apex}, x) = \{0\}$ satisfies all standing and local hypotheses of Theorems
  3.4 and 3.8 (with solution sets $[1, \infty)$, $(-\infty, -1]$, and $\mathbb{R}$), yet any
  continuous function $s : P \to \mathbb{R}$ must be constant and therefore cannot select from
  $[1, \infty)$ and $(-\infty, -1]$ simultaneously.
- **Compiling counterexamples**:
  - `Papers.arxiv_2405_01123.exists_nonR1_paracompact_counterexample_svi` in
    `Papers/arxiv_2405_01123/Unconstrained.lean`.
  - `Papers.arxiv_2405_01123.exists_nonR1_paracompact_counterexample_csvi` in
    `Papers/arxiv_2405_01123/Constrained.lean`.
- **Adjusted formulation and contrast with Section 4**: Pairing `[ParacompactSpace P]` with `[R1Space P]`
  yields `exists_continuous_selection_svi` and `exists_continuous_selection_csvi` (while
  `lowerHemicontinuous_sviSol` and `lowerHemicontinuous_csviSol` hold on arbitrary topological
  spaces without separation or paracompactness). Notably, in Section 4 (Theorem 4.4), pointedness of $C$ together with uniform continuity of $f(\cdot, x)$
  and joint upper/lower hemicontinuity of $\mathcal{R}$ into Euclidean space allows factoring the
  problem through a separable pseudometrizable range space, so
  `Papers.arxiv_2405_01123.exists_continuous_selection_ieSol` and `continuous_idealValue` in
  `IdealStability.lean` hold over arbitrary topological spaces $P$ without requiring `[R1Space P]`.

---

### 3. Perturbed vs. Unperturbed Cone-Increase Constant in Example 3.5 (`Zasl65b.tex`, line 1069)

- **Source location**: `Zasl65b.tex`, Section 3.1, Example
  3.5, lines 1067–1070.
- **Note**: For the concrete nonlinear planar system $\mathcal{F}(p, x) = 3 O_p x +
  h(x) + \mathcal{H}_L(x)$ with $h(x) = (-1 - |x_1|/4, -1 - |x_2|/4)^\top$ and $\mathcal{H}_L(x) =
  [-1/4, 1/4] x$, line 1069 writes $\alpha_{\mathcal{F}, \mathbb{R}^2_+} = \frac{3}{\sqrt{2}} + 1$
  before introducing $h$ and $\mathcal{H}_L$ on lines 1071–1086. The value $\frac{3}{\sqrt{2}} + 1$
  is the exact increase constant $\sigma_M$ of the unperturbed linear term $M(p) x = 3 O_p x$; for
  the full perturbed mapping $\mathcal{F}$, evaluating at $p = 0$ and $x = (1/10, 1/10)$ gives
  $\mathcal{F}(0, x) \not\subseteq \mathbb{R}^2_+$ and
  $$\alpha_{\mathcal{F}, \mathbb{R}^2_+} \le \mathrm{inc}(\mathcal{F}(0, \cdot); \mathbb{R}^2_+;
  (1/10, 1/10)) \le \frac{5}{2\sqrt{2}} + 1 < \frac{3}{\sqrt{2}} + 1.$$
- **Compiling counterexample**:
  `Papers.arxiv_2405_01123.globalIncreaseConst_planarRotNonlinearFan_lt_unperturbed` in
  `Papers/arxiv_2405_01123/Unconstrained.lean`.
- **Formalization**: Applying the additive Lipschitz perturbation bound of Proposition 2.4 with $\ell_h + \ell_{\mathcal{H}_L} \le \frac{1}{4} + \frac{1}{4} =
  \frac{1}{2} < 1 - (\frac{3}{\sqrt{2}} + 1)^{-1}$ gives the sharp lower bound
  $1 < \frac{1}{2}(\frac{3}{\sqrt{2}} + 1) \le \alpha_{\mathcal{F}, \mathbb{R}^2_+}$, so Theorem 3.4
  and the explicit continuous selection $s(p) = (\cos(\frac{\pi}{4} - p), \sin(\frac{\pi}{4} - p))$
  hold unchanged (`matrixLinearMinIncrease_planarRotMatrix_eq`,
  `half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan`, and
  `mem_sviSol_planarRotSelection` in `Unconstrained.lean`).

---

### 4. Transposed Non-Origin Vertex Branches in Example 4.2 (`Zasl65b.tex`, lines 1752–1759)

- **Source location**: `Zasl65b.tex`, Section 4, Example
  4.2, lines 1751–1760.
- **Note**: For $f(p, x) = O_p x$ on the unit simplex $T = \{(x_1, x_2) \in
  \mathbb{R}^2: x_1 \ge 0,\, x_2 \ge 0,\, x_1 + x_2 \le 1\}$ ordered by $\mathbb{R}^2_+$, lines
  1752–1759 display $\mathcal{IE}(p) = \{(1, 0)\}$ for $p \in [\frac{\pi}{2}, \frac{3\pi}{4}]$ and
  $\mathcal{IE}(p) = \{(0, 1)\}$ for $p \in [\frac{5\pi}{4}, \frac{3\pi}{2}]$. Under the rotation
  matrix $O_p = \begin{pmatrix} \cos p & -\sin p \\ \sin p & \cos p \end{pmatrix}$ specified on
  lines 1741–1745, evaluating at $p = \frac{\pi}{2}$ gives $O_{\pi/2}(1, 0) = (0, 1)$ and
  $O_{\pi/2}(0, 1) = (-1, 0)$, so $(0, 1)$ is the unique $\mathbb{R}^2_+$-ideal efficient point on
  $T$ across $[\frac{\pi}{2}, \frac{3\pi}{4}]$, while at $p = \frac{3\pi}{2}$ one has
  $O_{3\pi/2}(1, 0) = (0, -1)$ and $O_{3\pi/2}(0, 1) = (1, 0)$, so $(1, 0)$ is the unique ideal
  efficient point across $[\frac{5\pi}{4}, \frac{3\pi}{2}]$.
- **Compiling counterexample**:
  `Papers.arxiv_2405_01123.ieSol_rotSimplexObj_at_pi_div_two_and_three_pi_div_two` in
  `Papers/arxiv_2405_01123/SimplexRotation.lean`.
- **Formalization**: `Papers.arxiv_2405_01123.ieSol_rotSimplexObj_eq` in `SimplexRotation.lean`
  establishes the complete piecewise formula across $[0, 2\pi]$ (`{(0, 0)}` on $\{0, 2\pi\}$,
  `{(0, 1)}` on $[\frac{\pi}{2}, \frac{3\pi}{4}]$, `{(1, 0)}` on $[\frac{5\pi}{4}, \frac{3\pi}{2}]$,
  and $\varnothing$ otherwise), confirming `not_forall_nonempty_ieSol_rotSimplexObj` (failure of
  global ideal solvability when $\ell_f = 1 > \frac{1}{\sqrt{2}} = \underline{\alpha}_{f,
  \mathbb{R}^2_+, \mathcal{R}} - 1$).

## Source & Attribution

- **Title**: *On some global implicit function theorems for set-valued inclusions with applications to parametric vector optimization*
- **Author(s)**: Amos Uderzo
- **Copyright**: Copyright © 2024 Amos Uderzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01123 (`arXiv:2405.01123v1`, formalized from `arXiv:2405.01123v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given a topological parameter space $P$, a complete metric (or Banach) state space $X$, a real
normed target space $Y$, a cone-valued multifunction $\mathcal{C} : P \rightrightarrows Y$, an
objective multifunction $\mathcal{F} : P \times X \rightrightarrows Y$, and (in the constrained
setting) a feasible-set multifunction $\mathcal{R} : P \rightrightarrows X$, the paper studies
global solvability, quantitative distance-to-solution error bounds, and global continuous implicit
selections for:

1. **Unconstrained parameterized set-valued inclusions `(SVI_p)`**: find $x \in X$ such that
   $\mathcal{F}(p, x) \subseteq \mathcal{C}(p)$, with solution multifunction `sviSol`.
2. **Constrained parameterized set-valued inclusions `(CSVI_p)`**: find $x \in \mathcal{R}(p)$ such
   that $\mathcal{F}(p, x) \subseteq \mathcal{C}(p)$, with solution multifunction `csviSol`.
3. **Parametric finite-dimensional vector optimization `(VOP_p)`**: find global ideal efficient
   points $x \in \mathcal{R}(p)$ satisfying $f(p, \mathcal{R}(p)) - f(p, x) \subseteq
   \mathcal{C}(p)$, with solution multifunction `ieSol` and single-valued ideal value mapping
   `idealValue`.

Global solvability and quantitative error bounds are established by minimizing extended-real excess
and penalized distance-plus-excess merit functions satisfying a Caristi-type decrease step derived
from the metric cone-increase property (`IsConeIncreasingWithAt`, `exactConeIncreaseBound`) and
Menger metric segments (`Metric.IsMengerConvex`), invoking Ekeland's variational principle. Global
continuous implicit functions are then constructed from lower hemicontinuity, closedness, and
convexity of solution sets via Michael's continuous selection theorem (and, for pointed-cone vector
optimization in Section 4, via a continuous factorization into a separable pseudometrizable space
that removes separation and paracompactness requirements on $P$).

## Module Map

- `Papers/arxiv_2405_01123.lean`: Top-level umbrella re-exporting all seven modules below.
- `Papers/arxiv_2405_01123/Preliminaries.lean` (Section 2, first part): Proper nontrivial closed
  convex cones and pointed cones (`IsProperNontrivialCone`, `IsPointedCone`, `nonnegOrthant`),
  cone-translation invariance and Hahn-Banach radial enlargement growth for directed Hausdorff
  semidistance `Metric.hausdorffESemidist` (`hausdorffESemidist_add_cone_eq`,
  `hausdorffESemidist_cthickening_cone_eq`), Caristi-type conditions and Ekeland error bounds
  (`IsCaristiWith`, `exists_eq_zero_and_edist_le_of_isCaristiWith`), and semicontinuity / Lipschitz
  laws for excess and distance (`lowerSemicontinuousAt_hausdorffESemidist`,
  `upperSemicontinuousAt_hausdorffESemidist`,
  `dist_toReal_hausdorffESemidist_le_of_isSetLipschitzWith`,
  `upperSemicontinuousAt_infEDist_of_lowerHemicontinuousAt`).
- `Papers/arxiv_2405_01123/ConeIncrease.lean` (Section 2, second part, & cone concavity): Metric
  `C`-increase property and exact bound of `C`-increase (`IsConeIncreasingWithAt`,
  `IsConeIncreasingAt`, `exactConeIncreaseBound`), strict witness displacement under finite excess
  (`ne_of_isConeIncreasingWithAt_of_not_subset`) and an infinite-excess self-witness counterexample
  (`exists_self_witness_coneIncreasing_of_excess_eq_top`), rescaled orthogonal and planar rotation
  mappings (`exactConeIncreaseBound_orthogonal_eq`, `isConeIncreasing_rescaledRotation`,
  `exactConeIncreaseBound_rot2Matrix_eq`), the unbounded minimum-coordinate level multifunction
  (`minCoordLevel`, `isConeIncreasing_minCoordLevel`), Lipschitz additive perturbation stability
  (`exactConeIncreaseBound_add_ge_of_isSetLipschitzWith`), and set-valued `C`-concavity
  (`IsConeConcaveOn`, `IsConeConcave`).
- `Papers/arxiv_2405_01123/Unconstrained.lean` (Section 3.1): Unconstrained solution mapping and
  merit function (`sviSol`, `sviMerit`, `globalIncreaseConst`), global solvability and error bounds
  (`global_solvability_svi`, `infDist_sviSol_le_of_ne_top`), quantitative Lipschitz lower
  semicontinuity recovery (`exists_lipschitz_lsc_sviSol`), compactly generated operator and matrix
  fans (`compactFan`, `matrixFan`, `fanLipConst`), closedness, convexity, and lower hemicontinuity
  (`isClosed_sviSol`, `convex_sviSol`, `lowerHemicontinuous_sviSol`), global implicit functions on
  paracompact `R₁` spaces (`exists_continuous_selection_svi`) alongside a 3-point non-`R₁`
  paracompact counterexample (`exists_nonR1_paracompact_counterexample_svi`), and the
  matrix-plus-nonlinear-plus-fan class and explicit planar rescaled-rotation example
  (`exists_continuous_selection_matrixNonlinearFan`, `planarRotSelection`,
  `mem_sviSol_planarRotSelection`, `half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan`,
  `globalIncreaseConst_planarRotNonlinearFan_lt_unperturbed`).
- `Papers/arxiv_2405_01123/Constrained.lean` (Section 3.2): Constrained solution mapping (`csviSol`)
  on canonical proximinal constraint sets (`NormedSpace.IsProximinal`), Menger-segment strict
  distance decrease (`exists_infDist_eq_sub_dist_of_isProximinal`), constrained global solvability
  and error bounds requiring Hausdorff Lipschitz continuity strictly on `(R p)ᶜ`
  (`global_solvability_csvi_of_le`, `nonempty_csviSol`, `global_solvability_csvi`,
  `infDist_csviSol_le_of_ne_top`), constrained global implicit functions
  (`lowerHemicontinuous_csviSol`, `exists_continuous_selection_csvi`), a 3-point non-`R₁`
  paracompact counterexample (`exists_nonR1_paracompact_counterexample_csvi`), and a
  non-degenerate moving-constraint witness (`exists_moving_constraint_csvi_witness`).
- `Papers/arxiv_2405_01123/VectorOptimization.lean` (Section 4, first part): Parametric vector
  optimization `(VOP_p)`, cone preorder (`coneLe`), ideal efficient solutions (`ieSol`), objective
  difference multifunction (`vopMap`), single-valued ideal value (`idealValueSet`, `idealValue`,
  `eq_of_mem_ieSol`), metric `C`-decrease (`IsConeDecreasingWithAt`, `exactConeDecreaseBound`,
  `vopDecreaseConst`), global ideal solvability and error bounds (`nonempty_ieSol`,
  `global_ideal_solvability`, `infDist_ieSol_le`), and vector `C`-convexity (`IsConeConvex`,
  `isConeConcave_vopMap_of_isConeConvex`).
- `Papers/arxiv_2405_01123/SimplexRotation.lean` (Section 4, rotating-simplex example): Planar
  rotation objective `rotSimplexObj` on `unitSimplex2` over `[0, 2π]`, complete piecewise formula
  for `ieSol` (`ieSol_rotSimplexObj_eq`), verification of the transposed non-origin vertex intervals
  (`ieSol_rotSimplexObj_at_pi_div_two_and_three_pi_div_two`), failure of global ideal solvability
  (`not_forall_nonempty_ieSol_rotSimplexObj`), exact decrease constant `1 / √2 + 1`
  (`vopDecreaseConst_rotSimplexObj_eq`), and sharp Lipschitz threshold violation
  (`simplexRotation_counterexample_summary`).
- `Papers/arxiv_2405_01123/IdealStability.lean` (Section 4, second part): Vietoris and Wijsman
  continuity of constraint multifunctions (`continuous_vietoris_iff_upper_and_lowerHemicontinuous`,
  `continuous_infDist_of_upper_and_lowerHemicontinuous`), Hausdorff `C`-upper semicontinuity of
  `vopMap` (`isHausdorffConeUpperSemicontinuous_vopMap`), lower hemicontinuity of `ieSol`
  (`lowerHemicontinuous_ieSol`), global continuous dependence of ideal efficient solutions
  (`exists_continuous_selection_ieSol`, `exists_continuous_selection_ieSol_of_r1Space`), continuity
  of the ideal value mapping (`continuous_idealValue`, `continuous_comp_idealSelection`), the
  shifted absolute-value family (`absShiftObj`, `exactConeDecreaseBound_absShiftObj_of_ne`,
  `exactConeDecreaseBound_absShiftObj_self`, `exists_continuous_selection_absShiftObj`), and a
  non-degenerate moving-constraint witness (`exists_moving_constraint_vop_witness`).

## Upstream Library Reuse

Built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and theorems, including
`EuclideanSpace ℝ (Fin n)`, `Metric.infEDist`, `Metric.infDist`, `Metric.cthickening`,
`Metric.hausdorffEDist`, `Metric.hausdorffESemidist`
(`PaperLib.Dynamics.Semigroup.HausdorffSemidistance`), `NormedSpace.IsProximinal`
(`PaperLib.Analysis.Normed.BestApproximation`), `LowerHemicontinuous`, `UpperHemicontinuous`,
`TopologicalSpace.vietoris`, `UniformFun`, `TendstoUniformly`, Ekeland's variational principle
(`TauCeti.Topology.MetricSpace.Ekeland`), Michael's continuous selection theorem
(`Mathlib.Topology.Semicontinuity.Michael`), and Menger's metric segment theorem
(`PaperLib.Topology.MetricSpace.MengerConvex`).
