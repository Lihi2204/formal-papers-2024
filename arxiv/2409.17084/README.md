# Incorporating Shape Knowledge into Regression Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Miltiadis Poursanidis, Patrick Link, Jochen Schmid, and Uwe Teicher, *Incorporating Shape Knowledge into Regression Models* (`arXiv:2409.17084v1`).

## Formalization Notes

All entries below apply strictly to the compiled source of `author.tex` (`arXiv:2409.17084v1`, submitted 2024-09-25).

### 1. Milling Anisotropic Polynomial Basis Dimension (`19` vs. `20`)

- **Source location**: `author.tex` (`arXiv:2409.17084v1`), line 323: *"The feature map is again an anisotropic polynomial with degrees (3, 2, 3) for ($\mu$, $v_c$, $f_z$) that induces the parameter space $W=[-10^5, 10^5]^{20}$."*
- **Note**: In three variables, the isotropic space of all monomials of total degree at most $3$ (per-axis bounds $(3, 3, 3)$) has dimension $\binom{3 + 3}{3} = 20$. Enforcing the anisotropic per-axis bound $\alpha_1 \le 2$ on the middle variable $v_c$ excludes the single pure-cubic monomial $v_c^3$ (multi-index $(0, 3, 0)$), so the resulting anisotropic polynomial basis has dimension $19$, not $20$.
- **Lean verification and repair**:
  - **Counterexample / exact basis count**: `Papers.arxiv_2409_17084.card_millingMonomials` (`AnisotropicPolynomials.lean`) proves `(anisotropicMonomials ![3, 2, 3]).card = 19`, `card_isotropicDegreeThreeMonomials` proves `(anisotropicMonomials ![3, 3, 3]).card = 20`, and `sdiff_isotropic_millingMonomials` proves `anisotropicMonomials ![3, 3, 3] \ anisotropicMonomials ![3, 2, 3] = {![0, 3, 0]}`.
  - **Formalized statement**: `millingParamBox`, `millingSIP`, `existsUnique_isOptimal_millingSIP`, and `milling_approx_optimal_discretization` (`ManufacturingApplications.lean`) index parameters over the $19$-element canonical monomial basis `↥(anisotropicMonomials millingDeg)`.

### 2. Coordinate Subscript Typos in Displayed $f_4^{\mathrm{toy}}$ and $f_5^{\mathrm{toy}}$

- **Source location**: `author.tex` (`arXiv:2409.17084v1`), lines 377–383 (Equation (2)–(3)), defining $f^{\mathrm{toy}}(x) = \sum_{i=1}^5 f_i^{\mathrm{toy}}(x_i) + 0.1$ with:
  $$f_4^{\mathrm{toy}}(x_4) = 0.02(x_4 - 0.6)^2(x_3 - 2.4)^2, \qquad f_5^{\mathrm{toy}}(x_5) = 0.02(x_4 - 1.1)^2(x_3 - 3)^2.$$
- **Note**: The text states that $f^{\mathrm{toy}} : [0, 1]^5 \to \mathbb{R}$ is additively separable across the five input coordinates $x_1, \dots, x_5$ and satisfies the five-dimensional shape constraints of the brushing problem. Under the literally printed formulas, however, the fourth and fifth summands depend jointly on $(x_3, x_4)$ and omit $x_5$ completely, so the printed sum is neither additively separable on $[0, 1]^5$ nor dependent on $x_5$.
- **Lean verification and repair**:
  - **Counterexample**: `Papers.arxiv_2409_17084.not_isAdditivelySeparableOn_toyFuncPrinted` (`AnisotropicPolynomials.lean`) disproves additive separability of the printed sum `toyFuncPrinted` on `unitCube 5` via an explicit four-point rectangular difference in coordinates `2` and `3` equal to `169 / 1250 ≠ 0`, and `toyFuncPrinted_indep_coord4` proves complete independence of coordinate `4` ($x_5$).
  - **Formalized statement**: `Papers.arxiv_2409_17084.toyFunc` (`AnisotropicPolynomials.lean`) evaluates `toyComp4` at `x 3` ($x_4$) and `toyComp5` at `x 4` ($x_5$), which is proved additively separable (`isAdditivelySeparableOn_toyFunc`), smooth (`contDiffOn_toyFunc`), bounded in `[87 / 1000, 4 / 5]` (`toyFunc_bounds_of_mem_unitCube`), coordinatewise monotone/convex in coordinates `0, 1, 4` (`isCoordMonoIncOn_toyFunc_coord0`..`isCoordConvexOn_toyFunc_coord4`), and `49 / 324`-rebound compliant in coordinates `2, 3` (`toyFunc_rebound_coord2`, `toyFunc_rebound_coord3`).

### 3. Printed Positive Parameter Box $[10^{-5}, 10^5]^{136}$ in the Artificial Example

- **Source location**: `author.tex` (`arXiv:2409.17084v1`), line 394: *"First, we set the maximal degrees of our anisotropic polynomial as (1, 5, 2, 2, 2). Accordingly, we have $W=[10^{-5}, 10^{5}]^{136}$."*
- **Note**: In the artificial example, $f^{\mathrm{toy}}$ satisfies the five-dimensional brushing shape constraints, which include coordinatewise monotonic decreasingness in $x_2$ and $x_5$ (0-based indices `1` and `4`), as well as the range `[0.087, 0.8]`. Every monomial $x^\alpha$ has nonnegative partial derivatives $\partial_{x_j}(x^\alpha) \ge 0$ on $[0, 1]^5$, and the degree-$(1, 5, 2, 2, 2)$ basis contains every linear monomial $x_j$ with $\partial_{x_j}(x_j) = 1$. Therefore, restricting every parameter coefficient to $w_\alpha \ge 10^{-5}$ forces $\partial_{x_j} \widehat{y}_w(x) \ge 10^{-5} > 0$ on all of $[0, 1]^5$ for every $w \in [10^{-5}, 10^5]^{136}$ and every coordinate $j \in \{0, \dots, 4\}$, leaving the shape-constrained SIP infeasible whenever any decreasingness constraint is imposed. Replacing the lower parameter bound by $-10^5$—matching the symmetric box $W = [-10^5, 10^5]^{136}$ in `\label{sec:brushing}` (line 250)—restores feasibility.
- **Lean verification and repair**:
  - **Counterexample**: `Papers.arxiv_2409_17084.partialDeriv_linearModel_ge_printedBox` (`ArtificialExample.lean`) proves `1 / 100000 ≤ partialDeriv j (linearModel w artificialFeatureMap) x` for all `w ∈ artificialPrintedParamBox`, `j : Fin 5`, and `x ∈ unitCube 5`; `not_isCoordMonoDecOn_of_mem_artificialPrintedParamBox`, `feasibleSet_artificialPrintedParamBox_eq_empty_of_monoDec`, and `feasibleSet_artificialPrintedParamBox_localConstraints_eq_empty` prove that `feasibleSet = ∅` for every dataset `(xData, yData)`.
  - **Formalized statement**: On the symmetric box `artificialParamBox = [-10^5, 10^5]^{136}`, `isStrictlyFeasible_artificialStrictWitness` establishes Slater strict feasibility of `artificialSIP xData yData`, `existsUnique_isOptimal_artificialSIP` establishes unique global optimality and full shape compliance, and `artificial_approx_optimal_discretization` establishes $\delta$-optimal finite discretization at precision `10^{-5}`.

## Source & Attribution

- **Title**: *Incorporating Shape Knowledge into Regression Models*
- **Author(s)**: Miltiadis Poursanidis, Patrick Link, Jochen Schmid, Uwe Teicher
- **Copyright**: Copyright © 2024 Miltiadis Poursanidis, Patrick Link, Jochen Schmid, Uwe Teicher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17084 (`arXiv:2409.17084v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - Linear-in-parameters regression models $\widehat{y}_w(x) = \langle w, \phi(x) \rangle$ on Euclidean spaces, convexity of hypothesis spaces, coordinate partial derivatives, qualitative shape properties (lower/upper bounds, coordinatewise monotonicity, coordinatewise convexity/concavity), and exact differential equivalences on convex domains with nonempty interior.
  - Shape-constrained ridge regression semi-infinite programs (SIASCOR), strict convexity and unique global optimality for $\lambda > 0$ (paired with a $\lambda = 0$ non-uniqueness witness), Slater strict-feasibility adaptive finite-discretization $\delta$-optimality, $\varepsilon$-constraint relaxation stability ($\varepsilon \to 0^+$), the ISI workflow (initial unconstrained ridge model, minimum/maximum dataset-distance inspection points, constraint-refinement monotonicity), and $K$-fold cross-validated RMSE evaluation.
  - Unit-cube and physical-box domains, affine min–max scaling preserving all six qualitative shape properties, `20`-point equidistant tensor-product reference grids (SIAMOR) together with polynomial grid-vs-continuum violation counterexamples on $[0, 1]^d$, and anisotropic polynomial feature maps with exact basis counts (`54` for press hardening, `136` for brushing and the artificial example, `19` vs. isotropic `20` for milling).
  - Concrete SIASCOR formulations, Slater strict-feasibility witnesses, unique optimal solutions, and $\delta$-optimal finite discretizations for press hardening, brushing (both a general affine-in-parameters theorem over arbitrary constraint families—since the preprint references Link et al. (2022) rather than listing the numerical thresholds inline—and a concrete `10`-constraint instance on the `136`-dimensional carrier), and all six milling tasks (`EN-AW5754`, `EN-AW6082`, `EN-AW7075` × $\{F_c, R_a\}$) including physical-box lifting and ISI $\mu$-constraint removal.
  - Complete analysis of the five-dimensional artificial benchmark $f^{\mathrm{toy}}$, including coordinatewise shape bounds, `49 / 324` rebound inequalities, non-convexity in coordinates `2` and `3`, non-polynomiality on $[0, 1]^5$, infeasibility of decreasing constraints on the printed positive parameter box $[10^{-5}, 10^5]^{136}$, repaired symmetric-box solvability, ridge-vs-SIASCOR objective comparison, and a `10`-fold cross-validation vs. out-of-sample generalization RMSE separation witness on `30` points.
- **Outside formalization scope**: Empirical wall-clock timings, raw experimental measurements on manufacturing machinery, and python/`auto-sklearn`/numerical solver run outputs summarized in Tables 1–5 lie outside the scope of mathematical theorem proving; three figure PDFs referenced in `author.tex` (`methodology.pdf`, `expert-knowledge.pdf`, `graph_*.pdf`) are not included in the arXiv source tarball, while the qualitative concepts and shape-violation phenomena described in their captions and Section 3–5 prose are formalized mathematically.

## Module & Section Mapping

| Module | Source Sections (`author.tex`, `arXiv:2409.17084v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [ShapeConstraints.lean](Papers/arxiv_2409_17084/ShapeConstraints.lean) | `\label{sec:methods}`, `\label{sec:SIASCOR}` | `linearModel`, `hypothesisSpace`, `convex_hypothesisSpace`, `partialDeriv`, `partialDeriv2`, `IsLowerBoundedOn`..`IsCoordConcaveOn`, `affineParamConstraint`, six `*_linearModel_iff` equivalences |
| [ShapeConstrainedSIP.lean](Papers/arxiv_2409_17084/ShapeConstrainedSIP.lean) | `\label{sec:SIASCOR}`, `\label{sec:ISI}` | `ridgeObj`, `strictConvexOn_ridgeObj`, `shapeConstrainedSIP`, `existsUnique_isOptimal_shapeConstrainedSIP`, `ridge_lam_zero_nonunique_witness`, `IsStrictlyFeasible`, `exists_finite_tightened_feasible_approx_optimal`, `relaxConstraint`, `tendsto_relaxConstraint_optimal`, `minDistToDataset`, `exists_high_and_low_fidelity_points`, `isi_ridgeObj_le_and_eq_iff`, `modelFoldRMSE`, `cvMeanRMSE` |
| [AnisotropicPolynomials.lean](Papers/arxiv_2409_17084/AnisotropicPolynomials.lean) | `\label{sec:realworldexamples}`, `\label{sec:presshardening}`–`\label{sec:milling}`, `\label{sec:artificialexample}` | `unitCube`, `paramBox`, `symmParamBox`, `inputBox`, `scaleToUnitCube`, `bijOn_millingScaleToUnitCube`, `equidistantGrid`, `anisotropicMonomials`, `anisotropicFeatureMap`, `card_pressHardeningMonomials` (`54`), `card_brushingMonomials` (`136`), `card_millingMonomials` (`19`), `toyComp1`..`toyComp5`, `toyFunc`, `toyFuncPrinted`, `isAdditivelySeparableOn_toyFunc`, `not_isAdditivelySeparableOn_toyFuncPrinted`, `not_exists_polynomial_eqOn_toyComp2`, `toyComp3_rebound`, `toyFunc_bounds_of_mem_unitCube` |
| [ManufacturingApplications.lean](Papers/arxiv_2409_17084/ManufacturingApplications.lean) | `\label{sec:realworldexamples}`, `\label{sec:milling}` | `grid20_lowerBound_separation`, `grid20_monoInc_separation`, `grid20_coordConvex_separation`, `is*On_comp_scaleToUnitCube_iff`, `pressHardeningSIP`, `existsUnique_isOptimal_pressHardeningSIP`, `brushingAffineSIP`, `isStrictlyFeasible_brushingTenConstraintSIP`, `MillingAlloy`, `MillingOutput`, `millingSIP`, `existsUnique_isOptimal_millingSIP`, `milling_drop_mu_constraint_obj_le` |
| [ArtificialExample.lean](Papers/arxiv_2409_17084/ArtificialExample.lean) | `\label{sec:artificialexample}`, `\label{tab:artificial}` | `isLowerBoundedOn_toyFunc`..`toyFunc_rebound_coord3`, `not_isCoordConvexOn_toyFunc_coord2`, `not_toyFunc_mem_hypothesisSpace`, `partialDeriv_linearModel_ge_printedBox`, `feasibleSet_artificialPrintedParamBox_eq_empty_of_monoDec`, `artificialSIP`, `existsUnique_isOptimal_artificialSIP`, `artificial_approx_optimal_discretization`, `artificial_unconstrainedRidge_obj_le`, `exists_unconstrainedRidge_violates_shape_witness`, `exists_cvMeanRMSE_vs_generalizationRMSE_separation` |
| [Papers/arxiv_2409_17084.lean](Papers/arxiv_2409_17084/) | Root paper umbrella | Re-exports all five submodules under `namespace Papers.arxiv_2409_17084` |

## Source Notes & Discrepancies

Three minor statement discrepancies in `arXiv:2409.17084v1` (milling polynomial basis count `19` vs. `20`, coordinate-index typos in the displayed formulas for $f_4^{\mathrm{toy}}$ and $f_5^{\mathrm{toy}}$, and the lower parameter bound `[10^{-5}, 10^5]^{136}` vs. `[-10^5, 10^5]^{136}` in the artificial example) are documented with formal counterexamples and amended statements in `## Formalization Notes`.
