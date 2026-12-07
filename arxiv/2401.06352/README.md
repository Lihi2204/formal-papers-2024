# Ellipsoidal Approximations of Reachable Sets via HJB Equations (`arXiv:2401.06352v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of
Reachable Sets for Linear Time-Varying Systems* by Vincent Liu, Chris Manzie, and Peter M. Dower.

## Source & Attribution

- **Title**: *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for Linear Time-Varying Systems*
- **Author(s)**: Vincent Liu, Chris Manzie, Peter M. Dower
- **Copyright**: Copyright © 2024 Vincent Liu, Chris Manzie, Peter M. Dower (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06352 (`arXiv:2401.06352v2`); DOI: https://doi.org/10.1109/TAC.2024.3512619; arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Conditional Hypothesis (Assumption 3)**: Theorem 5 (`underApprox_brs_ltv_of_assumption3`), Corollary 3 (`mem_frontier_underApprox_and_brs_of_pmp`), and the under-approximation theorems in Remarks 7–8 and Section 5 explicitly assume the existence and uniqueness of a continuous orthogonal matrix family `S_i` yielding a positive-definite solution to the under-approximating FVP (`HasUniqueUnderApproxFVPSol`, matching Assumption 3 of the paper; Remark 5 illustrates positive-definite existence for `S ≡ 1` and degeneracy for `S ≡ -1` in 1D, and `LTVTightnessExamples.lean` proves unconditional `Fin 2` joint-hypothesis witnesses for Assumption 3, Theorem 5(a)–(b), Corollary 3, Corollary 4, and Remark 8 forward reachability IVPs). The paper's over-approximation results (Theorem 6, Corollary 4, Remarks 7–8 over-approximations) require no such assumption and are proved unconditionally via explicit Duhamel solutions (`overApproxCenter`, `overApproxShape`).
- **Repaired Source Discrepancies**: Two local statement discrepancies in the compiled `arXiv:2401.06352v2` source—Lemma 3(b) (interior of non-strict sublevel sets under class `Z` alone) and Remark 6 (antipodal case `w_star = -w` in the Gram–Schmidt Jacobi rotation)—have formalized counterexamples and sharp repairs documented in [Formalization Notes](#formalization-notes). All downstream results in Sections 3–5 hold as proved.
- **Empirical / Numerical Plots**: Section 5's `MATLAB` grid-based comparison plots and CPU timing/area benchmarks (Figures 2–4 and Table 1 in `text/numerical_examples.tex`) are empirical computations outside the theorem scope; all analytical definitions, well-posedness, reachability inclusions, recursive feasibility/infeasibility, antipodal symmetry, and algorithm parameter properties for both the forced parametric oscillator (`n = 2, m = 1, T = 1.5`) and the `n`-state parameterised scalability LTV system (`T = 2, m = 1, n_q = 20`) are formalized in `NumericalExample.lean` and `ScalabilityExample.lean`.

## Module Structure

| Module | Paper Coverage |
| :--- | :--- |
| [`Papers/arxiv-2401.06352.lean`](Papers/arxiv_2401_06352/) | Root module re-exporting all submodules inside `namespace Papers.arxiv_2401_06352` |
| [`Background.lean`](Papers/arxiv_2401_06352/Background.lean) | Section 2 (`text/background.tex`): Assumptions 1–2, Remark 1, Definitions 1–4, Lemmas 1–2, Theorems 1–2 |
| [`ApproximateReachability.lean`](Papers/arxiv_2401_06352/ApproximateReachability.lean) | Section 3 (`text/approximate_reachability.tex`) & Appendix Lemmas 3–4: Definition 5, Lemmas 3–7 (+ Lemma 3(b) counterexample & repair), Remark 2, Theorems 3–4, Corollaries 1–2 |
| [`EllipsoidCalculus.lean`](Papers/arxiv_2401_06352/EllipsoidCalculus.lean) | Section 4 preliminaries & Appendix Lemma 8: Definition 6, Remark 4, support-function bounds (Lemmas 9–10), Remark 6 (+ antipodal counterexample & `orthogonalAlign` repair), LTV vector field, state-transition matrix, and variation of constants |
| [`LTVUnderApprox.lean`](Papers/arxiv_2401_06352/LTVUnderApprox.lean) | Section 4.1 & Algorithm 1: Assumption 3, Theorem 5(a)–(b), Remark 5 (`PosDef` & degeneracy witnesses), Corollary 3, and Algorithm 1 step selection |
| [`LTVOverApprox.lean`](Papers/arxiv_2401_06352/LTVOverApprox.lean) | Section 4.2 & Algorithm 2: Duhamel existence/uniqueness Theorem 6(a)–(b), recursive infeasibility, Corollary 4, `Fin 1` non-vacuity witness, and Algorithm 2 step selection |
| [`LTVTightnessExamples.lean`](Papers/arxiv_2401_06352/LTVTightnessExamples.lean) | Section 4 unconditional `Fin 2` non-vacuity witnesses for Assumption 3 (`HasUniqueUnderApproxFVPSol`), Theorem 5(a)–(b), Corollary 3, Corollary 4, and Remark 8 FRS IVPs on the 2D isotropic integrator |
| [`NumericalExample.lean`](Papers/arxiv_2401_06352/NumericalExample.lean) | Remarks 7–8 (non-ellipsoidal input/terminal sets & forward reachable set IVPs) and Section 5 forced parametric oscillator (`n = 2, m = 1, T = 1.5`) |
| [`ScalabilityExample.lean`](Papers/arxiv_2401_06352/ScalabilityExample.lean) | Section 5 `n`-state parameterised scalability LTV system (`T = 2, m = 1, n_q = 20`) |

Supporting paper-independent control theory, conic optimization, and variational-analysis lemmas sit in `PaperLib.Optimization.Control.{ControlFlowReachability,ControlMayerValue,ControlOptimalExistence,ControlMayerComparison}`, `PaperLib.Optimization.Conic.SProcedure`, `PaperLib.Optimization.VariationalAnalysis.HorizonClarke`, and `PaperLib.Analysis.ODE.{Caratheodory,ParametricLinear}`.

## Statement Coverage

- **Section 2 (HJB Reachability)**: Assumptions 1–2 (`Dynamics.IsControlFlowFieldOn`, `Dynamics.HasConvexVelocitySetOn`), Remark 1 (`hasConvexVelocitySetOn_controlAffine_euclidean`), Definitions 1–3 (`Dynamics.backwardReachableSet`, `Dynamics.forwardReachableSet`, `Dynamics.IsBackwardHJBViscosity{Supersol,Subsol,Sol}On`), Theorem 1 (`hjb_eq_for_brs`), Lemma 1 (`frs_eq_brs_reversed`), Definition 4 (`spacetimeFrechetSubdiff`, `spacetimeFrechetSuperdiff`), Lemma 2 (`mem_spacetimeFrechetSubdiff_iff_exists_contDiff`, `mem_spacetimeFrechetSuperdiff_iff_exists_contDiff`), Theorem 2 (`global_hjb_comparison`).
- **Section 3 (Approximate Reachability for Nonlinear Systems)**: Definition 5 (`IsClassZ`), Lemma 3 (`closure_strictSublevel_eq`, `not_interior_nonStrictSublevel_eq_of_isClassZ`, `interior_nonStrictSublevel_eq`), Lemma 4 (`isClassZ_controlMayerValue`), Lemma 5 (`truncAboveZero`, `isBackwardHJBViscositySupersolOn_truncAboveZero`), Theorem 3 (`underApprox_brs_subset`), Remark 2 (`forall_not_mem_pos_iff_sublevel_subset`), Corollary 1 (`recursive_feasibility_underApprox`), Lemma 6 (`truncBelowZero`, `isBackwardHJBViscositySubsolOn_truncBelowZero`), Theorem 4 (`brs_subset_overApprox`), Corollary 2 (`recursive_infeasibility_overApprox`), Lemma 7 (`isBackwardHJBViscositySupersolOn_iInf`, `isBackwardHJBViscositySubsolOn_iSup`), Remark 3 (viscosity vs. classical regularity noted in `ApproximateReachability.lean`).
- **Section 4 (LTV Ellipsoidal Approximations)**: Definition 6 (`ellipsoidSet`, `ellipsoidQuad`), Remark 4 (`ellipsoidSet_eq_affine_unitBall`, `interior_ellipsoidSet_eq`, `frontier_ellipsoidSet_eq`), Lemma 8 (`exists_ball_lt_zero_underApproxEllipsoidVal`, `isClassZ_underApproxEllipsoidVal`), Lemmas 9–10 (`half_inner_sqrt_orthog_{le,eq}_norm`, `norm_sqrt_{le,eq}_half_inner_scaled`), Assumption 3 (`HasUniqueUnderApproxFVPSol`, `isotropicIntegrator_hasUniqueUnderApproxFVPSol_fin2`), Theorem 5 (`underApprox_brs_ltv`, `underApprox_brs_ltv_of_assumption3`, `mem_ellipsoidSet_underApprox_of_orthog_align`), Remark 5 (`singleIntegrator_neg_one_fvp_solution_not_posDef`, `singleIntegrator_pos_one_fvp_posDef_witness`), Corollary 3 (`mem_frontier_underApprox_and_brs_of_pmp`, `isotropicIntegrator_tight_underApprox_witness_fin2`), Remark 6 (`jacobiRotation`, `jacobi_gramSchmidt_antipodal_counterexample`, `orthogonalAlign`), Theorem 6 (`existsUnique_overApproxFVP`, `brs_subset_overApprox_ltv`, `recursive_infeasibility_overApprox_ltv`), Corollary 4 (`mem_frontier_overApprox_and_brs_of_boundary_sol`, `singleIntegrator_tight_overApprox_witness`, `isotropicIntegrator_tight_overApprox_witness_fin2`), Remark 7 (`underApprox_brs_ltv_of_subset`, `overApprox_brs_ltv_of_superset`, `brs_subset_overApprox_ltv_of_superset`), Remark 8 (`IsUnderApproxIVP`, `IsOverApproxIVP`, `underApprox_frs_ltv`, `existsUnique_overApproxIVP`, `frs_subset_overApprox_ltv`, `mem_frontier_underApprox_and_frs_of_pmp`, `mem_frontier_overApprox_and_frs_of_boundary_sol`, `isotropicIntegrator_tight_underApprox_frs_witness_fin2`, `isotropicIntegrator_tight_overApprox_frs_witness_fin2`), Algorithms 1–2 (`alg1StepOrthog_spec`, `ellipsoidMaximizer_pmp_isMax`, `alg2StepKappa_spec`, `ellipsoidMaximizer_alg2_spec`).
- **Section 5 (Numerical Examples)**:
  - Forced parametric oscillator (`NumericalExample.lean`): `oscillatorFreq`, `oscillatorA`, `oscillatorB`, `oscillator_posDef_sets`, `oscillator_overApprox_wellPosed_and_sound`, `oscillator_overApprox_concrete_witness`, `oscillator_underApprox_of_assumption3`, `oscillator_underApprox_antipodal_symmetry`, `oscillator_alg_tolerances_spec`.
  - `n`-state parameterised scalability LTV system (`ScalabilityExample.lean`): `scalabilityA`, `scalabilityB`, `ltvField_scalability_apply_lt`, `ltvField_scalability_apply_last`, `continuous_scalabilityA`, `continuous_scalabilityB`, `scalability_posDef_sets`, `scalability_overApprox_wellPosed_and_sound`, `scalability_overApprox_concrete_witness`, `scalability_underApprox_of_assumption3`, `scalability_alg_tolerances_spec`.

## Formalization Notes

This section records statement discrepancies identified between the compiled LaTeX source of
Vincent Liu, Chris Manzie, and Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
Approximations of Reachable Sets for Linear Time-Varying Systems* (`arXiv:2401.06352v2`,
DOI: `10.1109/TAC.2024.3512619`), and the faithful Lean 4 formalization under standard Lean
axioms. Both discrepancies are local and repairable; all downstream results in Sections 3–5 hold as
proved.

### 1. Lemma 3(b) — Interior of Non-Strict Zero Sublevel Set for Class-`Z` Functions

- **Source location**: `text/approximate_reachability.tex:27-35` (Lemma 3,
  `eq: approx reach: interior of non-strict sublevel set`) and `text/appendices.tex:5-10`
  (`arXiv:2401.06352v2`).
- **Source statement**: For a continuous function `z : ℝ^n → ℝ` of class `Z` (every `x_bar` with
  `z x_bar = 0` admits arbitrarily close points with `z x_lt < 0`), the paper asserts
  `int (z⁻¹ ((-∞, 0])) = z⁻¹ ((-∞, 0))` in addition to `cl (z⁻¹ ((-∞, 0))) = z⁻¹ ((-∞, 0])`.
- **Discrepancy**: Class `Z` alone only guarantees arbitrarily close points of strictly negative
  value near each root, not arbitrarily close points of strictly positive value. If `z` has a zero
  where it stays non-positive on an open neighborhood, that zero belongs to
  `interior {x | z x ≤ 0}` without lying in `{x | z x < 0}`.
- **Formalized counterexample**: `Papers.arxiv_2401_06352.not_interior_nonStrictSublevel_eq_of_isClassZ`
  in `Papers/arxiv-2401.06352/ApproximateReachability.lean` constructs `z x = -‖x‖ ^ 2` on
  `EuclideanSpace ℝ (Fin 1)`, showing `Continuous z`, `IsClassZ z`, and
  `interior {x | z x ≤ 0} ≠ {x | z x < 0}` (since `{x | z x ≤ 0} = Set.univ` contains `0` in its
  interior while `z 0 = 0`).
- **Repair and downstream status**: Adding the dual zero-regularity hypothesis `IsClassZ (fun x ↦ -z x)`
  (every root of `z` admits arbitrarily close points with `z y > 0`) yields the exact identity
  `interior {x | z x ≤ 0} = {x | z x < 0}` (`Papers.arxiv_2401_06352.interior_nonStrictSublevel_eq`).
  Moreover, `isClassZ_ellipsoidQuad` and `isClassZ_neg_ellipsoidQuad` hold for non-degenerate
  ellipsoids, and Corollary 3 (`Papers.arxiv_2401_06352.mem_frontier_underApprox_and_brs_of_pmp`)
  is proved directly using the nonvanishing Pontryagin adjoint trajectory rather than Lemma 3(b).

### 2. Remark 6 — Antipodal Case in the Gram–Schmidt Jacobi Rotation

- **Source location**: `text/LTV_reachability.tex:308-324` (Remark 6,
  `remark: ellipsoidal approx: rodrigues rotation formula`,
  `eq: remark regarding choice of S matrix`, `arXiv:2401.06352v2`).
- **Source statement**: Given unit vectors `w` and `w_star`, Remark 6 handles `w = w_star` by
  taking `S = I` and asserts for `w ≠ w_star` that `{w, w_star}` spans a two-dimensional plane so
  that Gram–Schmidt produces the unit vector
  `r_perp = (w_star - ⟪w_star, w⟫ w) / ‖w_star - ⟪w_star, w⟫ w‖` for the Jacobi rotation.
- **Discrepancy**: When `w` and `w_star` are antipodal (`w_star = -w`), the condition `w ≠ w_star`
  holds, yet `span {w, w_star}` is one-dimensional and `w_star - ⟪w_star, w⟫ w = 0`, causing division
  by zero in `r_perp`.
- **Formalized counterexample**:
  `Papers.arxiv_2401_06352.jacobi_gramSchmidt_antipodal_counterexample` in
  `Papers/arxiv-2401.06352/EllipsoidCalculus.lean` exhibits `w = EuclideanSpace.single 0 1` and
  `w_star = -EuclideanSpace.single 0 1` in `EuclideanSpace ℝ (Fin 2)` satisfying `‖w‖ = 1`,
  `‖w_star‖ = 1`, `w ≠ w_star`, `w_star - ⟪w_star, w⟫_ℝ • w = 0`, and `finrank (span {w, w_star}) = 1`.
- **Repair and downstream status**: Restricting the Jacobi formula `jacobiRotation w w_star` to
  `w ≠ w_star` and `w_star ≠ -w` validates orthogonality and alignment (`jacobiRotation_mem_orthogonalGroup`,
  `jacobiRotation_toEuclideanLin_self`), while handling the antipodal case `w_star = -w` via the
  Householder reflection `1 - 2 • vecOuter w w` yields the total orthogonal matrix construction
  `Papers.arxiv_2401_06352.orthogonalAlign` (`orthogonalAlign_spec`), which works for all unit
  vector pairs `(w, w_star)` in `orthogonalAlign_satisfies_underApprox_eq` and `alg1StepOrthog`.
