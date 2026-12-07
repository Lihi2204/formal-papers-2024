# Overlapping Subspaces and Singular Systems with Application to Isogeometric Analysis (`arXiv:2408.17273v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, Krylov solver equivalences, and subspace
correction preconditioners of Andrea Bressan, Massimiliano Martinelli, and Giancarlo Sangalli,
*Overlapping subspaces and singular systems with application to Isogeometric Analysis*
(`arXiv:2408.17273v1`, `DD28_arXiv.tex`).

## Source & Attribution

- **Title**: *Overlapping subspaces and singular systems with application to Isogeometric Analysis*
- **Author(s)**: Andrea Bressan, Massimiliano Martinelli, Giancarlo Sangalli
- **Copyright**: Copyright © 2024 Andrea Bressan, Massimiliano Martinelli, Giancarlo Sangalli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17273 (`arXiv:2408.17273v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2408_17273` and are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
megatheorems, and zero `sorry`s.

- **Formalized in full**: Sections 1–4 of the compiled preprint `DD28_arXiv.tex`
  (`arXiv:2408.17273v1`), including the generating-system and $\ell^2$-product formulation,
  Theorem 1, Proposition 1,
  quadrature-error solvability and Riesz residual stopping bounds, Theorem 2
  (`\label{thm:krylov-iteration-CG}` in both variational and recurrence forms), Theorem 3
  (`\label{thm:krylov-iteration-MINRES}` without coercivity of $A$), GMRES Euclidean-residual
  basis dependence and Theorem 4, and Section 4 successive
  subspace correction (block-Gauss–Seidel loop, closed-form SSC operator, multiplicative Schwarz
  identity, forward/backward adjointness, and coercivity of symmetric Gauss–Seidel SSC), together
  with concrete overlapping-subspace instantiations and the analytical 2D polar-sector domain
  geometry of Section 5.
- **Outside formal scope**: Floating-point iteration count and residual tables in Section 5
  (`Tables 1–2`) report empirical numerical experiments rather than mathematical theorems. (Note
  that un-`\input`ed draft fragments shipped in the source archive alongside `DD28_arXiv.tex` are
  not part of the compiled preprint.)

## Section-to-Module Mapping

| Paper Section (`DD28_arXiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (`\label{eq:V}`–`\label{thm:system-equivalent}`) & Section 3 intertwining (`\label{eq:defn-B-from-wB}`–`\label{eq:TS=SwT}`) | `Papers/arxiv_2408_17273/Defs.lean` | `ExtendedSpace`, `extendedBasis`, `generatingFamily`, `sumOp`, `extendedDualEquiv`, `extendedOp`, `extendedRhs`, `thm_system_equivalent`, `inducedPrecond`, `precondOp`, `extendedPrecondOp`, `krylovSubspace_precondOp_eq_map` |
| Section 3 (`\label{prop:krylov-convergence}`, quadrature error) & Subsection 3.2 | `Papers/arxiv_2408_17273/KrylovConvergence.lean` | `ker_extendedPrecondOp_eq_ker_sumOp`, `ker_sq_extendedPrecondOp_eq_ker`, `prop_krylov_convergence`, `quadrature_error_stopping_threshold`, `thm_preconditioner_spectrum`, `charpoly_extendedPrecondOp`, `gmres_first_iterate_image_ne_witness` |
| Subsection 3.1 | `Papers/arxiv_2408_17273/CgMinres.lean` | `primalEnergyNorm`, `dualEnergyNorm`, `krylovSubspaceEquiv`, `cgIterate`, `extendedCgIterate`, `pcgRecIterate_eq_cgIterate`, `thm_krylov_iteration_cg`, `minresIterate`, `extendedMinresIterate`, `thm_krylov_iteration_minres` |
| Section 4 (`\label{eq:wBi}`, forward/backward/symmetric SSC) | `Papers/arxiv_2408_17273/SubspaceCorrection.lean` | `extendedLocalPrecond`, `sscAlgLoop`, `extendedSscPrecond`, `sscAlgLoop_eq`, `id_sub_extendedSscPrecondOp`, `id_sub_sscPrecond_comp`, `forwardSscPrecond`, `backwardSscPrecond`, `symmGaussSeidelPrecond`, `isDualCoercive_symmGaussSeidelPrecond` |
| End-to-end overlapping witnesses & Section 5 polar-sector geometry | `Papers/arxiv_2408_17273/Examples.lean` | `poissonOverlapSubspaces`, `poissonStiffness3`, `poissonSgsPrecond`, `poissonOverlap_sgs_end_to_end`, `indefiniteOverlap_minres_end_to_end`, `igaParamDomain0`, `igaParamDomainX`, `igaParamDomainY`, `igaPolarMap`, `injOn_igaPolarMap`, `igaPolarJacobianDet` |
| Umbrella export | `Papers/arxiv_2408_17273.lean` | Re-exports all five modules above |
