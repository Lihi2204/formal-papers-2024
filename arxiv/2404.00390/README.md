# Formalization of *Learning Truly Monotone Operators with Applications to Nonlinear Inverse Problems*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Younes Belkouchi, Jean-Christophe Pesquet,
Audrey Repetti, and Hugues Talbot, *Learning truly monotone operators with applications to
nonlinear inverse problems* (`arXiv:2404.00390v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source of Younes
Belkouchi, Jean-Christophe Pesquet, Audrey Repetti, and Hugues Talbot, *Learning truly monotone
operators with applications to nonlinear inverse problems*, `arXiv:2404.00390v2`
(`main_learning_monotone.tex`).

### 1. Smoothed Total Variation Gradient Formula (Appendix C, eq. (C.2), `arXiv:2404.00390v2`)

- **Location**: Appendix C, eq. (C.2),
  `main_learning_monotone.tex`, lines 2305–2308 (`arXiv:2404.00390v2`).
- **Note**: For the smoothed total variation functional
  $$r(x) = \sum_{i=1}^n \sqrt{[\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon}$$
  with linear difference operators $\nabla_h, \nabla_v : \mathbb{R}^n \to \mathbb{R}^n$ and
  smoothing parameter $\varepsilon > 0$, eq. (C.2) writes
  $$\nabla r(x) = \left( \frac{[\nabla_h^\top (\nabla_h x) + \nabla_v^\top (\nabla_v x)]_i}{\sqrt{[\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon}} \right)_{1 \le i \le n},$$
  placing the coordinatewise normalization factor $D_i(x)^{-1} = \bigl([\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon\bigr)^{-1/2}$ outside the adjoint operators $\nabla_h^\top$ and $\nabla_v^\top$. By the chain rule, the coordinatewise division must be applied *inside* the adjoints:
  $$\nabla r(x) = \nabla_h^\top\!\left(D(x)^{-1} \nabla_h x\right) + \nabla_v^\top\!\left(D(x)^{-1} \nabla_v x\right).$$
  The two expressions generally disagree whenever $D_i(x)$ varies with $i$ and $\nabla_h$ or $\nabla_v$ couples distinct coordinates.
- **Counterexample**: On $\mathbb{R}^2$ with $\varepsilon = 1$, horizontal forward difference
  $\nabla_h(x_0, x_1) = (x_0 - x_1, 0)$, vertical difference $\nabla_v = 0$, and $x = (1, 0)$, the
  exact gradient is $(1/\sqrt{2},\; -1/\sqrt{2})$, whereas eq. (C.2) evaluates to
  $(1/\sqrt{2},\; -1)$. Formalized and verified in
  `Papers.arxiv_2404_00390.smoothTVGradPaper_ne_gradient_counterexample`
  (`Papers/arxiv_2404_00390/ModelsAndSmoothTV.lean`).
- **Formalized statement**: The exact gradient formula `Papers.arxiv_2404_00390.smoothTVGradRepaired`
  is proved to be the Fréchet gradient of `smoothTV` everywhere on $\mathbb{R}^n$ for every
  $\varepsilon > 0$ in `Papers.arxiv_2404_00390.hasGradientAt_smoothTV_repaired` and
  `Papers.arxiv_2404_00390.gradient_smoothTV_eq_repaired`
  (`Papers/arxiv_2404_00390/ModelsAndSmoothTV.lean`).

## Source & Attribution

- **Title**: *Learning truly monotone operators with applications to nonlinear inverse problems*
- **Author(s)**: Younes Belkouchi, Jean-Christophe Pesquet, Audrey Repetti, Hugues Talbot
- **Copyright**: Copyright © 2025 Younes Belkouchi, Jean-Christophe Pesquet, Audrey Repetti, Hugues Talbot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00390 (`arXiv:2404.00390v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, remarks, Table 1 monotonicity claims, and
appendix formulas from Sections 1–4 and Appendices A and C of `arXiv:2404.00390v2` are formalized
inside `namespace Papers.arxiv_2404_00390` and exported by `Papers/arxiv_2404_00390.lean`, under
standard Lean axioms only (zero `sorry`s, zero extra axioms).

Empirical neural-network training and image-restoration experiments on BSD500/BSD68, learned kernel
visualizations, and PyTorch automatic-differentiation pseudocode (Sections 3.3, 4.3–4.5, and
Appendix B) are empirical/implementation material and are not formalized.

One mathematical discrepancy in Appendix C, eq. (C.2) of `arXiv:2404.00390v2` (the placement of the
normalization denominator relative to the adjoint operators in the smoothed total variation
gradient) is documented with a verified Lean counterexample and exact repaired gradient in
`## Formalization Notes`.

## Module Structure and Source Correspondence

| Module | Paper Section / Result | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2404_00390/Defs.lean` | Problem 1.1 (`e:incmain`), Problem 2.1 (`e:difincT`), Algorithms 2.5 & 3.1, Sec. 1 & 3.1–3.2 spectral/penalty definitions, Sec. 4.1–4.2 inverse problems & models, Appendices A & C | `IsMainInclusionSol`, `IsTsengInclusionSol`, `IsProjectedFBFSeq`, `maxAbsEigenvalue`, `jacobianMatrix`, `symmJacobian`, `monotonePenalty`, `penalSet`, `IsDirectInverseSol`, `IsLeastSquaresInverseSol`, `saturationScalar`, `saturationOp`, `measurementOp`, `measurementLin`, `measurementAff`, `smoothTV`, `smoothTVGradRepaired`, `smoothTVGradPaper` |
| `Papers/arxiv_2404_00390/TsengConvergence.lean` | Sec. 1 variational bridges, Prop. 2.4 (`prop:convFBF`), Prop. 2.6 (`p:conv`), eq. (2.6) minimal-norm local boundedness, non-vacuity witness | `subdifferential_charIndicator_eq_convexNormalCone`, `proximalOp_charIndicator_eq_nearestPointProj`, `subdifferential_coe_eq_singleton_gradient`, `isMainInclusionSol_iff_isTsengInclusionSol`, `isProjectedFBFSeq_iff_isTsengFBFSeq`, `exists_isMaximalMonotone_extension_and_opAdd_eq`, `isMaximalMonotone_mainInclusion_op`, `minimalNorm_le_norm_of_mem_convexNormalCone`, `locallyBounded_minimalNorm_opAdd_convexNormalCone`, `tendsto_of_isTsengFBFSeq_armijo_euclidean`, `tendsto_of_isProjectedFBFSeq_armijo`, `exists_nontrivial_projectedFBF_witness` |
| `Papers/arxiv_2404_00390/JacobianMonotonicity.lean` | Lemma 3.2 (`lem:eigenvalues`), Prop. 3.3 (`prop:jacobianmonotony`, TFAE + bijectivity), Remark 3.4(i), Sec. 3.2 penalty characterizations, Remark 3.5(ii), non-vacuity witness | `minEigenvalue_eq_sub_maxAbsEigenvalue`, `isStronglyMonotoneOperator_tfae_of_gateauxDifferentiable`, `bijective_of_gateauxDifferentiable_isStronglyMonotone`, `isStronglyMonotoneOperator_gradient_add_antisymm`, `isMonotoneOperator_iff_forall_monotonePenalty_le_zero`, `monotonePenalty_eq_neg_iff`, `exists_monotone_comp_not_monotone`, `exists_nontrivial_stronglyMonotone_jacobian_witness` |
| `Papers/arxiv_2404_00390/ModelsAndSmoothTV.lean` | Appendix A (`Sec:SaturationFunction`), Sec. 4.1–4.2 & Table 1 monotonicity properties and counterexample, Remark 4.3(ii), Appendix C (`sec:smooth-tv`) convexity, repaired gradient, and eq. (C.2) counterexample | `hasDerivAt_saturationScalar`, `deriv_saturationScalar_half`, `saturationScalar_mem_Ioo`, `strictMono_saturationScalar`, `isMonotoneOperator_saturationOp`, `isMonotoneOperator_adjoint_comp_self`, `isMonotoneOperator_measurementLin_adjoint_comp_measurementOp_one`, `isMonotoneOperator_measurementLin_of_posSemidef`, `exists_nonmonotone_measurement_models`, `convexOn_smoothTV`, `hasGradientAt_smoothTV_repaired`, `continuous_smoothTVGradRepaired`, `smoothTVGradPaper_ne_gradient_counterexample` |
| `Papers/arxiv_2404_00390/InverseProblems.lean` | Sec. 4.2 eqs. (4.6)–(4.8), Prop. 4.1 (`prop:existsolinvprob`), PnP-FBF convergence, Remarks 4.2 & 4.3(i), joint non-vacuity witnesses | `isDirectInverseSol_iff_isMainInclusionSol`, `existsUnique_isDirectInverseSol_of_strongConvex`, `exists_isDirectInverseSol_of_isBounded`, `exists_isDirectInverseSol`, `tendsto_of_isProjectedFBFSeq_directInverse`, `apply_eq_of_isDirectInverseSol_zero_reg`, `eq_of_isDirectInverseSol_zero_reg_of_injective`, `exists_isLeastSquaresInverseSol`, `exists_isLeastSquaresInverseSol_linear`, `exists_isLeastSquaresInverseSol_measurementOp_one`, `tendsto_of_isProjectedFBFSeq_leastSquares`, `exists_nontrivial_directInverse_bounded_smoothTV_witness`, `exists_nontrivial_directInverse_strongConvex_witness` |
| `Papers/arxiv_2404_00390.lean` | Root export module | Re-exports all five paper modules above |

Shared textbook foundations for Zorn's maximal monotone extension theorem, hemicontinuity and
finite-dimensional automatic continuity of single-valued maximally monotone operators, and Tseng's
forward–backward–forward splitting theorem with Armijo–Goldstein backtracking are proved under
standard Lean axioms in `PaperLib/Optimization/MonotoneOperator/TsengArmijo.lean`.
