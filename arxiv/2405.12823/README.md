# Chordal-NMF with Riemannian Multiplicative Update (`arXiv:2405.12823`)

Formalization in Lean 4 of *A new Riemannian Multiplicative Updates for Chordal Nonnegative Matrix Factorization* (arXiv metadata title: *Chordal-NMF with Riemannian Multiplicative Update*) by Flavia Esposito and Andersen Ang (`arXiv:2405.12823`).

## Formalization Notes

Notes on minor typographical discrepancies identified in `main_final.tex` (`arXiv:2405.12823`) during formalization:

1. **Appendix D, Eq. `(M2:grad)` (`main_final.tex`, lines 1638–1642)**:
   - **Printed formula**:
     $$\mathrm{grad}\, F(\mathbf{W}) = 2\mathrm{proj}_{T_{\mathbf{Z}}\mathcal{M}^{[2]}}\big(\nabla F(\mathbf{W})\big) = \nabla F(\mathbf{W}) - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 + \alpha_2^*\mathbf{A}_2).$$
   - **Note**: In Eq. `(M2:proj)` immediately above (`main_final.tex`, lines 1629–1634), the orthogonal projection onto $T_{\mathbf{Z}}\mathcal{M}^{[2]}$ is already derived as $\mathrm{proj}_{T_{\mathbf{Z}}\mathcal{M}^{[2]}}(\mathbf{W}) = \mathbf{W} - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 + \alpha_2^*\mathbf{A}_2)$ without an outer factor of $2$, and on line 1670 the explicit expression for $\mathrm{grad}\,F(\mathbf{W})$ likewise omits the outer factor of $2$. Thus the middle expression in Eq. `(M2:grad)` has an extraneous factor of $2$.
   - **Formalized statement & counterexample**: `projSpectrahedra2` and `projSpectrahedra2_mem_and_orthogonal` (`Papers/arxiv-2405.12823/TwistedSpectrahedronWSubproblem.lean`) formalize the orthogonal projector $\mathbf{W} - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 + \alpha_2^*\mathbf{A}_2)$, and `appendixD_M2_grad_factor_two_counterexample` (`Papers/arxiv-2405.12823/BCDAndExamples.lean`) gives an explicit $2 \times 2$ witness ($\mathbf{A}_1 = \mathbf{e}_1\mathbf{e}_1^\top$, $\mathbf{A}_2 = \mathbf{e}_2\mathbf{e}_2^\top$, $\mathbf{Z} = \mathbf{I}_2 \in \mathcal{M}^{[2]}$, $\mathbf{G} = \begin{bsmallmatrix} 0 & 1 \\ 1 & 0 \end{bsmallmatrix} \in T_{\mathbf{Z}}\mathcal{M}^{[2]}$) where $2\mathrm{proj}_{T_{\mathbf{Z}}\mathcal{M}^{[2]}}(\mathbf{G}) \ne \mathbf{G} - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 + \alpha_2^*\mathbf{A}_2)$.

2. **Section 3.2, EPG sign convention (`main_final.tex`, line 965)**:
   - **Printed formula**: $\mathbf{W}_{k+1} = [\mathbf{W}_k - \eta \nabla F(\mathbf{W}_k)]_+$ with $\eta \ge 0$ for `(W-subproblem)`.
   - **Note**: Equation `(W-subproblem)` (`main_final.tex`, line 908) is formulated as a maximization $\arg\max_{\mathbf{W} \ge \mathbf{0}} F(\mathbf{W})$ and Proposition 6 (`prop:gradient_W`, line 970) computes $+\nabla F(\mathbf{W})$. Projected gradient ascent maximizing $F(\mathbf{W})$ therefore updates via $[\mathbf{W}_k + \eta \nabla F(\mathbf{W}_k)]_+$ (whereas $[\mathbf{W}_k - \eta \nabla F(\mathbf{W}_k)]_+$ is gradient descent minimizing $F(\mathbf{W})$).
   - **Formalized statement & counterexample**: `epgUpdateW` (`Papers/arxiv-2405.12823/TwistedSpectrahedronWSubproblem.lean`) uses the ascent direction $[\mathbf{W}_k + \eta \nabla F(\mathbf{W}_k)]_+$ matching the maximization objective in `(W-subproblem)`, and `section3_2_epg_sign_counterexample` (`Papers/arxiv-2405.12823/BCDAndExamples.lean`) provides an explicit $2 \times 1$ witness ($\mathbf{M} = \begin{bsmallmatrix} 1 \\ 0 \end{bsmallmatrix}$, $\mathbf{H} = \begin{bsmallmatrix} 1 \end{bsmallmatrix}$, $\mathbf{W}_0 = \begin{bsmallmatrix} 1 \\ 1 \end{bsmallmatrix} > \mathbf{0}$, $\eta = \sqrt{2}$) where $F([\mathbf{W}_0 - \eta \nabla F(\mathbf{W}_0)]_+) < F(\mathbf{W}_0) < F([\mathbf{W}_0 + \eta \nabla F(\mathbf{W}_0)]_+)$.

3. **Appendix A, intermediate chain-rule step for Proposition 1 (`main_final.tex`, lines 1314–1331)**:
   - **Note**: In Appendix A, the intermediate chain-rule derivation for $h(\mathbf{x}) = (f(\mathbf{x}))^2$ prints $2f(\mathbf{x})\nabla f(\mathbf{x}) = \frac{\langle \mathbf{A}\mathbf{x}+\mathbf{b}, \mathbf{c}\rangle}{2\|\mathbf{D}\mathbf{x}+\mathbf{e}\|_2} \nabla f(\mathbf{x})$ (placing $2$ in the denominator rather than the numerator) and divides by $\langle \mathbf{A}\mathbf{x}+\mathbf{b}, \mathbf{c}\rangle$. The final gradient formula in Proposition 1 (`prop:grad_f`) is unaffected; in `Papers/arxiv_2405_12823/GradientTools.lean` (`hasGradientAt_affine_div_norm`, `gradient_affine_div_norm`), Proposition 1 is proved directly via the quotient/inverse rules for all $\mathbf{x}$ with $\mathbf{D}\mathbf{x}+\mathbf{e} \neq \mathbf{0}$.

## Source & Attribution

- **Title**: *Chordal-NMF with Riemannian Multiplicative Update* (*A new Riemannian Multiplicative Updates for Chordal Nonnegative Matrix Factorization*)
- **Author(s)**: Flavia Esposito, Andersen Ang
- **Copyright**: Copyright © 2024–2025 Flavia Esposito, Andersen Ang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12823 (`arXiv:2405.12823`); arXiv math.OC (2024; revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, derivations, and synthetic cone-invariance properties in `arXiv:2405.12823` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Empirical runtime benchmarks and remote-sensing image reconstructions in Section 4 (Monte Carlo speed rankings, Apulia Copernicus multispectral image experiments, and Samson hyperspectral unmixing figures/tables) are experimental evaluations outside the theorem-proving scope; the synthetic cone dataset $\mathbf{M}^{\epsilon,\delta} = \mathbf{W}_{\mathrm{true}}\mathbf{H}_{\mathrm{true}}^{\epsilon,\delta}$ in Section 4.2 and its exact attenuation-invariance property are formalized in `Papers.arxiv_2405_12823.BCDAndExamples`.

## Module Map

- `Papers/arxiv-2405.12823.lean`: root module importing and exporting all components of `Papers.arxiv_2405_12823`.
- `Papers/arxiv-2405.12823/ChordalDistance.lean`:
  - Definition 1 (`def:chord_dist`, `sqChordalDist`), unsquared ray-to-ray chordal distance (`chordalDistBar`), column-wise $\ell_2$-normalization (`normalizeCols`, `normalizeCols_mem_unitColNormSet` using `Matrix.unitColNormSet` from `PaperLib.Analysis.Matrix.MetricProjection`, and `normalizeCols_isEntrywiseNonneg` using `Matrix.IsEntrywiseNonneg` from `PaperLib.LinearAlgebra.Matrix.Metzler`), the Chordal-NMF objective (`def:chordal_NMF`, `chordalNMFObjective`), column-scaling invariance (`chordalNMFObjective_smul_cols`), and the unit-column Frobenius identity (`eqn:NMF_Fnorm_expand_unit`, `half_frobenius_norm_sq_eq_sum_one_sub_inner`).
- `Papers/arxiv-2405.12823/GradientTools.lean`:
  - Outer-product identity (`formula:tensor`, `vecMulVec_mulVec_eq_inner_smul`), Proposition 1 and Appendix A (`prop:grad_f`, `hasGradientAt_affine_div_norm`, `gradient_affine_div_norm`), $h$-subproblem linear gradient (`hasGradientAt_one_sub_inner_mulVec`), and single-ray Frobenius directional derivative (`hasDerivAt_frobenius_ray_term`).
- `Papers/arxiv-2405.12823/RiemannianMU.lean`:
  - Unit-sphere metric retraction (`metric_retraction`, `metricRetraction`, `hasDerivAt_metricRetraction_curve`), element-wise gradient sign decomposition (`vecPosPart`, `vecNegPart`, `matPosPart`, `matNegPart`), Proposition 2 (`prop:RMU_update`, `rmuUpdate`, `rmu_cancellation`, `rmuUpdate_nonneg`, `rmuUpdate_mem_sphere`), critical-point stationarity (`rmuUpdate_fixed_of_grad_eq_zero`), and abstract Block Coordinate Descent feasibility (`alg:BCD`, `bcdIter_isEntrywiseNonneg`).
- `Papers/arxiv-2405.12823/EllipsoidHSubproblem.lean`:
  - Section 3.1 and Appendix B: positive definiteness of $\mathbf{W}^\top\mathbf{W}$ for injective $\mathbf{W}$ (`posDef_transpose_mul_self_of_injective`), ellipsoid manifold $\mathcal{E}_{\mathbf{A}}^{r-1}$ (`def:ellipsoid-h`, `ellipsoidSet`), tangent space $T_{\boldsymbol{\zeta}}\mathcal{E}_{\mathbf{A}}^{r-1}$ (`def:TangentEllipse`, `ellipsoidTangentSpace`), Proposition 3 (`prop:projTE_h`, `projEllipsoidTangent`, `projEllipsoidTangent_eq_starProjection`), Proposition 4 (`prop:restract_h`, `retractEllipsoid`, `hasDerivAt_retractEllipsoid_curve`), and the column-wise $h$-subproblem RMU update (`rmuUpdateH`, `rmuUpdateH_nonneg`, `rmuUpdateH_mem_ellipsoid`).
- `Papers/arxiv-2405.12823/TwistedSpectrahedronWSubproblem.lean`:
  - Section 3.2, Appendix C, and Appendix D: Frobenius inner-product reformulation (`wSubproblemObjective`, `wSubproblemObjective_eq_sum_ray`), twisted spectrahedron shell $\mathcal{M}_j$ (`eq:matrix_man`, `twistedSpectrahedron`), tangent space $T_{\mathbf{Z}}\mathcal{M}_j$ (`def:TangentMatrixMan`, `twistedTangentSpace`), Proposition 7 (`prop:orth_projMatrixMan`, `projTwistedTangent`, `projTwistedTangent_unique`), Proposition 8 (`prop:retract_Mj`, `retractTwisted`, `hasDerivAt_retractTwisted_curve`), Lemma 5 (`RMU_W_n1`, `rmuUpdateW1`, `rmuUpdateW1_isEntrywiseNonneg`, `rmuUpdateW1_mem_twistedSpectrahedron`), Proposition 6 (`prop:gradient_W`, `wSubproblemGrad`, `hasDerivAt_wSubproblemObjective`), Euclidean Projected Gradient ascent (`epgUpdateW`), and the $n = 2$ product spectrahedra $\mathcal{M}^{[2]}$ (`eq:matrix_mantot`, `spectrahedra2`, `vec_mul_linComb_eq_kronecker`, `projSpectrahedra2`).
- `Papers/arxiv-2405.12823/BCDAndExamples.lean`:
  - Concrete Chordal-NMF BCD iteration combining column-wise ellipsoid RMU on $\mathbf{H}$ and matrix-wise EPG on $\mathbf{W}$ (`chordalNMFIter`, `chordalNMFIter_isEntrywiseNonneg`), Section 4.2 synthetic cone dataset (`syntheticWTrue`, `syntheticHTrue`, `syntheticM`, `chordalNMFObjective_synthetic_eq_zero`, `normalizeCols_syntheticM_indep_delta`), counterexamples for Appendix D Eq. `(M2:grad)` and Section 3.2's EPG sign convention (`appendixD_M2_grad_factor_two_counterexample`, `section3_2_epg_sign_counterexample`), and joint non-vacuity witnesses (`witness_ellipsoid_rmu_feasible`, `witness_twistedSpectrahedron_rmu_feasible`).
