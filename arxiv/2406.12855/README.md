# Formalization of `arXiv:2406.12855v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shou-Jyun Zou, *Moving frame and spin field representations of submanifolds in flat space*, `arXiv:2406.12855v1`.

## Scope and Overview

This formalization verifies the Clifford-algebraic spin field representation of 4-dimensional pseudo-Riemannian submanifolds in 10-dimensional Minkowski space $\mathbb{R}^{1,9}$, the equivalence with Cartan's moving frame method, the Gauss–Codazzi–Ricci integrability equations, explicit ansatz families (Type 1, Type 2, planar rotations, Lorentz boosts, and normal volume-element symmetry), the $S^3 \times \mathbb{R}$ example (including induced metric and Levi-Civita Riemannian curvature verification), spin-field product generation formulas, and the Section 3.3 decomposition framework (recording the open decomposition conjecture as an explicit `Prop` definition `GeneralSolutionDecompositionConjecture` and proving its constructive converse `prod_elementarySpinFactors_isSpinField` unconditionally).

All proofs are checked by the Lean 4 kernel (`v4.36.0`) using only the standard Lean axioms, built on top of `Mathlib`'s `CliffordAlgebra` and `TauCeti`'s Clifford algebra library inside `namespace Papers.arxiv_2406_12855`.

## Module Structure

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| `Papers/arxiv_2406_12855/Defs.lean` | Minkowski metric $\eta_{IJ}$, tangent/normal index embeddings, $Cl_{1,9}$, `IsMovingFrame`, curvature residuals, `IsSpinField`, `deformedFrame`, `killingBivector`, `SatisfiesKillingSpinEq` | Section 2 (`eq:moving_frame_equation`–`eq:killing_spin_field_equation`) |
| `Papers/arxiv_2406_12855/MovingFrameCalculus.lean` | Coordinate partial calculus `partialCl`, deformed-frame orthonormality, $\tilde{\psi}\psi$ conservation, commutator identities, spin field $\implies$ moving frame equations | Section 2.2 (lines 338–361) |
| `Papers/arxiv_2406_12855/MovingFrame.lean` | Bivector curvature 2-form vanishing, Gauss–Codazzi–Ricci equations from spin field integrability $\partial_\alpha\partial_\beta\psi = \partial_\beta\partial_\alpha\psi$, and curved witness (`spinField_integrable_sphere_witness`) | Section 2.2 (lines 364–385) |
| `Papers/arxiv_2406_12855/MovingFrameTheory.lean` | Direct Section 2.1 Cartan moving-frame consequences: induced metric, connection antisymmetry, first structure equations, Gauss–Codazzi–Ricci equations, and curved witness | Section 2.1 (lines 199–282) |
| `Papers/arxiv_2406_12855/SphereCurvature.lean` | Explicit $S^3 \times \mathbb{R}$ spin field $\psi_{\mathrm{ex}}$, Killing spin PDE verification, intrinsic curvature tensor $R_{12}{}^{12} = R_{13}{}^{13} = R_{23}{}^{23} = -4/(1+r^2)^2$, Gauss–Codazzi–Ricci residuals | Section 3.1.1 (lines 480–523, `eq:curvature_tensors`) |
| `Papers/arxiv_2406_12855/SphereExample.lean` | Deformed moving frame $\mathbf{e}_I = \tilde{\psi}_{\mathrm{ex}}\hat{e}_I\psi_{\mathrm{ex}}$, sign discrepancy witness in $\mathbf{e}_3$, immersion $\mathbf{q}$, vielbein $\vartheta$, Cartan system, and induced metric $g_{\mu\nu}$ | Section 3.1.1 (lines 524–538) |
| `Papers/arxiv_2406_12855/SphereMetricCurvature.lean` | Inverse metric $g^{\alpha\beta}$, Koszul Christoffel symbols $\Gamma^\lambda_{\alpha\beta}$, vielbein compatibility, coordinate Riemann tensor $R^\lambda{}_{\sigma\alpha\beta}$, and consistency with `intrinsicCurvature` | Section 3.1.1 (lines 536–537) |
| `Papers/arxiv_2406_12855/AnsatzCore.lean` | Normal volume-element symmetry $H \mapsto -H$, normal planar rotations with vanishing curvature, and shared multivector calculus helpers | Section 3 (lines 396–413) |
| `Papers/arxiv_2406_12855/TypeOneAnsatz.lean` | Type 1 ansatz $\psi = f + \sum_\mu f^{\mu 5}\hat{e}_\mu\hat{e}_5$ existence, unique coefficient extraction, and non-vacuity witness (`type1SpinField_nonvacuity`) | Section 3.1 (lines 419–473) |
| `Papers/arxiv_2406_12855/AnsatzSolutions.lean` | Type 2 ansatz $\psi = f + \sum_k f^{1k}\hat{e}_1\hat{e}_k$ norm identity, spin-field verification, and Killing spin PDE solution | Section 3.2 (lines 621–660) |
| `Papers/arxiv_2406_12855/SpinFieldProduct.lean` | Footnote 4 non-vector-preserving counterexample $T$, spin-field product closure (`spinField_mul_isSpinField`), and general Killing spin PDE product rule (`spinField_mul_killing_pde`) | Section 2.2 fn. 4 (lines 305–309), Section 3.1.2 (lines 548–558) |
| `Papers/arxiv_2406_12855/TypeOneProduct.lean` | Exact Type 1 product transformation formulas (`type1ProdOmega`, `type1ProdH`, `type1ProdA` retaining both $\omega^{(1)}$ and $H^{(1)}$), solution generation, and 5 counterexamples to printed formulas | Section 3.1.2, Appendix A |
| `Papers/arxiv_2406_12855/TypeTwoAnsatz.lean` | Type 2 unique coefficient extraction (`type2SpinField_killing_coefficients`) and non-vacuity witness (`type2SpinField_nonvacuity`) | Section 3.2 (lines 621–669) |
| `Papers/arxiv_2406_12855/TypeTwoProduct.lean` | Exact Type 2 product transformation formulas, solution generation, 4 counterexamples to printed coefficients, and curved product non-vacuity witness | Section 3.2.1, Appendix B |
| `Papers/arxiv_2406_12855/GeneralDecomposition.lean` | Rotation conjugation, normal volume-element `IsSpinField` preservation, tangent rotations and Lorentz boosts, general Type 1/2 factors, `IsElementarySpinFactor`, `GeneralSolutionDecompositionConjecture`, constructive converse, and non-vacuity witnesses (`type1SpinFieldOp_mul_H1_nonvacuity`, `prod_elementarySpinFactors_nonvacuity`) | Section 2.2 (l. 296), Section 3 (ll. 404–412), Section 3.3 |
| `Papers/arxiv_2406_12855.lean` | Public umbrella module re-exporting all 15 modules | Entire paper (`arXiv:2406.12855v1`) |

## Formalization Notes

During formalization of `moving_frame_and_spin_field_representations_of_submainfolds.tex` (`arXiv:2406.12855v1`), ten local typographical discrepancies in displayed intermediate/product expressions were identified, explicitly disproved via concrete examples in Lean 4, and resolved using the exact Clifford-algebraic expressions:

1. **Deformed frame $\mathbf{e}_3$ in Section 3.1.1 (`moving_frame_and_spin_field_representations_of_submainfolds.tex:531`, `arXiv:2406.12855v1`):**
   - Printed $\hat{e}_2$-component of $\mathbf{e}_3 = \tilde{\psi}\hat{e}_3\psi$ has $+\frac{2x_2 x_3}{1+r^2}$ instead of $-\frac{2x_2 x_3}{1+r^2}$. With the printed `+` sign, $\mathbf{e}_2 \cdot \mathbf{e}_3 = 4/9 \neq 0$ at $x = (0,0,1,1)$ (proved in `Papers.arxiv_2406_12855.sphereFrameVec_e3_sign_erratum`). `sphereFrameVec` uses the exact Clifford conjugation coefficient $-\frac{2x_2 x_3}{1+r^2}$, under which $\{\mathbf{e}_I\}$ is orthonormal and solves Cartan's moving frame system.

2. **Type 1 product formulas in Section 3.1.2 and Appendix A (`moving_frame_and_spin_field_representations_of_submainfolds.tex:578,585,586,592,813,815,816,818`, `arXiv:2406.12855v1`):**
   - $\omega'^{\mu\nu}_\alpha$ (lines 578, 813): the printed diagonal multiplier $(f)^2 + \sum_{\gamma \neq \mu,\nu} f_{\gamma 5}f^{\gamma 5}$ omits the $\gamma = \mu, \nu$ diagonal terms while summing the cross terms over all $\gamma$ (`Papers.arxiv_2406_12855.type1Prod_omega_erratum_counterexample`). The exact coefficient in `type1ProdOmega` uses $(f)^2 + \sum_\gamma \eta_{\gamma\gamma}(f^{\gamma 5})^2$.
   - $H'^{\mu 5}_\alpha$ (lines 585, 815): the printed formula omits both the additive $H^{(1)\;\mu 5}_\alpha$ term present in lines 563 and 570 (`Papers.arxiv_2406_12855.type1Prod_H5_missing_H1_counterexample`) and the $\gamma = \mu$ diagonal term $+\eta_{\mu\mu}(f^{\mu 5})^2$, while carrying a factor of $2$ on $\sum_{\gamma \neq \mu} f_{\gamma 5}f^{\gamma 5}$ and $4$ instead of $2$ on the $\gamma \neq \mu$ cross sum (`Papers.arxiv_2406_12855.type1Prod_H5_erratum_counterexample`). `type1ProdH` implements the exact Clifford conjugation formula including $H^{(1)\;\mu 5}_\alpha$.
   - $H'^{\mu i}_\alpha$ for $i \neq 5$ (lines 586, 816): the printed formula omits the $\gamma = \mu$ diagonal term $-\eta_{\mu\mu}(f^{\mu 5})^2$ and prints $+2$ instead of $-2$ on the $\gamma \neq \mu$ cross sum (`Papers.arxiv_2406_12855.type1Prod_Hi_erratum_counterexample`).
   - $A'^{5i}_\alpha$ (lines 592, 818): the printed factor $(f)^2 - 2\sum_\gamma f_{\gamma 5}f^{\gamma 5}$ carries an extra factor of $2$ (`Papers.arxiv_2406_12855.type1Prod_A5i_erratum_counterexample`). The exact formula in `type1ProdA` uses $(f)^2 - \sum_\gamma \eta_{\gamma\gamma}(f^{\gamma 5})^2$.

3. **Type 2 product formulas in Section 3.2.1 and Appendix B (`moving_frame_and_spin_field_representations_of_submainfolds.tex:698,705,706,712,850,851,852,853`, `arXiv:2406.12855v1`):**
   - $\omega'^{1\mu}_\alpha$ (lines 698, 850): the printed formula carries an extra factor of $2$ in $(f)^2 - 2(f^1{}_k f^{1k})$ (`Papers.arxiv_2406_12855.type2Prod_omega1mu_erratum_counterexample`). The exact expression in `type2ProdOmega` uses $(f)^2 - \sum_k (f^{1k})^2$.
   - $H'^{1i}_\alpha$ (lines 705, 852): the printed formula restricts the quadratic diagonal sum to $k \neq i$ while doubling $1 \mapsto 2$ and $2 \mapsto 4$ (`Papers.arxiv_2406_12855.type2Prod_H1i_erratum_counterexample`).
   - $H'^{\mu i}_\alpha$ for $\mu \neq 1$ (lines 706, 851): the printed formula omits the $k = i$ diagonal term $-H^{(2)\;\mu i}_\alpha (f^{1i})^2$ while keeping $k = i$ in the final sum (`Papers.arxiv_2406_12855.type2Prod_Hmui_erratum_counterexample`).
   - $A'^{ij}_\alpha$ (lines 712, 853): the printed formula restricts the first sum to $k \neq i, j$ while keeping $m = i, j$ in the subsequent sums (`Papers.arxiv_2406_12855.type2Prod_Aij_erratum_counterexample`).

4. **Section 3.3 open conjecture and Figure 1 (`moving_frame_and_spin_field_representations_of_submainfolds.tex:172-176,727-740`, `arXiv:2406.12855v1`):**
   - `fig1.png` illustrates the three coordinate conventions formalized in `Defs.lean` (ambient fixed frame $\hat{e}_I$, moving frame $\mathbf{e}_I$ split into tangent and normal components, and local coordinates $x^{\underline{\mu}}$).
   - The local product decomposition statement of Section 3.3 is explicitly stated as an open `Prop` definition `Papers.arxiv_2406_12855.GeneralSolutionDecompositionConjecture` (incorporating all five elementary factor families explicitly appearing in lines 727–732, including timelike Lorentz boosts $e^{\theta_{(0\nu)}\hat{e}_0\hat{e}_\nu}$), while its constructive converse `prod_elementarySpinFactors_isSpinField` is proved unconditionally.

## Source & Attribution

- **Source paper:** *Moving frame and spin field representations of submanifolds in flat space*
- **Author:** Shou-Jyun Zou
- **Identifier:** [arXiv:2406.12855v1](https://arxiv.org/abs/2406.12855) (`arXiv:2406.12855v1`)
- **Copyright & License:** Original paper copyright (c) 2024 the author(s), distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer (CC BY 4.0 §5):** The source material and this adapted work are provided as-is without warranties of any kind.
- **Adaptation & Non-Endorsement:** This repository provides an AI-generated Lean 4 formalization and adaptation in which mathematical statements and proofs are translated and formalized in Lean 4. No endorsement by the original author(s) is implied.
