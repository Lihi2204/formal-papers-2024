# Kinetic Derivation of Spatial Distributed Models for Tumor--Immune System Interactions (`arXiv:2410.17420v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Martina Conte** and **Romina Travaglini**,
*"A kinetic derivation of spatial distributed models for tumor-immune system interactions"*,
`arXiv:2410.17420v3` (*Chaos, Solitons & Fractals*, Vol. 200, 116969, 2025; DOI:
`10.1016/j.chaos.2025.116969`).

All definitions, macroscopic PDE derivations, spatially homogeneous ODE equilibria, stability and
bifurcation analyses, nondimensionalizations, drift--diffusion splittings, numerical test
configurations, and source-discrepancy counterexamples from the compiled manuscript (`Clear_Revision.tex`)
are formalized inside `namespace Papers.arxiv_2410_17420` with **zero `sorry`** and under
**standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`).

---

## Source & Attribution

- **Title:** *A kinetic derivation of spatial distributed models for tumor-immune system interactions*
- **Authors:** Martina Conte, Romina Travaglini
- **Identifier:** [arXiv:2410.17420](https://arxiv.org/abs/2410.17420) (`arXiv:2410.17420v3`, DOI: `10.1016/j.chaos.2025.116969`)
- **Publication Venue:** *Chaos, Solitons & Fractals*, Vol. 200, 116969 (2025); arXiv `v3` revision submitted 2026-02-22
- **Original Copyright & License:** Copyright © 2025 the author(s) (journal publication 2025; arXiv `v3` revision 2026). Licensed under the Creative Commons
  Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
  legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer:** Provided without warranties of any kind (see CC BY 4.0 Section 5).
- **Adaptation Notice:** This directory is an AI-generated Lean 4 formalization and mathematical
  adaptation of the original work; no endorsement by the original authors is implied.
- **Formalization Notes:** All minor sign, prefactor, and boundary discrepancies found in
  `Clear_Revision.tex` are documented with explicit Lean 4 counterexamples and sharp repairs under
  [`## Formalization Notes`](#formalization-notes) below.

---

## Module Structure

| Module | Manuscript Scope | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2410_17420.lean`](Papers/arxiv_2410_17420/) | Package root | Re-exports all 8 formalization modules in `Papers.arxiv_2410_17420` |
| [`Papers/arxiv_2410_17420/KineticModel.lean`](Papers/arxiv_2410_17420/KineticModel.lean) | Section 2 (Eqs. (1)–(13)) | Activity intervals, velocity moments, turning operators, Pearson random walk kernel, conservative (`IsConservativeKineticSol`) and proliferative (`IsProliferativeKineticSol`) Boltzmann kinetic systems, immune mass conservation |
| [`Papers/arxiv_2410_17420/MacroscopicDerivation.lean`](Papers/arxiv_2410_17420/MacroscopicDerivation.lean) | Section 3 (Eqs. (14)–(39)) | Myopic diffusion tensor `diffusionTensor`, Chapman--Enskog derivations for linear (`IsMacroLin1Sol`, `IsMacroLin2Sol`), nonlinear cross-diffusion (`IsMacroCrossSol`), and nonlinear self-diffusion (`IsMacroNonlinSol`) PDEs, plus `erratum_fv_firstorder_counterexample` |
| [`Papers/arxiv_2410_17420/MacroscopicWitnesses.lean`](Papers/arxiv_2410_17420/MacroscopicWitnesses.lean) | Section 3 witnesses & Eq. (39) | Positive `UnitSphere 2` non-vacuity witnesses for all 4 macroscopic PDE systems (`exists_positive_isMacroLin1Sol`--`exists_positive_isMacroNonlinSol`) and `erratum_eq576_d12_d21_counterexample` |
| [`Papers/arxiv_2410_17420/HomogeneousConservative.lean`](Papers/arxiv_2410_17420/HomogeneousConservative.lean) | Section 4.1 (conservative 2-pop linear & cross-diffusion ODEs, Fig. 1) | Conservative 3-pop and 2-pop cross-diffusion ODEs, invariant first quadrant, physical strip $[0, \infty) \times [0, I]$, and tumor-free axis, stability `isLyapunovStable_homoCross_zero_iff` ($1/A < I_0$), boundary counterexamples (`consLin1E2_boundary_counterexample`, `homoCross_boundary_counterexample`), transcritical bifurcation `exists_transcritical_branch_homoCross`, Figure 1 witnesses |
| [`Papers/arxiv_2410_17420/HomogeneousProliferativeLin.lean`](Papers/arxiv_2410_17420/HomogeneousProliferativeLin.lean) | Section 4.2.1 (proliferative 3-pop linear-diffusion ODEs & equilibria) | Proliferative 3-pop ODE system, octant invariance, equilibria `prolLin3E1`--`prolLin3E4`, sharp positivity criteria, Figure 3 witnesses, `erratum_eq686_sign_witness`, `erratum_eq703_H_counterexample`, `erratum_eq726_counterexample` |
| [`Papers/arxiv_2410_17420/ProliferativeNonlinEquilibria.lean`](Papers/arxiv_2410_17420/ProliferativeNonlinEquilibria.lean) | Section 4.2.2 (proliferative 2-pop nonlinear ODEs, Table 1) | Proliferative 2-pop ODE system, equilibria `prolNonlinE1`--`prolNonlinE4`, complete sharp classification for Table 1 (`table1_scenario1`--`table1_scenario4`), `erratum_eq753_counterexample`, and Table 1 boundary counterexamples |
| [`Papers/arxiv_2410_17420/ProliferativeNonlinStability.lean`](Papers/arxiv_2410_17420/ProliferativeNonlinStability.lean) | Section 4.2.2 (stability, Hopf threshold $\bar{B}$, Figs. 2–3) | Jacobian analysis, instability of $E_1, E_4$, stability/instability of $E_2, E_3$, Crandall--Rabinowitz transcritical bifurcation at $H = 1$, Hopf bifurcation locus `hopf_at_bBar` at $B = \bar{B}$, Figure 2 & 3 witnesses |
| [`Papers/arxiv_2410_17420/AdimensionalPDE.lean`](Papers/arxiv_2410_17420/AdimensionalPDE.lean) | Section 5 (adimensional PDE systems & numerical test setups) | Dimensionless PDE systems (`IsAdimLin1Sol`, `IsAdimCrossSol`, `IsAdimLin2Sol`, `IsAdimNonlinSol`), exact scaling equivalences, chemotactic drift--diffusion splittings (`gradient_crossDiffusivity`, `gradient_selfDiffusivity`), Test 1 & 2 Gaussian data on `[0, 2]²`, positive equilibrium witnesses |

---

## Formalization Notes

All discrepancies listed below are verified directly against the active compiled source in
`Clear_Revision.tex` (`arXiv:2410.17420v3`, DOI `10.1016/j.chaos.2025.116969`)
and formalized in `Papers/arxiv_2410_17420/` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Every issue below is a local repairable sign, prefactor, or boundary discrepancy; all
compiled theorems, propositions, definitions, and models are formalized cleanly and unconditionally
without `sorry`.

1. **Spatially Varying Turning Rate in First-Moment Velocity Closure (`Clear_Revision.tex`, Section 3.1, Eq. (21) and adjacent unnumbered equations):**
   At leading order $O(1)$, the unnumbered first-moment velocity balance immediately preceding Eq. (21) reads
   $\nabla_{\mathbf{x}} \cdot \!\left(\int_{\mathbf{V}} \mathbf{v} \otimes \mathbf{v} \, T(\mathbf{x}, \mathbf{v}) \, d\mathbf{v} \, p_i^\varepsilon\right) = -\lambda(\mathbf{x}) \int_{\mathbf{V}} \mathbf{v} \, h_i^\varepsilon \, d\mathbf{v}$.
   Dividing by $\lambda(\mathbf{x})$ and substituting the unnumbered diffusion tensor definition
   $\mathbb{D}_i(\mathbf{x}) := \lambda(\mathbf{x})^{-1} \int_{\mathbf{V}} T(\mathbf{x}, \mathbf{v}) \, \mathbf{v} \otimes \mathbf{v} \, d\mathbf{v}$
   immediately following Eq. (21), Eq. (21) pulls $\lambda(\mathbf{x})^{-1}$
   inside the spatial divergence $\nabla_{\mathbf{x}} \cdot$ to write
   $\nabla_{\mathbf{x}} \cdot [\mathbb{D}_i(\mathbf{x}) p_i^\varepsilon] = -\int_{\mathbf{V}} \mathbf{v} \, h_i^\varepsilon \, d\mathbf{v}$.
   When $\lambda(\mathbf{x})$ varies spatially ($\nabla \lambda(\mathbf{x}) \ne 0$), pulling $\lambda(\mathbf{x})^{-1}$ inside
   $\nabla_{\mathbf{x}} \cdot$ omits the extra gradient term $+(p_i^\varepsilon / \lambda(\mathbf{x})) \mathbb{D}_i(\mathbf{x}) \nabla \lambda(\mathbf{x})$.
   `Papers.arxiv_2410_17420.firstMoment_closure_general` proves the exact varying-$\lambda$ identity
   $-\int_{\mathbf{V}} \mathbf{v} \, h \, d\mu_V = \nabla_{\mathbf{x}} \cdot (p \mathbb{D}) + (p / \lambda) \mathbb{D} \nabla \lambda$,
   `Papers.arxiv_2410_17420.firstMoment_closure` recovers Eq. (21) under $\nabla \lambda(\mathbf{x}) = 0$,
   and `Papers.arxiv_2410_17420.erratum_fv_firstorder_counterexample` constructs an explicit counterexample on
   `UnitSphere 1` (`n = 1`) with `T₀ = pearsonWalkKernel 1`, $\lambda(x) = x_0 + 2$, $p \equiv 1$, and $h \equiv 0$, where
   the $O(1)$ balance holds everywhere yet $-\int \mathbf{v} h \, d\mu_V = 0 \ne -1/4 = \nabla_{\mathbf{x}} \cdot (p \mathbb{D})(0)$.
   In all downstream Section 3--5 reductions with spatially uniform turning frequency $\lambda$, $\nabla \lambda = 0$ and both forms coincide.

2. **Rate Index $\bar{d}_{12}$ vs. $\bar{d}_{21}$ in Nonlinear Self-Diffusion Macroscopic Equation (`Clear_Revision.tex`, Section 3.3, Eqs. (34), (38), and (39)):**
   In Section 3.3, Eq. (39) is obtained by summing Eq. (38)
   with the active-immune equation in Eq. (34), which carries $-\bar{d}_{21} n_1 n_2$.
   However, Eq. (39) prints $-\bar{d}_{12} \bar{d}_{35} n_5 n_1$ in the $N$-equation even though the identification
   $\bar{d}_{12} = \bar{d}_{21}$ is not introduced until Section 4.1.
   `Papers.arxiv_2410_17420.IsMacroNonlinSol` and `Papers.arxiv_2410_17420.isMacroNonlinSol_of_chapmanEnskog` formalize the exact
   un-strengthened $-\bar{d}_{21}$ equation without assuming $\bar{d}_{12} = \bar{d}_{21}$,
   `Papers.arxiv_2410_17420.isMacroNonlinSol_eqN_printed_of_d12_eq_d21` recovers the printed $-\bar{d}_{12}$ form whenever
   $\bar{d}_{12} = \bar{d}_{21}$ (used in Sections 4--5), and `Papers.arxiv_2410_17420.erratum_eq576_d12_d21_counterexample`
   exhibits an explicit `UnitSphere 2` solution with $\bar{d}_{12} = 1 \ne 2 = \bar{d}_{21}$ satisfying all Section 3.3 hypotheses
   for which the printed $-\bar{d}_{12}$ equation evaluates to $0 \ne 5$.

3. **Boundary of the Disease-Free Equilibrium Stability Region and Coexistence Determinant in Conservative ODEs (`Clear_Revision.tex`, Section 4.1):**
   - For the conservative linear-diffusion two-population ODE system in Section 4.1, on the boundary $A = 1/I$ the coexistence
     equilibrium merges with $E_1$ and $\det(\mathcal{J}(E_2)) = 0$ rather than strictly negative (`Papers.arxiv_2410_17420.consLin1E2_boundary_counterexample`).
   - For the adimensional conservative cross-diffusion ODE system in Section 4.1, the paper states
     that the tumor-free equilibrium $E_1 = 0$ is locally asymptotically stable whenever $I_0 \ge 1/A$.
     At the critical threshold $I_0 = 1/A$, the linear part of $dY_1/d\tau$ at $E_1$ vanishes, leaving the
     strictly positive quadratic term $+ A (1 + B I_0) Y_1^2 / (C + A Y_1) > 0$ (`A > 0`, `B > 0`).
     `Papers.arxiv_2410_17420.homoCross_boundary_counterexample` proves that at $A = B = C = I_0 = 1$,
     $E_1 = 0$ is not Lyapunov stable, and `Papers.arxiv_2410_17420.isLyapunovStable_homoCross_zero_iff`
     establishes the sharp necessary and sufficient condition $1/A < I_0$ (with a forward transcritical
     bifurcation at $I_0 = 1/A$ in `Papers.arxiv_2410_17420.exists_transcritical_branch_homoCross`).

4. **Sign Typo in Dimensional Three-Population Proliferative System (`Clear_Revision.tex`, Section 4.2.1):**
   In the third equation of the dimensional three-population proliferative ODE system in Section 4.2.1,
   the passive-immune interaction term with interleukins is printed with a plus sign $+\bar{d}_{35} n_3(t) n_5$,
   conflicting with both the kinetic equation (Section 2.2, Eq. (13)) and the
   nondimensionalized three-population proliferative ODE system in Section 4.2.1 (which has $-C Y_3(t)$).
   `Papers.arxiv_2410_17420.erratum_eq686_sign_witness` witnesses this sign discrepancy, while
   `Papers.arxiv_2410_17420.homoProlLin3DimField` uses $-\bar{d}_{35} n_3 n_5$ to recover the exact
   dimensionless coefficient $-C Y_3$ in `Papers.arxiv_2410_17420.homoProlLin3Field`.

5. **Missing Factor of `A` in Coexistence Equilibria `E₃, E₄` & `n₄²` in `H` (`Clear_Revision.tex`, Section 4.2.1):**
   - In Section 4.2.1, the parameter definition of $H$ prints $\frac{n_2^* \kappa_2}{\delta_{14} n_4}$ (missing
     a factor of $n_4$ in the denominator relative to $H = G Y_2^*$ and the adimensional three-population proliferative ODE system);
     `Papers.arxiv_2410_17420.erratum_eq703_H_counterexample` exhibits an explicit dimensional parameter tuple
     (`n₄ = 2`) where the printed formula disagrees with $G Y_2^*$ ($1/2 \ne 1/4$), while
     `Papers.arxiv_2410_17420.toProlLin3Params` uses $\kappa_2 n_2^* / (\delta_{14} n_4^2)$ so the
     nondimensionalization is exact.
   - In Section 4.2.1, the coexistence coordinates $\bar{Y}_3^\pm$ of the adimensional three-population proliferative ODE system omit a
     prefactor $A$ multiplying outside the square root, printing $\pm \sqrt{(AC - E)^2 - 4BCE}$ instead of
     $\pm A\sqrt{(AC - E)^2 - 4BCE}$ (the quadratic discriminant is $A^2((AC - E)^2 - 4BCE)$).
     `Papers.arxiv_2410_17420.erratum_eq726_counterexample` exhibits an explicit parameter tuple where the
     printed formula fails to annihilate the three-population proliferative ODE vector field, while
     `Papers.arxiv_2410_17420.prolLin3E3`, `Papers.arxiv_2410_17420.prolLin3E4`, and
     `Papers.arxiv_2410_17420.homoProlLin3Field_coexistence_iff` formalize the exact roots and steady-state
     equivalence.

6. **Numerator/Denominator Structure in Coexistence Equilibria `E₃, E₄` of the Two-Population Nonlinear ODE System (`Clear_Revision.tex`, Section 4.2.2):**
   In Section 4.2.2, the first coordinate of $E_3, E_4$ for the adimensional two-population nonlinear self-diffusion ODE system is printed with
   denominator $A (\bar{Y}_N^\pm)^2$ rather than $A \bar{Y}_N^\pm$ (since $\dot{Y}_1 = 0$ gives
   $Y_1 = (D P Y_N^2 + (H P - G) Y_N + H) / (A Y_N)$). `Papers.arxiv_2410_17420.erratum_eq753_counterexample`
   verifies that the printed formula leaves a nonzero steady-state residual on concrete
   parameters, while `Papers.arxiv_2410_17420.prolNonlinE3` and `Papers.arxiv_2410_17420.prolNonlinE4`
   prove the exact steady-state identities.

7. **Boundary & Sign Conditions in Table 1 (`Clear_Revision.tex`, Section 4.2.2, Table 1):**
   Table 1 classifies non-negativity of $E_3$ and $E_4$ for the adimensional two-population nonlinear self-diffusion ODE system under $A > P$:
   in Scenario 2 ($G/A \le H < 2G/(A+P)$), $D_+^*$ and $D_-^*$ swap ordering ($D_+^* \le D_-^*$) so $E_4$ (not $E_3$)
   is the branch that loses non-negativity at $D < D_+^*$, and on the boundary $D = D_+^*$ with $B \le B^*$,
   $E_3$ remains negative when $D < D_-^*$ (only $E_4$ is non-negative). Explicit counterexamples are proved in
   `Papers.arxiv_2410_17420.erratum_table1_scenario2_le_bStar_counterexample`,
   `Papers.arxiv_2410_17420.erratum_table1_scenario2_gt_bStar_counterexample`, and
   `Papers.arxiv_2410_17420.erratum_table1_scenario3_le_bStar_counterexample`, while the sharp classification
   across all scenarios is proved in `Papers.arxiv_2410_17420.table1_scenario1`,
   `Papers.arxiv_2410_17420.table1_scenario1_boundary`, `Papers.arxiv_2410_17420.table1_scenario2_le_bStar`,
   `Papers.arxiv_2410_17420.table1_scenario2_gt_bStar`, `Papers.arxiv_2410_17420.table1_scenario3_le_bStar`,
   `Papers.arxiv_2410_17420.table1_scenario3_gt_bStar`, and `Papers.arxiv_2410_17420.table1_scenario4`.

8. **Parenthesization & Numerical Parameter Typos in Hopf Locus and Figure Captions (`Clear_Revision.tex`, Section 4.2.2 and Section 5):**
   - In Section 4.2.2, the Hopf bifurcation threshold $\bar{B} = \frac{H}{P} \frac{(A - P)^2}{(H + 1)^2}$
     has a stray closing parenthesis in TeX; `Papers.arxiv_2410_17420.hopf_at_bBar` proves the exact
     trace-zero and transversality conditions at `nonlinBBar`.
   - In Section 4.2.2, the running text mentions $B = 0.5$ for the unstable focus example
     ($A = G = 1.5, P = 0.5, H = 4.5$), whereas the caption of Figure 2 and the plotted
     limit cycle in `Hopf.png` use $B = D = 0.25$ (at $B = 0.5 = \tilde{B}$, $\operatorname{tr} J(E_3) < 0$ and
     $E_3$ hits the existence boundary; also in `BifDiag.png`, $\gamma_1$ hits $H = 1$ at $B = 0.25$ whereas
     $\tilde{D}(1) = (1.5 - 0.5)^2 / 2 = 0.5$). Both are verified in
     `Papers.arxiv_2410_17420.fig2_hopf_unstableFocus_witness` and
     `Papers.arxiv_2410_17420.erratum_fig2_text_and_bdiag_witness`.
   - In Section 5, the caption of Figure 9 prints $\mathcal{D}_2 = 0.05$ (the Test 1
     value) instead of the Test 2 value $\mathcal{D}_2 = 0.01$ used in the Test 2 parameter specification
     (`Papers.arxiv_2410_17420.test2_parameters_witness`).

---

## Verification

Every declaration in `Papers.arxiv_2410_17420` compiles cleanly in Lean 4 with zero `sorry`
and depends solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
