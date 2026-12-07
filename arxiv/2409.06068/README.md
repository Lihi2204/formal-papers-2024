# Formalization of *The nerd snipers problem* (`arXiv:2409.06068`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Boris Alexeev and Dustin G. Mixon's paper
*"The nerd snipers problem"* (`arXiv:2409.06068`). All definitions and theorems live inside the
namespace `Papers.arxiv_2409_06068` and are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

1. **Right-hand certificate configuration in Section 3 / Figure 1 (`main.tex`, lines 526 and 539–551)**
   - **Original statement**: In Section 3 (`main.tex`, line 526) and the right-hand panel of
     Figure 1 (the certificate configurations figure), the authors consider the 5-point
     configuration given (in Tao–Wu indexing, where $t_i = \|\mathbf{r}_i\| / \|\mathbf{r}_{i-1}\|$
     for $i = 2, \dots, 5$) by
     $$\theta_1 = \theta_2 = \theta_3 = \theta_4 = \frac{11\pi}{28}, \qquad t_2 = t_3 = t_4 = \frac{3}{2}, \qquad t_5 = \frac{1}{2}$$
     (in the paper's indexing $t_i = \|\mathbf{r}_{i+1}\| / \|\mathbf{r}_i\|$, this corresponds to
     $t_1 = t_2 = t_3 = \frac{3}{2}$ and $t_4 = \frac{1}{2}$), and state that while this
     configuration avoids Tao and Wu's region of integration for $I(1,1,1,1,1)$, every point in a
     small neighborhood snipes the origin.
   - **Note**: Because $\theta_4 = \frac{11\pi}{28}$ satisfies
     $2\cos\bigl(\frac{11\pi}{28}\bigr) > \frac{1}{2} = t_4$, the fourth sniper
     $\mathbf{r}_4$ is strictly closer to the fifth sniper $\mathbf{r}_5$ than to the origin:
     $$\|\mathbf{r}_4 - \mathbf{r}_5\|^2 - \|\mathbf{r}_4\|^2 = \|\mathbf{r}_4\|^2 \bigl(t_4^2 - 2 t_4 \cos\theta_4\bigr) = \|\mathbf{r}_4\|^2 \Bigl(\frac{1}{4} - \cos\frac{11\pi}{28}\Bigr) < 0.$$
     Consequently, the fourth point fails to snipe the origin (and since $\theta_5 = \frac{3\pi}{7} > \theta_4$,
     no choice of $t_4$ with $\theta_1 = \dots = \theta_4 = \frac{11\pi}{28}$ can lie inside
     $(2\cos\theta_4, 1/(2\cos\theta_4))$ while avoiding $(2\cos\theta_5, 1/(2\cos\theta_5))$).
   - **Formalization & repair (`Papers/arxiv-2409.06068/VerificationAndErrata.lean`)**:
     - `Papers.arxiv_2409_06068.certConfig2Orig_not_closerToOrigin_three_four` and
       `Papers.arxiv_2409_06068.certConfig2Orig_not_mem_YSet` formalize the counterexample for the
       parameters stated on line 526.
     - `Papers.arxiv_2409_06068.repairedConfig2Params` adjusts the parameters to
       $\theta_1 = \theta_2 = \theta_3 = \frac{5\pi}{12}$, $\theta_4 = \frac{29\pi}{72}$ (forcing
       $\theta_5 = \frac{25\pi}{72} < \theta_4$), $t_1 = t_2 = t_3 = \frac{11}{10}$, $t_4 = \frac{3}{4}$
       (forcing $t_5 = \frac{4000}{3993}$). `Papers.arxiv_2409_06068.repairedConfig2_mem_XQuadDomain`
       and `Papers.arxiv_2409_06068.repairedConfig2_mem_YSet` prove that this configuration lies in
       `YSet 5` (all five points snipe the origin in counterclockwise order) while violating Tao and
       Wu's mismatched constraint $t_4 \in (2\cos\theta_5, 1/(2\cos\theta_5))$.

## Source & Attribution

- **Title**: *The nerd snipers problem*
- **Author(s)**: Boris Alexeev, Dustin G. Mixon
- **Copyright**: Copyright © 2024 Boris Alexeev, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06068 (`arXiv:2409.06068v2`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Coverage

Every mathematical definition, theorem, lemma, and proof argument in `main.tex`
is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Planar Sniping Geometry (`SnipingGeometry.lean`)**:
   - Pairwise sniping relation `CloserToOrigin` and `IsPairwiseSnipingTuple`.
   - Counterclockwise cyclic angle ordering `IsCounterclockwiseOrder` and the sniping configuration
     set `YSet n`.
   - Proof that no `6` points can mutually snipe the origin (`card_sniping_le_five`,
     `YSet_eq_empty_of_six_le`) and construction of an explicit `5`-sniper witness
     (`exists_mem_YSet_five`).
2. **Homogeneous Poisson Point Process Model (`PoissonModel.lean`)**:
   - Almost-sure simplicity of unit-intensity planar Poisson point processes
     (`IsPoissonRandomMeasure.ae_isSimple`).
   - Factorial-moment and Campbell–Mecke expansion of the unscathed origin probability
     `unscathedProb = 1 + ∑_{n ≥ 1} (-1)^n c_n` (`unscathedProb_eq_one_add_alternating_sum`),
     truncation at `n = 5` (`cCoeff_eq_zero_of_six_le`, `unscathedProb_eq_alternating_sum`),
     `c_1 = 1` (`cCoeff_one_eq_one`), and reduction to `c_n = (n!)⁻¹ ∫_{Y_n} exp(-V_n(r)) dr`
     (`cCoeff_eq_counterclockwise_integral`).
3. **Thermodynamic Box Limit (`ThermodynamicLimit.lean`)**:
   - Finite-box `[-L/2, L/2]^2` binomial point process model with `N = ⌊L^2⌋` points and proof
     that the expected unscathed proportion converges to `unscathedProb` as `L → ∞`
     (`tendsto_expectedUnscathedProp`, `tendsto_expectedUnscathedProp_seq`,
     `tendsto_expectedUnscathedProp_alternating_sum`).
4. **Sniper Disk Union Area (`DiskUnionArea.lean`, `DiskUnionAreaProof.lean`)**:
   - Polar ray-envelope integral representation of `V_n(r) = Vol(⋃_{i=1}^n B(r_i, ‖r_i‖))`,
     rotational invariance (`diskUnionVol_planarRot`), quadratic scaling (`diskUnionVol_smul`),
     and exact closed-form sector-and-triangle decomposition formulas `W_n` for `n ≤ 5`
     (`diskUnionUnitArea_eq_closedFormW`, `diskUnionVol_paramTuple_eq_closedFormW`).
5. **Five-Sniper Area Lower Bound (`WedgeLowerBound.lean`)**:
   - Proof of `V_5(r) ≥ (π/3 + √3/2) ∑_{i=1}^5 ‖r_i‖^2` for any `5` points sniping the origin
     (`five_snipers_area_lower_bound`).
6. **Parameter Integration Domains (`IntegrationBounds.lean`, `QuadrantDomains.lean`)**:
   - Quadrant classification (`Quadrant`) and exact iterated parameter domains for `n = 2, 3, 4, 5`,
     including cylindrical algebraic decomposition of `I(1, 2, 1, 2)` and non-degeneracy witnesses.
7. **Polar/Ratio Change of Variables (`ChangeOfVariables.lean`)**:
   - Explicit bijection `paramTuple` / `paramInverse` between `X_n` and `Y_n`
     (`paramTuple_bijOn_XDomain_YSet`), Jacobian computation, and reduction of `c_n` to the
     `(2n - 2)`-dimensional integral over `X'_n` (`cCoeff_eq_integral_closedFormW`).
8. **Dihedral Quadrant Symmetry & Decomposition (`QuadrantSymmetry.lean`)**:
   - Cyclic and reflectional invariance of `quadIntegral`, elimination of all infeasible quadrant
     tuples for `n ≤ 5`, orbit-decomposed formulas for `c_2, c_3, c_4, c_5`, and exact identities for
     Tao and Wu's `I(...)` integrals.
9. **Certificate Configurations, Inversion Substitution & `n = 5` Analytic Separation (`VerificationAndErrata.lean`)**:
   - Formal verification of the first certificate configuration (`certConfig1_mem_taoWu_region`,
     `certConfig1_not_closerToOrigin_four_zero`), formal disproof and repair of the second
     certificate configuration (`certConfig2Orig_not_closerToOrigin_three_four`,
     `repairedConfig2_mem_YSet`; see `## Formalization Notes`), the Section 4 `u = 1/t` inversion change of
     variables (`integral_Ioo_inv_sq_change`), and the rigorous analytic bound `c_5 < 1 / 9` and
     `∫(I, I, I, I, II) < 1 / 45` (`cCoeff_five_le_bound`, `quadIntegral_five_I_I_I_I_II_le`).

### Scope Notes on Numerical Quadrature Tables

The paper also reports floating-point numerical quadrature approximations (generated via Mathematica)
in Tables 1, 2, and 3 and the resulting numerical estimate `P ≈ 0.28418556313(96)`.
Every exact integral formula, algebraic reduction, change of variables, and the rigorous analytic
separation bound `c_5 < 1 / 9` underlying those tables is proved formally; floating-point quadrature
tables themselves are not approximated numerically in Lean.
