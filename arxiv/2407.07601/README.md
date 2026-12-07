# Formalization of *Stability of Cantilever-like Structures with Applications to Soft Robot Arms* (`arXiv:2407.07601v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four formulas in `Arxiv.tex` (`arXiv:2407.07601v3`) whose printed expressions differ mathematically from the definitions and derivations in the paper under its standing assumptions. Each entry identifies the source location, a compiling genuine-carrier counterexample under all standing assumptions, and the amended formulation proved in Lean 4.

### 1. Missing normalization and radial projection in $\partial \mathbf{d}_3 / \partial \mathbf{q}$ (`Arxiv.tex:442–447`, Section 3.1)

- **Printed claim**: `Arxiv.tex` lines 319–324 define the third director by
  $$\mathbf{d}_3(\mathbf{q}) = \frac{1}{|\mathbf{q}|^2} \begin{bmatrix} 2(q_1 q_3 + q_2 q_4) \\ 2(q_2 q_3 - q_1 q_4) \\ -q_1^2 - q_2^2 + q_3^2 + q_4^2 \end{bmatrix},$$
  and lines 442–447 write $\partial \mathbf{d}_3 / \partial \mathbf{q}$ as the polynomial Jacobian matrix `director3JacobianMatrix q` without the $|\mathbf{q}|^{-2}$ normalization factor or the radial derivative of $|\mathbf{q}|^{-2}$.
- **Note**: Because $\mathbf{d}_3$ is homogeneous of degree $0$ in $\mathbf{q}$, its exact Fréchet derivative away from $\mathbf{q} = \mathbf{0}$ is
  $$D_{\mathbf{q}} \mathbf{d}_3(\mathbf{q})\,\delta\mathbf{q} = \frac{1}{|\mathbf{q}|^2}\,\mathbf{J}_3(\mathbf{q})\,\delta\mathbf{q} - \frac{2(\mathbf{q}\cdot\delta\mathbf{q})}{|\mathbf{q}|^4}\,\tilde{\mathbf{d}}_3(\mathbf{q}),$$
  where $\tilde{\mathbf{d}}_3(\mathbf{q}) = |\mathbf{q}|^2 \mathbf{d}_3(\mathbf{q})$ (`directorPoly 2 q`) and $\mathbf{J}_3(\mathbf{q})$ is the printed matrix (`director3JacobianMatrix q`). Even on the unit sphere $|\mathbf{q}| = 1$, the two maps disagree on radial directions $\delta\mathbf{q}$ with $\mathbf{q} \cdot \delta\mathbf{q} \neq 0$ (since $D_{\mathbf{q}} \mathbf{d}_3(\mathbf{q})\,\mathbf{q} = \mathbf{0}$ whereas $\mathbf{J}_3(\mathbf{q})\mathbf{q} = 2\mathbf{d}_3(\mathbf{q})$).
- **Counterexample (`KirchhoffRod.lean`)**: `fderiv_director_two_ne_director3JacobianMatrix_at_e4` verifies at the unit quaternion `e4 = ![0, 0, 0, 1]` that `e4 ⬝ᵥ e4 = 1` while `fderiv ℝ (director 2) e4 e4 ≠ director3JacobianMatrix e4 *ᵥ e4` (`![0, 0, 0]` vs `![0, 0, 2]`).
- **Amended theorem (`KirchhoffRod.lean`)**: `hasFDerivAt_director_two` and `fderiv_director_two_apply` establish the exact normalized Fréchet derivative for all `q ≠ 0`, and `fderiv_director_two_eq_of_unit_orthog` proves equality with `director3JacobianMatrix q *ᵥ dq` on the tangent subspace `q ⬝ᵥ dq = 0` at `q ⬝ᵥ q = 1`.

### 2. Missing factor `4` in the projected bending/torsional Hessian $\bar{\mathbf{P}}$ (`Arxiv.tex:499`, Eq. (41), Section 3.2)

- **Printed claim**: Along the tangent basis $\Pi(\mathbf{q}) = [\mathbf{B}_1 \mathbf{q}\;\; \mathbf{B}_2 \mathbf{q}\;\; \mathbf{B}_3 \mathbf{q}]$, `Arxiv.tex` line 499 (Eq. (41)) states $\bar{\mathbf{P}} = \Pi^T L_{\mathbf{q}'\mathbf{q}'} \Pi = \mathrm{diag}(K_1, K_2, K_3)$.
- **Note**: Since $u_j = \frac{2}{|\mathbf{q}|^2} (\mathbf{B}_j \mathbf{q}) \cdot \mathbf{q}'$ (`Arxiv.tex:329`, Eq. (25)) carries a factor of $2$, differentiating $W = \frac{1}{2} \sum_{j=1}^3 K_j (u_j - \hat{u}_j)^2$ twice with respect to $\mathbf{q}'$ on $|\mathbf{q}| = 1$ gives $L_{\mathbf{q}'\mathbf{q}'} = 4 \sum_{j=1}^3 K_j (\mathbf{B}_j \mathbf{q})(\mathbf{B}_j \mathbf{q})^T$. Because $(\mathbf{B}_i \mathbf{q}) \cdot (\mathbf{B}_j \mathbf{q}) = \delta_{ij}$ for $|\mathbf{q}| = 1$, the projected matrix is $\bar{\mathbf{P}} = 4\,\mathrm{diag}(K_1, K_2, K_3)$.
- **Counterexample (`CantileverStability.lean`)**: `projected_strainHessian_ne_diagonal_unit` proves at unit stiffness `K ≡ 1` and unit quaternion `q = ![0, 0, 0, 1]` that `(tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q 0 * tangentBasisMatrix q ≠ Matrix.diagonal (K 0)` (diagonal entries are `4`, not `1`).
- **Amended theorem (`CantileverStability.lean`)**: `projected_strainHessian_eq_four_mul_diagonal` proves `(tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q s * tangentBasisMatrix q = 4 • Matrix.diagonal (K s)` for every unit quaternion `q`, and `projected_strainHessian_posDef` establishes positive definiteness whenever all $K_j(s) > 0$.

### 3. Omitted terms in the projected potential Hessian $\bar{\mathbf{Q}}$ (`Arxiv.tex:493`, Section 3.2)

- **Printed claim**: Substituting $\delta\mathbf{q} = \Pi \boldsymbol{\Lambda}$ into the second variation, `Arxiv.tex` line 493 writes $\bar{\mathbf{Q}} = (\Pi')^T L_{\mathbf{q}'\mathbf{q}'} \Pi'$.
- **Note**: Substituting $\delta\mathbf{q} = \Pi \boldsymbol{\Lambda}$ and $\delta\mathbf{q}' = \Pi' \boldsymbol{\Lambda} + \Pi \boldsymbol{\Lambda}'$ into the full second variation produces four terms in the $\boldsymbol{\Lambda}$–$\boldsymbol{\Lambda}$ quadratic form:
  $$\bar{\mathbf{Q}} = (\Pi')^T L_{\mathbf{q}'\mathbf{q}'} \Pi' + (\Pi')^T L_{\mathbf{q}\mathbf{q}'}^T \Pi + \Pi^T L_{\mathbf{q}\mathbf{q}'} \Pi' + \Pi^T L_{\mathbf{q}\mathbf{q}} \Pi.$$
  The printed expression omits the last three terms, in particular $\Pi^T L_{\mathbf{q}\mathbf{q}} \Pi$, which governs gravity/tip-load coupling even on constant-orientation straight configurations where $\Pi' = 0$.
- **Counterexample (`CantileverStability.lean`)**: `oneTermQbar_ne_exactQbar` evaluates both formulas along the constant unit-quaternion curve `q(s) ≡ ![0, 0, 0, 1]` with `Q = Matrix.diagonal ![4, 4, 0, 0]`: the one-term expression vanishes identically since `Π' = 0`, whereas `projectedQbar 1 Proj P 0 Q 0` is non-zero.
- **Amended theorem (`CantileverStability.lean`, `CantileverHessians.lean`)**: `projectedQbar` defines the full four-term matrix, `projectedQbar_isSymm` proves its symmetry, `secondVariation_tangentProj_eq` proves exact equality between unprojected and tangent-projected second variations, and `secondVariation_decoupledRodEnergy_tangentProj` specializes the identity to `decoupledRodEnergy`.

### 4. Coefficient `+1` instead of `-2` in the linearized tip boundary conditions (`Arxiv.tex:535`, Eq. (44a), Section 3.2)

- **Printed claim**: Linearizing the tip moment boundary condition $m_i(l) - (\boldsymbol{\Upsilon}(\mathbf{q}(l)) \times \mathbf{F}) \cdot \mathbf{d}_i(\mathbf{q}(l)) = 0$ (`Arxiv.tex:463`, Eq. (39b)), `Arxiv.tex` line 535 (Eq. (44a)) writes
  $$\delta\boldsymbol{\mu}(l) \cdot \mathbf{B}_i \mathbf{q}(l) + \boldsymbol{\mu}(l) \cdot \mathbf{B}_i \delta\mathbf{q}(l) + \frac{\partial}{\partial \mathbf{q}}\left(\boldsymbol{\Upsilon}(l) \times \mathbf{F}\right)_i \delta\mathbf{q}(l) = 0, \qquad i = 1, 2, 3.$$
- **Note**: Because $m_i(l) = \frac{1}{2}\,\boldsymbol{\mu}(l) \cdot \mathbf{B}_i \mathbf{q}(l)$ (`Arxiv.tex:416`, Eq. (35)), clearing the factor $\frac{1}{2}$ multiplies the differentiated tip torque term $\tau_i(\mathbf{q}) = (\boldsymbol{\Upsilon}(\mathbf{q}) \times \mathbf{F}) \cdot \mathbf{d}_i(\mathbf{q})$ by $-2$, not $+1$:
  $$\delta\boldsymbol{\mu}(l) \cdot \mathbf{B}_i \mathbf{q}(l) + \boldsymbol{\mu}(l) \cdot \mathbf{B}_i \delta\mathbf{q}(l) - 2\,D_{\mathbf{q}}\tau_i(\mathbf{q}(l))(\delta\mathbf{q}(l)) = 0.$$
- **Counterexample (`CantileverJacobi.lean`)**: `linearizedTipBC_erratum_witness` constructs a unit quaternion `q_l = ![0, 0, 0, 1]`, dead load `F = ![0, -1, 0]`, rigid lever arm `Δ = ![1, 0, 0]`, and equilibrium tip impetus `μ_l = ![0, 0, -2, 0]` satisfying `SatisfiesRodNaturalBC`, together with tangent perturbation `dq_l = quatGen 0 *ᵥ q_l` (where `D_q τ₁(q_l)(dq_l) = -2`), showing that the vector `dμ_printed = ![0, 4, 0, 0]` solving the printed condition `SatisfiesLinearizedTipBC` violates `SatisfiesRepairedLinearizedTipBC`, whereas `dμ_repaired = ![0, -2, 0, 0]` satisfies the amended condition and violates the printed one (see also `not_satisfiesRepairedLinearizedTipBC_of_satisfiesLinearizedTipBC`).
- **Amended theorem (`CantileverJacobi.lean`, `CantileverShooting.lean`)**: `projected_tipHessian_eq_repaired_torque` derives the exact `-2` coefficient by differentiating the normalized tip-potential gradient, and `satisfiesLinearizedBC_tangentProj_iff_repairedTipBC` proves that the projected $3 \times 3$ Jacobi terminal condition $\bar{\mathbf{P}}(l)\boldsymbol{\Lambda}'(l) + \bar{\mathbf{C}}(l)^T\boldsymbol{\Lambda}(l) + \bar{\mathbf{B}}\boldsymbol{\Lambda}(l) = \mathbf{0}$ is equivalent to `SatisfiesRepairedLinearizedTipBC`.

## Source & Attribution

- **Title**: *Stability of Cantilever-like Structures with Applications to Soft Robot Arms*
- **Author(s)**: Siva Prasad Chakri Dhanakoti
- **Copyright**: Copyright © 2025 Siva Prasad Chakri Dhanakoti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07601 (`arXiv:2407.07601v3`); DOI: https://doi.org/10.1098/rspa.2024.0561; Proceedings of Royal Society A, 2025, 481:20240561
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies the mathematical theory of Sections 1–4 of `Arxiv.tex` (`arXiv:2407.07601v3`) in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external theorem assumptions:

1. **General fixed-endpoint and fixed-free variational conjugate-point theory (Section 2)**: Euler–Lagrange and natural boundary conditions, integration by parts, self-adjointness of the vector Jacobi operator, accessory extremal uniqueness, the Riccati/Legendre–Clebsch necessary condition for strict second-variation positivity (Theorem 1), and the broken-extremal and $C^2$ corner-rounding sufficient condition for instability (Theorem 2), alongside concrete one- and three-dimensional oscillatory witnesses.
2. **Quaternion Kirchhoff rod theory and Hamiltonian cantilever stability (Section 3)**: Euler parameters, skew-symmetric quaternion generators, $SO(3)$ director frames, Darboux vector kinematics, Legendre transformation to the 14-dimensional Hamiltonian system, conservation of $|q|^2$ and gauge multiplier invariants, position/force $(r, n)$ decoupling, tangent-space projection $\Pi(q)$, exact second directional derivative of the decoupled rod energy, the 8-dimensional linearized Hamiltonian Jacobi ODEs, 24-dimensional backward shooting IVP existence, equivalence between non-vanishing of the $3 \times 3$ stability matrix determinant and absence of conjugate points, and closed-form subcritical stability and supercritical Euler buckling instability for a compressed straight cantilever.
3. **Symmetries, dimensionless scaling, and exact rod equilibria (Section 4)**: $2\pi$-periodicity in the clamp rotation parameter via antipodal $S^3 \to SO(3)$ symmetry, dimensionless rescaling of the Hamiltonian ODEs and boundary conditions, $\mathbb{Z}_2$ mirror symmetry and symmetry-breaking obstructions from intrinsic torsion $\hat{u}_3 \neq 0$ or non-planar tip load arm $\Delta_1 \neq 0$, $SO(2)$ isotropic rotational gauge invariance, and exact straight, circular-arc, helical, and compressed straight rod equilibria.

**Boundary of formalization**: Section 4 also presents numerical parameter-continuation runs in `AUTO-07p` (bifurcation surfaces, fold curves, and shaded $\Gamma$–$\psi$ snap-back regions in Figures 4–14); those floating-point continuation plots and empirical bifurcation-diagram explorations are outside the scope of theorem proving and are not formalized as numeric continuation claims. Four printed formula discrepancies in Section 3 of `Arxiv.tex` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Proof-Sketch and Notation Notes

In addition to the four formula discrepancies logged in `## Formalization Notes`, the compiled source text in `Arxiv.tex` contains the following minor expositional typos that do not affect the formalized theorems once aligned with the surrounding equations:

- `Arxiv.tex` lines 208, 216, 225, 228 (Theorem 1 proof sketch): the prose at line 208 writes `W(l) + B = O` (`W(l) = -B`) and drops the overall factor `1/2`, whereas Eqs. (18) and (20) at lines 233 and 243 use the sign convention `W(l) = B`; lines 216, 225, and 228 also print `(Q + W')^{1/2}` and `P^{-1/2}(Q + W) Q^{-1/2} h` in place of `P^{-1/2}(C^T + W) h`. `JacobiNecessary.lean` formalizes the exact Legendre–Clebsch Riccati identity with `W(l) = B` and `P^{-1/2}(C^T + W)`.
- `Arxiv.tex` line 266 (Theorem 2 proof sketch): the boundary evaluation of the broken extremal prints `[(P h' + C^T h) \cdot h]_l^{l*} + B h(l) \cdot h(l)` with reversed bracket limits and an omitted `1/2` on `B`; the resulting vanishing `δ²J[γ] = 0` holds and is proved in `secondVariation_brokenExtremal_eq_zero`.
- `Arxiv.tex` line 486 (Section 3.2): the projected second-variation integrand writes `\bar{Q}^T`, which equals `\bar{Q}` by symmetry (`projectedQbar_isSymm`).
- `Arxiv.tex` lines 607–608 and 615 (Section 4): the dimensionless ODEs write `m_j` instead of `\tilde{m}_j` (where $m_i = EI\,\hat{u}_1 \tilde{m}_i$), and the free-end condition evaluates `\tilde{m}_i` at `l` rather than at the dimensionless arc length `\phi = l \hat{u}_1`; `dimensionless_cantilever_odes_and_bcs` states the exact rescaled moment at `\phi`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2407_07601.lean`](Papers/arxiv_2407_07601/) | Umbrella module exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2407_07601/Defs.lean) | Action functionals, Jacobi operators, conjugate-point predicates, Euler parameters, directors, strain energy, Hamiltonian ODEs, boundary conditions, stability matrix |
| [`VariationalJacobi.lean`](Papers/arxiv_2407_07601/VariationalJacobi.lean) | First and second variations, Euler–Lagrange and natural BCs, integration by parts, self-adjointness of `jacobiOp`, accessory extremal uniqueness |
| [`JacobiNecessary.lean`](Papers/arxiv_2407_07601/JacobiNecessary.lean) | Terminal matrix Jacobi uniqueness/existence, variational matrix Riccati, perfect-square identity, Theorem 1 (fixed-free) and fixed-endpoint Jacobi positivity |
| [`JacobiSufficient.lean`](Papers/arxiv_2407_07601/JacobiSufficient.lean) | Broken accessory extremals, Weierstrass–Erdmann corner momentum jump, explicit $C^2$ Hermite corner smoothing, Theorem 2, and 1D/3D oscillatory witnesses |
| [`KirchhoffRod.lean`](Papers/arxiv_2407_07601/KirchhoffRod.lean) | Quaternion generator algebra, $SO(3)$ director frames, Darboux kinematics, Legendre transform, Hamiltonian conservation laws, and $\partial d_3/\partial q$ counterexample |
| [`CantileverStability.lean`](Papers/arxiv_2407_07601/CantileverStability.lean) | Position/force decoupling, tangent-space projection $\Pi$, projected Hessians $(\bar{P}, \bar{C}, \bar{Q}, \bar{B})$, and counterexamples for $\bar{P}$ and $\bar{Q}$ |
| [`DirectorHessians.lean`](Papers/arxiv_2407_07601/DirectorHessians.lean) | Exact first and second Fréchet derivatives of normalized directors and quaternion strains away from $q = 0$, and continuity on `[0, l]` |
| [`CantileverHessians.lean`](Papers/arxiv_2407_07601/CantileverHessians.lean) | Exact $4 \times 4$ Lagrangian and tip Hessians, second directional derivative of `decoupledRodEnergy`, and tangent-projection equivalence |
| [`CantileverExamples.lean`](Papers/arxiv_2407_07601/CantileverExamples.lean) | $2\pi$-periodicity, dimensionless ODE/BC rescaling, $\mathbb{Z}_2$ mirror symmetry and symmetry breaking ($\hat{u}_3, \Delta_1$), $SO(2)$ gauge invariance, straight/circular/helical equilibria |
| [`CantileverJacobi.lean`](Papers/arxiv_2407_07601/CantileverJacobi.lean) | Repaired linearized tip BC (with `-2` counterexample witness), 8D linearized rod Jacobi ODEs, $C^2$ bootstrapping, and reduction to $3 \times 3$ tangent accessory extremals |
| [`CantileverShooting.lean`](Papers/arxiv_2407_07601/CantileverShooting.lean) | Global 24D backward shooting IVP existence, stability-matrix determinant non-conjugacy criterion, cantilever stability/instability theorems, and closed-form Euler buckling witnesses |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_07601
lake exe axioms --module Papers.arxiv_2407_07601
```
