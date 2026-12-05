# Bifurcations and Multistability in Empirical Mutualistic Networks (`arXiv:2406.06897v1`)

## Formalization Notes

The notes below record discrepancies verified in the compiled LaTeX source of `arXiv:2406.06897v1` (`GL_LVNetworks.tex`), together with the corresponding Lean counterexamples and amended statements in `Papers/arxiv_2406_06897/`.

### 1. Inverse rescaling factor in Section II (`GL_LVNetworks.tex`, line 156)

- **Source location**: `arXiv:2406.06897v1`, `GL_LVNetworks.tex`, Section II (*Model and overview*), line 156 (following Eq. (2), referring to Eq. (1)).
- **Note**: For the Lotka–Volterra system $\dot{\mathbf{x}} = \mathbb{X}(\boldsymbol{\alpha} + \mathbb{B}\mathbf{x})$ with uniform growth rate $\alpha$, the text states: *"if $\mathbf{x}(t)$ is a solution for a particular $\alpha$ then $\alpha\mathbf{x}(\alpha t)$ is a solution to Eq. (1) with $\alpha = 1$."* Differentiating $\mathbf{y}(t) := \alpha \mathbf{x}(\alpha t)$ instead yields
  $$\frac{d y_i}{dt}(t) = \alpha^2 \dot{x}_i(\alpha t) = \alpha^2 x_i(\alpha t)\bigl(\alpha + (\mathbb{B}\mathbf{x}(\alpha t))_i\bigr) = y_i(t)\bigl(\alpha^2 + (\mathbb{B}\mathbf{y}(t))_i\bigr),$$
  so $\mathbf{y}(t)$ solves Eq. (1) with growth rate $\alpha^2$ rather than $\alpha = 1$, and therefore does not satisfy $\dot{\mathbf{y}} = \mathbb{Y}(\mathbf{1}_s + \mathbb{B}\mathbf{y})$ whenever $\alpha \notin \{0, 1\}$ (for non-trivial trajectories). The forward factor $\alpha \mathbf{z}(\alpha t)$ maps a normalized ($\alpha = 1$) solution $\mathbf{z}(t)$ to a growth-$\alpha$ solution, whereas mapping a growth-$\alpha$ solution $\mathbf{x}(t)$ ($\alpha \neq 0$) to a normalized ($\alpha = 1$) solution requires the inverse factor $\alpha^{-1} \mathbf{x}(\alpha^{-1} t)$.
- **Lean counterexample**: [`sec2_rescaling_erratum_counterexample`](Papers/arxiv_2406_06897/Model.lean) constructs an explicit `1 × 1` bipartite mutualistic network (`np = 1`, `na = 1`, `A = [[1]]`, `c = 1 / 2`, `m = 1 / 4`, `α = 2`) with strictly positive stationary solution `x(t) = (8 / 3, 8 / 3)` to `lvNetField A c m α` on `[0, ∞)`, proves that `τ ↦ α • x (α * τ)` fails the `α = 1` ODE at `t = 0` (`lvNetField A c m 1 (α • x (α * 0)) (Sum.inl 0) = -16 ≠ 0`), and proves that `τ ↦ α⁻¹ • x (α⁻¹ * τ)` solves the `α = 1` ODE on `[0, ∞)`.
- **Amended statements**:
  - [`hasDerivWithinAt_lvNetField_rescaled_inv`](Papers/arxiv_2406_06897/Model.lean) and [`hasDerivWithinAt_lvNetField_rescaled_inv_Ici`](Papers/arxiv_2406_06897/Model.lean): for `α ≠ 0`, if `x` solves `lvNetField A c m α`, then `τ ↦ α⁻¹ • x (α⁻¹ * τ)` solves `lvNetField A c m 1`.
  - [`hasDerivWithinAt_lvNetField_comp_smul`](Papers/arxiv_2406_06897/Model.lean): in the forward direction, if `z` solves `lvNetField A c m 1`, then `τ ↦ α • z (α * τ)` solves `lvNetField A c m α`.

## Source & Attribution

- **Title**: *Bifurcations and multistability in empirical mutualistic networks*
- **Author(s)**: Andrus Giraldo, Deok-Sun Lee
- **Copyright**: Copyright © 2024 Andrus Giraldo, Deok-Sun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06897 (`arXiv:2406.06897v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results, bifurcation theorems, multistability proofs, and constructive low-dimensional network witnesses of `arXiv:2406.06897v1` (`GL_LVNetworks.tex`, Sections II–V and Appendix A), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized**:
  - Bipartite competitive–mutualistic Lotka–Volterra model, rescaling symmetry (and the Section II rescaling factor formalization note), coordinate-face equilibria, singular dichotomy, Goh global attractivity at $m = 0$ ($0 \le c < 1$), and open persistence for small $|m|$.
  - Symmetric orthogonality criterion for singular faces, degenerate transcritical lines connecting boundary faces, transcritical bifurcation at infinity with norm blowup, the $(c, m) = (1, 0)$ continuum of nonhyperbolic equilibria, the negative-definiteness phase boundary $\mathbf{B}$ ($m = 2(1 - c) \to 0$ as $c \to 1^-$), and the pure-mutualism edge $c = 0$ ($m \ge 0$ survival floor $x_i \ge 1$ and $m > 1$ finite-time blowup).
  - Local stability of surviving faces when $-B_{\bar{J}} \succ 0$, block characteristic-polynomial splitting, Schur-complement sign identity, spectral and nonlinear Lyapunov instability of unfeasible surviving coordinates, generic transcritical stability exchange, and permutation equivariance / simultaneous collapse of symmetric extinct blocks.
  - MacArthur real-spectrum Hopf obstruction on feasible equilibria, necessity of unfeasibility for complex eigenvalues, quartic Routh–Hurwitz and discriminant Hopf-crossing theorems, continuous spectral crossing along Hurwitz transitions, parametric transcritical crossing, and multistability with disjoint positive-orthant basins of attraction.
  - Constructive $2 \times 2$ identity mutualism witness (all four phase-diagram regimes) and $3 \times 2$ asymmetric witness (Hopf stabilization of an unfeasible equilibrium).
- **Not formalized**:
  - Numerical bifurcation continuation curves, invariant-manifold computations, and empirical Web of Life adjacency matrices ($A_1$, $A_2$) analyzed numerically in Sections III–V.

## Section-to-Module Mapping

| Source Section (`arXiv:2406.06897v1`) | Lean Module | Main Declarations |
| --- | --- | --- |
| Sec. II, Sec. III (item 1), Sec. V, App. A | [`Model.lean`](Papers/arxiv_2406_06897/Model.lean) | `bipartiteInteractionMatrix`, `lvNetField`, `lvNetField_zero_zero_apply`, `hasDerivWithinAt_lvNetField_rescaled_inv`, `faceEquilibrium`, `singular_survivingMatrix_exact_extinct_zero_or_infinite`, `globalAttr_of_zero_mutualism`, `globalAttr_and_no_multistability_of_neg_posDef_of_pos`, `exists_pos_small_mutualism_globalAttr` |
| Sec. III (item 2), Sec. IV.C, Sec. V | [`PhaseDiagram.lean`](Papers/arxiv_2406_06897/PhaseDiagram.lean) | `exists_face_solution_iff_orthogonal_ker_of_isSymm`, `degenerate_transcritical_line`, `transcritical_at_infinity_blowup`, `isLotkaVolterraEquilibrium_one_zero_hyperplane`, `one_le_faceEquilibrium_empty_zero_c`, `not_exists_globalForwardODESol_zero_c_gt_one` |
| Sec. III, Sec. IV.A, Sec. IV.B | [`StabilityBifurcations.lean`](Papers/arxiv_2406_06897/StabilityBifurcations.lean) | `charpoly_lvNetJacobian_faceEquilibrium`, `localStability_faceEquilibrium_of_neg_posDef`, `transcritical_sign_relation_of_neg_posDef`, `generic_transcritical_exchange_of_neg_posDef`, `extinct_charpoly_multiplicity_of_equivariant` |
| Sec. IV.A, Sec. IV.B, Sec. IV.C, Sec. V | [`HopfMultistability.lean`](Papers/arxiv_2406_06897/HopfMultistability.lean) | `charpoly_lvNetJacobian_im_eq_zero_of_nonneg`, `exists_neg_coord_of_eigenvalue_im_ne_zero`, `exists_hopf_crossing_faceEquilibrium_of_hurwitz_transition`, `parametric_transcritical_crossing_of_neg_posDef`, `multistability_faceEquilibria_of_neg_posDef` |
| Sec. III–V (concrete examples) | [`ConcreteWitnesses.lean`](Papers/arxiv_2406_06897/ConcreteWitnesses.lean) | `twoByTwo_identity_degenerate_transcritical_and_multistability`, `threeByTwo_hopf_stabilization_unfeasible_witness` |
| Top-level umbrella export | [`arxiv-2406.06897.lean`](Papers/arxiv_2406_06897/) | Re-exports all five modules under `Papers.arxiv_2406_06897` |
