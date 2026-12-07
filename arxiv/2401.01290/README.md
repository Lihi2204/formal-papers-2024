# `arXiv:2401.01290v1` — Data-driven model reduction via non-intrusive optimization of projection operators and reduced-order dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory, optimization geometry, adjoint gradient
identities, benchmark systems, and stability penalty analysis from:

- **Authors**: Alberto Padovan, Blaine Vollmer, and Daniel J. Bodony
- **Paper**: *"Data-driven model reduction via non-intrusive optimization of projection operators and reduced-order dynamics"*
- **Identifier**: `arXiv:2401.01290v1` (SIAM Journal on Applied Dynamical Systems, DOI `10.1137/24m1628414`)
- **Axiom & Scope Status**: Formalized strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All mathematical definitions, realization equivalences, Grassmannian/Stiefel symmetries and retractions, adjoint ODE and gradient derivations (with the two Proposition 2.1 transpose typos repaired and accompanied by counterexamples in `## Formalization Notes`), Operator Inference normal equations, 3D toy model stability/step-response characterizations, Complex Ginzburg–Landau (CGL) real-imaginary tensor realizations, and lid-driven cavity divergence-free pre-projection and matrix-exponential stability penalty theorems are formalized; empirical solver convergence curves and numerical CFD/PDE simulation benchmarks (Figures 1–10) are not mathematical theorems and are outside scope.

## Formalization Notes

Formalization record of mathematical statement discrepancies found in the compiled LaTeX source
`manuscript.tex` (`arXiv:2401.01290v1`, Alberto Padovan, Blaine
Vollmer, and Daniel J. Bodony, *"Data-driven model reduction via non-intrusive optimization of
projection operators and reduced-order dynamics"*). Both discrepancies are minor transpose
typographical slips in Section 2.3, Proposition 2.1 (lines 311–313); all
other definitions, derivations, and benchmark model properties match the source.

### 1. Rightmost matrix inverse transpose in $\nabla_{\Phi} L$ (Proposition 2.1, lines 311–312)

- **Printed statement (`arXiv:2401.01290v1`, `manuscript.tex`, lines 311–312)**:
  $$\nabla_{\Phi} L = -2 \sum_{i=0}^{N-1} \left(I - \Psi (\Phi^{\mathsf{T}}\Psi)^{-1} \Phi^{\mathsf{T}}\right) \mathbf{C}(t_i)^{\mathsf{T}} \mathbf{e}(t_i) \hat{\mathbf{z}}(t_i)^{\mathsf{T}} (\Psi^{\mathsf{T}} \Phi)^{-1}.$$
- **Source of the discrepancy**: In Appendix A (`manuscript.tex`, lines 885–886), the directional
  derivative of $L$ with respect to $\Phi$ in direction $\xi$ is derived accurately as
  $$D_{\Phi} L[\xi] = -2 \sum_{i=0}^{N-1} \mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i) \left(I - \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \Psi^{\mathsf{T}}\right) \xi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{\mathbf{z}}(t_i).$$
  Applying trace cyclicity $\mathrm{Tr}(M A \xi B) = \mathrm{Tr}((B M A) \xi) = \langle A^{\mathsf{T}} M^{\mathsf{T}} B^{\mathsf{T}}, \xi \rangle_{\mathrm{F}}$
  with $A = I - \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \Psi^{\mathsf{T}}$,
  $M = \hat{\mathbf{z}}(t_i) \mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i)$, and
  $B = (\Psi^{\mathsf{T}} \Phi)^{-1}$ transposes the rightmost factor to
  $B^{\mathsf{T}} = \left((\Psi^{\mathsf{T}} \Phi)^{-1}\right)^{\mathsf{T}} = (\Phi^{\mathsf{T}} \Psi)^{-1}$,
  whereas the printed gradient equation in Proposition 2.1 prints $(\Psi^{\mathsf{T}} \Phi)^{-1}$ instead of
  $(\Phi^{\mathsf{T}} \Psi)^{-1}$.
- **Formalization**: Replace the rightmost factor $(\Psi^{\mathsf{T}} \Phi)^{-1}$ with
  $(\Phi^{\mathsf{T}} \Psi)^{-1}$:
  $$\nabla_{\Phi} L = -2 \sum_{i=0}^{N-1} \left(I - \Psi (\Phi^{\mathsf{T}}\Psi)^{-1} \Phi^{\mathsf{T}}\right) \mathbf{C}(t_i)^{\mathsf{T}} \mathbf{e}(t_i) \hat{\mathbf{z}}(t_i)^{\mathsf{T}} (\Phi^{\mathsf{T}} \Psi)^{-1},$$
  formalized as `nitromGradPhi` (`Papers/arxiv-2401.01290/LagrangianGradient.lean`) and proved exact
  for both the Fréchet derivative `hasFDerivAt_nitromLagrangian_phi` and directional derivative
  `hasDerivAt_nitromLagrangian_phi` (`Papers/arxiv-2401.01290/ParameterGradients.lean`).
- **Lean counterexample**: `exists_grad_phi_paper_formula_counterexample` in
  `Papers/arxiv-2401.01290/GradientCounterexamples.lean` constructs explicit orthonormal Stiefel
  matrices $\Phi, \Psi \in \mathrm{St}(3, 2)$ with invertible $\Psi^{\mathsf{T}} \Phi$,
  horizontal Grassmannian tangent direction $\xi \in \mathcal{H}_{\Phi}$ ($\Phi^{\mathsf{T}} \xi = 0$),
  strictly positive interval $t_0 = 0 < 1 = t_1$, and consistent NiTROM and adjoint trajectories
  where the true directional derivative and Grassmannian Riemannian inner product with $\xi$ equal
  $-10$, while the printed formula `nitromGradPhiPaperFormula` evaluates to $106 / 15 \neq -10$.

### 2. Transposed output Jacobian $\mathbf{C}(t_i)^{\mathsf{T}}$ in $\nabla_{\Psi} L$ (Proposition 2.1, line 313)

- **Printed statement (`arXiv:2401.01290v1`, `manuscript.tex`, line 313)**:
  $$\nabla_{\Psi} L = \sum_{i=0}^{N-1} \left(2 \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{\mathbf{z}}(t_i) \mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i)^{\mathsf{T}} \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} - \mathbf{x}(t_0) \pmb{\lambda}_i(t_0)^{\mathsf{T}}\right).$$
- **Source of the discrepancy**: Since $\mathbf{e}(t_i) \in \mathbb{R}^p$, $\mathbf{C}(t_i) = \partial \mathbf{h}/\partial \mathbf{x} \in \mathbb{R}^{p \times n}$, and $\Phi \in \mathbb{R}^{n \times r}$, the vector $\mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i) \Phi \in \mathbb{R}^{1 \times r}$ matches the inner dimensions $p$ and $n$, whereas $\mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i)^{\mathsf{T}} \Phi$ fails matrix dimension conformability whenever $p \neq n$ and disagrees with the true derivative even when $p = n$. Differentiating $L$ with respect to $\Psi$ in direction $\eta$ yields
  $$D_{\Psi} L[\eta] = \sum_{i=0}^{N-1} \left(2\,\mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i) \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \eta^{\mathsf{T}} \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{\mathbf{z}}(t_i) - \pmb{\lambda}_i(t_0)^{\mathsf{T}} \eta^{\mathsf{T}} \mathbf{x}(t_0)\right),$$
  whose Euclidean gradient is $\Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{\mathbf{z}}(t_i) \mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i) \Phi (\Psi^{\mathsf{T}} \Phi)^{-1}$ in the first term.
- **Formalization**: Replace $\mathbf{C}(t_i)^{\mathsf{T}}$ with $\mathbf{C}(t_i)$:
  $$\nabla_{\Psi} L = \sum_{i=0}^{N-1} \left(2 \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{\mathbf{z}}(t_i) \mathbf{e}(t_i)^{\mathsf{T}} \mathbf{C}(t_i) \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} - \mathbf{x}(t_0) \pmb{\lambda}_i(t_0)^{\mathsf{T}}\right),$$
  formalized as `nitromGradPsi` (`Papers/arxiv-2401.01290/LagrangianGradient.lean`) and proved exact
  in `hasFDerivAt_nitromLagrangian_psi` and `hasDerivAt_nitromLagrangian_psi`
  (`Papers/arxiv-2401.01290/ParameterGradients.lean`).
- **Lean counterexample**: `exists_grad_psi_paper_formula_counterexample` in
  `Papers/arxiv-2401.01290/GradientCounterexamples.lean` uses orthonormal $\Phi, \Psi \in \mathrm{St}(3, 2)$
  ($p = n = 3$, $r = 2$) and a Stiefel tangent vector $\eta \in T_{\Psi} \mathrm{St}(3, 2)$ where
  the true directional derivative and Stiefel Riemannian inner product with $\eta$ equal $50$, while
  the printed formula `nitromGradPsiPaperFormula` evaluates to $18 \neq 50$.

## Source & Attribution

- **Title**: *Data-driven model reduction via non-intrusive optimization of projection operators and reduced-order dynamics*
- **Author(s)**: Alberto Padovan, Blaine Vollmer, Daniel J. Bodony
- **Copyright**: Copyright © 2024 Alberto Padovan, Blaine Vollmer, Daniel J. Bodony (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01290 (`arXiv:2401.01290v1`); DOI: https://doi.org/10.1137/24m1628414; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Sections Covered | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2401.01290.lean` | All | Public umbrella re-exporting all 12 paper modules. |
| `Papers/arxiv-2401.01290/PetrovGalerkin.lean` | §§1, 2.1, 2.2 | Petrov–Galerkin oblique decoders and projectors (`Matrix.obliqueProj`), biorthogonality (`Matrix.IsBiorthogonalPair`), idempotence, full-rank necessity, Galerkin orthogonality, right `GL_r` equivariance, ambient/reduced trajectory equivalence, and NiTROM output cost. |
| `Papers/arxiv-2401.01290/GrassmannSymmetry.lean` | §§2.2, 2.4 | Grassmannian quotient descent on `TauCeti.finiteGrassmannian` (`NiTROMManifold`), explicit `GL_r` non-invariance counterexample in `Ψ`, and TrOOP bi-Grassmannian descent (`TrOOPManifold`). |
| `Papers/arxiv-2401.01290/PolynomialDynamics.lean` | §§2.2, 2.4, 3, 4 | Quadratic, bilinear, and cubic reduced-order drifts, mode-1 tensor matricizations, Tikhonov-regularized matrix Frobenius normal equations, and `Matrix.pinv` global least-squares minimizers. |
| `Papers/arxiv-2401.01290/OperatorInference.lean` | §§2.4, 3 | Single-trajectory and weighted multi-trajectory quadratic-linear Operator Inference least squares (`OpInfManifold`), invertible normal-equation solutions, and `Matrix.pinv` global minimizers. |
| `Papers/arxiv-2401.01290/CubicOperatorInference.lean` | §4 | Cubic-linear Operator Inference with fourth-order tensor Frobenius regularization (`cubicOpInfRegCost`), unique normal-equation minimizers, and `Matrix.pinv` global optimality. |
| `Papers/arxiv-2401.01290/RiemannianManifold.lean` | §2.3 | Homeomorphism and tangent isomorphism onto `TauCeti.stiefel`, Stiefel and non-orthogonal Grassmannian ambient metrics, vertical/horizontal splitting, thin-QR retraction via `gramSchmidtNormed`, and `DR_Ψ(0)[ξ] = ξ`. |
| `Papers/arxiv-2401.01290/LagrangianGradient.lean` | §2.3, App. A | Constrained NiTROM Lagrangian, reduced-order adjoint ODE (`IsAdjointROMTrajectory`), integration-by-parts stationarity derivation, and closed-form Euclidean gradient definitions. |
| `Papers/arxiv-2401.01290/ParameterGradients.lean` | §2.3, App. A | Matrix-inverse Fréchet/directional derivatives and closed-form Fréchet and directional derivatives of `nitromLagrangian` and `nitromCubicLagrangian` across `Φ`, `Ψ`, `Ar`, `Hr`, `Br`, and `Kr`. |
| `Papers/arxiv-2401.01290/TrajectorySensitivity.lean` | §§2.2–2.4, App. A | Total constrained cost sensitivity along parameter curves and thin-QR manifold retractions, horizontal Grassmannian invariance of `nitromGradPhi`, and optimization manifold interfaces. |
| `Papers/arxiv-2401.01290/GradientCounterexamples.lean` | §2.3, App. A | Genuine-carrier Stiefel and Grassmannian counterexamples for the two printed transpose discrepancies in Proposition 2.1 (`## Formalization Notes`). |
| `Papers/arxiv-2401.01290/ToyAndCGLModels.lean` | §§3–4 | 3D toy model equilibrium existence/uniqueness, Hurwitz stability (`Matrix.IsHurwitzStable`), closed-form step response and sharp boundedness iff `u < 1 / 4`, fixed-input Operator Inference, and Complex Ginzburg–Landau real-imaginary tensor/grid realizations and branch-I neutrality. |
| `Papers/arxiv-2401.01290/CavityStabilityPenalty.lean` | §5, §§2–3 | Lid-driven cavity localized forcing, divergence-free POD pre-projection invariance, normalized cavity error, linearized matrix-exponential stability penalty (`NormedSpace.exp`), spectral Hurwitz bound, adjoint gradient wrt `Ar`, and joint intended-domain witness. |

## Verification

Verified under Lean 4 (`v4.36.0`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2401_01290'`
- `lake exe axioms --module 'Papers.arxiv_2401_01290'`
