# Dynamic Computerized Tomography using Inexact Models and Motion Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and analytical phantom models of
`arXiv:2403.08714v1`.

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing the
compiled preprint `arXiv:2403.08714v1` (`SWM_arxiv.tex`, submitted 2024-03-13) by Gesa
Sarnighausen, Anne Wald, and Alexander Meaney. Both items arise from concise summaries of cited
background results in Section 2; in each case, we provide a compiling Lean 4 counterexample on
canonical carriers satisfying all standing and local assumptions of the paper together with the
sharp amended theorem.

---

### 1. Theorem 2.8, Item 3 — Projection Target of Stopped RESESOP-Kaczmarz Iterates for Nonzero $f_0$

- **Source location**: `SWM_arxiv.tex`, Section 2.1, Theorem 2.8 (*Convergence and
  Regularization of RESESOP-Kaczmarz*), item 3, lines 1063–1077 (`arXiv:2403.08714v1`).
- **Source statement**: Under the assumptions of Theorem 2.7 (with initial value $f_0 \in B_\rho(0)$
  from Algorithm 2.6, line 624) and linear independence of the exact search directions, item 3
  states
  $$\lim_{\eta, \delta \to (0, 0)} f_{r_*}^{\eta, \delta}
    = P_{\mathcal{M}_{\mathcal{A}_{j,m} f = g_{j,m}} \cap \mathcal{B}_\rho(0)}(f_0).$$
- **Note**: In the underlying regularization analysis of Blanke, Hahn, and Wald (2020), the
  radius $\rho > 0$ serves as an a priori norm bound on the target projection
  $f^+ = P_{\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}}}(f_0)$ (which is automatically satisfied
  when $f_0 = 0$ and $\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}} \cap \overline{\mathcal{B}_\rho(0)}
  \neq \emptyset$, as in Listing 1, line 1483). For a general nonzero initial iterate
  $f_0 \in \mathcal{B}_\rho(0)$, however, even when $\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}}
  \cap \mathcal{B}_\rho(0) \neq \emptyset$, the affine-subspace projection
  $f^+ = P_{\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}}}(f_0)$ can lie strictly outside the closed
  ball $\overline{\mathcal{B}_\rho(0)}$. Because RESESOP-Kaczmarz projects onto stripes parallel to
  the operator hyperplanes without projecting onto $\mathcal{B}_\rho(0)$, the stopped iterates can
  converge to $P_{\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}}}(f_0) \notin
  \overline{\mathcal{B}_\rho(0)}$ rather than to the ball-constrained projection. (Additionally, in
  the notation of Algorithm 2.6, $r_*$ counts full sweeps of size $J$, so the stopped iterate in the
  original index is $f_{n_*}^{\eta, \delta} = f_{r_* J}^{\eta, \delta}$.)
- **Lean counterexample**: `Papers.arxiv_2403_08714.planar_resesopKaczmarz_discrepancy_counterexample`
  in `Papers/arxiv_2403_08714/ResesopRegularization.lean`. On $X = \mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`), $J = 1$, $M = \mathrm{Unit}$, $Y = \mathbb{R}$, $\rho = 3$,
  $\mathcal{A}(x_1, x_2) = x_1$, $g = 2$, $\tau = 2 > 1$, and $f_0 = (0, 5/2) \in \mathcal{B}_3(0)$
  ($\|f_0\| = 5/2 < 3$), the point $z = (2, 0)$ lies in
  $\mathcal{M}_{\mathcal{A}, g} \cap \mathcal{B}_3(0)$ ($\|z\| = 2 < 3$), the exact search direction
  is nonzero (hence linearly independent), and the optimization parameters are bounded. Yet for all
  noise levels $\delta \in (0, 1)$ (with exact data perturbation $\|g^\delta - g\| \le \delta$ and
  $\eta = 0$), the stopped RESESOP-Kaczmarz iterate equals $f^+ = (2, 5/2) =
  P_{\mathcal{M}_{\mathcal{A}, g}}(f_0)$, which has $\|f^+\|^2 = 41/4 > 9 = \rho^2$ and therefore
  lies strictly outside $\overline{\mathcal{B}_3(0)}$ and differs from
  $P_{\mathcal{M}_{\mathcal{A}, g} \cap \overline{\mathcal{B}_3(0)}}(f_0)$.
- **Formalized statement**: `Papers.arxiv_2403_08714.tendsto_resesopIter_stopped_of_proj_mem_closedBall`
  and `Papers.arxiv_2403_08714.tendsto_resesopIter_stopped_zero_init` in
  `Papers/arxiv_2403_08714/ResesopRegularization.lean` prove in arbitrary real Hilbert spaces that
  whenever $f^+ = P_{\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}}}(f_0) \in
  \overline{\mathcal{B}_\rho(0)}$ — and unconditionally whenever $f_0 = 0$ and
  $\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}} \cap \overline{\mathcal{B}_\rho(0)} \neq \emptyset$ —
  both $f^+ = P_{\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}} \cap \overline{\mathcal{B}_\rho(0)}}(f_0)$
  and the stopped iterates $f_{n_*}^{\eta, \delta} = f_{r_* J}^{\eta, \delta}$ converge strongly in
  $X$ to $f^+$ as $(\eta, \delta) \to (0, 0)$.

---

### 2. Lemma 2.13 — Single-Covering Condition on Deformed Ray Normals in Affine Dynamic CT

- **Source location**: `SWM_arxiv.tex`, Section 2.3, Lemma 2.13 (*Application to Affine
  Deformations in Dynamic CT*), lines 1922–1952, `\label{eq:recKernel}` (`arXiv:2403.08714v1`).
- **Source statement**: For an affine motion $\Gamma_\theta x = C_\theta x + b_\theta$ ($\theta =
  (\cos\varphi, \sin\varphi)^\top \in S^1$) with continuously differentiable entries,
  $\det C_\theta \neq 0$, and nonvanishing angular Wronskian
  $$h(\theta) := (C_\theta^{-*} \theta)_1 \frac{\partial}{\partial \varphi}(C_\theta^{-*} \theta)_2
    - (C_\theta^{-*} \theta)_2 \frac{\partial}{\partial \varphi}(C_\theta^{-*} \theta)_1 \neq 0,$$
  Lemma 2.13 states that the auxiliary problem $(R^\Gamma)^* \Psi_x^\gamma = \delta_x^\gamma$ is
  solved analytically by
  $$\Psi_x^\gamma(\theta, s)
    = \frac{1}{4\pi} |\det C_\theta|^2 |h(\theta)|\,\ell^{-1}(R^\Gamma \delta_x^\gamma)(\theta, s).$$
- **Note**: In Section 4 of Hahn (2014), the polar change of variables
  $\xi = \sigma C_{\theta(\varphi)}^{-*} \theta(\varphi)$ in the 2D Fourier inversion integral
  additionally requires that the deformed unit ray-normal trajectory
  $\varphi \in (0, 2\pi) \mapsto C_{\theta(\varphi)}^{-*} \theta(\varphi) /
  \|C_{\theta(\varphi)}^{-*} \theta(\varphi)\| \in S^1$ traverse $S^1$ injectively with full-measure
  coverage (winding number $\pm 1$). The local hypotheses $\det C_\theta \neq 0$ and $h(\theta) \neq 0$
  alone guarantee local immersion, not global injectivity: if the deformed normal winds $k \ge 2$
  times around $S^1$ during $[0, 2\pi]$, the polar map is $k$-to-$1$ and $(R^\Gamma)^* \Psi_x^\gamma$
  equals $k\,\delta_x^\gamma$ rather than $\delta_x^\gamma$.
- **Lean counterexample**: `Papers.arxiv_2403_08714.affineDynamicBackproj_doubleSpeedRotation_origin`
  (with smooth $SO(2)$ motion `Papers.arxiv_2403_08714.doubleSpeedRotation`) in
  `Papers/arxiv_2403_08714/DynamicRadonInversion.lean`. Setting
  $$C_{\theta(\varphi)} = \begin{pmatrix} \cos\varphi & -\sin\varphi \\ \sin\varphi & \cos\varphi
    \end{pmatrix} = \begin{pmatrix} \theta_1 & -\theta_2 \\ \theta_2 & \theta_1 \end{pmatrix},
    \qquad b_\theta = 0,$$
  defines a $C^\infty$, single-valued rigid-body rotation on $S^1$ with $\det C_\theta = 1 \neq 0$,
  deformed ray normal $C_{\theta(\varphi)}^{-*} \theta(\varphi) = (\cos 2\varphi, \sin 2\varphi)^\top$,
  and constant Wronskian $h(\theta) = 2 \neq 0$ for all $\theta \in S^1$. For every $\gamma > 0$,
  evaluating $(R^\Gamma)^* \Psi_0^\gamma$ on the Gaussian mollifier $\delta_0^\gamma(y) =
  (2\pi\gamma^2)^{-1} \exp(-\|y\|^2 / (2\gamma^2))$ at the origin gives
  $$((R^\Gamma)^* \Psi_0^\gamma)(0, 0) = \frac{1}{\pi \gamma^2}
    = 2\,\delta_0^\gamma(0, 0) \neq \delta_0^\gamma(0, 0).$$
- **Formalized statement**: `Papers.arxiv_2403_08714.affineDynamicBackproj_analyticRecKernel_eq` and
  `Papers.arxiv_2403_08714.affineDynamicBackproj_gaussianRecKernel_eq` in
  `Papers/arxiv_2403_08714/DynamicRadonInversion.lean` prove that when the deformed polar frequency
  map $(\sigma, \varphi) \in (0, \infty) \times (0, 2\pi) \mapsto \sigma C_{\theta(\varphi)}^{-*}
  \theta(\varphi)$ is injective and covers $\mathbb{R}^2$ up to a Lebesgue null set, the exact
  auxiliary identity $(R^\Gamma)^* \Psi_x^\gamma = \delta_x^\gamma$ and dynamic FBP formula hold.
  Furthermore, `Papers.arxiv_2403_08714.dynamicFBPRec_continuousStretchMatrix_eq_integral` and
  `Papers.arxiv_2403_08714.dynamicFBPRec_static_shift_eq_integral` in
  `Papers/arxiv_2403_08714/DynamicFBP.lean` verify that the paper's horizontal-stretch and
  rigid-shift motions from Section 3.1 satisfy all hypotheses of this amended theorem
  unconditionally.

## Source & Attribution

- **Title**: *Dynamic Computerized Tomography using Inexact Models and Motion Estimation*
- **Author(s)**: Gesa Sarnighausen, Anne Wald, Alexander Meaney
- **Copyright**: Copyright © 2024 Gesa Sarnighausen, Anne Wald, Alexander Meaney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08714 (`arXiv:2403.08714v1`, submitted 2024-03-13); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2403_08714` and are proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external
megatheorems.

- **Formalized sections**: Every mathematical definition, remark, algorithm, lemma, and theorem in
  the compiled preprint (`SWM_arxiv.tex`, `arXiv:2403.08714v1`) across **Section 1** (dynamic planar
  Radon forward model and static-plus-inexactness decomposition), **Section 2.1** (SESOP,
  RESESOP, and semi-discrete RESESOP-Kaczmarz in arbitrary real Hilbert spaces, including one- and
  two-stripe metric projections, strong norm convergence, finite discrepancy stopping, and
  regularization), **Section 2.2** (constant-speed affine motion and four-landmark $8 \times 6$
  least-squares motion recovery), **Section 2.3** (method of the approximate inverse, intertwining
  reduction, dynamic Radon backprojection duality, analytical and closed-form Gaussian/Dawson
  reconstruction kernels, and discretized interpolated dynamic filtered backprojection), and the
  analytical shift and stretch phantom models and estimators of **Section 3.1**.
- **Empirical material outside formalization scope**: **Section 2.2.1** (CNN6 neural network
  training loss curves on 500 synthetic $128 \times 128$ images) and **Section 3.2** (experimental
  cone-beam X-ray hardware preprocessing and physical reconstructions of a composite Lego brick)
  report empirical experiments with no formal mathematical statements.

## Section-to-Module Mapping

| Paper Section (`arXiv:2403.08714v1`) | Module | Main Formalized Results |
|:--- |:--- |:--- |
| §1 (lines 144–167), §2.2, §3.1 (lines 2681–2736) | `Papers/arxiv_2403_08714/LandmarkMotion.lean` | Planar 2D affine maps and inverses; dynamic planar Radon transform $R^\Gamma$ and modeling-error decomposition $R^\Gamma f = R f + \eta$; constant-speed affine motion $\Gamma_t$; $8 \times 6$ four-landmark design matrix, positive-definite normal matrix on non-collinear landmarks, unique global least-squares parameter recovery, four-corner mean shift estimator, and synthetic shift/stretch motions (`N = 450`). |
| §2.1, Def. 2.1, Alg. 2.2, Rem. 2.3, Lem. 2.4, Rem. 2.5, Listing 1 | `Papers/arxiv_2403_08714/SubspaceProjection.lean` | Hyperplanes, half-spaces, and stripes in real Hilbert spaces; SESOP subspace projections and Pythagorean contraction; dual quadratic functional minimization and Gram-matrix uniqueness under linear independence; RESESOP stripe containment and global discrepancy principle; CT modalities V1–V4; closed-form one-stripe and two-stripe Hilbert projections. |
| §2.1, Alg. 2.6, Thm. 2.7 | `Papers/arxiv_2403_08714/ResesopKaczmarz.lean` | Semi-discrete operator equations over arbitrary real Hilbert spaces; RESESOP-Kaczmarz iteration, discrepancy sets, and stopping indices $n_*$ and $r_*$; regularized Fejér descent; strong norm convergence of exact SESOP-Kaczmarz (`tendsto_sesopKaczmarzIter`) to $P_{\mathcal{M}_{\mathcal{A}, g}^{\mathrm{sd}}}(f_0)$ without finite-dimensionality assumptions. |
| §2.1, Thm. 2.8 | `Papers/arxiv_2403_08714/ResesopRegularization.lean` | Finite Morozov discrepancy stopping (`exists_isStoppedAt_resesopIter`); fixed-step continuous dependence on $(\eta, \delta)$ (`tendsto_resesopIter_sesopKaczmarzIter`); nonzero-$f_0$ counterexample (`planar_resesopKaczmarz_discrepancy_counterexample`); sharp repaired regularization theorem (`tendsto_resesopIter_stopped_of_proj_mem_closedBall`, `tendsto_resesopIter_stopped_zero_init`). |
| §2.3, Def. 2.9, Rem. 2.10, Def. 2.11, Lem. 2.12, `\label{eq:dynFBP}` | `Papers/arxiv_2403_08714/ApproximateInverse.lean` | $L^2$ mollifier families and planar 2D Gaussian mollifier $\delta_G^\gamma$; auxiliary adjoint equation $\mathcal{A}^* \Psi^\gamma(x) = \delta^\gamma(\cdot, x)$ and approximate inverse operators; operator-intertwining reduction (`isReconstructionKernelAt_of_intertwining`); dynamic Radon backprojection $(R^\Gamma)^*$, Fubini adjoint duality, shift intertwining $T^x (R^\Gamma)^* = (R^\Gamma)^* T^{(0, (C_\theta^{-1} x)^\top \theta)}$, and dynamic FBP reconstruction. |
| §2.3 (lines 1924–1952), Thm. 2.14 | `Papers/arxiv_2403_08714/GaussianRecKernel.lean` | Deformed ray normal $C_\theta^{-*} \theta$, angular Wronskian $h(\theta)$, paper 1D/2D Fourier transforms and Riesz filter $\ell^{-1}$, dynamic Fourier slice identity (`paperFourier1D_dynamicPlanarRadon`), Dawson's integral $D(s)$, and closed-form Gaussian reconstruction kernel (`analyticRecKernel_gaussianMollifierOrigin`). |
| §2.3, Lem. 2.13 | `Papers/arxiv_2403_08714/DynamicRadonInversion.lean` | Smooth $SO(2)$ winding-number-two counterexample (`doubleSpeedRotation`, `affineDynamicBackproj_doubleSpeedRotation_origin`); deformed polar Jacobian $\det D\Phi(\sigma, \varphi) = \sigma\,h(\varphi)$; sharp single-covering dynamic Radon inversion and Gaussian FBP reconstruction (`affineDynamicBackproj_analyticRecKernel_eq`, `dynamicFBPRec_gaussianRecKernel_eq_integral`). |
| §2.3 Listing 2, §3.1 (lines 2681–2699) | `Papers/arxiv_2403_08714/DynamicFBP.lean` | Discretized convolution and linearly interpolated dynamic FBP (`discreteDynamicFBP`); unconditional verification that the Section 3.1 horizontal-stretch and rigid-shift phantom motions satisfy all hypotheses of the repaired dynamic FBP theorem (`dynamicFBPRec_continuousStretchMatrix_eq_integral`, `dynamicFBPRec_static_shift_eq_integral`). |
| Umbrella | `Papers/arxiv_2403_08714.lean` | Re-exports all eight modules of the formalization. |

## Statement Notes

See `## Formalization Notes` for details on two concise background statements in `arXiv:2403.08714v1`
where additional standing conditions from the cited primary sources are needed (the a priori ball
inclusion $P_{\mathcal{M}}(f_0) \in \overline{\mathcal{B}_\rho(0)}$ for nonzero $f_0$ in Theorem 2.8
item 3 from Blanke–Hahn–Wald 2020, and the global single-covering ray-normal condition in Lemma 2.13
from Hahn 2014), together with their Lean counterexamples and amended theorems.

## Building and Verifying

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2403_08714'
lake exe module-system 'Papers.arxiv_2403_08714'
```
