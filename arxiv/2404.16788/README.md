# Rectifying submanifolds of Riemannian manifolds with anti-torqued axis (`arXiv:2404.16788v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muhittin Evren Aydin, Adela Mihai, and Cihan Özgür, *"Rectifying submanifolds of Riemannian manifolds with anti-torqued axis"* (`arXiv:2404.16788v1`).

## Scope

- **Formalized version**: `arXiv:2404.16788v1` (`main.tex`, Sections 2–5: all definitions, lemmas, propositions, theorems, corollaries, remarks, and explicit examples).
- **Formalization notes**: Three mathematical discrepancies in `arXiv:2404.16788v1` (Theorem 3.1 unit-norm case, Proposition 4.7(1), and Theorem 5.1) are documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Paper-to-Module Map

| Source Section (`main.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2: Preliminaries, Definition 1.1, Gauss equation, Proposition 2.1 | [`Defs.lean`](Papers/arxiv_2404_16788/Defs.lean) | `firstNormalSpace`, `IsRectifyingSubmanifold`, `IsProperRectifyingSubmanifold`, `isRectifyingSubmanifold_iff_immersionShapeOperator_eq_zero`, `IsRealSpaceForm`, `inner_curvatureTensor_eq_realSpaceForm_add_secondFundamentalForm`, `warpedProd_leviCivitaConnection_horizontal`, `warpedProd_leviCivitaConnection_mixed` |
| Section 3: Theorem 3.1, Remark 3.2 | [`WarpedCharacterization.lean`](Papers/arxiv_2404_16788/WarpedCharacterization.lean) | `exists_local_warpedProduct_of_unit_antiTorquedField`, `exists_local_warpedProduct_of_antiTorquedField`, `warpedProd_admits_antiTorquedField`, `warpedProd_horizontal_leviCivitaConnection_self`, `warpedProd_horizontal_isConcircularField_imp_zero`, `warpedProd_horizontal_not_isConcircularField` |
| Section 4: Theorem 4.1, Corollaries 4.2 & 4.4, Eq. (14), Proposition 4.7 | [`SubmanifoldCharacterizations.lean`](Papers/arxiv_2404_16788/SubmanifoldCharacterizations.lean) | `antiTorqued_tangential_eq_zero_parallel_umbilic`, `antiTorqued_normal_eq_zero_det_shape_and_curvature`, `antiTorqued_normal_eq_zero_sectional_numerator`, `totallyUmbilical_of_codim_one_of_antiTorqued_tangential_eq_zero`, `shapeOperator_det_eq_zero_of_rectifying_hypersurface`, `torqued_normal_eq_zero_torqued_and_det_zero`, `torqued_normal_eq_zero_concircular_and_det_zero`, `torqued_tangential_eq_zero_umbilic_and_normalCovDeriv` |
| Section 5: Theorem 5.1, Remark 5.2 | [`RectifyingSubmanifolds.lean`](Papers/arxiv_2404_16788/RectifyingSubmanifolds.lean) | `proper_rectifying_tangential_isAntiTorquedField`, `proper_rectifying_submanifold_warpedProduct`, `isRectifyingSubmanifold_puncturedEuclidean_iff_radial_orth` |
| Section 4 Examples: Examples 4.3, 4.5, 4.6 | [`Examples.lean`](Papers/arxiv_2404_16788/Examples.lean) | `cliffordTorusImmersion`, `cliffordTorus_tangential_eq_zero_and_umbilic`, `tangentDevelopableMap`, `tangentDevelopable_normal_eq_zero_and_det_zero`, `quadraticConeMap`, `quadraticCone_equation`, `quadraticCone_normal_eq_zero_and_det_zero` |
| Section 5 Example: Example 5.3, Remark 5.4 | [`WarpedExamples.lean`](Papers/arxiv_2404_16788/WarpedExamples.lean) | `sphericalWarpedSurfaceMap`, `sphericalWarpedSurface_norm_and_warpedMetric` |
| Formalization notes counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2404_16788/ErrataCounterexamples.lean) | `counterexample_thm_3_1_unit_antiTorqued`, `counterexample_thm_5_1_warping_formula`, `counterexample_prop_4_7_item1` |

## Supporting Reusable Riemannian Modules (`PaperLib`)

- `PaperLib.Geometry.Riemannian.NormalConnection`: orthogonal tangential/normal projections along isometric immersions, normal bundle covariant derivative `normalCovDeriv`, Weingarten equation, normal parallelism (`IsNormalParallel`), umbilical directions (`IsUmbilicalDirection`), total umbilicity (`IsTotallyUmbilical`), and ambient curvature splitting.
- `PaperLib.Geometry.Riemannian.TorseForming`: geodesic, torse-forming, concircular, torqued, and anti-torqued vector fields (`IsGeodesicVectorField`, `IsTorseFormingField`, `IsConcircularField`, `IsTorquedField`, `IsAntiTorquedField`), unit-normalization calculus, warped-product horizontal lifts, and punctured Euclidean radial models.
- `PaperLib.Geometry.Riemannian.WarpedReconstruction`: local warped-product reconstruction from a unit umbilical foliation via closed 1-form primitives and regular level-set slices.

## Formalization Notes

Formalization target: Muhittin Evren Aydin, Adela Mihai, and Cihan Özgür, *"Rectifying submanifolds of Riemannian manifolds with anti-torqued axis"*, `arXiv:2404.16788v1` (`main.tex`).

### 1. Missing orthogonality condition in the unit-norm case of Theorem 3.1

- **Source location**: Section 3, Theorem 3.1 (lines 216–268 of `main.tex` in `arXiv:2404.16788v1`).
- **Note**: Theorem 3.1 asserts that a Riemannian $m$-manifold $(\widetilde{M}, \tilde{g})$ admits an anti-torqued vector field $V$ if and only if $\widetilde{M}$ is locally a warped product $I \times_\lambda F$. Writing $V = \lambda E_1$ with $\lambda = \|V\| > 0$ and $\|E_1\| = 1$ yields $E_1(\lambda) = f(1 - \lambda^2)$, $\widetilde{\nabla}_{E_1} E_1 = 0$, $E_j(\lambda) = 0$, and $\widetilde{\nabla}_{E_j} E_1 = (f/\lambda) E_j$ for $E_j \perp E_1$. When $\|V(p_0)\| \neq 1$, automatic orthogonality $(1 - \|V\|^2)\,df(u) = 0$ for $u \perp V$ forces $d(f / \|V\|)(u) = 0$, so the foliation $V^\perp$ is spherical and produces a local warped product $J \times_\mu N$ around $p_0$ with $\mu'(t)/\mu(t) = f / \|V\|$ (note also that the warping function $\mu$ solves $\mu'/\mu = f/\lambda$, rather than coinciding with $\lambda = \|V\|$). However, when $\|V\| \equiv 1$, one has $1 - \lambda^2 = 0$ identically, and $df(u) = 0$ for $u \perp V$ does not follow: on any twisted product $I \times_\mu F$ with metric $ds^2 + \mu(s, y)^2 g_F$, the horizontal unit field $V = \partial_s$ is unit anti-torqued with conformal scalar $f(s, y) = \partial_s \log \mu(s, y)$, which fails to be constant along the fibers $\{s\} \times F$ whenever $\partial_s \log \mu$ depends nontrivially on $y \in F$.
- **Counterexample**: [`Papers.arxiv_2404_16788.counterexample_thm_3_1_unit_antiTorqued`](Papers/arxiv_2404_16788/ErrataCounterexamples.lean) equips $\mathbb{R}^2$ with the smooth twisted-product metric $ds^2 + e^{2sy}\,dy^2$, proves that $V = \partial_s$ is a smooth unit anti-torqued vector field with conformal scalar $f(s, y) = y$, and proves that no local warped-product isometry $\Phi : J \times_\mu N \to W$ around $(0, 0)$ can map $\partial_t$ to $V$.
- **Formalized statements**: Theorem 3.1 is formalized in two complementary forms in [`WarpedCharacterization.lean`](Papers/arxiv_2404_16788/WarpedCharacterization.lean): [`Papers.arxiv_2404_16788.exists_local_warpedProduct_of_antiTorquedField`](Papers/arxiv_2404_16788/WarpedCharacterization.lean) for $\|V(p_0)\| \neq 1$, and [`Papers.arxiv_2404_16788.exists_local_warpedProduct_of_unit_antiTorquedField`](Papers/arxiv_2404_16788/WarpedCharacterization.lean) for $\|V\| \equiv 1$ with the necessary hypothesis $d\kappa(u) = 0$ for all $u \perp E_1$.

### 2. Missing tangential-vanishing condition for the generating 1-form $\omega$ in Proposition 4.7(1)

- **Source location**: Section 4.2, Proposition 4.7(1) (lines 435 and 448–452 of `main.tex` in `arXiv:2404.16788v1`).
- **Note**: Proposition 4.7(1) asserts that if $V$ is a torqued vector field on $(\widetilde{M}, \tilde{g})$ with conformal scalar $f$ and generating 1-form $\omega$ (with Riesz dual vector field $W$), and $V^\perp = 0$ identically on a submanifold $M \subseteq \widetilde{M}$, then $V^\top$ is a concircular vector field on $M$ and $\det(A_\xi) = 0$ for every normal vector $\xi$. In Case 1 of the proof (lines 448–450), the text infers $W|_M \in \Gamma(NM)$ from $V|_M \in \Gamma(TM)$ and $\tilde{g}(V, W) = 0$. However, $\tilde{g}(V, W) = 0$ only implies that $W$ is orthogonal to the one-dimensional span of $V$, not to the entire tangent space $T_p M$ when $\dim M \ge 2$. Consequently, along $M$ one has $\nabla_X V^\top = f X + \omega(X) V^\top$, so $V^\top$ is a torqued vector field on $M$ with generating 1-form $\omega|_{TM}$ and is concircular on $M$ if and only if $\omega|_{TM} = 0$ ($W^\top = 0$). The remaining conclusions—$h(u, V^\top) = 0$ and $\det(A_\xi) = 0$ when $\dim M \ge 1$—hold unconditionally without $W^\top = 0$.
- **Counterexample**: [`Papers.arxiv_2404_16788.counterexample_prop_4_7_item1`](Papers/arxiv_2404_16788/ErrataCounterexamples.lean) constructs the smooth torqued vector field
  $$V(x) = \left(1 + \frac{x_0^2}{\|x\|^2}\right) x$$
  on $N = \mathbb{R}^2 \setminus \{0\}$ (`WithMetric (puncturedEuclideanMetric 2)`) with conformal scalar $f(x) = 1 + x_0^2 / \|x\|^2 > 0$ and generating 1-form $\omega = f^{-1}\,df$ ($\omega(V) = 0$). For the identity isometric immersion $\varphi = \mathrm{id} : N \to N$, $V^\perp = 0$ identically, while $V^\top = V$ is not a concircular vector field on $N$ for any scalar function $g : N \to \mathbb{R}$.
- **Formalized statements**: [`Papers.arxiv_2404_16788.torqued_normal_eq_zero_torqued_and_det_zero`](Papers/arxiv_2404_16788/SubmanifoldCharacterizations.lean) proves the unconditional part (for $V^\perp = 0$ alone, $V^\top$ is torqued on $M$ with generating 1-form $\omega \circ d\varphi$, $h(u, V^\top(x)) = 0$, and $\det(A_\xi) = 0$ when $\dim M \ge 1$), while [`Papers.arxiv_2404_16788.torqued_normal_eq_zero_concircular_and_det_zero`](Papers/arxiv_2404_16788/SubmanifoldCharacterizations.lean) adds $\omega_{\varphi(x)}(d\varphi_x u) = 0$ ($W^\top = 0$) to obtain that $V^\top$ is concircular on $M$ with conformal scalar $f \circ \varphi$.

### 3. Warping function formula in Theorem 5.1

- **Source location**: Section 5, Theorem 5.1 (Eq. (16), lines 473–476 and 516–524 of `main.tex` in `arXiv:2404.16788v1`).
- **Note**: Theorem 5.1 states that an $n$-dimensional ($1 < n < m - 1$) proper rectifying submanifold $M$ with unit anti-torqued axis $V$ and conformal scalar $f$ is locally isometric to a warped product $J \times_\lambda N$ with metric tensor
  $$g = ds^2 + \left(\tanh \int^s f(u)\,du\right)^2 g_N, \quad \frac{V^\top}{|V^\top|} = \frac{\partial}{\partial s}.$$
  In the proof, $\lambda(s) = \|V^\top\| \in (0, 1)$ denotes the norm of the tangential component $V^\top = \lambda E_1$. By Eq. (20) (line 522), $\lambda(s)$ solves the Riccati equation $\lambda'(s) = f(s)(1 - \lambda(s)^2)$, whose general solution with $0 < \lambda(s) < 1$ is
  $$\lambda(s) = \tanh\!\left(\mathrm{artanh}(\lambda(0)) + \int_0^s f(u)\,du\right).$$
  By Eq. (21) (line 510), however, the normal curvature of the orthogonal leaves $\{s\} \times N$ is $f(s) / \lambda(s)$, so the warping function $\mu(s)$ of the warped-product metric $g = ds^2 + \mu(s)^2 g_N$ satisfies $\mu'(s)/\mu(s) = f(s)/\lambda(s)$, not $\mu(s) = \lambda(s)$. Integrating $\mu'(s)/\mu(s) = f(s) \coth(\mathrm{artanh}(\lambda(0)) + \int_0^s f(u)\,du)$ gives
  $$\mu(s) = \mu(0)\,\frac{\sinh\!\left(\mathrm{artanh}(\lambda(0)) + \int_0^s f(u)\,du\right)}{\sinh(\mathrm{artanh}(\lambda(0)))}.$$
  In the paper's Example 5.3 (lines 555–575) with $f_0(s) = (1 + s^2)^{-1/2}$ and $\int_0^s f_0(u)\,du = \mathrm{arsinh}(s)$, one has $\lambda(s) = \|V^\top\| = \tanh(\mathrm{arsinh}(s)) = s/\sqrt{1+s^2}$, whereas the induced metric (after rescaling $t$ by $\sqrt{5/2}$) is $ds^2 + s^2 g_N$ with warping function $\mu(s) = s = \sinh(\mathrm{arsinh}(s)) \neq s/\sqrt{1+s^2}$ for all $s > 0$.
- **Counterexample**: [`Papers.arxiv_2404_16788.counterexample_thm_5_1_warping_formula`](Papers/arxiv_2404_16788/ErrataCounterexamples.lean) verifies that in Example 5.3, for every $s > 0$, $\lambda(s) = s/\sqrt{1+s^2} = \tanh(\mathrm{arsinh}(s))$ while $\mu(s) = s = \sinh(\mathrm{arsinh}(s))$ satisfies $\mu(s) \neq \lambda(s)$.
- **Formalized statement**: [`Papers.arxiv_2404_16788.proper_rectifying_submanifold_warpedProduct`](Papers/arxiv_2404_16788/RectifyingSubmanifolds.lean) proves local warped-product equivalence with warping function $\mu(0) = 1$, establishing both the Riccati first integral for $\lambda_0(s) = \|V^\top(\Phi(s, y))\|$ and the $\sinh$-ratio formula for $\mu(s)$.

## Source & Attribution

- **Title**: *Rectifying submanifolds of Riemannian manifolds with anti-torqued axis*
- **Author(s)**: Muhittin Evren Aydin, Adela Mihai, and Cihan Özgür
- **Copyright**: Copyright © 2024 Muhittin Evren Aydin, Adela Mihai, and Cihan Özgür (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2404.16788 (formalized version: `arXiv:2404.16788v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode#s5), the original work is offered as-is and as-available without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2404_16788/*.lean` and `README.md`) is an AI-generated adaptation translated and formalized from the preprint above. No endorsement by or affiliation with the original authors or copyright holders is implied.
