# Radial Symmetry in the Moving Plane Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies identified during formalization of Shu-Yu Hsu, *A note on the radially symmetry in the moving plane method* (`arXiv:2409.10834v1`, `main.tex`).

### 1. Interiority of the Symmetry Center on Non-Convex Bounded Domains (Theorem 1.1, line 150, and Section 2, line 195)

- **Source location**: `main.tex` (`arXiv:2409.10834v1`), Section 1, Theorem 1.1 (lines 149–151), and Section 2, Proof of Theorem 1.1 (line 195).
- **Note**: In the proof of Theorem 1.1, line 195 assumes that for a bounded connected $C^2$ domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$) symmetric about the coordinate hyperplanes $T_{\lambda_i}^{e_i}$ ($i = 1, \dots, n$), the intersection point $(\lambda_1, \dots, \lambda_n)$ necessarily lies in $\Omega$, and Theorem 1.1 concludes that $\Omega$ is a ball centered at $x_0 \in \Omega$. When $\Omega$ is connected and $C^2$ but not simply connected, reflection symmetry about $T_{\lambda_i}^{e_i}$ does not force $(\lambda_1, \dots, \lambda_n) \in \Omega$, and $\Omega$ may instead be a concentric open spherical shell.
- **Formal counterexample**: In [`BoundedDomain.lean`](Papers/arxiv_2409_10834/BoundedDomain.lean), `Papers.arxiv_2409_10834.annulus_counterexample_bounded_domain` proves for every $n \ge 2$ that the open spherical shell
  $$\Omega = B(0, 2) \setminus \overline{B(0, 1)} \subset \mathbb{R}^n$$
  and $u(x) = -\|x\|^2 \in C^2(\overline{\Omega})$ satisfy every hypothesis of Theorem 1.1 with $\lambda_\nu = 0$ for all $\nu \in S^{n-1}$ (`IsBoundedCkHolderDomain 2 0 Ω`, `IsConnected Ω`, `ContDiffOn ℝ 2 u (closure Ω)`, domain and function reflection symmetry across $T_0^\nu$, $\partial_\nu u > 0$ on $\Sigma_0^\nu$, and $\partial_\nu u < 0$ on $\widetilde{\Sigma}_0^\nu$), yet $(\lambda_1, \dots, \lambda_n) = 0 \notin \Omega$, $\Omega$ is not a ball, and $u$ is not radially symmetric about any point $x_0 \in \Omega$.
- **Amended statements and proofs**: In [`BoundedDomain.lean`](Papers/arxiv_2409_10834/BoundedDomain.lean):
  - `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_dichotomy` establishes the exact unconditional classification under the verbatim hypotheses of Theorem 1.1: all hyperplanes $T_{\lambda_\nu}^\nu$ intersect at the Lebesgue centroid $x_0$ of $\Omega$, $u$ is radially symmetric and strictly radially decreasing about $x_0$, and $\Omega$ is either an open ball $B(x_0, R)$ ($x_0 \in \Omega$) or an open concentric spherical shell $B(x_0, R) \setminus \overline{B(x_0, r)}$ ($0 < r < R$, $x_0 \notin \Omega$).
  - Three sharp additional hypotheses exclude the spherical-shell branch and restore $\Omega = B(x_0, R)$ with $x_0 \in \Omega$: constant boundary values along $\partial\Omega$ (`Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_const_frontier`, which suffices for Remark 1.4 and Serrin's overdetermined problem in [`Applications.lean`](Papers/arxiv_2409_10834/Applications.lean)), explicit membership $(\lambda_1, \dots, \lambda_n) \in \Omega$ (`Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_coord_center_mem`), or convexity of $\Omega$ (`Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_of_convex`).

### 2. Dimension Notation in Remark 1.5 (Section 1, line 183)

- **Source location**: `main.tex` (`arXiv:2409.10834v1`), Section 1, Remark 1.5 (lines 182–184).
- **Note**: Line 183 considers a solution $u \in C^2(\mathbb{R}^2)$ of Eq. (1.1) in $\mathbb{R}^2$ and writes *"about some point $x_0 \in \mathbb{R}^n$"* in place of $x_0 \in \mathbb{R}^2$.
- **Formalization note**: In [`Applications.lean`](Papers/arxiv_2409_10834/Applications.lean), `Papers.arxiv_2409_10834.chen_li_liouville_radial` states the conclusion on `EuclideanSpace ℝ (Fin 2)`.

## Source & Attribution

- **Title**: *A note on the radially symmetry in the moving plane method*
- **Author(s)**: Shu-Yu Hsu
- **Copyright**: Copyright © 2024 Shu-Yu Hsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10834 (`arXiv:2409.10834v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, remarks, and proofs in `arXiv:2409.10834v1` (`main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem pillars.

- **Geometric and analytic carriers**: Ambient Euclidean space is `EuclideanSpace ℝ (Fin n)` with unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, directional derivatives via `fderiv ℝ u x ν`, Laplacians via `InnerProductSpace.Laplacian.Δ`, and bounded $C^2$ domains via `TauCeti.PDE.IsBoundedCkHolderDomain 2 0 Ω`. Radial symmetry about $x_0$ is deduced directly from hyperplane reflections passing through $x_0$ via perpendicular-bisector reflections (`Papers.arxiv_2409_10834.movingPlaneReflect_bisector`).
- **Generality of whole-space results**: `Papers.arxiv_2409_10834.radially_symmetric_univ_of_semilinear_pde` (Theorem 1.2) holds for every dimension $n \in \mathbb{N}$ and any function $f : \mathbb{R} \to \mathbb{R}$ satisfying $f(s) > 0$ for all $s > 0$, without requiring $f \in C^1([0, \infty))$, $0 \le f$, or $n \ge 2$.
- **Bounded-domain dichotomy and adjusted formulations**: Under the verbatim hypotheses of Theorem 1.1 (`main.tex:149–151`), `Papers.arxiv_2409_10834.annulus_counterexample_bounded_domain` exhibits a concentric spherical-shell counterexample $\Omega = B(0, 2) \setminus \overline{B(0, 1)}$ with $u(x) = -\|x\|^2$ in every dimension $n \ge 2$ where $(\lambda_1, \dots, \lambda_n) = 0 \notin \Omega$; `Papers.arxiv_2409_10834.radially_symmetric_bounded_domain_dichotomy` proves that $\Omega$ is always either an open ball $B(x_0, R)$ ($x_0 \in \Omega$) or an open concentric spherical shell $B(x_0, R) \setminus \overline{B(x_0, r)}$ ($0 < r < R$, $x_0 \notin \Omega$) centered at the Lebesgue centroid $x_0$; and three sharp amended theorems restore the ball conclusion under constant boundary values (`radially_symmetric_bounded_domain_of_const_frontier`), explicit center membership (`radially_symmetric_bounded_domain_of_coord_center_mem`), or convexity (`radially_symmetric_bounded_domain_of_convex`). See `## Formalization Notes`.
- **Non-vacuity witnesses**: `Papers.arxiv_2409_10834.serrinTorsionProfile_satisfies_hypotheses` verifies all hypotheses of `serrin_overdetermined_radial` (and the bounded-domain ball theorems) on the $n$-dimensional Serrin torsion profile $u(x) = (R^2 - \|x - x_0\|^2)/(2n)$ on $B(x_0, R)$ ($n \ge 2$, $R > 0$); `Papers.arxiv_2409_10834.chenLiBubble_satisfies_hypotheses` verifies all hypotheses of `chen_li_liouville_radial` and `radially_symmetric_univ` on the 2D Chen–Li Liouville bubble $u(x) = \log(8 / (1 + \|x - x_0\|^2)^2)$; and `Papers.arxiv_2409_10834.aubinTalentiBubble3D_satisfies_hypotheses` verifies all hypotheses of `radially_symmetric_univ_of_semilinear_pde` on the 3D Aubin–Talenti bubble $u(x) = (1 + \|x - x_0\|^2 / 3)^{-1/2}$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2409_10834.Defs`](Papers/arxiv_2409_10834/Defs.lean) | Hyperplanes $T_\lambda^\nu$, caps $\Sigma_\lambda^\nu$ and $\widetilde{\Sigma}_\lambda^\nu$, reflections $x^\ast$, plane-symmetry and radial-symmetry predicates, orthogonal-invariance and radial-profile characterizations, and bisector-reflection symmetry criteria |
| [`Papers.arxiv_2409_10834.WholeSpace`](Papers/arxiv_2409_10834/WholeSpace.lean) | Whole-space radial symmetry under strict directional monotonicity (`radially_symmetric_univ`) and for positive solutions of $\Delta u + f(u) = 0$ under weak directional monotonicity (`radially_symmetric_univ_of_semilinear_pde`) |
| [`Papers.arxiv_2409_10834.BoundedDomain`](Papers/arxiv_2409_10834/BoundedDomain.lean) | Spherical-shell $C^{k,\gamma}$ regularity and connectedness, annulus counterexample (`annulus_counterexample_bounded_domain`), regular-open property of $C^{k,\gamma}$ domains, unconditional Lebesgue-centroid dichotomy (`radially_symmetric_bounded_domain_dichotomy`), and sharp ball repairs |
| [`Papers.arxiv_2409_10834.Applications`](Papers/arxiv_2409_10834/Applications.lean) | Serrin overdetermined torsion profile (`serrin_overdetermined_radial`), planar Liouville symmetry (`chen_li_liouville_radial`), and three concrete intended-domain witnesses |
| [`Papers.arxiv_2409_10834`](Papers/arxiv_2409_10834/) | Umbrella module re-exporting all four submodules |

## Source Correspondence

| Source item (`main.tex`, `arXiv:2409.10834v1`) | Lean declaration(s) | File |
|:--- |:--- |:--- |
| Section 1 (`main.tex:123–145`), hyperplanes, caps, reflections, and symmetry | `movingPlane`, `movingCap`, `movingPlaneReflect`, `movingPlaneReflectEquiv`, `reflectedCap`, `IsPlaneSymmetricSet`, `IsPlaneSymmetricFunOn`, `IsRadiallySymmetricSet`, `IsRadiallySymmetricOn`, `IsRadiallySymmetric` | `Defs.lean` |
| Section 2 (`main.tex:222–225`, `295–297`), common-point reflections imply radial symmetry | `movingPlaneReflect_bisector`, `isRadiallySymmetricSet_of_forall_unit_plane`, `isRadiallySymmetricOn_of_forall_unit_plane`, `isRadiallySymmetric_of_forall_unit_plane` | `Defs.lean` |
| Section 1 & Section 2, Theorem 1.1 (`main.tex:149–151`, `194–226`) | `annulus_counterexample_bounded_domain`, `radially_symmetric_bounded_domain_dichotomy`, `radially_symmetric_bounded_domain_of_const_frontier`, `radially_symmetric_bounded_domain_of_coord_center_mem`, `radially_symmetric_bounded_domain_of_convex` | `BoundedDomain.lean` |
| Section 1 & Section 2, Theorem 1.2 (`main.tex:153–168`, `228–299`) | `radially_symmetric_univ_of_semilinear_pde` | `WholeSpace.lean` |
| Section 1, Theorem 1.3 (`main.tex:172–174`) | `radially_symmetric_univ` | `WholeSpace.lean` |
| Section 1, Remark 1.4 (`main.tex:176–178`), Eq. (1.2), Eq. (1.3), Eq. (1.4) | `serrin_overdetermined_radial`, `serrinTorsionProfile_satisfies_hypotheses` | `Applications.lean` |
| Section 1, Remark 1.5 (`main.tex:182–184`), Eq. (1.1) | `chen_li_liouville_radial`, `chenLiBubble_satisfies_hypotheses` | `Applications.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2409_10834
```
