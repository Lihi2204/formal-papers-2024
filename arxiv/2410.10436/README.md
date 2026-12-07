# Convergence of the Immersed Interface Method in Linear Elasticity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sabia Asghar, Qiyao Peng, Etelvina Javierre, and Fred J. Vermolen, *"Convergence of the Immersed Interface Method in Linear Elasticity"* (`arXiv:2410.10436v2`, DOI: `10.1007/s44007-026-00211-2`).

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled source text `sn-article.tex` (*Convergence of the Immersed Interface Method in Linear Elasticity*, Sabia Asghar, Qiyao Peng, Etelvina Javierre, and Fred J. Vermolen, `arXiv:2410.10436v2`, DOI: `10.1007/s44007-026-00211-2`) identified during Lean 4 formalization, together with their formal counterexamples and repairs in [`Papers/arxiv_2410_10436/ErrataAndWitnesses.lean`](Papers/arxiv_2410_10436/ErrataAndWitnesses.lean).

### 1. Factor of 2 in the 3D Kelvin Fundamental Solution (Eq. (1), line 170)

- **Source location**: Section 2.2, Equation (1) (`sn-article.tex`, line 170).
- **Compiled statement**: For $d = 3$, the Green's tensor for $-\nabla \cdot \boldsymbol{\sigma}(\mathbf{u}) = \mathbf{F}\,\delta(\mathbf{x} - \mathbf{x}')$ is written with leading prefactor
  $$\frac{1 + \nu}{16\pi E(1 - \nu)}$$
  in front of $\frac{3 - 4\nu}{\|\mathbf{x} - \mathbf{x}'\|}\mathbf{I}_3 + \frac{(\mathbf{x} - \mathbf{x}') \otimes (\mathbf{x} - \mathbf{x}')}{\|\mathbf{x} - \mathbf{x}'\|^3}$.
- **Details**: The standard 3D Kelvin fundamental solution satisfying $-\nabla \cdot \boldsymbol{\sigma}(\mathbf{G}(\cdot, \mathbf{x}')\mathbf{F}) = \mathbf{F}\,\delta(\mathbf{x} - \mathbf{x}')$ has prefactor
  $$\frac{1}{16\pi \mu (1 - \nu)} = \frac{1 + \nu}{8\pi E (1 - \nu)}$$
  (using $\mu = \frac{E}{2(1+\nu)}$), which is twice the printed prefactor; substituting the printed formula into $-\nabla \cdot \boldsymbol{\sigma}$ yields $\frac{1}{2}\mathbf{F}\,\delta(\mathbf{x} - \mathbf{x}')$ instead of $\mathbf{F}\,\delta(\mathbf{x} - \mathbf{x}')$.
- **Counterexample and formalization**:
  - `Defs.lean` defines both the true Kelvin tensor `kelvinGreenTensor` and the literal source formula `paperGreenTensor`, proving `paperGreenTensor_three_eq_half_kelvin` (`paperGreenTensor 3 E ν x y = (1 / 2 : ℝ) • kelvinGreenTensor 3 E ν x y`).
  - `ErrataAndWitnesses.lean` proves `erratum1_paperGreenTensor_three_ne_kelvinGreenTensor` at the Table 1 moduli $E = 10^7$, $\nu = 0.25$ and $\mathbf{x} = (1, 0, 0)$, $\mathbf{y} = (0, 0, 0)$.
  - Because the convergence rate estimates in Propositions 1–2 and Theorems 1–2 hold up to a positive constant factor, `PotentialConvergence.lean` and `MainConvergence.lean` prove both the corrected `kelvinGreenTensor` theorems and the literal `paperGreenTensor` theorems.

### 2. $L^2(\partial\Omega)$ vs. $H^{1/2}(\partial\Omega)$ Norm in the Trace Extension Bound (Section 3, line 463 & Appendix, line 700)

- **Source location**: Section 3, proof of Theorem 1 (`sn-article.tex`, line 463), and Appendix, proof of Lemma 1 (`sn-article.tex`, line 700).
- **Compiled statement**: Both proofs invoke the Trace Extension Theorem to obtain an $H^1(\Omega)$ extension $\mathbf{v}^P$ of boundary data $\mathbf{g} \in H^{1/2}(\partial\Omega)$ bounded solely by the $L^2(\partial\Omega)$ norm:
  $$\|\mathbf{v}_h - \mathbf{v}\|_{H^1(\Omega)} \le \beta \|\mathbf{v}_h - \mathbf{v}\|_{L^2(\partial\Omega)}, \qquad \|\mathbf{v}^P\|_{H^1(\Omega)} \le C_I \|\mathbf{u}^*\|_{L^2(\partial\Omega)}.$$
- **Details**: The continuous right inverse of the Sobolev trace operator $\gamma : H^1(\Omega) \to H^{1/2}(\partial\Omega)$ is bounded in the fractional Sobolev norm $\|\cdot\|_{H^{1/2}(\partial\Omega)}$, not in $\|\cdot\|_{L^2(\partial\Omega)}$: oscillatory boundary traces on a bounded Lipschitz domain can have uniformly bounded $L^2(\partial\Omega)$ norm while every $H^1(\Omega)$ extension has arbitrarily large $H^1(\Omega)$ norm.
- **Counterexample and formalization**:
  - `ErrataAndWitnesses.lean` proves `erratum2_l2_boundary_not_control_h1_extension` on the unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$: for every $C \in \mathbb{R}$, the harmonic polynomial $u_N(x) = \operatorname{Re}((x_0 + i x_1)^N)$ has boundary trace bounded by $\sqrt{\sigma_\partial(\partial\Omega)}$ in $L^2(\partial\Omega)$, while by Dirichlet's principle every $v \in H^1(\Omega)$ with $\gamma(v) = \gamma(u_N)$ satisfies $\|v\|_{H^1(\Omega)} \ge \|\nabla u_N\|_{L^2(\Omega)} \ge N^{1/4} / 8 > C \|\gamma(v)\|_{L^2(\partial\Omega)}$ for sufficiently large $N$.
  - `WeakElasticity.lean` and `MainConvergence.lean` repair both proofs without loss of generality by extending the smooth off-interface potentials $-\mathbf{u}^*$ and $-(\mathbf{u}_h^* - \mathbf{u}^*)$ from a compact neighborhood of $\partial\Omega$ disjoint from $\Gamma$ via a $C^1$ cutoff (`cutoffExtensionH1Vec`), which controls the $H^1(\Omega)$ norm by the uniform $C^1$ norm near $\partial\Omega$ (and hence by $\mathcal{O}(h^r)$ via Proposition 1's $C^1$ off-interface estimate).

## Source & Attribution

- **Title**: *Convergence of the Immersed Interface Method in Linear Elasticity*
- **Author(s)**: Sabia Asghar, Qiyao Peng, Etelvina Javierre, Fred J. Vermolen
- **Copyright**: Copyright © 2024–2026 Sabia Asghar, Qiyao Peng, Etelvina Javierre, Fred J. Vermolen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10436 (`arXiv:2410.10436v2`, submitted 2024-10-14, revised 2026-03-12); DOI: https://doi.org/10.1007/s44007-026-00211-2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized mathematical definitions, lemmas, propositions, theorems, and corollaries from `sn-article.tex` (Sections 2–3 and the Appendix) are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms. Section 4 reports numerical FEniCS and Python simulation tables for specific parameter values (Tables 1–4); the convergence rates tested numerically there correspond to the analytical bounds proved in `PotentialConvergence.lean` and `MainConvergence.lean`, and Table 1's parameter configuration is instantiated in `ErrataAndWitnesses.lean`.

Two minor discrepancies identified in the source text are documented in `## Formalization Notes` and formalized with counterexamples in [`Papers/arxiv_2410_10436/ErrataAndWitnesses.lean`](Papers/arxiv_2410_10436/ErrataAndWitnesses.lean).

## Module Map

- [`Papers/arxiv_2410_10436/`](Papers/arxiv_2410_10436/): Directory containing all formalization modules.
- [`Papers/arxiv_2410_10436/Defs.lean`](Papers/arxiv_2410_10436/Defs.lean): Linear elasticity definitions (Section 2): Lamé parameters (`lameMu`, `lameLambda`), positivity/ellipticity inequalities for $E > 0$ and $-1 < \nu < 1/2$, linearized strain (`pointwiseStrain`), isotropic Hooke stress (`hookeStressENu`, `hookeStressLame`), Navier–Lamé differential operator (`navierLameOp`), 2D and 3D Kelvin fundamental solutions (`kelvinGreenTensor`), and the literal 3D tensor (`paperGreenTensor`) from Equation (1).
- [`Papers/arxiv_2410_10436/FreeSpacePotentials.lean`](Papers/arxiv_2410_10436/FreeSpacePotentials.lean): Off-interface smoothness and uniform derivative bounds of `kelvinGreenTensor` and `paperGreenTensor`, continuous and discrete singular potentials `uStar` and `uStarH` (Section 2.2), the off-interface subdomain `omegaDelta` ($\Omega_\delta$), and $C^1$ regularity on $\Gamma^c$.
- [`Papers/arxiv_2410_10436/PolygonQuadrature.lean`](Papers/arxiv_2410_10436/PolygonQuadrature.lean): 2D closed polygonal curve geometry, 1-dimensional Euclidean Hausdorff measure on segments, and sharp $\mathcal{O}(h^2)$ composite midpoint quadrature (Lemma 2 in 2D).
- [`Papers/arxiv_2410_10436/TriangleQuadrature.lean`](Papers/arxiv_2410_10436/TriangleQuadrature.lean): 3D triangulated surface geometry, 2-dimensional Euclidean Hausdorff measure on triangles via the area formula, barycentric cancellation, and sharp $\mathcal{O}(h^2)$ composite centroid quadrature (Lemma 2 in 3D).
- [`Papers/arxiv_2410_10436/ForceQuadrature.lean`](Papers/arxiv_2410_10436/ForceQuadrature.lean): General order-$r$ quadrature predicate `IsForceQuadratureOrder` (Section 3), uniform bounds on continuous-linear-map contractions against $Q(\mathbf{y})\mathbf{n}(\mathbf{y})$, and $r = 2$ instances for 2D polygonal midpoint and 3D triangulated centroid rules.
- [`Papers/arxiv_2410_10436/PotentialConvergence.lean`](Papers/arxiv_2410_10436/PotentialConvergence.lean): Off-interface uniform $C^1$ convergence of $\mathbf{u}_h^* - \mathbf{u}^*$ on compact sets disjoint from $\Gamma$, **Proposition 1** (Section 3: pointwise and $L^2(\Omega_\delta)$ convergence of $\mathbf{u}_h^* - \mathbf{u}^*$), and **Proposition 2** (Section 3: $L^2(\partial\Omega)$ boundary trace convergence and $L^2(S)$ curve/surface convergence).
- [`Papers/arxiv_2410_10436/WeakElasticity.lean`](Papers/arxiv_2410_10436/WeakElasticity.lean): Auxiliary weak variational problem `(WF_{v_p})`, bilinear symmetry and Korn coercivity, uniqueness, smooth compactly supported cutoff lifting of boundary data, and **Lemma 1** (Section 3 / Appendix: existence, uniqueness, and continuous dependence of $\mathbf{v}_p \in H^1(\Omega; \mathbb{R}^d)$ on bounded Lipschitz domains).
- [`Papers/arxiv_2410_10436/MainConvergence.lean`](Papers/arxiv_2410_10436/MainConvergence.lean): **Theorem 1** (Section 3: $H^1(\Omega)$ and $L^2(\Omega_\delta)$ convergence $\|\mathbf{v} - \mathbf{v}_h\| \le K h^r$), **Theorem 2** (Section 3: total singularity-removal convergence $\|\mathbf{u}_h - \mathbf{u}\|_{L^2(\Omega_\delta)} \le C_0 h^r$), and second-order $\mathcal{O}(h^2)$ corollaries for 2D polygonal midpoint and 3D triangulated centroid quadrature on bounded Lipschitz domains.
- [`Papers/arxiv_2410_10436/ErrataAndWitnesses.lean`](Papers/arxiv_2410_10436/ErrataAndWitnesses.lean): Formal counterexamples on canonical domain objects for the two source-text discrepancies in `## Formalization Notes`, plus a joint non-vacuity witness on the disk $B(0, 2) \subset \mathbb{R}^2$ with a 4-segment square interface and Table 1 parameters.
