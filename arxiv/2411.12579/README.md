# Ryll-Wojtaszczyk Formulas for Bihomogeneous Polynomials on the Sphere

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2411.12579v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor typographical and normalization discrepancies were noted while formalizing
`JFA_revised__1_.tex` (`arXiv:2411.12579v2`). Each item below
records the compiled source location, the mathematical explanation, a compiling Lean witness on the
paper's canonical carriers satisfying all standing assumptions, and the corresponding repaired
statement proved in `namespace Papers.arxiv_2411_12579` (or `PaperLib`).

### 1. Quantifier Domain in Definition 3.6 (Section 3.2, lines 854–860)

- **Source location**: Section 3.2, Definition 3.6 (`JFA_revised__1_.tex` lines 854–860,
  `arXiv:2411.12579v2`).
- **Note**: The prose immediately preceding Definition 3.6 (lines 850–851) states that
  $\pi_S|_{C(K)}$ is the unique $G$-equivariant projection from $C(K)$ onto $S$, whereas the
  displayed condition inside Definition 3.6 writes
  $\mathbf{Q}(f \circ \varphi_g) = \mathbf{Q}(f) \circ \varphi_g$ "for all $f \in S, g \in G$".
  Since any projection $\mathbf{Q}$ onto $S$ restricts to the identity on $S$ and $S$ is
  $G$-invariant, restricting $f$ to $S$ reduces the condition to $f \circ \varphi_g = f \circ \varphi_g$,
  which holds automatically for every projection onto $S$ and does not force $\mathbf{Q} = \pi_S|_{C(K)}$
  (nor is it sufficient for the averaging argument in Theorem 3.7).
- **Compiling witness**: `Papers.arxiv_2411_12579.exists_retraction_biharmonicZero_ne_orthoProj`
  (`Papers/arxiv_2411_12579/SphereRudinTriple.lean`), constructing on the complex sphere Rudin
  triple $K = \mathbb{S}^1 \subset \mathbb{C}^2$ ($n = 2$) and the invariant subspace
  $S = \mathcal{H}_{0,0}(\mathbb{S}^1)$ of constant functions the point-evaluation projection
  $\mathbf{Q}(f) = f(e_1)\mathbf{1}$, which satisfies $\mathbf{Q}|_S = \mathrm{id}_S$ and
  $\mathbf{Q}(f \circ U) = \mathbf{Q}(f) \circ U$ for all $f \in S$ and $U \in \mathcal{U}_2$, yet
  $\mathbf{Q}(z_1) = \mathbf{1} \neq 0 = \pi_S(z_1)$.
- **Amended definition**: `MeasureTheory.IsRudinTriple.IsAccessible`
  (`PaperLib/Analysis/BanachLocalTheory/RudinAccessibility.lean`) quantifies equivariance over
  all $f \in C(K, \mathbb{C})$ and $g \in G$, matching the prose on lines 850–851 and the proof of
  Theorem 3.7.

### 2. Codomain of the Disk Profile $L_{n,p,q}^{\diamond}$ (Section 4, Equation (10), lines 1278–1283)

- **Source location**: Section 4, Equation (10) (`JFA_revised__1_.tex` lines 1278–1283,
  `arXiv:2411.12579v2`).
- **Note**: Line 1278 writes $L_{n,p,q}^{\diamond} \colon \mathbb{D} \to \mathbb{R}$ for
  $L_{n,p,q}^{\diamond}(w) := \sum_{j=0}^{p \wedge q} c_j(n,p,q)\, w^{p-j}\overline{w}^{q-j}(1 - |w|^2)^j$.
  When $p \neq q$, the factor $w^{p-j}\overline{w}^{q-j} = |w|^{|p-q|} e^{i(p-q)\theta}$ (also
  appearing in Theorem 4.6, line 1434) takes non-real complex values on the open
  unit disk $\mathbb{D}$.
- **Compiling witness**: `Papers.arxiv_2411_12579.legendreDiamond_im_ne_zero`
  (`Papers/arxiv_2411_12579/LegendreKoornwinder.lean`), verifying at $n = 2, p = 1, q = 0$ and
  $w = i/2 \in \mathbb{D}$ ($|w| = 1/2 < 1$) that $L_{2,1,0}^{\diamond}(i/2) = i/2$, whose imaginary
  part is $1/2 \neq 0$.
- **Amended definition**: `Papers.arxiv_2411_12579.legendreDiamond` has codomain $\mathbb{C}$.

### 3. Power-of-$2$ Normalization in $[-1, 1]$ Jacobi Integral Formulas and Equidistant Asymptotics (Theorems 5.2 and 5.3; Propositions 6.1 and 6.3)

- **Source locations**:
  - Theorem 5.2, second display (`JFA_revised__1_.tex` line 1582, `arXiv:2411.12579v2`);
  - Theorem 5.3, second display (`JFA_revised__1_.tex` line 1634, `arXiv:2411.12579v2`);
  - Proposition 6.1 (`JFA_revised__1_.tex` lines 1766 and 1832, `arXiv:2411.12579v2`);
  - Proposition 6.3 (`JFA_revised__1_.tex` lines 1945 and 1980, `arXiv:2411.12579v2`).
- **Note**: Under the affine change of variables $s = 2t - 1$ ($t = (1+s)/2$, $dt = ds/2$)
  from $[0, 1]$ to $[-1, 1]$, one has
  $$(1 - t)^{n-2}\, t^{|p-q|/2}\, dt = \frac{1}{2^{(n-2) + |p-q|/2 + 1}} (1 - s)^{n-2} (1 + s)^{|p-q|/2}\, ds = \frac{1}{2^{n - 1 + |p-q|/2}} (1 - s)^{n-2} (1 + s)^{|p-q|/2}\, ds.$$
  The second displays of Theorem 5.2 (line 1582) and Theorem 5.3 (line 1634) write
  $2^{n + |p-q|/2}$ in the denominator instead of $2^{n - 1 + |p-q|/2}$ (an extra factor
  of $1/2$; note that the $[0, 1]$ displays in lines 1569 and 1629 are unaffected, as are Sections
  6.2 and 6.3, which use the $[0, 1]$ integral or substitute $t = (1+s)/2$ back consistently).
  Because the proofs of Propositions 6.1 and 6.3 start from those $[-1, 1]$ displays (lines 1832
  and 1980) while applying Szegő's $[-1, 1]$ asymptotic correctly, both equidistant asymptotic
  constants in Section 6.1 inherit the missing factor of $2$: the limit in Proposition 6.1 has
  numerator $4$ rather than $2$, and the limit in Proposition 6.3 has numerator $2$ rather than $1$.
- **Compiling witnesses**:
  - `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_neg_one_one_erratum` and
    `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_neg_one_one_erratum`
    (`Papers/arxiv_2411_12579/IntegralFormulas.lean`): at $n = 2, p = 0, q = 0$, the printed
    $[-1, 1]$ expressions evaluate to $1/2$, whereas
    $\boldsymbol{\lambda}(\mathcal{H}_{0,0}(\mathbb{S}^1)) = \boldsymbol{\lambda}(\mathfrak{P}_{0,0}(\mathbb{S}^1)) = 1$.
  - `Papers.arxiv_2411_12579.not_tendsto_projectionConstant_biharmonicSphere_equidistant_paper`
    and `Papers.arxiv_2411_12579.not_tendsto_projectionConstant_bihomogeneousSphere_equidistant_paper`
    (`Papers/arxiv_2411_12579/EquidistantAsymptotics.lean`): for every $n \ge 2$ and $d \in \mathbb{Z}$,
    the normalized equidistant projection constants do not converge to the factor-of-$2$ smaller
    constants printed in lines 1766 and 1945.
- **Amended statements**:
  - `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_eq_integral_neg_one_one` and
    `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one`
    (with denominator $2^{n - 1 + |p-q|/2}$);
  - `Papers.arxiv_2411_12579.tendsto_projectionConstant_biharmonicSphere_equidistant` (limit
    $4\,\Gamma((2n-1)/4)\Gamma(3/4) / (\pi^{3/2}\Gamma(n-1)\Gamma((n+1)/2))$) and
    `Papers.arxiv_2411_12579.tendsto_projectionConstant_bihomogeneousSphere_equidistant` (limit
    $2\,\Gamma((2n-3)/4)\Gamma(3/4) / (\pi^{3/2}\Gamma(n-1)\Gamma(n/2))$).

### 4. Index Notation in Intermediate Bihomogeneous Kernel Equation (14) (Section 5, lines 1652–1657)

- **Source location**: Proof of Theorem 5.3, Equation (14) (`JFA_revised__1_.tex` lines 1652–1657,
  `arXiv:2411.12579v2`).
- **Note**: Equation (14) writes
  $\frac{\Gamma(p \wedge q + n)}{\Gamma(n)\Gamma(1 + p \wedge q)} P_{p \wedge q}^{n-1, q-p}(2r^2 - 1)$
  for general $p, q \ge 0$, which matches the unified formula only when $p \le q$ (so that
  $p \vee q$ was not yet substituted for $q$ and $|p - q|$ for $q - p$, whereas Theorem 5.3
  itself on line 1629 states the symmetric form with $p \vee q$ and $|p - q|$).
- **Compiling witness**: `Papers.arxiv_2411_12579.reproducingKernel_bihomogeneousSphere_start_erratum`
  (`Papers/arxiv_2411_12579/IntegralFormulas.lean`), showing at $n = 2, p = 0, q = 2, \eta = e_1$
  ($r = 1, \theta = 0$) that the expression with $p \wedge q$ in the Gamma ratio evaluates to $1$,
  whereas $\mathbf{k}_{\mathfrak{P}_{0,2}(\mathbb{S}^1)}(e_1, e_1) = \dim \mathfrak{P}_{0,2}(\mathbb{S}^1) = 3$.
- **Formalized statement**: `Papers.arxiv_2411_12579.reproducingKernel_bihomogeneousSphere_e1_eq_jacobiPoly`
  proves the unified identity for all $p, q \ge 0$ with $\max(p, q)$ in the Gamma ratio and
  $|p - q|$ as the second Jacobi parameter.

## Source & Attribution

- **Title**: *Ryll-Wojtaszczyk Formulas for bihomogeneous polynomials on the sphere*
- **Author(s)**: Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro
- **Copyright**: Copyright © 2026 Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12579 (`arXiv:2411.12579v2` / `arXiv:2411.12579v2`); DOI: https://doi.org/10.1016/j.jfa.2026.111360; *Journal of Functional Analysis*, Volume 290, Issue 9, 1 May 2026, 111360
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, intermediate lemmas, propositions, theorems, and corollaries in Sections 1–7 of
`arXiv:2411.12579v2` (`JFA_revised__1_.tex`) are formalized in
`namespace Papers.arxiv_2411_12579` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems or conditional hypotheses.

### Notation & Canonical Carriers

In `arXiv:2411.12579v2` (Section 1), $\mathbb{S}^{n-1}$ denotes the complex Euclidean unit sphere
$\{z \in \mathbb{C}^n : \|z\|_2 = 1\}$ (topologically the real $(2n - 1)$-sphere $S^{2n-1}$; in
particular, $\mathbb{S}^1$ for $n = 2$ is the unit sphere in $\mathbb{C}^2$). The formalization
states all results directly on canonical shared carriers:

- **Complex unit sphere & surface measure**: `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` and
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))`, acted upon by the compact
  unitary group `Matrix.unitaryGroup (Fin n) ℂ` with Haar probability measure `TauCeti.haarProb`.
- **Bihomogeneous & biharmonic spherical spaces**: `MvPolynomial.bihomogeneousSphereSubmodule n p q`
  ($\mathfrak{P}_{p,q}(\mathbb{S}^{n-1})$) and `MvPolynomial.biharmonicSphereSubmodule n p q`
  ($\mathcal{H}_{p,q}(\mathbb{S}^{n-1})$) as subspaces of `C(sphere 0 1, ℂ)` equipped with the
  supremum norm (`PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.UnitaryInvariance`).
- **Projection constants & Rudin triples**: `NormedSpace.projectionConstant` and
  `Submodule.relativeProjectionConstant` (`PaperLib.Analysis.BanachLocalTheory.ProjectionConstant`),
  together with `MeasureTheory.IsRudinTriple`, `IsAccessible`, and `IsStronglyAccessible`
  (`PaperLib.Analysis.BanachLocalTheory.RudinTriple` and
  `PaperLib.Analysis.BanachLocalTheory.RudinAccessibility`).
- **Jacobi polynomials & compact operators**: `Polynomial.jacobiPoly` and Szegő's weighted $L^1$
  Jacobi asymptotic (`PaperLib.Analysis.OrthogonalPolynomials.Jacobi` and
  `PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics`), `ProbabilityTheory.beta`, and
  `IsCompactOperator`.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sections 2, 3.2–3.3, Remark 5.4 (Eq. (5), Lemmas 2.1–2.2, Theorems 2.3–2.4, Definition 3.6, Theorem 3.12) | `Papers/arxiv_2411_12579/SphereRudinTriple.lean` | Unitary-sphere Rudin triple (`isRudinTriple_complexSphere`), dimension formula (`finrank_biharmonicSphere_eq_factorial_div`), unitary invariance, harmonic $L^2$-orthogonality and decomposition $\mathfrak{P}_{p,q} = \bigoplus_{j=0}^{\min(p,q)} \mathcal{H}_{p-j,q-j}$, density in $C(\mathbb{S}^{n-1})$, degree-swap linear isometries (`biharmonicSphereSwapEquiv`, `bihomogeneousSphereSwapEquiv`), and accessibility domain witness |
| Sections 3.1–3.2 (Definition 3.1, Lemmas 3.2, 3.4, 3.5, 3.10, Definitions 3.6, 3.8, Theorems 3.7, 3.9, Proposition 3.11) | `PaperLib/Analysis/BanachLocalTheory/{RudinTriple,RudinAccessibility}.lean` | Abstract Rudin triples, Rudin's averaging retraction, reproducing-kernel existence/uniqueness/norm identities, accessibility, strong accessibility, and finite orthogonal sums of accessible subspaces |
| Section 4 (Eqs. (8), (10), Proposition 4.1, Corollary 4.2, Theorem 4.6) | `Papers/arxiv_2411_12579/LegendreKoornwinder.lean` | $(p,q)$-Legendre polynomial $L_{n,p,q}$, disk profile $L_{n,p,q}^\diamond$, uniqueness under $\mathcal{U}_n(e_1)$-invariance, zonal characterization on $\mathcal{H}_{p,q}$, and Koornwinder's Jacobi identity (`legendreDiamond_eq_jacobiPoly`) |
| Sections 4–5 (Lemmas 4.3–4.4, Theorem 4.5, Remark 5.1, Theorems 5.2–5.3, Eq. (14)) | `Papers/arxiv_2411_12579/IntegralFormulas.lean` | Strong accessibility of $\mathcal{H}_{p,q}$ and accessibility of $\mathfrak{P}_{p,q}$, spherical reproducing-kernel formulas, Ryll–Wojtaszczyk holomorphic specialization ($q = 0$), and weighted Jacobi $L^1$ integral formulas on $[0, 1]$ and $[-1, 1]$ |
| Section 6 preliminaries (Eqs. (16)–(18), Remark 6.2, dimensions) | `Papers/arxiv_2411_12579/AsymptoticPrelims.lean` | Gamma ratio asymptotics, trigonometric Beta identity for $\boldsymbol{C}(u,v)$, shifted Jacobi $(t - 1)/2$ Gamma expansion, real Beta integral identities/bounds, and dimension formulas & asymptotics |
| Section 6.1 (Propositions 6.1 and 6.3) | `Papers/arxiv_2411_12579/EquidistantAsymptotics.lean` | Equidistant ($q = p + d$, $p \to \infty$) asymptotic limits for $\boldsymbol{\lambda}(\mathcal{H}_{p,p+d}(\mathbb{S}^{n-1})) / p^{n - 3/2}$ and $\boldsymbol{\lambda}(\mathfrak{P}_{p,p+d}(\mathbb{S}^{n-1})) / p^{n - 3/2}$, plus Kadets–Snobar optimality vs. sub-optimality limits |
| Section 6.2 (Propositions 6.4 and 6.5; Eqs. (19)–(24)) | `Papers/arxiv_2411_12579/UpperBounds.lean` | Finite-sum integral and Gamma upper bounds (Eqs. (19), (22)), fixed-$q$ $\limsup_{p \to \infty}$ bounds (Eqs. (20)–(21), (23)–(24)), uniform-in-$p$ projection-constant bounds, and $2^{n-1}$ bound for $q = 0$ |
| Section 6.3 (Propositions 6.6–6.8; Eqs. (25)–(26)) | `Papers/arxiv_2411_12579/SpecialCases.lean` | Two-sided $\liminf$/$\limsup$ bounds for $q = 1$, exact closed forms and $p \to \infty$ limits ($8/\sqrt{e} - 2$ and $8/e$) for $(p, 1)$ when $n = 2$, and exact $(1, 1)$ formulas for all $n \ge 2$ |
| Section 7 (Eqs. (27)–(28), Theorem 7.1, Corollaries 7.2–7.3) | `Papers/arxiv_2411_12579/NonCompactInclusions.lean` | Rutovitz's formula for $\ell_2^n(\mathbb{C})$, Ryll–Wojtaszczyk $L^2$ lower bound on Rudin triples, abstract $L^1(\mu)$ non-compactness for infinite orthogonal families, and non-compactness of $X \hookrightarrow L^1(\mathbb{S}^{n-1}, \sigma_n)$ when $\mathcal{H}_{J,q} \subseteq X$ or $\mathcal{H}_{p,J} \subseteq X$ ($J \subseteq \mathbb{N}$ infinite) |

See `## Formalization Notes` for minor typographical and normalization notes on
`arXiv:2411.12579v2`, together with their compiling Lean witnesses and amended statements.
