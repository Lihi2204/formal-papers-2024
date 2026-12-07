# Characterization and Dynamics of Certain Classes of Polynomial Vector Fields on the Torus (`arXiv:2401.07843`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characterization and dynamics of certain classes of polynomial vector fields on the torus*
- **Author(s)**: Supriyo Jana
- **Copyright**: Copyright © 2025 Supriyo Jana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07843 (`arXiv:2401.07843v3`); DOI: https://doi.org/10.1016/j.jmaa.2024.128875; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `manuscript_rev2.tex` (`arXiv:2401.07843v3`, 760 lines through `\end{document}`), including the inline TikZ phase portrait in Figure 1.
- **Carriers**: Multivariate real polynomials `MvPolynomial (Fin 3) ℝ` and Euclidean spaces `EuclideanSpace ℝ (Fin 3)` / `EuclideanSpace ℝ (Fin 2)`, connected via `PaperLib.Dynamics.DarbouxIntegrability.{Algebraic,FirstIntegrals,CompactFlows}`.
- **Notes**: One statement transposition in Theorem 5.8 (L675 vs. L681) is disproved on genuine carriers and proved in its corrected form `(f y, -f x, 0)`; see [Formalization Notes](#formalization-notes).

## Module Map

### Supporting `PaperLib` Foundations

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib/Dynamics/DarbouxIntegrability/Algebraic.lean` | Polynomial derivations, vector-field degrees, Lie brackets, Kolmogorov fields, cofactors, invariant algebraic hypersurfaces, Christopher–Llibre–Pereira extactic matrices/polynomials and divisibility theorem, binary coprime and ternary Koszul syzygies |
| `PaperLib/Dynamics/DarbouxIntegrability/FirstIntegrals.lean` | Real evaluation `evalEuclidean`, real polynomial vector fields `realPolyVecField`, analytic first integrals, complete integrability, Lie-bracket persistence via Schwarz commutators, rational first integrals from dependent cofactors |
| `PaperLib/Dynamics/DarbouxIntegrability/CompactFlows.lean` | Global flows on compact cofactor-invariant zero loci, periodic orbits, limit cycles, orbital (asymptotic) stability and instability, periodic-orbit immersion criterion, planar Jacobian equilibrium classification |

### Paper Modules (`Papers/arxiv_2401_07843/`)

| Module | Source Sections & Main Results |
| :--- | :--- |
| `Papers/arxiv_2401_07843.lean` | Root module re-exporting all 11 paper submodules |
| `Papers/arxiv_2401_07843/Defs.lean` | Torus polynomial `(x² + y² - a²)² + z² - 1` and compact surface `torusSet a`, general cofactor degree bound `K.totalDegree ≤ n - 1`, pseudo-type-$n$ predicate, cubic/Kolmogorov/quadratic/two-parallel normal forms |
| `Papers/arxiv_2401_07843/InvariantCurves.lean` | Meridian planes, ray meridians and `2π`-periodic trigonometric immersions, meridian extactic polynomial `ℰ_{⟨x, y⟩}(χ)` and factor multiplicity, subspace extactic divisibility, analytic first integrals and syzygies |
| `Papers/arxiv_2401_07843/TorusCharts.lean` | Parallel planes and parallel circles on `torusSet a`, open upper/lower half-torus diffeomorphisms onto the planar annulus `M`, pushforwards `p₁(χ)`/`p₂(χ)`, and isolated singular points |
| `Papers/arxiv_2401_07843/Classification.lean` | Theorems 2.1 & 2.2, Corollaries 4.1–4.3, Propositions 4.4 & 4.6, Remarks 4.5 & 4.7, Example 4.9 (cubic/Kolmogorov/quadratic/degree-1 classification, rational first integrals, quadratic Lie-bracket integrability, cubic counterexample) |
| `Papers/arxiv_2401_07843/PseudoType.lean` | Proposition 1.1, Theorem 2.3, Corollary 4.8, Proposition 5.2, Remark 5.3, Proposition 5.7 (homogeneous radial vanishing, pseudo-type-$n$ classification and complete integrability, extactic finiteness and bounds) |
| `Papers/arxiv_2401_07843/Meridians.lean` | Section 5 L506 remark, Theorem 5.1 + sharpness, Theorem 5.4 (`2(n - 1)` meridian bound and four-meridian cubic normal form) |
| `Papers/arxiv_2401_07843/MeridianPolarFlow.lean` | Periodic-orbit criterion, limit-cycle isolation, and signed polar-sector orbital stability/instability criteria |
| `Papers/arxiv_2401_07843/MeridianStability.lean` | Theorem 2.4: alternating orbital asymptotic stability and instability of four meridian limit cycles around `torusSet a` |
| `Papers/arxiv_2401_07843/ExampleFourMeridian.lean` | Example 5.5 and Figure 1: degree, tangency, four invariant meridians, polar speed `-(r²/2) sin(2θ)`, and alternating limit-cycle portrait |
| `Papers/arxiv_2401_07843/Parallels.lean` | Theorem 2.5, Remark 5.6, cubic bound `≤ 2`, pseudo-type parallels, Theorem 2.6 (`z = ±1` normal form & periodic-orbit criteria + witness), Theorem 5.8 (disproof of transposed statement and verified repair) |
| `Papers/arxiv_2401_07843/Singularities.lean` | Theorem 2.7 (non-existence of quadratic singularities), Proposition 2.8, Remark 6.1, half-torus chart diffeomorphisms and tangent pushforwards, Definition 6.2, and Proposition 6.3 (classification of singular points) with semicircle IVT refinement and witnesses |

## Formalization Notes

Target source: Supriyo Jana, *"Characterization and dynamics of certain classes of polynomial vector fields on the torus"*, `arXiv:2401.07843v3` (`manuscript_rev2.tex`).

### 1. Theorem 5.8 (`manuscript_rev2.tex` L674–684): Transposed Coordinates in Infinitely Many Invariant Parallels

- **Compiled source claim (`manuscript_rev2.tex`, L675)**: Theorem 5.8 states that a cubic vector field $\chi = (P, Q, R)$ on $\mathbb{T}^2_a$ ($a > 1$) has infinitely many invariant parallels if and only if
  $$P = f x, \qquad Q = -f y, \qquad R = 0$$
  for some quadratic polynomial $f \in \mathbb{R}[x, y, z]$.
- **Proof discrepancy (`manuscript_rev2.tex`, L681)**: Immediately below the statement, the author's own proof sets $K = 0$ and $\beta = \gamma = 0$ in the cubic normal form Equation (2.1) (`P = (1/4) K x + f y + β z`, `Q = (1/4) K y - f x + γ z`), obtaining
  $$P = f y, \qquad Q = -f x, \qquad R = 0.$$
  Thus $x$ and $y$ are transposed in the displayed theorem statement at L675.
- **Disproof on genuine carriers (`Papers/arxiv_2401_07843/Parallels.lean`)**:
  - `Papers.arxiv_2401_07843.not_isVecFieldOnTorus_transposed_of_ne_zero`: for every $a > 1$ and every nonzero polynomial $f \in \mathbb{R}[x, y, z]$ of total degree at most $2$, the transposed vector field $(f x, -f y, 0)$ fails to be tangent to $\mathbb{T}^2_a$ (`¬ IsVecFieldOnTorus a ![f * X 0, -f * X 1, 0]`).
  - `Papers.arxiv_2401_07843.counterexample_infiniteParallels_transposed`: for every $a > 1$, the cubic vector field `exampleCubicFieldY` = $(y^3, -x y^2, 0)$ (from Section 4, `manuscript_rev2.tex` L496) has exact vector-field degree $3$, is tangent to $\mathbb{T}^2_a$, and admits infinitely many invariant parallels, yet cannot be written in the form $(f x, -f y, 0)$ for any $f \in \mathbb{R}[x, y, z]$.
- **Verified correction (`Papers/arxiv_2401_07843/Parallels.lean`)**:
  - `Papers.arxiv_2401_07843.infinite_invariantParallels_cubic_le_iff` (vector-field degree $\le 3$ and $\deg f \le 2$) and `Papers.arxiv_2401_07843.infinite_invariantParallels_cubic_eq_three_iff` (exact vector-field degree $3$ and $\deg f = 2$) establish the corrected equivalence `χ = ![f * X 1, -f * X 0, 0]`.
