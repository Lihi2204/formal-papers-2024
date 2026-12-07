# Notes on Three Formulas of Abel (`arXiv:2410.03745v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **David A. Cox**, *Notes on Three Formulas of Abel* (`arXiv:2410.03745v1`).

## Formalization Notes

- **Author**: David A. Cox
- **Source**: `arXiv:2410.03745v1` (https://arxiv.org/abs/2410.03745)

None.

## Source & Attribution

- **Title**: *Notes on Three Formulas of Abel*
- **Author(s)**: David A. Cox
- **Copyright**: Copyright © 2024 David A. Cox (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03745 (`arXiv:2410.03745v1`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions,
theorems, corollaries, figure transformations, and worked examples of `arXiv:2410.03745v1` across
Sections 3, 4, 5, 6.2, and Appendix A inside `namespace Papers.arxiv_2410_03745`,
verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Abel's differential formula for $dv$ (Section 3, Section 6.2, and Appendix A)**: rational
  residues on `RatFunc K`, the polynomial-part operator $\varPi$, global residue theorems on
  $\mathbb{P}^1$, Boole's operator $\Theta$, elimination resultant $r(x, \underline{a}) =
  \mathrm{Res}_Y(\chi, \theta) = F_0(x) F(x)$ (Equation (3.5)), unique $y_i$-recovery
  (Proposition 3.3), cofactor identity and reduced polynomial numerator $R_D(x)$ (Lemma 3.7),
  modern residue formula for $dv$ (Theorem 3.9), independent/dependent parameter specialization
  (Section 6.2), Abel's partial-fraction proof and original formula (Theorem A.7 and the
  intermediate identities `abel_eq_n86`–`abel_eq_n88a`), Sylow's polynomial $\theta_1$ and
  Remark A.11 counterexample, Figure A.2 transformation, Rowe's $\Theta$ form (Appendix A.4), and
  Rowe's and Cox's worked quartic and elliptic examples (Examples 3.1, 3.2, 3.10, and 3.11).
- **Abel's integral formula for $v$ (Section 4 and Appendix A.1)**: commuting logarithmic
  differential field extensions `logExtField`, Puiseux formal logarithms $\log_\beta$ and
  $\log_\infty$ (Definition 4.1 and Lemma 4.2), rational integral formula (Theorem A.4), Puiseux
  branch sums $\widehat{S}_\beta$ and $\widehat{S}_\infty$, Abel's algebraic antiderivative formula
  for $v$ (Theorem 4.3), affine-linear parameter dependence of logarithmic arguments (Remark 4.4),
  constancy of $v$ on $\Omega$, and worked elliptic integral examples (Examples 4.5 and 4.6).
- **Abel's formula for $\gamma$, Newton polygons, generic toric genus, and function-field
  differentials (Section 5 and Section 6.2)**: Puiseux highest-exponent valuation $h(R)$, Abel's
  Puiseux-exponent inequalities (Section 5.1), planar Newton polygon $P(\chi)$ and interior
  monomial criterion (Lemma 5.2), Abel's differential space $\Omega$, ceiling formula for
  $\tau_m$, interior lattice-point dimension $\gamma$ (Proposition 5.3), first-quadrant edge
  invariants $(n_i, m_i, \mu_i)$, slice area formula (Lemma 5.5), boundary lattice-point count
  (Section 5.3), Pick-based proof of Abel's formula for $\gamma$ (Theorem 5.6), the degree-13
  Abel–Baker example with $\gamma = 38$ (Example 5.1), the generic toric genus and
  holomorphic-differential theorems `abel_gamma_eq_genus_generic` (Theorem 5.8) and
  `abel_holomorphic_differentials_generic` (Section 5.4), the high-degree Riemann–Roch relation
  $\mu - \alpha = g$ (Section 6.2), and the inclusion and $g = \gamma$ equality of Abel's
  differentials with holomorphic Weil differentials $\Omega_F(0)$
  (`abelWeilDifferentialSpace_le_holomorphic`, `abelWeilDifferentialSpace_eq_holomorphic`,
  `hasDistinctHighestTerms_of_toricInitialForm`).
- **Expository context**: Sections 1, 2, and 6.1 are historical and expository discussions of
  Abel's 1826 Paris memoir, Rowe (1881), Baker (1897), and Brill–Noether (1894) containing no
  standalone mathematical theorems; Section 4.5 provides qualitative commentary comparing indefinite
  differential-field antiderivatives with definite path integrals over $\mathbb{C}$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_03745/Residues.lean` | Residues on `RatFunc K`, operator $\varPi$, global residue theorems on $\mathbb{P}^1$, Boole's $\Theta$, Corollary 3.4, and Appendix A.1/A.2 rational partial-fraction lemmas (Theorem A.1, Proposition A.2, Lemma A.9, Lemma A.10). |
| `Papers/arxiv_2410_03745/ResultantCurve.lean` | Bivariate resultant $r = \mathrm{Res}_Y(\chi, \theta)$, factorization $r = F_0 F$ (Equation (3.5)), transcendental derivations, and unique $y_i$-coordinate recovery (Proposition 3.3). |
| `Papers/arxiv_2410_03745/DifferentialFormula.lean` | Parameter differential $\delta_D \theta$, cofactor polynomial $\Psi_{\chi,\theta}$, reduced numerator $R_D$ (Lemma 3.7), residue identity (Lemma 3.5), modern formula for $dv$ (Theorem 3.9), and Section 6.2 specialization. |
| `Papers/arxiv_2410_03745/AppendixDifferential.lean` | Abel's original partial-fraction proof of $dv$ (Theorem A.7 and `abel_eq_n86`–`abel_eq_n88a`), Sylow's $\theta_1$ and Remark A.11 counterexample, Figure A.2 transformation, and Rowe's $\Theta$-formula (Appendix A.4). |
| `Papers/arxiv_2410_03745/DifferentialExamples.lean` | Iterated-derivative residue formula at higher-multiplicity roots, Rowe's quartic examples (Examples 3.1 and 3.2), and elliptic differential examples (Examples 3.10 and 3.11). |
| `Papers/arxiv_2410_03745/PuiseuxSlopes.lean` | Puiseux series in $x^{-1}$, highest-exponent map $h(R)$, operator $\varPi$, `HasDistinctHighestTerms`, Abel's Puiseux-exponent inequalities (Section 5.1), and ordered curve slopes. |
| `Papers/arxiv_2410_03745/NewtonPolygon.lean` | Curve Newton polygon $P(\chi)$, interior lattice-point lemma (Lemma 5.2), space $\Omega$, ceiling formula for $\tau_m$, and dimension count $\gamma$ (Proposition 5.3). |
| `Papers/arxiv_2410_03745/PolygonArea.lean` | First-quadrant edge invariants $(n_i, m_i, \mu_i)$, horizontal-slice area formula (Lemma 5.5), and boundary lattice-point count (Section 5.3). |
| `Papers/arxiv_2410_03745/AbelGamma.lean` | Abel's closed formula for $\gamma$ (Theorem 5.6), degree-13 Abel–Baker curve with $\gamma = 38$ (Example 5.1), and Riemann–Roch identity $\mu - \alpha = g$ (Section 6.2). |
| `Papers/arxiv_2410_03745/Genus.lean` | Generic equality $g = \gamma$ (Theorem 5.8) and identification of Abel's differentials with holomorphic Weil differentials $\Omega_F(0)$ (Section 5.4). |
| `Papers/arxiv_2410_03745/LogarithmicPuiseux.lean` | Commuting logarithmic differential field extensions `logExtField` and Puiseux formal logarithms $\log_\beta$ and $\log_\infty$ (Definition 4.1 and Lemma 4.2). |
| `Papers/arxiv_2410_03745/RationalIntegral.lean` | Puiseux embeddings of `RatFunc` at finite points and $\infty$, and Abel's rational integral formula (Theorem A.4). |
| `Papers/arxiv_2410_03745/IntegralFormula.lean` | Puiseux branch sums $\widehat{S}_\beta$ and $\widehat{S}_\infty$, Abel's integral formula for $v$ (Theorem 4.3), affine-linear logarithmic arguments (Remark 4.4), constancy on $\Omega$, and elliptic integral examples (Examples 4.5 and 4.6). |

### Shared Library Addition

- `PaperLib/AlgebraicGeometry/Toric/PolygonCurveBertini.lean`: Zariski-generic smoothness,
  toric-initial-form nondegeneracy, and interior-lattice-point genus interface for Laurent
  polynomials with a two-dimensional lattice Newton polygon on a projective toric surface, together
  with the monic fixed-top-vertex slice corollary (`khovanskii_toricPolygonCurve_bertini_monicSlice`)
  and standard-Lean-axiom base-case and sharpness theorems.
