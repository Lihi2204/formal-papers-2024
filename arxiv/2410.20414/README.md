# Formalization of `arXiv:2410.20414v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhen Xiong, *"Skew-Hom-Lie algebras in Semi-Euclidean spaces"* (`arXiv:2410.20414v1`), built over `Mathlib`, `TauCeti`, and `PaperLib` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record minor discrepancies and proof typos in Zhen Xiong, *"Skew-Hom-Lie algebras in
Semi-Euclidean spaces"* (`arXiv:2410.20414v1`, `main.tex`), together
with their formal resolutions and counterexamples in
`Papers/arxiv_2410_20414/ErrataCounterexamples.lean`.

1. **Section 2, Remark 2.6 (`main.tex`, lines 407–416) — Dimension dependence of $(\mathfrak{gl}(V), [\cdot, \cdot]_\alpha, \mathrm{Ad}_\alpha^2)$**
   - *Compiled source (`arXiv:2410.20414v1`, lines 407–416)*: Following Proposition 2.5 (which constructs the skew-Hom-Lie algebra $(\mathfrak{gl}(V), [\cdot, \cdot]_\alpha, \mathrm{Ad}_\alpha)$ for $\alpha \in \mathfrak{gl}(V)$ with $\alpha^2 = -\mathrm{id}$), Remark 2.6 states without a dimension hypothesis on $V$ that $(\mathfrak{gl}(V), [\cdot, \cdot]_\alpha, \mathrm{Ad}_\alpha^2)$ is not a Hom-Lie algebra because the cyclic Hom-Jacobi sum does not vanish.
   - *Resolution*: For $\dim_{\mathbb{R}} V \ge 4$ (for instance $V = \mathbb{R}^4$), the Hom-Jacobi sum indeed fails to vanish (`exists_gl4HomJacobi_ne_zero`). On $V = \mathbb{R}^2$ (the real vector space specialized in Section 4, lines 567–568), however, every $\alpha \in \mathfrak{gl}(\mathbb{R}^2)$ with $\alpha^2 = -\mathrm{id}$ has trace zero, and the cyclic Hom-Jacobi sum vanishes identically while $[\cdot, \cdot]_\alpha \neq 0$, making $(\mathfrak{gl}(\mathbb{R}^2), [\cdot, \cdot]_\alpha, \mathrm{Ad}_\alpha^2)$ a non-abelian multiplicative Hom-Lie algebra (`gl2HomLieAlgebraOfTwistSqEqNegOne` and `exists_gl2SkewBracket_ne_zero`).

2. **Section 3, Proof of Proposition 3.1 (`main.tex`, lines 517–519 and 543–545) — Index and map typos in the intermediate expansion**
   - *Compiled source (`arXiv:2410.20414v1`, lines 504–554)*: In the intermediate expansions of $d^s \circ d^s$, lines 517–519 write $\beta([x_i, x_j])$ in place of $\beta([x_m, x_n])$ (and similarly in lines 543–545), and line 545 writes $\beta^{k+2+s}\rho(x_i)\beta^{-k-3-s}$ in place of $\phi^{k+2+s}\rho(x_i)\phi^{-k-3-s}$.
   - *Resolution*: The statement $d^s \circ d^s = 0$ holds unconditionally as stated and is proved in `Papers/arxiv_2410_20414/Cohomology.lean` (`coboundary_coboundary`, `coboundary_comp_coboundary`) via the twisted Cartan decomposition.

3. **Section 4, Displayed Scalar Formula (`main.tex`, line 607) — Skew-symmetric $+2\theta(x_3 y_2 - x_2 y_3)$ term in $[x, y]_\theta$**
   - *Compiled source (`arXiv:2410.20414v1`, lines 593–607)*: Defines $[x, y]_\theta = P x \wedge r \wedge y - P y \wedge r \wedge x$ (line 593), expands $P x \wedge r \wedge y$ on lines 601–605 (including $+\theta(y_2 x_3 - x_2 y_3)$ in the first and fourth coordinates), and states on line 607 that $[x, y]_\theta = (a, 0, 0, a)^T$ with $a = -\sqrt{1+\theta^2}[(x_1-x_4)(y_2+y_3)-(x_2+x_3)(y_1-y_4)]$.
   - *Resolution*: Subtracting $P y \wedge r \wedge x$ from $P x \wedge r \wedge y$ doubles rather than cancels the skew-symmetric term $\theta(x_3 y_2 - x_2 y_3)$, giving $[x, y]_\theta = (a, 0, 0, a)^T$ with exact scalar
     $$a = -\sqrt{1+\theta^2}\bigl((x_1-x_4)(y_2+y_3)-(x_2+x_3)(y_1-y_4)\bigr) + 2\theta(x_3 y_2 - x_2 y_3).$$
     For $\theta \neq 0$ (e.g., $\theta = 1$, $x = e_3$, $y = e_2$), the $+2\theta(x_3 y_2 - x_2 y_3)$ contribution is nonzero (`bracketTheta_omitted_term_witness`). Defining `bracketTheta` directly from $P x \wedge r \wedge y - P y \wedge r \wedge x$ yields `bracketTheta_apply` with the exact scalar $a$; since $[x, y]_\theta$ still has the form $(a, 0, 0, a)^T$, both Proposition 4.1 (`r42SkewHomLieAlgebra`) and Theorem 4.2 (`bracketTheta_mem_vStar`, `r42_vStar_invariance`) hold verbatim as stated.

## Source & Attribution

- **Title**: *Skew-Hom-Lie algebras in Semi-Euclidean spaces*
- **Author(s)**: Zhen Xiong
- **Copyright**: Copyright © 2024 Zhen Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20414 (`arXiv:2410.20414v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version**: `arXiv:2410.20414v1` (submitted 2024-10-27; latest version on arXiv).
- **Coverage**: All compiled definitions, remarks, examples, propositions, and theorems in Sections 2–4 of `main.tex`, together with explicit counterexamples and boundary refinements in `## Formalization Notes` and `Papers/arxiv_2410_20414/ErrataCounterexamples.lean`.

## Module Map

### Shared Library Prerequisites (`PaperLib`)
- `PaperLib/Geometry/PseudoRiemannian/MovingFrame.lean` and `PaperLib/Geometry/PseudoRiemannian/CurveBitension.lean`:
  - `PseudoEuclidean.IsCausalSignVec`, `PseudoEuclidean.signedBilinForm`, `PseudoEuclidean.nondegenerate_signedBilinForm`, `PseudoEuclidean.signedInner` (used in Section 4 for the semi-Euclidean space `ℝ⁴₂`).

### Paper Formalization (`namespace Papers.arxiv_2410_20414`)
- `Papers/arxiv_2410_20414/Basic.lean`:
  - `HomModule`, `HomModuleHom`, `HomLieAlgebra`, `HomLieAlgebra.IsRegular`, `HomLieAlgebra.map_twistPow_bracket`, `HomLieSubalgebra`, `HomLieAlgebraHom` (Section 2, Definition 2.1(1)–(3)).
  - `SkewHomLieAlgebra`, `SkewHomLieAlgebra.IsRegular`, `SkewHomLieSubalgebra`, `SkewHomLieAlgebraHom` (Section 2, Definition 2.2(1)–(3)).
  - `homLie_jacobi_of_twist_eq_id`, `exists_lieAlgebra_of_homLie_twist_eq_id`, `SkewHomLieAlgebra.two_nsmul_bracket_eq_zero_of_twist_eq_id`, `SkewHomLieAlgebra.twist_ne_id_of_bracket_ne_zero`, `not_exists_skewHomLieAlgebra_twist_eq_id_of_lie_ne_zero`, `exists_skewHomLieAlgebra_twist_eq_id` (Section 2, Remark 2.3(1)).
  - `SkewHomLieAlgebra.ofHomLieNegTwist`, `SkewHomLieAlgebra.toHomLieNegTwist` (Section 2, Remark 2.3(2)).
  - `SkewHomLieAlgebra.map_twistPow_even_bracket`, `SkewHomLieAlgebra.map_twistPow_odd_bracket`, `SkewHomLieAlgebra.map_twistPow_two_mul_sub_one_bracket` (Section 2, Remark 2.3(3)).
  - `dotProduct_crossProduct_eq_det`, `dotProduct_mulVec_crossProduct`, `mulVec_crossProduct_of_mul_transpose_eq_one`, `dotProduct_crossProduct_mulVec_of_mul_transpose_eq_one`, `cross3HomLieOfDetOne`, `cross3SkewHomLieOfDetNegOne`, `exists_cross3SkewHomLie_bracket_ne_zero` (Section 2, Example 2.4(1)–(2)).
- `Papers/arxiv_2410_20414/Representation.lean`:
  - `adAlpha`, `adAlpha_adAlpha`, `glSkewBracket`, `glSkewHomLieAlgebra`, `instIsRegularGlSkewHomLieAlgebra`, `glSkewBracket_adAlpha_sq`, `endTwistEquiv` (Section 2, Proposition 2.5 and Remark 2.6 expansion).
  - `SkewHomLieRep`, `SkewHomLieRep.toSkewHomLieAlgebraHom`, `SkewHomLieRep.ofSkewHomLieAlgebraHom`, `SkewHomLieRep.equivSkewHomLieAlgebraHom`, `isRep_iff_isSkewHomLieAlgebraHom`, `endSkewHomLieRep` (Section 2, Definition 2.7 and Theorem 2.8).
  - `pseudoAdjoint`, `pseudoAdjoint_homJacobi`, `pseudoAdjointHom`, `pseudoAdjointRep`, `SkewHomLieAlgebra.two_nsmul_bracket_eq_zero_of_twist_sq_eq_neg_one` (Section 2, Definition 2.9, Remark 2.10, and Proposition 2.11).
- `Papers/arxiv_2410_20414/Coboundary.lean`:
  - `twistedLieDeriv`, `curryLeft_twistedLieDeriv`, `coboundary`, `curryLeft_coboundary_zero`, `curryLeft_coboundary_succ`, `coboundary_zero_apply`, `coboundary_one_apply`, `coboundary_succ_apply` (Section 3 coboundary operator construction and explicit formulas).
- `Papers/arxiv_2410_20414/Cohomology.lean`:
  - `compLinearMap_twist_coboundary`, `twistedLieDeriv_coboundary`, `coboundary_coboundary`, `coboundary_comp_coboundary`, `skewHomLieCochainComplex`, `skewHomLieCochainComplex_X`, `skewHomLieCochainComplex_d_succ`, `exists_skewHomLie_coboundary_ne_zero` (Section 3, Proposition 3.1).
- `Papers/arxiv_2410_20414/SemiEuclidean.lean`:
  - `r42Sign`, `isCausalSignVec_r42Sign`, `r42Bilin`, `nondegenerate_r42Bilin`, `r42Inner`, `nullCone`, `not_exists_submodule_nullCone`, `alphaMat`, `alphaMat_sq`, `not_orthogonal_alphaMat`, `pMat`, `alphaMat_mul_vec4ToMat2`, `pMat_sq`, `not_orthogonal_pMat`, `rVec`, `pMat_mulVec_rVec`, `wedge4`, `dotProduct_wedge4_eq_det`, `wedge4_pMat_rVec_apply`, `bracketTheta`, `bracketTheta_apply`, `bracketTheta_pMat_mulVec` (Section 4 setup).
  - `r42SkewHomLieAlgebra`, `instIsRegularR42SkewHomLieAlgebra`, `r42SkewHomLieAlgebra_bracket_ne_zero` (Section 4, Proposition 4.1).
  - `vStar`, `rVec_mem_vStar`, `pMat_mulVec_rVec_mem_vStar`, `bracketTheta_mem_vStar`, `pMat_mulVec_mem_vStar_of_mem`, `r42_vStar_invariance` (Section 4, Theorem 4.2).
- `Papers/arxiv_2410_20414/ErrataCounterexamples.lean`:
  - `gl2HomLieAlgebraOfTwistSqEqNegOne`, `exists_gl2SkewBracket_ne_zero`, `exists_gl4HomJacobi_ne_zero`, `bracketTheta_omitted_term_witness` (counterexamples and boundary refinements documented in `## Formalization Notes`).
- `Papers/arxiv_2410_20414.lean`:
  - Root module exporting all paper modules.
