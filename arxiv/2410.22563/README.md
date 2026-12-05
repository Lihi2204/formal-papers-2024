# Robust Chaos in $\mathbb{R}^n$ (`arXiv:2410.22563v1`)

Lean 4 formalization of *Robust chaos in $\mathbb{R}^n$* by Indranil Ghosh and David J. W. Simpson (`arXiv:2410.22563v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record two minor domain-bound discrepancies found in auxiliary intermediate bounds of Indranil Ghosh and David J. W. Simpson, *Robust chaos in $\mathbb{R}^n$* (`arXiv:2410.22563v1`, `main.tex`). Neither discrepancy affects any downstream proposition or main theorem of the paper, as every subsequent application fixes $\varepsilon = \frac{1}{10} < \frac{1}{3}$.

### 1. Upper bound on $\varepsilon$ in Proposition 4.5, second inequality (eq. (4.33))

- **Source location**: `main.tex` (`arXiv:2410.22563v1`), Section 4.4, lines 1194–1208.
- **Note**: Proposition 4.5 states that under Assumption 2.1, $0 < \varepsilon < 1$, $n \ge 2$, and $0 \le r(n-1) \le \varepsilon$,
  $$\left| \frac{1}{\sum_{i=1}^n \alpha^{1-i} a^R_i} - \frac{1}{\beta} \right| \le \frac{2}{\beta (1 - 3\varepsilon)} \, r(n-1).$$
  (Note also the minor typographical omission of the subscript $i$ on $a^R_i$ in eq. (4.33).) In the proof, substituting $\frac{\alpha\beta}{\alpha+\beta} > \frac{1}{2}$ and $r(n-1) \le \varepsilon$ into the denominator $\frac{\alpha\beta(1-\varepsilon)}{\alpha+\beta} - r(n-1)$ produces $\frac{1-3\varepsilon}{2}$, which requires $1 - 3\varepsilon > 0$, i.e. $\varepsilon < \frac{1}{3}$. At $\varepsilon = \frac{1}{3}$ the denominator vanishes, and for $\frac{1}{3} < \varepsilon < 1$ the right-hand side is strictly negative while the left-hand side is nonnegative. (The first inequality of Proposition 4.5, eq. (4.32), holds for the full stated range $0 < \varepsilon < 1$ and is formalized verbatim as `sum_aL_double_bound`.)
- **Formalized counterexample**: `Papers.arxiv_2410_22563.counterexample_sumBounds_right` in `Papers/arxiv-2410.22563/Bounds.lean`. Taking the genuine 2D BCNF instance $n = 2$, $a^L = (-2, 0)$, $a^R = (2, 0)$, $\alpha = \beta = 2$, $r = \varepsilon = \frac{1}{2}$, and stable eigenvalues $\lambda^L_2 = \lambda^R_2 = 0$, every standing and local hypothesis holds (including nonzero denominators $\sum_{i=1}^2 \alpha^{1-i} a^R_i = 2 \neq 0$ and $\beta(1 - 3\varepsilon) = -1 \neq 0$), yet the left-hand side is $0$ while the right-hand side is $-1 < 0$.
- **Sharp amended statement**: `Papers.arxiv_2410_22563.abs_inv_sum_aR_weighted_sub_inv_beta_le` in `Papers/arxiv-2410.22563/Bounds.lean`, proved under the sharp hypothesis $\varepsilon < \frac{1}{3}$.

### 2. Upper bound on $\varepsilon$ in Lemma 5.4 (eq. (5.6))

- **Source location**: `main.tex` (`arXiv:2410.22563v1`), Section 5.2, lines 1457–1464.
- **Note**: Lemma 5.4 states that under Assumption 2.1 and $r(n-1) \le \varepsilon < 1$,
  $$\left| C_1 - \frac{\alpha}{(\alpha-1)\beta} \right| \le \frac{2\alpha + 2 + \varepsilon}{(1 - 3\varepsilon)(\alpha - 1)\beta} \, r(n-1).$$
  Because the proof invokes eq. (4.33) of Proposition 4.5, the denominator again carries the factor $1 - 3\varepsilon$, which vanishes at $\varepsilon = \frac{1}{3}$ and is strictly negative for $\frac{1}{3} < \varepsilon < 1$, rendering the stated upper bound strictly negative whenever $\frac{1}{3} < \varepsilon < 1$.
- **Formalized counterexample**: `Papers.arxiv_2410_22563.counterexample_C1Bounds` in `Papers/arxiv-2410.22563/PolytopeBounds.lean`. On the same 2D BCNF instance $n = 2$, $a^L = (-2, 0)$, $a^R = (2, 0)$, $\alpha = \beta = 2$, $r = \varepsilon = \frac{1}{2}$, $\lambda^L_2 = \lambda^R_2 = 0$, every standing and local hypothesis holds with nonzero denominators, $C_1 = 1 = \frac{\alpha}{(\alpha-1)\beta}$ gives left-hand side $0$, while the right-hand side is $-\frac{13}{4} < 0$.
- **Sharp amended statement**: `Papers.arxiv_2410_22563.abs_vertexC1_sub_le` in `Papers/arxiv-2410.22563/PolytopeBounds.lean`, proved under the sharp hypothesis $\varepsilon < \frac{1}{3}$.

## Source & Attribution

- **Title**: *Robust chaos in $\mathbb{R}^n$*
- **Author(s)**: Indranil Ghosh, David J. W. Simpson
- **Copyright**: Copyright © 2024 Indranil Ghosh, David J. W. Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22563 (`arXiv:2410.22563v1`); arXiv nlin.CD (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Complete compiled coverage**: Every formalizable definition, assumption, lemma, proposition, corollary, and theorem in `arXiv:2410.22563v1` (Sections 2–7 and Appendix A) is formalized on canonical Mathlib carriers (`EuclideanSpace ℝ (Fin n)`, `Matrix (Fin n) (Fin n) ℝ`, `Polynomial ℝ` / `Polynomial ℂ`, `ContDiff ℝ 1`, `fderiv`, `convexHull`, `OpenPartialHomeomorph`), all isolated inside `namespace Papers.arxiv_2410_22563`.
- **Axioms**: Every declaration depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Attractor characterization**: Following the proofs in Sections 6.3 and 7 of the paper, the main theorems (`bcnf_robust_chaos`, `border_collision_robust_chaos`) establish the existence of a compact trapping region $S$ ($F(S) \subset \mathrm{int}(S)$) whose maximal invariant attracting set $\Lambda = \bigcap_{k \ge 0} F^k(S) \subset \mathrm{int}(S)$ is nonempty, compact, and strictly invariant ($F(\Lambda) = \Lambda$), contains a point (specifically the right fixed point $X$, or its perturbed continuation $X(\mu)$) whose entire forward orbit avoids the switching manifold, and exhibits a strictly positive directional upper Lyapunov exponent $\limsup_{k \to \infty} \frac{1}{k} \ln \|\mathrm{D}F^k(x) v\| \ge \ln c > 0$ along every orbit in $\Lambda$ avoiding the switching manifold. Topological transitivity (existence of a dense orbit in $\Lambda$) is not proved in the source paper and is not asserted here.
- **Verified statement discrepancies**: Two intermediate auxiliary bounds (Proposition 4.5, eq. (4.33) and Lemma 5.4, eq. (5.6)) contain the denominator $1 - 3\varepsilon$ while stating $\varepsilon < 1$; both are repaired under the sharp bound $\varepsilon < 1/3$ (all downstream proofs apply them at $\varepsilon = 1/10 < 1/3$) and accompanied by concrete 2D counterexamples (`counterexample_sumBounds_right`, `counterexample_C1Bounds`). See `## Formalization Notes`.
- **Intended-domain non-vacuity**: All four numerical/concrete systems discussed in the paper are formally instantiated and verified to satisfy every hypothesis of the main theorems: the 3D BCNF eq. (2.10) (`example3D_robust_chaos`), the 10D BCNF eq. (2.11) (`example10D_robust_chaos`), the 2D BCNF family eq. (2.12) (`example2D_robust_chaos`), and the 3D nonlinear border-collision map eq. (7.6) (`exampleBcb_robust_chaos`).

## Module Map

| Module | Paper Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2410.22563.lean` | Umbrella export | Re-exports all 10 submodules |
| `Papers/arxiv-2410.22563/Defs.lean` | §1.2, §2.1–§2.2, §3.1–§3.3 (`as:main`, `df:trappingRegion`, `df:iec`) | `bcnfMatrix`, `bcnfMap`, `fixedPointY`, `fixedPointX`, `IsOneDirectionExpanding`, `HasOneUnstableDirection`, `skewTentMap`, `IsForwardInvariant`, `IsTrappingRegion`, `trappingAttractor`, `IsContractingInvariantCone`, `IsExpandingCone`, `polytopeOmega`, `conePsi` |
| `Papers/arxiv-2410.22563/CharPoly.lean` | §4.1–§4.2 (`pr:charPolyCoeffs`, `co:aZiBounds`) | `charpoly_bcnfMatrix`, `det_one_sub_bcnfMatrix`, `bcnfDelta_bounds_left`, `bcnfLeft_mem_stableHyperplaneE`, `bcnfRight_vertexC_mem_stableHyperplaneE`, `charPolyCoeffs_aL_*`, `charPolyCoeffs_aR_*`, `aL_*_bound`, `aR_*_bound` |
| `Papers/arxiv-2410.22563/Bounds.lean` | §4.3–§4.4, App. A (`le:linearBounds`, `pr:DeltaBounds`, `pr:sumBounds`, `le:boundForContractingInv`, `le:G`) | `pow_one_add_le_linear`, `pow_one_sub_neg_le_linear`, `abs_bcnfDelta_add_le`, `abs_inv_bcnfDelta_add_le`, `sum_aL_double_bound`, `abs_inv_sum_aR_weighted_sub_inv_beta_le`, `counterexample_sumBounds_right`, `bound_for_contractingInv`, `sum_sq_choose_mul_pow_lt` |
| `Papers/arxiv-2410.22563/ObservableForm.lean` | §7 linear-algebraic & local diffeomorphism reduction | `exists_rankOne_sub_of_eq_on_ker`, `observabilityMatrix`, `isUnit_det_observabilityMatrix`, `observableTransform`, `observableTransform_mul_left`, `observableTransform_mul_right`, `shiftElimVec`, `shiftElimScalar_eq_bcnfDelta_mul`, `linearizeManifold`, `exists_localInverse_linearizeManifold`, `fderiv_eq_on_ker_of_eq_on_zeroSet` |
| `Papers/arxiv-2410.22563/PolytopeBounds.lean` | §5.1–§5.3 (`le:P1Bound`, `pr:fPsInOmega`, `le:C1Bounds`, `pr:fCInOmega`, `le:gQs1`, `le:QsPart1`–`le:QsPart3`) | `abs_firstCoord_vertexP_add_le`, `bcnfMap_vertexP_mem`, `abs_vertexC1_sub_le`, `counterexample_C1Bounds`, `bcnfMap_vertexC_mem`, `firstCoord_bcnfMap_intersectionQ_pos`, `one_sub_inv_vertexC1_gt`, `abs_vertexP_second_div_lt`, `vertexC1_sub_vertexP_ratio_gt`, `bcnfMap_intersectionQ_coord_lt_W` |
| `Papers/arxiv-2410.22563/Cone.lean` | §3.3, §6.1–§6.3 (`pr:coneInvariantL`, `le:HProofEnd`, `pr:coneExpandingL`, `pr:cone`) | `conePsi_contractingInvariant`, `r_mul_pred_le_HProofEnd`, `conePsi_expanding`, `conePsi_contractingInvariant_and_expanding`, `exists_conePsi_robust_clm`, `exists_conePsi_robust` |
| `Papers/arxiv-2410.22563/PolytopeInvariance.lean` | §3.2, §5.3–§5.4 (`pr:fQsInOmega`, `pr:forwardInvariantRegion`) | `mem_polytopeOmega_iff`, `mem_interior_polytopeOmega_iff`, `bcnfMap_intersectionQ_mem_interior_polytopeOmega`, `isForwardInvariant_polytopeOmega`, `perturbedOmega`, `exists_trappingRegion_perturbedOmega`, `forwardInvariant_and_trappingRegion`, `fixedPointX_mem_interior_polytopeOmega` |
| `Papers/arxiv-2410.22563/Lyapunov.lean` | §6.3, §7 dynamical engine | `upperLyapunovExp`, `upperLyapunovExp_ge_of_growth`, `positive_lyapunov_of_cone_orbit`, `bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma`, `isTrappingRegion_of_uniform_close`, `isTrappingRegion_conj_openPartialHomeomorph`, `positive_lyapunov_conj`, `exists_fixedPoint_near_of_c1_small` |
| `Papers/arxiv-2410.22563/MainTheorem.lean` | §2.3–§2.4, §6.3 (`th:main`, `eq:3dexample`, `eq:10dexample`, `eq:2dexample`) | `bcnf_robust_chaos`, `bcnf_robust_chaos_perturbedOmega`, `example3D_robust_chaos`, `example10D_robust_chaos`, `example2D_robust_chaos` |
| `Papers/arxiv-2410.22563/BorderCollisionBifurcation.lean` | §7 (`th:hots`, `eq:exampleMap`) | `piecewiseBcbMap`, `gradAtZero`, `spatialJacobianAtZero`, `paramDerivAtZero`, `border_collision_robust_chaos`, `exampleBcb_robust_chaos` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2410_22563'
lake exe axioms --module 'Papers.arxiv_2410_22563'
```
