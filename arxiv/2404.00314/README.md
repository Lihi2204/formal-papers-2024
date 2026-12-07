# Cell Escape Probabilities for Markov Processes on a Grid

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Toon Ingelaere, Vince Maes, Giovanni Samaey**, *Cell Escape Probabilities for Markov Processes
> on a Grid*, `arXiv:2404.00314v1` (`math-ph`, `math.MP`, `math.PR`), March 2024.  
> Source: https://arxiv.org/abs/2404.00314 (`main.tex`)

## Formalization Notes

1. **Transposed numerators in the third and fourth branches of the 3D tetrahedral intersection volume (`arXiv:2404.00314v1`, Section 3.3.1, `main.tex`, lines 444–445)**:
   - **Note**: In the piecewise formula for $V(T_3 \cap (T_3 - \Delta\boldsymbol\xi))$ on lines 444–445, the third branch (guarded by $\Delta\xi\Delta\eta < 0$, $\Delta\eta\Delta\zeta < 0$, $\Delta\eta(\Delta\xi + \Delta\eta + \Delta\zeta) < 0$, and $|\Delta\xi + \Delta\zeta| \le 1$) is printed with numerator $\frac{1}{6}(1 - |\Delta\xi| - |\Delta\eta|)^3$, and the fourth branch (guarded by $\Delta\xi\Delta\zeta < 0$, $\Delta\eta\Delta\zeta < 0$, $\Delta\zeta(\Delta\xi + \Delta\eta + \Delta\zeta) < 0$, and $|\Delta\xi + \Delta\eta| \le 1$) is printed with numerator $\frac{1}{6}(1 - |\Delta\xi| - |\Delta\zeta|)^3$. In the corresponding conditional escape probability formula twenty lines later (lines 467–468), these two numerators appear in the opposite (correct) order: $1 - (1 - |\Delta\xi| - |\Delta\zeta|)^3$ in the third branch and $1 - (1 - |\Delta\xi| - |\Delta\eta|)^3$ in the fourth branch.
   - **Counterexample**: At $\Delta\boldsymbol\xi = (1/4, -1/8, 1/2)$, the third-branch guard holds ($\Delta\xi\Delta\eta = -1/32 < 0$, $\Delta\eta\Delta\zeta = -1/16 < 0$, $\Delta\eta(\Delta\xi + \Delta\eta + \Delta\zeta) = (-1/8)(5/8) = -5/64 < 0$, and $|\Delta\xi + \Delta\zeta| = 3/4 \le 1$). The printed expression on line 444 evaluates to $\frac{1}{6}(1 - 1/4 - 1/8)^3 = 125/3072$, whereas the true intersection volume $V(T_3 \cap (T_3 - \Delta\boldsymbol\xi))$ (and the formula implied by line 467) is $\frac{1}{6}(1 - 1/4 - 1/2)^3 = 1/384$. This is formalized in `Papers.arxiv_2404_00314.source_line444_transposition_counterexample` (`Papers/arxiv_2404_00314/SpatialElements3D.lean`).
   - **Resolution**: `unitTetrahedronPiecewiseInterVol` aligns branches 3 and 4 with lines 467–468, and `unitTetrahedronPiecewiseInterVol_eq_of_ne_zero` together with `unitTetrahedronPiecewiseInterVol_ae_eq` prove agreement with the unconditional closed-form intersection volume off the four hyperplanes $\Delta\xi = 0$, $\Delta\eta = 0$, $\Delta\zeta = 0$, and $\Delta\xi + \Delta\eta + \Delta\zeta = 0$ (and hence Lebesgue-almost everywhere on $\mathbb{R}^3$).

## Source & Attribution

- **Title**: *Cell Escape Probabilities for Markov Processes on a Grid*
- **Author(s)**: Toon Ingelaere, Vince Maes, Giovanni Samaey
- **Copyright**: Copyright © 2024 Toon Ingelaere, Vince Maes, Giovanni Samaey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00314 (`arXiv:2404.00314v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, derivations, and closed-form probability formulas in Sections 1–5 and
Appendix A of `arXiv:2404.00314v1` are formalized under standard Lean axioms inside the namespace
`Papers.arxiv_2404_00314`:

1. **General integral and affine framework (Section 2 & Appendix A)**: representation of
   conditional escape and transition probabilities as Lebesgue volume ratios under cell uniformity
   and step independence (`IsUniformOnCell`, `IndepOnCell`), total-probability integral
   representations (`cond_escape_prob_eq_integral`, `cond_transition_prob_eq_integral`), affine
   invariance (`condEscapeProb_affineTransform`), and the local-coordinate change-of-variables
   formula (`integral_condEscapeProb_affineTransform`).
2. **Mesh element closed-form formulas (Section 3)**: intersection volumes and conditional escape
   probabilities for 1D linear intervals (`LinearElement1D`), 2D triangles and parallelograms
   (`PlanarElements2D`), and 3D tetrahedra and parallelepipeds (`SpatialElements3D`), proved via
   Fubini/Tonelli integration and affine convex-hull characterizations.
3. **Monte Carlo estimator, transition probabilities, and verification instances (Sections 4–5 &
   Appendix A)**: unbiasedness, variance $p(1 - p)/N$, and statistical error $\sqrt{p(1 - p)/N}$ of
   the $N$-particle Monte Carlo estimator; 1D interval transition probabilities; regular-grid
   translation invariance; and the Table 1 non-degenerate verification geometries and $n$-dimensional
   Wiener step density (`MonteCarloAndTransitions`). Empirical MATLAB quadrature runtimes and
   floating-point error tables in Section 5 (Table 2) are numerical benchmarks and not formalized.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2404_00314/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2 | `GeneralFramework.lean` | `translateBack`, `condEscapeProb`, `condTransitionProb`, `IsUniformOnCell`, `IndepOnCell`, `joint_law_on_cell`, `cond_escape_prob_eq_integral`, `cond_transition_prob_eq_integral`, `affineTransform`, `condEscapeProb_affineTransform`, `integral_condEscapeProb_affineTransform` |
| Section 3.1 (`\label{sec:cond_escp_prob}`, 1D) | `LinearElement1D.lean` | `unitIntervalCell`, `lineCell`, `volume_real_lineCell_inter_translateBack`, `condEscapeProb_lineCell`, `condEscapeProb_unitIntervalCell` |
| Section 3.2 (`\label{sec:cond_escp_prob}`, 2D) | `PlanarElements2D.lean` | `unitSquareCell`, `unitTriangleCell`, `volume_real_rightTriangle`, `volume_real_unitTriangleCell_inter_translateBack`, `unitTrianglePiecewiseInterArea`, `unitTrianglePiecewiseCondEscapeProb`, `cellMatrix2D`, `cellAffine2D`, `condEscapeProb_triangleCell`, `condEscapeProb_parallelogramCell` |
| Section 3.3 (`\label{sec:cond_escp_prob}`, 3D) | `SpatialElements3D.lean` | `unitCubeCell`, `unitTetrahedronCell`, `volume_real_simplex3D`, `volume_real_unitTetrahedronCell_inter_translateBack`, `unitTetrahedronPiecewiseInterVol`, `unitTetrahedronPiecewiseCondEscapeProb`, `cellMatrix3D`, `cellAffine3D`, `condEscapeProb_tetrahedronCell`, `condEscapeProb_parallelepipedCell`, `source_line444_transposition_counterexample` |
| Sections 4–5 & Appendix A | `MonteCarloAndTransitions.lean` | `escapeIndicator`, `mcEscapeEstimate`, `integral_mcEscapeEstimate`, `variance_mcEscapeEstimate`, `stdError_mcEscapeEstimate`, `volume_real_Icc_inter_translateBack_Icc`, `condTransitionProb_Icc`, `condTransitionProb_affineTransform_translate`, `wienerStepDensity`, `table1TriangleMatrix`, `table1ParallelogramMatrix`, `table1TetrahedronMatrix`, `table1ParallelepipedMatrix` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2404_00314'`
- `lake exe axioms --module 'Papers.arxiv_2404_00314'`
