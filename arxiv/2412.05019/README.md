# Affine Relationships Between Steady Currents (`arXiv:2412.05019v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Faezeh Khodabandehlou, Christian Maes, and Karel Netočný, *Affine relationships between steady currents*, `arXiv:2412.05019v2` (2025 *J. Phys. A: Math. Theor.* **58** 155002).

## Formalization Notes

1. **Section V, Eq. (V.7) (`current_main.tex`, lines 701–704) — Intermediate sign inversion in the quasipotential identity**:
   - **Source statement**: Eq. (V.4) (line 678) states the affine current relation
     $$j(x, y) = j^0(x, y) + (V^0_{xy}(b) - V^0_{xy}(a))\,j(a, b),$$
     which requires $V^0_{xy}(b) - V^0_{xy}(a) = \lambda^0(ab, (x, y))$. In the intermediate derivation on lines 701–704, however, the manuscript evaluates $V^0_{xy}(a) - V^0_{xy}(b)$ instead and writes
     $$V^0_{xy}(a) - V^0_{xy}(b) = -\nu(x)k^0(x, y) + \nu(y)k^0(y, x) = \lambda^0(ab, (x, y)),$$
     where $-\nu(x)k^0(x, y) + \nu(y)k^0(y, x) = -\lambda^0(ab, (x, y))$ by Eq. (V.3).
   - **Formalization & counterexample**: Whenever $\lambda^0(ab, (x, y)) \ne 0$ (for instance on the single-edge-removed three-loop network `threeLoopsRateNo12` in `Papers/arxiv_2412_05019/ThreeLoopsExample.lean` at $(a, b) = (0, 1)$ and $(x, y) = (3, 5)$, where $\lambda^0_1(12, (4, 6)) = 1/19 \ne 0$), $V^0_{xy}(a) - V^0_{xy}(b) = -1/19 \ne 1/19 = \lambda^0(ab, (x, y))$. This is proved in `quasipotential_diff_swap_ne` (`Papers/arxiv_2412_05019/MutualLinearity.lean`), while `quasipotential_diff_eq_edgeSusceptibility` establishes the true identity $V^0_{xy}(b) - V^0_{xy}(a) = \lambda^0(ab, (x, y))$ and `mutual_linearity_quasipotential` proves Eq. (V.4).

2. **Example V.1, Eq. (V.8) (`current_main.tex`, lines 721–725) — Typographical duplication of edge labels in the rate specification**:
   - **Source statement**: Lines 722–724 list the transition rates for the 9-vertex three-loop graph (Fig. 2) with $k_{46} = k_{65} = k_{54}$ repeated on both the $= 2$ line and the $= 1$ line, $k_{15} = k_{51} = 1$ in place of the bridge rates $k_{34} = k_{43} = 1$, and $k_{46} = 1$ on line 724 in place of $k_{43} = 1$.
   - **Formalization**: Using the intended reverse triangle rates $k_{64} = k_{56} = k_{45} = 1$ and bridge rates $k_{34} = k_{43} = 1$ matching Fig. 2, all reported currents and susceptibilities in Example V.1, Eqs. (V.9)–(V.11) ($j(4,6) = 1/9$, $j^0_1(4,6) = 2/19$, $\lambda^0_1(12,(4,6)) = 1/19$, $j^0_2(4,6) = 2/19$, $\lambda^0_2(89,(4,6)) = 1/19$, $j^0_3(4,6) = 1/10$, and $\lambda^0_3(12,(4,6)) = \lambda^0_3(89,(4,6)) = 1/20$) hold identically and are proved in `Papers/arxiv_2412_05019/ThreeLoopsExample.lean`.

## Source & Attribution

- **Title**: *Affine relationships between steady currents*
- **Author(s)**: Faezeh Khodabandehlou, Christian Maes, Karel Netočný
- **Copyright**: Copyright © 2024 Faezeh Khodabandehlou, Christian Maes, Karel Netočný (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05019 (`arXiv:2412.05019v2`); DOI: https://doi.org/10.1088/1751-8121/adc8ea; 2025 J. Phys. A: Math. Theor. 58 155002
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, intermediate identities, main theorems, and worked examples in the compiled manuscript `current_main.tex` (`arXiv:2412.05019v2`) are formalized in `namespace Papers.arxiv_2412_05019` and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms are introduced.

## Module Overview

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_05019/Defs.lean` | Section II (Setup) & Section III (Eq. (III.5)) | Multigraph transition rates `totalRate`, forward/backward generators `forwardGenerator` and `ProbabilityTheory.jumpGenerator`, generator duality, discrete maximum principle, uniqueness of stationary distributions `IsStationaryDist`, steady currents `channelCurrent` and `totalCurrent`, rate perturbations `perturbationCurrent`, and existence/uniqueness of solutions to the mean first-passage Poisson equation `IsMeanFirstPassageTime`. |
| `Papers/arxiv_2412_05019/AffineCurrents.lean` | Section III & Section IV | Perturbed stationary distribution identities (`stationaryDist_perturbation_eq`, `stationaryDist_perturbation_eq_half_diff`), current-current susceptibilities `channelSusceptibility`, general multigraph affine current relation (`channelCurrent_affine_relation`), and perturbation current decompositions (`perturbationCurrent_eq_totalCurrent_sub`, `perturbationCurrent_eq_totalCurrent_sub_diff`). |
| `Papers/arxiv_2412_05019/MutualLinearity.lean` | Section V | Single-edge stationary shift (`stationaryDist_single_edge_eq`), mutual linearity of steady currents (`mutual_linearity_single_edge`), multi-edge affine current relation (`mutual_linearity_multi_edge`), quasipotential Poisson representation (`quasipotential_diff_eq_edgeSusceptibility`, `mutual_linearity_quasipotential`), and Kemeny constant invariance. |
| `Papers/arxiv_2412_05019/ThreeLoopsExample.lean` | Example V.1 | Explicit 9-vertex three-loop Markov jump process (`threeLoopsRate`), exact stationary distributions and steady currents ($j(4,6) = 1/9$, $j^0_1(4,6) = 2/19$, $j^0_2(4,6) = 2/19$, $j^0_3(4,6) = 1/10$) and susceptibilities ($1/19$, $1/19$, $1/20$, $1/20$), and proof of nonadditivity (`threeLoops_nonadditivity`). |
| `Papers/arxiv_2412_05019/KirchhoffTree.lean` | Appendix A & Example A.1 | Kirchhoff's spanning in-arborescence representation of stationary probabilities and steady currents (`kirchhoff_stationaryDist_eq`, `kirchhoff_totalCurrent_eq`), existence and uniqueness of stationary distributions (`existsUnique_isStationaryDist_of_isIrreducibleRate`), tree-level susceptibility (`treeEdgeSusceptibility_eq_edgeSusceptibility`, `kirchhoff_affine_current_relation`), and exact symbolic evaluation on the 6-vertex two-loop bowtie graph (`doubleLoops_treeBaseCurrent_xy`, `doubleLoops_treeEdgeSusceptibility_ab_xy`). |
| `Papers/arxiv_2412_05019.lean` | All sections | Root module exporting the complete formalization. |
