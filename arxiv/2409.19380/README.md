# On Computing Elastic Shape Distances between Curves in $d$-dimensional Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematics and algorithms of `arXiv:2409.19380v1` inside
`namespace Papers.arxiv_2409_19380`.

## Formalization Notes

Factual notes on mathematical formulas in Javier Bernal, Jim Lawrence, Gunay Dogan, and Charles
Hagwood, *"On Computing Elastic Shape Distances between Curves in d-dimensional Space"*,
`arXiv:2409.19380v1` (`paperesdistd.tex`).

### 1. Typographical Extra Rotation Factor in Equation (11)

- **Source location**: `paperesdistd.tex`
  (`arXiv:2409.19380v1`), Section 4, Equation (11), lines 1134–1137:
  $$E^{\mathrm{discr}}(t_0, R, \vec{\gamma}) = \sum_{l=1}^{N} h_l' \, \| R q_1(t_0 + t_l) - \sqrt{\dot{\gamma}_l} R q_2(\gamma_l) \|^2.$$
- **Note**: Equation (11) applies the orthogonal matrix $R$ to
  both $q_1(t_0 + t_l)$ and $\sqrt{\dot{\gamma}_l} q_2(\gamma_l)$. Because $R \in SO(d) \subseteq O(d)$
  preserves the Euclidean norm, factoring $R$ out of the difference gives
  $$\| R q_1(t_0 + t_l) - \sqrt{\dot{\gamma}_l} R q_2(\gamma_l) \|^2 = \| q_1(t_0 + t_l) - \sqrt{\dot{\gamma}_l} q_2(\gamma_l) \|^2,$$
  so the literal formula in Equation (11) is independent of $R$ over $O(d)$. By
  contrast, the continuous energy in Equation (9) (Section 4, line 966) that it
  discretizes, as well as the algorithmic energy evaluations in Procedure 2 (Section 4, line 1204)
  and Procedure 3 (Section 5, line 1434), omit the second $R$:
  $$E^{\mathrm{discr}}(t_0, R, \vec{\gamma}) = \sum_{l=1}^{N} h_l' \, \| R q_1(t_0 + t_l) - \sqrt{\dot{\gamma}_l} q_2(\gamma_l) \|^2.$$
- **Lean formalization and counterexample**: In `Papers/arxiv_2409_19380/Discretization.lean`:
  - `Papers.arxiv_2409_19380.discrMismatchEnergy₂` formalizes the intended discretized second
    mismatch energy matching Equation (9), Procedure 2 (line 1204), and Procedure 3
    (line 1434).
  - `Papers.arxiv_2409_19380.discrMismatchEnergy₂LiteralEq9` formalizes the literal display in
    Equation (11) (line 1136), and `Papers.arxiv_2409_19380.discrMismatchEnergy₂LiteralEq9_eq_one_of_orthogonal`
    proves that for every $R \in O(d)$ it coincides with the unrotated value at $R = I$.
  - `Papers.arxiv_2409_19380.exists_so2_discrMismatchEnergy₂_lt_literalEq9` exhibits two simple
    (injective on $[0, 1]$) unit-length absolutely continuous planar curves $\beta_1(t) = (t, 0)$
    and $\beta_2(t) = (0, t)$, a valid partition $P$ of $[0, 1]$, and the $90^\circ$ rotation
    $R \in SO(2)$ for which `discrMismatchEnergy₂` vanishes (`= 0`) while
    `discrMismatchEnergy₂LiteralEq9` equals `2`.

## Source & Attribution

- **Title**: *On Computing Elastic Shape Distances between Curves in d-dimensional Space*
- **Author(s)**: Javier Bernal, Jim Lawrence, Gunay Dogan, Charles Hagwood
- **Copyright**: Copyright © 2024 Javier Bernal, Jim Lawrence, Gunay Dogan, Charles Hagwood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19380 (`arXiv:2409.19380v1`); DOI: https://doi.org/10.6028/NIST.TN.2164; 2021 NIST Technical Note 2164
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2409_19380/` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no unproved conjecture
hypotheses.

- **Sections 1–5 (Mathematical Theory and Registration Algorithms)**: Every definition, proposition,
  theorem, corollary, identity, complexity bound, and registration procedure in Sections 1–5 is
  formalized, including continuous and discrete square-root velocity functions (SRVFs), curve
  reconstruction, reparametrization and rotational equivariance, continuous reparametrization
  duality between the two mismatch energies, clamped `C^2` cubic spline interpolation, piecewise-linear
  grid homeomorphisms, trailing-neighborhood dynamic programming (`Procedure DP` and
  `Procedure opt-diffeom`), Euclidean Voronoi cells and linear-time multiresolution adapting-strip
  dynamic programming (`adapt-DP` on dyadic sizes `2^n + 1` and its general `N × M` extension
  `adaptDPGen` with default strip half-width `lstrp = 30`), the purely algebraic justification of the
  Kabsch–Umeyama algorithm (Proposition 1 and the SVD optimality Theorem), the
  orientation-preserving Euclidean rigid-motion centroid reduction (Proposition 2 and its
  Corollary), cyclic DFT/FFT cross-covariance evaluation (`KU2`) and its equivalence with sequential
  Kabsch–Umeyama, and the four registration procedures (`Procedure 1`, `Procedure 1'`,
  `Procedure 2`, and `Procedure 3`, each wired to multiresolution `adaptDPGen` with default
  `lstrp = 30`).
- **Section 6 (Three-Dimensional Benchmark Curves and Preprocessing)**: Polygonal arc-length
  normalization, `[0, T]` partition rescaling, closed-curve `max N M` uniform common partitions,
  open-curve union partitions, and the analytical and algorithmic properties of the 3D circular
  helix and spherical ellipsoid benchmark families are formalized (exact zero continuous and
  discrete registration energies for equal-loop `6π` helices and quarter-period shifted `(r, a, b)`
  vs `(r, b, a)` spherical ellipsoids at `N = 1001 = max 1001 901` and `N = 46001 = max 46001 45001`
  under `KU2`, `Procedure 2`, and `Procedure 3` with `itop = 1`, strict positivity across all
  proper rotations and diffeomorphisms for `(6π, 8π)` and `(6π, 10π)` helices, strict positivity of
  single-direction reversed spherical-ellipsoid `SO(3)` energy at `(t₀ = 1/4, γ = id)`, and exact
  zero recovery under bidirectional curve reversal). Empirical Matlab/Fortran wall-clock timings
  and floating-point distances (`0.48221`, `0.60352`, `0.195`) reported from numerical software runs
  in Section 6 are empirical execution measurements rather than mathematical theorems.
- **Statement notes**: Equation (11) (Section 4, line 1136)
  prints a typographical second factor of `R` that is absent in Equation (9) (line 966),
  Procedure 2 (line 1204), and Procedure 3 (line 1434); both formulas and a 2D unit-length injective
  counterexample are documented in `## Formalization Notes` and `Discretization.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Sections 1–4 | `Papers/arxiv_2409_19380/SRVF.lean` | Continuous SRVF (`srvfVec`, `srvfHomeomorph`, `srvf`), 1D SRSF, unit-length AC curves, `reconstructCurve`, `IsUnitDiffeo`, `diffeoEnergy`, `rotEnergy`, `mismatchEnergy₁`, `mismatchEnergy₂`, reparametrization duality via `invUnitDiffeo`, and `reverseCurve` / `unorientedMismatchInf₂`. |
| Sections 2–4, 6 | `Papers/arxiv_2409_19380/Discretization.lean` | `UnitPartition`, `uniformUnitPartition` & shift characterization, `[0, T]` rescaling, positive `trapWeight` summing to `1`, closed-curve trapezoidal reduction, `polygonalLength` & `normalizeCurveNodes`, `centeredFiniteDiff`, `discreteSRVF`, `C^2` `cubicSplineInterp`, and discrete energies (`discrDiffeoEnergy`, `discrMismatchEnergy₁`, `discrMismatchEnergy₂`, `discrMismatchEnergy₂LiteralEq9`). |
| Section 2 | `Papers/arxiv_2409_19380/GridChains.lean` | `N × M` grid vertices, `IsValidGridSet`, strictly monotone piecewise-linear chains `GridChain` & `GridChain.toHomeomorph`, trapezoidal `fullSegmentEnergy`, and `R`-adjusted `adjSegmentEnergy` / `adjPathEnergy`. |
| Section 2 | `Papers/arxiv_2409_19380/DynamicProgramming.lean` | Trailing `ω × ω` square neighborhood `trailingNeighborhood` (`≤ ω^2` candidates, `O(ω^2 \|R\|)` transitions), `Procedure DP` (`dpCost`, `dpParent`), `Procedure opt-diffeom` (`dpBacktrackChain`, `optDiffeom`), `ω`-admissible optimality, and diagonal self-alignment. |
| Section 2 | `Papers/arxiv_2409_19380/AdaptiveDP.lean` | Dyadic hierarchy `dyadicSize`, midpoint cell boundaries `multiresBoundary`, exact Euclidean Voronoi cells `mem_voronoiBin_iff_nearest`, `intersectedBins` (`≤ 4 · 2^r`) & `adaptingStrip` linear bounds, `sum_dyadicSize_range`, and Algorithm `adapt-DP` (`adaptDP`). |
| Section 2 | `Papers/arxiv_2409_19380/AdaptiveDPGeneral.lean` | General `N × M` (`N, M ≥ 2`) multiresolution `adapt-DP` (`genNumLevels`, `genGridFinset`, `genVoronoiBin`, `genIntersectedBins`, `genAdaptingStrip` linear bounds, and `adaptDPGen` with boundary, strict-monotonicity, strip-optimality, and diagonal self-alignment guarantees). |
| Section 3 | `Papers/arxiv_2409_19380/KabschUmeyama.lean` | Discretized Wahba energy `discrRotEnergy` & `discrCrossCov`, Proposition 1 (`trace_mul_diagonal_le_sum`, `trace_mul_orthConj_diagonal_le_trace`, `trace_mul_diagonal_le_sum_sub_last_of_det_neg_one`), SVD Kabsch–Umeyama Theorem (`kabsch_umeyama_maximizes_trace`), `kabschUmeyama`, Proposition 2 (`recenterRigidMotion_strict_decrease`), and Corollary (`minimizes_rigidMotionEnergy_of_minimizes_centered_rot`, `kabschUmeyamaRigidMotion_minimizes_rigidMotionEnergy`). |
| Section 5 | `Papers/arxiv_2409_19380/FFTAlignment.lean` | `shiftedRotEnergy`, cyclic `shiftedClosedNodes`, `discrShiftedRotEnergy`, `fftCrossCov`, `ZMod L` cyclic DFT convolution `invDFT_dft_revCoordZMod_mul_dft_coordZMod`, non-closed sharpness counterexample, `selectTopCouples`, and Algorithm `KU2` (`kabschUmeyamaFFT`) with shift equivalence to sequential `kabschUmeyama`. |
| Section 4 | `Papers/arxiv_2409_19380/DirectRegistration.lean` | General full-grid solver `solveDPDiffeom`, `adaptDPGen`-backed `Procedure 1` (`procedure1AtShift`, `procedure1`) with post-warping rotation & shift optimality, and 1D distinct-partition `Procedure 1'` (`procedure1Prime`, `procedure1PrimeAdaptDP`). |
| Section 4 | `Papers/arxiv_2409_19380/IterativeRegistration.lean` | Iterative top-`itop` alternating registration `Procedure 2` (`procedure2ScreenCouples`, `procedure2Step`, `procedure2`, backed by `adaptDPGen`) with termination bounds `1 ≤ iters ≤ iten + 1`, energy monotonicity, and open- & closed-curve zero-energy recovery. |
| Section 5 | `Papers/arxiv_2409_19380/FFTRegistration.lean` | FFT-accelerated closed-curve iterative registration `Procedure 3` (`discrClosedMismatchEnergy`, `procedure3Step`, `procedure3`, backed by `adaptDPGen`) with closed trapezoidal equivalence, `q₂Reg` closure preservation, first-iteration shift agreement with `Procedure 2`, and zero-energy recovery. |
| Sections 1, 6 | `Papers/arxiv_2409_19380/CircularHelix.lean` | 3D circular helices `circularHelixZ`, `circularHelixX`, `unitHelixZ`, `unitHelixX`, cyclic rotation `helixCyclicRot`, equal-loop zero continuous & discrete distances (`6π`), and distinct-loop strict positivity (`(6π, 8π)`, `(6π, 10π)`). |
| Section 6 | `Papers/arxiv_2409_19380/SphericalEllipsoid.lean` | 3D spherical ellipsoids `sphericalEllipsoidZ`, `sphericalEllipsoidX`, `unitSphericalEllipsoidZ`, `unitSphericalEllipsoidX`, quarter-period alignment `ellipsoidAlignRot`, `kabschUmeyamaFFT` (`itop = 1`) zero-energy recovery at `N = 1001` & `N = 46001`, reversed `SO(3)` strict positivity at `(t₀ = 1/4, γ = id)`, and unoriented `reverseCurve` recovery. |
| Sections 1, 6 | `Papers/arxiv_2409_19380/BenchmarkRegistration.lean` | Common-partition preprocessing (`closedCommonPartition`, `openUnionPartition`), end-to-end `procedure1`, `procedure2`, and `procedure3` (`itop = 1`) zero-energy registration on the Section 6 benchmark helices and spherical ellipsoids, and bidirectional discrete registration (`unorientedProcedure2Energy`, `unorientedProcedure3Energy`). |
