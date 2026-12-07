# Spherically Symmetric Einstein–Scalar-Field Equations (`arXiv:2404.19493v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference: Chuxiao Liu and Xiao Zhang, *Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v2`).

### Scale Dependence of the Decay Constant in Theorem 1.1

- **Source location**: Section 1, Theorem 1.1 (lines 301–304), and Section 3, `Proof of Theorem 1.1` (lines 853–855).
- **Note**: The source preprint states that for small `C¹` initial data satisfying `d₀ < δ`, the unique global classical solution `h` satisfies
  $$|h(u, r)| \le \frac{C}{(1 + u + r)^\varepsilon}, \qquad \left|\frac{\partial h}{\partial r}(u, r)\right| \le \frac{C}{(1 + u + r)^{1 + \varepsilon}}$$
  "for some constant `C` depending on `ε` only." While the unit-scale solution `\hat h` constructed for `\hat h(0, r) = \breve h(a r)` has `X`-norm bounded in terms of `ε` alone (namely `\|\hat h\|_X \le x` with `0 < x < \tilde x(\varepsilon)`), the proof recovers `h` via the scaling transformation
  $$h(u, r) = \hat h\!\left(\frac{u}{a}, \frac{r}{a}\right)$$
  for a positive scale parameter `a > 0` witnessing `\|\breve h(a \cdot)\|_{X,1} < \delta`. For `a > 1`, comparing `(1 + u + r)^ε` against `(1 + u/a + r/a)^ε` introduces a factor `a^ε`; for `0 < a < 1`, differentiating with respect to `r` introduces a factor `a⁻¹`. Consequently, `C` cannot depend on `ε` (or `ε, δ`) alone: it necessarily depends on the initial-data scale `a > 0`.
- **Formalized counterexamples**: Both failure modes (for `h` as `a → ∞` and for `∂_r h` as `a → 0⁺`) are formally verified under all standing assumptions (`0 < ε < 1`, `δ > 0`, `ContDiffOn ℝ 1 h₀ (Ici 0)`, `HasSmallInitData ε δ h₀`, and `0 < initInfNorm ε h₀ < δ`) using rescalings `r ↦ sampleInitialData η (r / a)` in `Papers/arxiv-2404.19493/MainTheorem.lean`:
  - `Papers.arxiv_2404_19493.counterexample_decay_const_depends_on_scale`: for any proposed `C : ℝ`, choosing `a > 0` sufficiently large yields valid small initial data `h₀` for which `C / (1 + 0 + r)^ε < |h 0 r|` at `r = a` whenever `h 0 r = h₀ r`.
  - `Papers.arxiv_2404_19493.counterexample_deriv_decay_const_depends_on_scale`: for any proposed `C : ℝ`, choosing `a > 0` sufficiently small yields valid small initial data `h₀` for which `C / (1 + 0 + r)^(1 + ε) < |derivWithin (h 0) (Ici 0) r|` at `r = 0` whenever `h 0 r = h₀ r`.
- **Formalized statement**: `Papers.arxiv_2404_19493.inSpaceX_rescaleSol` (`UniquenessAndScaling.lean`) proves `‖h‖_X ≤ max (a ^ ε) (max 1 a⁻¹) * ‖\hat h‖_X`, and `Papers.arxiv_2404_19493.theorem_1_1` (`MainTheorem.lean`) establishes the sharp repaired decay constant `C = max (a ^ ε) (max 1 a⁻¹) * x > 0` depending on `ε` and the initial-data scale `a`.

### Smallness Hypothesis in Lemma 3.1

- **Source location**: Section 3, Lemma 3.1 (lines 547–556, proof lines 649–658).
- **Note**: The literal statement of Lemma 3.1 in the source preprint assumes only `‖h_{n-1}‖_X ≤ x` and `‖h_n‖_X ≤ x` for `x > 0` and concludes that there exists `F(x) ∈ (0, 1/2)` with `‖h_{n+1} - h_n‖_Y ≤ F(x) ‖h_n - h_{n-1}‖_Y`. In the proof, the bound `0 < F(x) < 1/2` holds for sufficiently small `x ∈ (0, x₁)` (since `F(0) = 0` and `F` is increasing).
- **Formalized statements**: `Papers.arxiv_2404_19493.lemma_3_1_bound` (`ContractionEstimate.lean`) proves the unconditional `Y`-norm inequality `‖h_{n+1} - h_n‖_Y ≤ contractionFactor ε x * ‖h_n - h_{n-1}‖_Y` for any `x ≥ max ‖h_{n-1}‖_X ‖h_n‖_X`, while `Papers.arxiv_2404_19493.lemma_3_1` supplies the smallness hypothesis `0 < x < xTilde ε` (where `xTilde ε ≤ x₁`) to conclude `0 < contractionFactor ε x < 1 / 2`.

## Source & Attribution

- **Title**: *Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity*
- **Author(s)**: Chuxiao Liu, Xiao Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.19493 (`arXiv:2404.19493v2`); arXiv gr-qc (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, intermediate lemmas, and main results of `sesf-lz241221-final.tex` (`arXiv:2404.19493v2`), placed strictly inside `namespace Papers.arxiv_2404_19493`:

- **Canonical shared carriers**: Built on `Mathlib` alongside `TauCeti.Analysis.Calculus.ParametricIntegral` (parametric Leibniz differentiation), `PaperLib.Analysis.ODE.PeanoDissipative` (global Peano ODE existence), `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz` (moving-boundary integral differentiation), and `PaperLib.Topology.CompactOpen.Ascoli` (sequential Arzelà–Ascoli).
- **Statement discrepancy (detailed in `## Formalization Notes`)**: In Theorem 1.1 (lines 301–304 and proof lines 853–855), `arXiv:2404.19493v2` asserts that the decay constant `C` depends on `ε` alone; as formalized in `counterexample_decay_const_depends_on_scale` and `counterexample_deriv_decay_const_depends_on_scale`, `C` necessarily depends on both `ε` and the initial-data rescaling parameter `a > 0`. `theorem_1_1` proves the repaired sharp bound `C = max (a ^ ε) (max 1 a⁻¹) * x`.
- **Non-vacuity**: `theorem_1_1_sample_witness` jointly instantiates all hypotheses and conclusions of `theorem_1_1` (including `1 / 2 < ε < 1`, `0 < initInfNorm ε h₀ < smallDataDelta ε`, and vanishing final Bondi mass) on the concrete `C¹` initial profile `sampleInitialData η r = η / (1 + r)²`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2404_19493.Defs` | Guarded radial average `radialAvg`, guarded division `divRadius`, spaces `InSpaceY`/`InSpaceX`, scale-invariant initial norm `initInfNorm`/`HasSmallInitData`, reduced ESF systems `IsReducedESFSolution`/`IsFullReducedESFSolution`, linearized iteration predicates, Bondi and Bondi–Christodoulou masses, and `sampleInitialData`. |
| `Papers.arxiv_2404_19493.BondiGeometryAndMass` | Bondi–Sachs Lorentzian metric `bondiMetric` (signature `(1, 3)`), geodesic equation `IsBondiGeodesicOn`, conservation laws, asymptotic metric decay, and vanishing of final Bondi/Bondi–Christodoulou mass for `1 / 2 < ε < 1`. |
| `Papers.arxiv_2404_19493.MetricRegularity` | Joint `C¹` regularity and quantitative `u`/`r`-derivative decay bounds for `metricG h` and `metricQ h` when `h ∈ InSpaceX ε` solves `IsReducedESFSolution h`. |
| `Papers.arxiv_2404_19493.BondiGeodesicBounds` | A priori bounds along future causal Bondi–Sachs geodesics and global Peano ODE existence for bounded continuous vector fields. |
| `Papers.arxiv_2404_19493.BondiGeodesicClamped` | Clamped global Peano geodesic construction, bootstrap lemma, and radial outgoing null geodesic completeness. |
| `Papers.arxiv_2404_19493.RadialAxisAnalysis` | Center-crossing velocity transmission law `transmitAxisVel` preserving causal norm and `geoK`, uniform `O(r) + O(\|r'\|)` radial acceleration bound, backward Grönwall proof of strict incoming velocity `v_in 1 < 0`, and radial outgoing null escape `radial_null_axis_escape`. |
| `Papers.arxiv_2404_19493.RadialAxisStep` | Shift invariance of `IsBondiGeodesicOn`, valid axis-crossing state invariant `ValidAxisState`, and single-step radial timelike axis extension `radial_timelike_axis_step` with uniform minimum bounce spacing. |
| `Papers.arxiv_2404_19493.RadialGeodesicContinuation` | Global piecewise/reflected future causal continuation `radial_global_axis_continuation` across isolated `r = 0` crossings on `[s₀, ∞)`. |
| `Papers.arxiv_2404_19493.GeodesicCompleteness` | `future_causal_geodesic_completeness` (global future extension and reflected center-crossing continuation preserving causal norm and `geoK` across isolated `r = 0` crossings). |
| `Papers.arxiv_2404_19493.MetricEstimates` | A priori two-regime radial deviation bounds, uniform lower bounds `estK`, and second radial derivative estimate on `metricQ`. |
| `Papers.arxiv_2404_19493.IncomingCharacteristics` | Global incoming radial null characteristic flow `incomingChar`, lower bounds, flow identity, and exact `r₁`-/`u₁`-partial derivatives. |
| `Papers.arxiv_2404_19493.LinearizedStep` | Existence and uniqueness of `IsLinearizedStep` via characteristic integration and the radial derivative transport equation. |
| `Papers.arxiv_2404_19493.MainEstimates` | Weighted `Y`- and `X`-norm estimates for a single linearized step, proving `lemma_2_1` (Lemma 2.1). |
| `Papers.arxiv_2404_19493.ContractionConstants` | Explicit contraction constants, `contractionFactor` (`F(x)`), barrier function `barrierPhi` (`Φ(x)`), and threshold `xTilde`. |
| `Papers.arxiv_2404_19493.MetricDifferenceEstimates` | Weighted `Y`-norm difference estimates for `radialAvg`, `metricG`, and `metricQ` across iterates. |
| `Papers.arxiv_2404_19493.ContractionEstimate` | Linearized difference transport equation and contraction inequality `lemma_3_1` (Lemma 3.1). |
| `Papers.arxiv_2404_19493.IterationAndEquicontinuity` | Iteration sequence `linearizedIterSeq`, `Y`-Cauchy convergence to `iterLimit`, third radial derivative bound on `metricQ`, and equicontinuity of `{h_n}`. |
| `Papers.arxiv_2404_19493.DerivativePerturbations` | Characteristic perturbation ODE (3.12) and `A₁`, `A₂`, `A₄` derivative perturbation estimates. |
| `Papers.arxiv_2404_19493.DerivativeEquicontinuity` | Uniform equicontinuity of radial derivatives `{∂_r h_n}` and full statement of `lemma_3_2` (Lemma 3.2). |
| `Papers.arxiv_2404_19493.GlobalExistence` | Unit-scale global classical existence `unitScale_global_existence` and `unitScale_global_existence_of_lt` via sequential Arzelà–Ascoli and dominated convergence. |
| `Papers.arxiv_2404_19493.UniquenessAndScaling` | Difference transport uniqueness `global_uniqueness_inSpaceX` and scaling group invariance `rescaleInit`/`rescaleSol`. |
| `Papers.arxiv_2404_19493.MainTheorem` | `theorem_1_1`, `theorem_1_1_full_system` (Theorem 1.1), `theorem_1_1_sample_witness`, and the scale-dependent decay counterexamples. |

## Source Results to Lean Declarations

| Source item (`sesf-lz241221-final.tex`) | Lean declarations (`Papers.arxiv_2404_19493.*`) |
|:--- |:--- |
| Theorem 1.1 (lines 290–306, proof lines 834–892) | `smallDataDelta`, `theorem_1_1`, `theorem_1_1_full_system`, `theorem_1_1_sample_witness`, `counterexample_decay_const_depends_on_scale`, `counterexample_deriv_decay_const_depends_on_scale` |
| Lemma 2.1 (lines 329–339, proof lines 340–533) | `lemma_2_1`, `lemma_2_1_of_le_one`, `linearizedStep_yPointwise_le`, `linearizedStep_deriv_r_le` |
| Lemma 3.1 (lines 547–556, proof lines 557–658) | `lemma_3_1`, `lemma_3_1_bound`, `linearizedStep_diff_eq` |
| Lemma 3.2 (lines 661–667, proof lines 668–832) | `lemma_3_2`, `equicontinuousOn_linearizedIterSeq`, `equicontinuousOn_derivWithin_linearizedIterSeq` |
