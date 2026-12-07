# Formalization of *Chirality Effects in Molecular Chainmail* (`arXiv:2406.13590v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, geometric models,
curvature derivations, asymptotic error bounds, and combinatorial/convex-geometric ropelength bounds
from Alexander R. Klotz, Caleb J. Anderson, and Michael S. Dimitriyev, *"Chirality Effects in
Molecular Chainmail"* (`arXiv:2406.13590v1`, *Soft Matter*, 2024, 20, 7044–7058). All results are
formalized inside `namespace Papers.arxiv_2406_13590`, exported via
[`Papers/arxiv-2406.13590.lean`](Papers/arxiv_2406_13590/), and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or
conjectures.

Two minor local statement discrepancies in the compiled source text—the transpose/sign convention in
Eq. (9) (`eq:circuit_commutator_result`) and the unbound summation index `r*_{j,2}` in Eq. (14)
(`main.tex:435`)—are formally disproved under standard Lean axioms and cleanly repaired; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Chirality Effects in Molecular Chainmail*
- **Author(s)**: Alexander R. Klotz, Caleb J. Anderson, Michael S. Dimitriyev
- **Copyright**: Copyright © 2024 Alexander R. Klotz, Caleb J. Anderson, Michael S. Dimitriyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13590 (`arXiv:2406.13590v1`); DOI: https://doi.org/10.1039/D4SM00729H; Soft Matter, 2024,20, 7044-7058
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Sections 1–3.1, the empirical simulation/Ridgerunner data and Table 1 exponents in Section 3.2, and
the simulation plots in the first Appendix describe molecular dynamics (LAMMPS) and polygonal
tightening experiments rather than analytical proofs; all mathematical definitions, exact identities,
curvature/holonomy derivations, asymptotic Taylor estimates, and ropelength lower-bound theorems
across the paper and its three appendices are formalized under standard Lean axioms across five
paper modules supported by [`PlanarPerimeter.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/MixedVolume/PlanarPerimeter.lean):

1. **Discrete Affine Connection & Plaquette Transport** ([`DiscreteConnection.lean`](Papers/arxiv_2406_13590/DiscreteConnection.lean)):
   - Connection matrices `connectionR1` and `connectionR2` (`eq:affine_connection_1` Eq. (17),
     `eq:affine_connection_2` Eq. (18)), coordinate-axis rotation factorizations, orthogonality, and
     `SO(3)` membership (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`).
   - Infinitesimal generators `genA1`, `genA2` in `LieAlgebra.Orthogonal.so (Fin 3) ℝ` (Eq. (19)),
     exact cross-product identifications via `TauCeti.crossProductMatrix` and `TauCeti.soThreeEquiv`,
     and exact Lie brackets `[A₂, A₁]` and `[A₁, A₂]`.
   - Four-step plaquette transport `frameStep0..4`, circuit holonomy `circuitHolonomy`, ring-center
     non-closure vector `nonClosureVector` (Eq. (7) / `eq:ring_centers`), exact `θ ↦ -θ` reflection
     parity (`altNonClosureNormSq_neg_left`, `nonAltNonClosureNormSq_neg_left`), and uniform scalar
     trigonometric Taylor bounds (via `Real.abs_sub_sin_le` and `TauCeti.abs_sub_taylorWithinEval_le`).
2. **Holonomy Commutator, Discrete Curvature & Gauss Map** ([`HolonomyCurvature.lean`](Papers/arxiv_2406_13590/HolonomyCurvature.lean)):
   - Entrywise quadratic and `O(t²)` linearization (`connectionR1_sub_linear_le`,
     `connectionR2_sub_linear_le`, `connectionR1_sub_linear_isBigO`, `connectionR2_sub_linear_isBigO`).
   - Entrywise `O(r³)` and `O(t³)` commutator expansions against `commutatorHolonomyApprox = 1 + [A₂, A₁]`
     (Eq. (20)) for `circuitHolonomy` and against `displayedEq9Matrix = 1 + [A₁, A₂]` for
     `(circuitHolonomy)ᵀ`.
   - Standard-Lean-axioms disproofs (`eq_circuit_commutator_literal_ne`,
     `circuitHolonomy_ne_displayedEq9Matrix_witness`,
     `circuitHolonomy_sub_displayedEq9Matrix_not_isLittleO`) for Eq. (9).
   - Discrete Gaussian curvature `nonAltGaussCurvature = -ψ² / R² < 0` (Eq. (10)) and
     `altGaussCurvature = 7ψ² / (2R²) > 0` (Eq. (11)), discrete mean curvature
     `altMeanCurvature = ±√(5/2) ψ / R`, and Gauss map normal non-closure (`frameNormal_step4_nonAlt_ne`,
     `frameNormal_step4_alt_ne`, `frameNormal_step4_half_pi_div_ten_ne`).
   - Projected Gauss map signed double area `gaussMapProjectedDoubleArea` (`Fig. 9(g)–(h)`): exact
     non-alternating clockwise formula `-(sin ψ)² (1 + cos ψ) < 0` (`gaussMapProjectedDoubleArea_nonAlt_neg`),
     unconditional alternating counterclockwise positivity (`gaussMapProjectedDoubleArea_alt_pos`,
     incl. `(1/2, π/10)` and `(θ*(π/10), π/10)`), and `O(r³)` / `O(t³)` agreement with
     `2 (θ₁ θ₂ + ψ₁ ψ₂)`.
3. **Quartic Non-Closure Asymptotics & Optimal Bend Angle** ([`NonClosureAsymptotics.lean`](Papers/arxiv_2406_13590/NonClosureAsymptotics.lean)):
   - Exact reductions of `altNonClosureNormSq` and `nonAltNonClosureNormSq` to polynomials in
     `1 - cos θ` and `1 - cos ψ`.
   - Exact quartic minimizers `θ* = ±√(5/2) ψ` for alternating sheets (`altQuarticDelta_eq_iff`,
     `altQuarticApprox_at_optimal = 4ψ² - (95/24)ψ⁴`, Eq. (8)) and `θ = 0` for non-alternating
     sheets (`nonAltQuarticApprox_eq_iff = (1/2)ψ⁴`).
   - Rigorous `O((|θ| + |ψ|)⁶)` and factored `O(θ²(θ² + ψ²)²)` Taylor error bounds.
   - True-function qualitative and global-minimality theorems (`altNonClosureNormSq_optimal_lt_zero`,
     `nonAltNonClosureNormSq_lt_altNonClosureNormSq`, `nonAltNonClosureNormSq_zero_le_of_abs_le`,
     `nonAltNonClosureNormSq_zero_lt_of_abs_le` on `|θ| ≤ π/2, |ψ| ≤ π/6`), plus explicit numerical
     verification at `ψ = π / 10`, `θ = 0.513` (`altNonClosureNormSq_pi_div_ten_lt`,
     `nonAltNonClosureNormSq_pi_div_ten_lt_alt`).
4. **Gyration Tensor & Monge Quadric Surface Fitting** ([`QuadricSurfaceAndGyration.lean`](Papers/arxiv_2406_13590/QuadricSurfaceAndGyration.lean)):
   - Center of mass `gyrationCenter` and gyration tensor `gyrationTensor` (Eq. (6) / `eq:gyration`):
     translation invariance, symmetry, positive semidefiniteness (`Matrix.PosSemidef`), nonnegative
     eigenvalues (`Matrix.IsHermitian.eigenvalues`), trace-radius identity, and existence of an
     ordered right-handed orthonormal eigenframe (`gyrationTensor_exists_eigenframe`).
   - Monge quadric surface `quadricPatch` parameterized via `ParametricSurface` (Eqs. (12)–(13)):
     exact first fundamental form, global regularity (`normalCross ≠ 0`), Gaussian curvature
     `det C / (1 + ‖B + Cp‖²)²` (Eq. (15)), and mean curvature (Eq. (16)) for any right-handed
     orthonormal frame, specializing at `0` to the Appendix formulas (`quadricPatch_gaussCurvature_zero`,
     `quadricPatch_meanCurvature_zero`).
   - Curvature-ratio benchmarks (`main.tex:265`): umbilical sphere `K / H² = 1`
     (`quadricPatch_umbilic_gauss_div_mean_sq`), symmetric minimal saddle `H = 0 ∧ K < 0` and
     `K / H² → -∞` divergence (`quadricPatch_minimal_saddle_mean_zero_gauss_neg`,
     `quadricPatch_saddle_ratio_tendsto_atBot`), and parabolic `K / H² = 0`
     (`quadricPatch_parabolic_gauss_zero`).
   - Least-squares residual functional `quadricResidual` (Eq. (14), with disproof
     `quadricResidual_misindexed_ne_zero` of the literal `r*_{j,2}` index typo) and concrete
     non-degenerate 4-point saddle/bowl witnesses (`saddleCloud`).
5. **Square-Grid & Polycatenane Ropelength Lower Bounds** ([`RopelengthBounds.lean`](Papers/arxiv_2406_13590/RopelengthBounds.lean)):
   - Exact valence partition of an `L × L` square lattice (`2 ≤ L`): `4` divalent corners,
     `4(L - 2)` trivalent edges, and `(L - 2)²` tetravalent interior rings (`card_valence_two`,
     `card_valence_three`, `card_valence_four`, `card_valence_partition`).
   - Geometric lower bounds and exact attainment bridged to `ConvexBody.planarPerimeter`, Steiner's
     parallel-body formula, and `1`-dimensional Euclidean Hausdorff measure `μHE[1]` from
     `PaperLib.Geometry.Convex.MixedVolume.PlanarPerimeter` (`outerParallelConvexLength_eq_planarPerimeter`,
     `idealLinkRopelength_le_planarPerimeter_add_two_unitBall`,
     `idealLinkRopelength_le_hausdorffMeasure_frontier_add_two_unitBall`,
     `idealLinkRopelength_{two,three,four}_attained`,
     `squareGridRopelengthBound_le_sum_{planarPerimeter,hausdorffMeasure}`,
     `squareGridRopelengthBound_attained`).
   - Closed-form lattice bound `squareGridRopelengthBound_eq = 4π L² + 8L(L - 1)`, numerical
     verifications for `L = 3, 4, 5` (`~161.1`, `~297.1`, `~474.2`), and Appendix polycatenane
     untwisted ropelength attainment (`untwistedPolycatenaneRopelength_attained`), twist degree
     `N_tw / (M / 2) ∈ [0, 1]`, and strictly decreasing maximal excess envelope `1 + 2 / M`.

## Formalization Notes

Two local discrepancies in `main.tex` are logged with formal
disproofs and sharp repairs in [Formalization Notes](#formalization-notes):

1. Eq. (9) (`eq:circuit_commutator_result`, `main.tex:348–354`) prints the transpose
   `1 + [A₁, A₂]` approximating `(circuitHolonomy)ᵀ` rather than `1 + [A₂, A₁]` approximating
   `circuitHolonomy` (failing both equality and `o(t²)` small-angle agreement).
2. Eq. (14) (`main.tex:435`) prints a free summation-outside index `r*_{j,2}` instead of `r*_{i,2}`.

This document records two minor statement discrepancies identified during the formalization of
Alexander R. Klotz, Caleb J. Anderson, and Michael S. Dimitriyev, *"Chirality Effects in Molecular
Chainmail"* (`main.tex`, `arXiv:2406.13590v1`; *Soft Matter*, 2024,
20, 7044–7058, DOI `10.1039/D4SM00729H`). Both discrepancies are local and cleanly repaired so that
all downstream geometric and asymptotic conclusions hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Matrix Transpose / Sign Convention in Eq. (9) (`eq:circuit_commutator_result`)

- **Source location**: `main.tex:346–354` (Eq. (9),
  `eq:circuit_commutator_result`) and Appendix `"Discrete affine connection"`
  (`main.tex:449–515`, `arXiv:2406.13590v1`).
- **Discrepancy**: In `main.tex:346` and `main.tex:510–512`, the holonomy around a counterclockwise
  lattice plaquette is defined as
  `R_square = R_2⁻¹ R_1⁻¹ R_2 R_1` and approximated by `I + [A_2, A_1]`, where
  `[A_2, A_1] = A_2 A_1 - A_1 A_2` and `A_1, A_2` are defined in Eq. (19) (`main.tex:497–508`).
  Direct matrix multiplication gives
  `([A_2, A_1])_{0,1} = +(θ_1 θ_2 + ψ_1 ψ_2)` and `([A_2, A_1])_{1,0} = -(θ_1 θ_2 + ψ_1 ψ_2)`.
  However, the explicit `3 × 3` matrix printed in Eq. (9) (`main.tex:348–354`) swaps the signs of
  those two entries, printing `I + [A_1, A_2] = (I + [A_2, A_1])ᵀ` (approximating the transposed
  active frame-rotation matrix `R_squareᵀ` rather than `R_square` itself).
- **Formal disproofs (under standard Lean axioms)**:
  - `Papers.arxiv_2406_13590.eq_circuit_commutator_literal_ne` proves that
    `commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ ≠ displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂` whenever
    `θ₁ * θ₂ + ψ₁ * ψ₂ ≠ 0`.
  - `Papers.arxiv_2406_13590.circuitHolonomy_ne_displayedEq9Matrix_witness` proves the concrete
    non-equality
    `circuitHolonomy (1 / 1000) 0 (1 / 1000) 0 ≠ displayedEq9Matrix (1 / 1000) 0 (1 / 1000) 0`.
  - `Papers.arxiv_2406_13590.circuitHolonomy_sub_displayedEq9Matrix_not_isLittleO` proves that
    along `(t θ₁, t ψ₁, t θ₂, t ψ₂)` as `t → 0`, `(circuitHolonomy - displayedEq9Matrix) 0 1` is
    not even `o(t²)` whenever `θ₁ * θ₂ + ψ₁ * ψ₂ ≠ 0`.
- **Sharp repair**:
  - `Papers.arxiv_2406_13590.circuitHolonomy_sub_commutatorHolonomyApprox_le` and
    `Papers.arxiv_2406_13590.circuitHolonomy_sub_commutatorHolonomyApprox_isBigO` prove that
    `circuitHolonomy` agrees with `commutatorHolonomyApprox = 1 + [A_2, A_1]` up to `O(r³)` / `O(t³)`.
  - `Papers.arxiv_2406_13590.circuitHolonomy_transpose_approx_eq9` and
    `Papers.arxiv_2406_13590.circuitHolonomy_transpose_sub_displayedEq9Matrix_isBigO` prove that
    `(circuitHolonomy)ᵀ` agrees with `displayedEq9Matrix` up to `O(r³)` / `O(t³)`.
  - Because transposing reverses only the sign convention of the in-plane holonomy rotation angle
    without changing `θ₁ θ₂ + ψ₁ ψ₂`, all downstream discrete Gaussian and mean curvature formulas
    (`nonAltGaussCurvature`, `altGaussCurvature`, `altMeanCurvature`) and Gauss map orientation /
    non-closure theorems remain unaffected.

---

### 2. Free Summation Index Typo in the Monge Quadric Residual Functional (Eq. (14))

- **Source location**: `main.tex:434–436` (Eq. (14), line 435;
  `Appendix: Quadric surface fitting`, `main.tex:420–446`, `arXiv:2406.13590v1`).
- **Discrepancy**: Line 435 prints the least-squares residual functional as
  `I[A_0, B, C] = (1 / M) ∑_{i=1}^M (r*_{i,3} - ζ(r*_{i,1}, r*_{j,2}))²`, where the second
  coordinate argument of `ζ` carries an unbound index `j` instead of the summation index `i`.
- **Formal disproof (under standard Lean axioms)**:
  - `Papers.arxiv_2406_13590.gyrationTensor_saddleCloud_posDef` establishes that the 4-point
    configuration `saddleCloud` lying on `z = (1/2)(x² - y²)` is non-degenerate (strictly
    positive definite `3 × 3` gyration tensor).
  - `Papers.arxiv_2406_13590.quadricResidual_saddleCloud_zero` proves that the properly indexed
    residual `quadricResidual` vanishes identically on `saddleCloud`.
  - `Papers.arxiv_2406_13590.quadricResidual_misindexed_ne_zero` proves that for every fixed
    `j : Fin 4`, replacing `r*_{i,2}` with `r*_{j,2}` yields a strictly nonzero residual on
    `saddleCloud`.
- **Repair**: `Papers.arxiv_2406_13590.quadricResidual` evaluates `ζ` at `(r*_{i,1}, r*_{i,2})` for
  each ring `i`.
