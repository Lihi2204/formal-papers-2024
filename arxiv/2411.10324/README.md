# One-Dimensional Inelastic Collapse of Four Particles (`arXiv:2411.10324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, asymmetric collision patterns (`ababcb` and `abcab`), and spherical billiard reduction in Théophile Dolmaire and Eleni Hübner-Rosenau, *"One-dimensional inelastic collapse of four particles: asymmetric collision sequences and spherical billiard reduction"*, `arXiv:2411.10324` (published in *Nonlinearity*, DOI `10.1088/1361-6544/adc9ee`).

## Source & Attribution

- **Title**: *One-dimensional inelastic collapse of four particles: asymmetric collision sequences and spherical billiard reduction*
- **Author(s)**: Théophile Dolmaire, Eleni Hübner-Rosenau
- **Copyright**: Copyright © 2025 Théophile Dolmaire, Eleni Hübner-Rosenau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10324 (`arXiv:2411.10324v1`); DOI: https://doi.org/10.1088/1361-6544/adc9ee; Nonlinearity (Rank #70)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized statement and proof in `Papers.arxiv_2411_10324` holds unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `sorry`.
- **Sections 2–4 (analytical model, asymmetric patterns, and spherical reduction)**: All definitions, propositions, theorems, corollaries, and analytical remarks in `main.tex` and `asymmetric_patterns_eleni.tex` are formalized inside `namespace Papers.arxiv_2411_10324`, including `THEORPatteAsyme`, the `(ab)^3(cb)^3` threshold coincidence remark, the `abcab` self-similar infeasibility remark, `THEORSpherical_Reduc`, `REMARInfinitely_ManyColli`, trigonometric and vectorial trilinear updates, `PROPOImposSeqACA_CAC`, and `COROLDescrColliPatte`.
- **Section 5 (numerical simulations)**: Analytical restitution thresholds cited in Section 5 (`threeBallCritR = 7 - 4√3`, `cipraMaxR2`–`cipraMaxR6`, `cipraExistR`, their strict ordering, and vanishing of `(B * A)^n` entry `(1, 0)` for `n = 2, ..., 6`) are proved in `PatternAbabcb/CipraThresholds.lean`. The floating-point numerical bifurcation experiments and `ω`-limit set plots (Section 5, Figures 5–11) are empirical visualizations rather than formal mathematical claims and are not represented as theorems.
- Five localized expression/proof discrepancies in the compiled LaTeX source (all leaving the main theorems intact under natural repaired displays/projections) are documented with Lean counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

- **`Papers/arxiv_2411_10324.lean`** (`Papers.arxiv_2411_10324`): Top-level module re-exporting all submodules.
- **`Papers/arxiv_2411_10324/Model.lean`**: Four-particle absolute and relative coordinates (`EuclideanSpace ℝ (Fin 3)`), collision matrices `A`, `B`, `C`, Euclidean 3D cross product, collision steps (`IsCollisionStep`, `IsBinaryCollisionStep`), `HasInelasticCollapse`, `GeneratesCollisionPattern`, `IsEventuallyPeriodicPattern`, scaling invariance, and non-vacuity witnesses.
- **`Papers/arxiv_2411_10324/PatternAbabcb/Certificates.lean`**: Radical thresholds (`5 - 2√6`, `(7 - 2√10)/3`, `cipraExistR`), Sturm root isolation, rational enclosures, and polynomial positivity certificates on `(0, 1)`.
- **`Papers/arxiv_2411_10324/PatternAbabcb/Algebra.lean`**: Return matrix `M = B C B A B A`, characteristic polynomial discriminant, full real-spectrum classification (`ababcbLowerLam`, `ababcbMiddleLam`, `ababcbUpperLam`), branch continuity, and eigenvector formulas.
- **`Papers/arxiv_2411_10324/PatternAbabcb/Homography.lean`**: Homography coefficients `(a, b, c, d)`, Möbius derivative identities, Sylvester resultants (`3 × 3`, `4 × 4`, `5 × 5`), and fixed-point elimination cubic `ababcbFixedPtK`.
- **`Papers/arxiv_2411_10324/PatternAbabcb/Trajectory.lean` & `Identities.lean` & `Continuity.lean`**: Six-step trajectory evaluation, eigenvalue swap `μ = p_1(t_6)`, intermediate contact positivity, subcritical sign propagation across `(0, 5 - 2√6)`, and infeasibility on `[5 - 2√6, 1)`.
- **`Papers/arxiv_2411_10324/PatternAbabcb.lean`**: Proof of `THEORPatteAsyme` (`ababcb_selfSimilar_iff_lt_critR`, `isAbabcbSelfSimilarData_iff_branches`, `ababcb_upper_branch_collapse`, `ababcb_lower_branch_diverges`, `ababcb_upper_branch_repelling_instability`, `ababcb_lower_branch_velocity_instability`) and Section 3 errata counterexamples.
- **`Papers/arxiv_2411_10324/PatternAbabcb/CipraThresholds.lean`**: Cipra et al. threshold inequalities and `(ab)^3(cb)^3` critical threshold coincidence at `5 - 2√6`.
- **`Papers/arxiv_2411_10324/PatternAbabcb/AbcabSpectrum.lean` & `AbcabTrajectory.lean` & `AbcabInfeasibility.lean`**: Five-step `abcab` return matrix `B A C B A`, fixed-point elimination, strict collision ordering failure (`t_a < t_c` in `abcab_selfSimilar_collision_a_before_c`), and global nonexistence of self-similar `abcab` initial data on `(0, 1)` (`not_isAbcabSelfSimilarData`).
- **`Papers/arxiv_2411_10324/SphericalReduction/PlaneAndCoordinates.lean`**: Conserved-plane spherical billiard reduction (`spherical_billiard_reduction`), spherical tangent frame `(sphPos, sphTanE1, sphTanE2, sphVel)`, and binary step reduction.
- **`Papers/arxiv_2411_10324/SphericalReduction/TrigonometricMap.lean`**: Six-branch trigonometric spherical map (`sphTrigPos`, `sphTrigVel`, `sphTrigStep`), corrected vectorial trilinear updates (`trilinear_ab_aligned`, `trilinear_ac_aligned`), `e_y` misprint counterexample, and cross-product non-associativity witnesses.
- **`Papers/arxiv_2411_10324/SphericalReduction/OrbitsAndBlocks.lean`**: Corner-avoiding `SphericalOrbit` matching physical prefixes (`sphericalOrbit_from_physical_binary`), impossibility of `aca`/`cac` (`impos_aca_spherical`, `impos_cac_spherical`), infinite `b` recurrence (`infinite_b_collisions`), and 4-block decomposition into `ab`, `cb`, `acb`, `cab` (`fourBlock_decomposition`).
- **Supporting shared prerequisites**: `PaperLib.Algebra.Polynomial.SturmInterval`, `PaperLib.Algebra.Polynomial.RealCubic`, and `TauCeti.LinearAlgebra.CrossProduct`.

## Formalization Notes

Source: Théophile Dolmaire & Eleni Hübner-Rosenau, *"One-dimensional inelastic collapse of four particles: asymmetric collision sequences and spherical billiard reduction"* (`arXiv:2411.10324`, DOI `10.1088/1361-6544/adc9ee`), compiled source files `main.tex` and `asymmetric_patterns_eleni.tex`.

All items below are localized discrepancies in intermediate computations, displays, or proof arguments whose main theorems hold as stated (or under the natural corrected display formula) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Sign of `c(r, λ)` for `r > 5 - 2√6`** (`asymmetric_patterns_eleni.tex:240`, `arXiv:2411.10324`):
   - *Source text*: In Step 2.3 of the proof of `\label{THEORPatteAsyme}`, the text prints `"c > 0 for r < 5 - 2√6 and c > 0 for r > 5 - 2√6"`.
   - *Discrepancy*: Since `c = 16 (r - 1)^2 (r + 1)^2 (r^2 - 10 r + 1) λ` and `λ > 0` while `r^2 - 10 r + 1 < 0` on `(5 - 2√6, 1)`, one actually has `c < 0` for `r ∈ (5 - 2√6, 1)` (as used correctly in Step 2.4 at `asymmetric_patterns_eleni.tex:243`).
   - *Formal witness*: `Papers.arxiv_2411_10324.ababcbC_neg_at_half_counterexample` (`Papers/arxiv_2411_10324/PatternAbabcb.lean`) proves `1 / 2 ∈ Set.Ioo ababcbCritR 1`, `0 < ababcbUpperLam (1 / 2)`, and `ababcbC (1 / 2) (ababcbUpperLam (1 / 2)) < 0`.

2. **Homography stability multiplier `q` is `f'(x_+)⁻¹` rather than `f'(x_+)`** (`asymmetric_patterns_eleni.tex:300–313`, `arXiv:2411.10324`):
   - *Source text*: In Step 4 of `\label{THEORPatteAsyme}`, the text defines
     `q = (c x_+ + d) / (c x_- + d) = (a + d + √((a - d)^2 + 4bc)) / (a + d - √((a - d)^2 + 4bc))`
     and writes that `x_+` is stable if `|q| < 1` and unstable if `|q| > 1`, asserting `|q| > 1` on the upper branch and `|q| < 1` on the lower branch for `r ∈ (0, 5 - 2√6)`.
   - *Discrepancy*: For the homography `f(x) = (a x + b) / (c x + d)`, the derivative at `x_+` is `f'(x_+) = (a d - b c) / (c x_+ + d)^2 = (c x_- + d) / (c x_+ + d) = q⁻¹` (`Papers.arxiv_2411_10324.deriv_eq_q_inv`). Consequently, the sign of `|q| - 1` is inverted: on `(0, 5 - 2√6)`, `0 < q < 1 < f'(x_+)` on the upper branch (repelling in `f`) and `0 < f'(x_+) < 1 < q` on the lower branch (contracting in `f`, though unstable in velocity).
   - *Formal witness and proof*: `Papers.arxiv_2411_10324.ababcb_q_multiplier_reciprocal_erratum` and `Papers.arxiv_2411_10324.ababcb_upper_branch_repelling_instability` (`Papers/arxiv_2411_10324/PatternAbabcb.lean`).

3. **Criterion for `q = 1` and vanishing of `d² + 4bc` below `5 - 2√6`** (`asymmetric_patterns_eleni.tex:303`, `arXiv:2411.10324`):
   - *Source text*: Step 4 states `"The case q = 1 corresponds to d^2 + 4bc = 0, which does not happen below r = 5 - 2√6 by Step 2."`
   - *Discrepancy*: From `q = (a + d + √((a - d)^2 + 4bc)) / (a + d - √((a - d)^2 + 4bc))`, `q = 1` occurs when `(a - d)^2 + 4bc = 0` (when `a + d ≠ 0`), not `d^2 + 4bc = 0`. Moreover, `d^2 + 4bc = 0` does occur on the middle eigenvalue branch for a value `r ∈ (98/1000, 100/1000) ⊂ (0, 5 - 2√6)` where `(a - d)^2 + 4bc > 0` (and hence `q ≠ 1`).
   - *Formal witness*: `Papers.arxiv_2411_10324.ababcb_q_eq_one_criterion_counterexample` (`Papers/arxiv_2411_10324/PatternAbabcb.lean`).

4. **Misprinted `e_y` in the `a → c` vectorial trilinear update display** (`main.tex:798`, `arXiv:2411.10324`):
   - *Source text*: In the `a → c` case (`\varphi ∈ (\pi/2, \pi)`), the display at `main.tex:798` writes `\widetilde{u}(1) = [u(0) \wedge e_y] \wedge [C(u(0) \wedge [e_x \wedge u(0)])]`.
   - *Discrepancy*: As derived at `main.tex:778–781`, the `a → c` case intersects `\mathcal{P}(0)` with `z = 0`, requiring `u(0) \wedge e_z` rather than `u(0) \wedge e_y`. Using `u(0) \wedge e_y` yields a non-collinear vector whose third coordinate is strictly negative.
   - *Formal witness and repair*: `Papers.arxiv_2411_10324.trilinear_ac_wrong_eY_counterexample` (witness at `r = 1/2, θ = π/4, φ = 3π/4`) and `Papers.arxiv_2411_10324.trilinear_ac_aligned` (`Papers/arxiv_2411_10324/SphericalReduction/TrigonometricMap.lean`).

5. **Projection subspace in the proof of `\label{PROPOImposSeqACA_CAC}`** (`main.tex:834,841–850`, `arXiv:2411.10324`):
   - *Source text*: In proving that `\mathfrak{aca}` cannot occur, lines 834 and 841–850 write `C q(k) - (C q(k) \cdot p(k)) p(k)`, subtracting the component along `p(k)` rather than `p(k+1)` as specified in Section 4.2.1 (`main.tex:716`).
   - *Discrepancy*: Subtracting `(C q(k) \cdot p(k)) p(k)` fails to project `C q(k)` onto `p(k+1)^\perp` in general, even though the stated proposition itself holds.
   - *Formal witness and verified proof*: `Papers.arxiv_2411_10324.exists_aca_prevNormal_proj_not_orthog` (witness at `r = 1/2, θ = π/4, φ = 3π/4`), together with `Papers.arxiv_2411_10324.impos_aca_step` and `Papers.arxiv_2411_10324.impos_aca_spherical` using the `p(k+1)^\perp` projection (`Papers/arxiv_2411_10324/SphericalReduction/OrbitsAndBlocks.lean`).
