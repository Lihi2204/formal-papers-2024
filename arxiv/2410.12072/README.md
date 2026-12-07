# Formalization of `arXiv:2410.12072`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor proof and statement discrepancies identified during the formalization of Luca Tanganelli Castrillón, *An improved stability result for Grünbaum's inequality*, `arXiv:2410.12072` (DOI `10.1007/s12220-025-02079-0`, source file `main.tex`).

### 1. Translation sign in Step 2 of Lemma `\ref{intxf}`

- **Source location**: `main.tex`, Section 2, Lemma `\ref{intxf}`, Step 2 (line 160).
- **Note**: To reduce the sign-change threshold `w` to `0`, the proof writes
  $$\int x f(x)\,\mathrm{d}x = \int (x - w) f(x - w)\,\mathrm{d}x = \int x f(x - w)\,\mathrm{d}x - w \int f\,\mathrm{d}x = \int x f(x - w)\,\mathrm{d}x.$$
  In the lemma's convention (`f(x) ≤ 0` for `x < w` and `f(x) ≥ 0` for `x > w`), replacing `x` by `x - w` places the sign-change point of `x ↦ f(x - w)` at `x = 2w` rather than `0`. Moreover, for the change of variable `y = x - w`, one has `x = y + w`, so `(x - w) f(x - w)` equals `y f(y)` rather than translating `f` by `-w` in the same direction. The intended shift is `x ↦ f(x + w)`.
- **Lean counterexample**: `Papers.arxiv_2410_12072.not_sign_change_sub_shift_erratumStepFunc` in `Papers/arxiv_2410_12072/OneDimIntegral.lean`. Taking `w = 1` and `erratumStepFunc` equal to `-1` on `(-1, 1)`, `1` on `(1, 3]`, and `0` elsewhere (which satisfies all hypotheses of Lemma `\ref{intxf}` with `∫ erratumStepFunc = 0` and `|erratumStepFunc| ≤ 1`), at `x = 1 / 2 > 0` one has `erratumStepFunc (1 / 2 - 1) = -1 < 0`.
- **Amended formalization**: `Papers.arxiv_2410_12072.sign_change_add_shift`, `Papers.arxiv_2410_12072.integral_mul_add_shift`, and `Papers.arxiv_2410_12072.integral_abs_le_two_sqrt_mul_integral_mul` (`Papers/arxiv_2410_12072/OneDimIntegral.lean`).

### 2. Closed upper crossing interval in Proposition `\ref{aborder}`

- **Source location**: `main.tex`, Section 2, Proposition `\ref{aborder}` (lines 262 and 267).
- **Note**: Proposition `\ref{aborder}` asserts the existence of `v ∈ (0, b]` such that `g(x) ≥ c(x)` for all `x ∈ [0, v]` and `g(x) ≤ c(x)` for all `x ∈ [v, b]`, after observing that `{x ∈ [0, b] : g(x) ≥ c(x)}` has the form `[0, v]`. When `K` has a flat positive-measure top face `{b} × K_b` satisfying `g(b) > c(b)`, one has `g(x) > c(x)` on `(0, b]`, forcing `v = b`; then `b ∈ [v, b]`, yet `g(b) > c(b)`. The upper crossing condition holds on the half-open interval `(v, b]` (equivalently on `[v, b]` only under strict/equal crossing at `v`, which fails when `v = b` and `g(b) > c(b)`).
- **Lean counterexample**: `Papers.arxiv_2410_12072.not_exists_closed_crossing_symmHalfCube2` in `Papers/arxiv_2410_12072/ComparisonModel.lean`, constructed on the normalized 2D square `symmHalfCube2 = [-1/2, 1/2]^2` along `e₀Two` (`isNormalizedBody_symmHalfCube2`, satisfying all standing hypotheses `(H1)`–`(H4)`), where `b = 1 / 2`, `b' = 1`, `g(x) = 1`, and `c(x) = 1 - x`, so `g(1 / 2) = 1 > 1 / 2 = c(1 / 2)`.
- **Amended formalization**: `Papers.arxiv_2410_12072.IsNormalizedBody.exists_crossing_sectionRad_modelRad` (`Papers/arxiv_2410_12072/ComparisonModel.lean`), stating `g ≤ c` on `Ioc v (supportMax e K)` = `(v, b]`. Notice that the right-endpoint difference `(v, b]` suffices everywhere downstream (including in Section 3's sign splitting), since `{v}` has Lebesgue measure zero.

### 3. Auxiliary point `Q` in Section 3 containment proof

- **Source location**: `main.tex`, Section 3, proof of Proposition (`|K Δ C| = ∫ |g^{n-1} - s^{n-1}|`), line 424.
- **Note**: To show `K ∩ ([a', 0] × ℝ^{n-1}) ⊆ C`, the proof takes `P = (x, y) ∈ K ∩ ([a', 0] × ℝ^{n-1})`, defines
  $$Q := \frac{b'}{b' - x} P + \frac{-x}{b' - x} S,$$
  states `Q ∈ {0} × K_0 = {0} × C_0 ⊂ C`, and concludes that `P` lies on the line `(SQ)` with `S, Q ∈ C` and `a' ≤ x ≤ b`, hence `P ∈ C`. Because `S = (b, β)` has first coordinate `b` rather than `b'`, the first coordinate of `(b' / (b' - x)) P + (-x / (b' - x)) S` is `x (b' - b) / (b' - x)`, which is nonzero whenever `b' ≠ b` and `x ≠ 0`; hence `Q ∉ {0} × K_0`. Replacing `b'` by `b` in the definition of `Q`, namely `Q := (b / (b - x)) P + (-x / (b - x)) S`, places `Q` in `{0} × K_0 = {0} × C_0`, after which the affine-line `(SQ)` argument with `a' ≤ x ≤ b` holds directly (in coordinates, `y = β + ((b - x) / b) (y_Q - β)` matches the cone slice `C_x = β + ((b - x) / b)(K_0 - β)`).
- **Lean counterexample**: `Papers.arxiv_2410_12072.erratum_comparison_point_bprime_not_zero_slice` in `Papers/arxiv_2410_12072/ComparisonCone.lean`, constructed on the normalized body `symmHalfCube2` at `P = (-1 / 4) • e₀Two`, `β = 0`, `S = (1 / 2) • e₀Two` (`b = 1 / 2`, `b' = 1`), verifying `⟪e₀Two, Q'⟫ = -1 / 10 ≠ 0` while `⟪e₀Two, Q⟫ = 0` for the repaired `Q`.
- **Amended formalization**: `Papers.arxiv_2410_12072.IsNormalizedBody.halfspace_modelLeft_zero_subset_comparisonCone` and `Papers.arxiv_2410_12072.IsNormalizedBody.volumeReal_symmDiff_comparisonCone` (`Papers/arxiv_2410_12072/ComparisonCone.lean`).

## Source & Attribution

- **Title**: *An improved stability result for Grünbaum's inequality*
- **Author(s)**: Luca Tanganelli Castrillón
- **Copyright**: Copyright © 2025 Luca Tanganelli Castrillón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12072 (`arXiv:2410.12072v3`); DOI: https://doi.org/10.1007/s12220-025-02079-0; Luca Tanganelli Castrillón (2025), *An improved stability result for Grünbaum's inequality*, *Journal of Geometric Analysis*.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source article (`main.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all formalizable definitions, lemmas, propositions, theorems, and substantive remarks (including Remark `\ref{not1}` and the concavity/continuity, zero-extension, and dimension-one remarks) in `main.tex` (`arXiv:2410.12072`; the two unlabelled Section 2 remarks giving heuristic motivation for `(H3)` and shear-uniqueness are expository commentary), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`, no custom axioms, and no unproved external pillars.

All statements are formalized on canonical shared upstream carriers inside `namespace Papers.arxiv_2410_12072`:
- `Convex.barycenter`, `Convex.IsConvexBody`, `Convex.symmUnitCube`, `Convex.grunbaum_halfspace_volume`, `Convex.grunbaum_halfspace_volume_nonpos`
- `Convex.concaveOn_volume_real_hyperplaneSection_rpow`, `Convex.continuousOn_volume_real_hyperplaneSection`
- `TauCeti.orthogonalLineEquiv`, `TauCeti.measurePreserving_orthogonalLineEquiv`, `TauCeti.volume_eq_lintegral_volume_hyperplaneSection`

## Section-to-Module Map

- **`Papers/arxiv_2410_12072.lean`**: Root entry module exporting all nine submodules below.
- **`Papers/arxiv_2410_12072/OneDimIntegral.lean`**: Section 1 Grünbaum constant `grunbaumConst` (`\eqref{grunbaum}`) and bounds (`1 / 3 < q_n ≤ 1 / 2`, exponent and mean-value estimates), one-dimensional truncated-cone integrals, Section 2 Lemma `\ref{intxf}` (`integral_mul_nonneg_of_sign_change`, `integral_abs_le_two_sqrt_mul_integral_mul`), and the shift counterexample/repair (`erratumStepFunc`, `not_sign_change_sub_shift_erratumStepFunc`, `sign_change_add_shift`).
- **`Papers/arxiv_2410_12072/HyperplaneSlices.lean`**: Section 2 hyperplane slices `hyperplaneSlice` ($S_x$), section volume and radius profiles `sectionVol`, `sectionRad` (`\ref{defi_n_geq_2}`), support endpoints `supportMin` ($a$) and `supportMax` ($b$), Cavalieri formulas, Brunn concavity `concaveOn_sectionRad`, closed-interval continuity `continuousOn_sectionRad`, and axial stretching `stretchAlongAxis`.
- **`Papers/arxiv_2410_12072/Normalization.lean`**: Section 2 normalization predicate `IsNormalizedBody` for `(H1)`–`(H4)`, affine normalization reduction `exists_affineEquiv_isNormalizedBody`, and the 2D unit-volume cube witness `symmHalfCube2`.
- **`Papers/arxiv_2410_12072/Cones.lean`**: Affine Lebesgue measure scaling, cone predicate `IsCone`, affine invariance `IsCone.image_affineEquiv`, cone slice/volume/centroid/halfspace evaluations, concrete cones and non-conicity of the closed unit ball `not_isCone_closedBall`, and the one-dimensional cone characterization `isCone_of_finrank_eq_one`.
- **`Papers/arxiv_2410_12072/Aconicity.lean`**: Section 1 aconicity index `aconicity` ($A(K)$), affine invariance `aconicity_image_affineEquiv`, dimension-one vanishing `aconicity_eq_zero_of_finrank_eq_one`, and non-reversibility (`Remark \ref{not1}`, `not_exists_pos_lower_bound_aconicity`).
- **`Papers/arxiv_2410_12072/ComparisonModel.lean`**: Section 2 support bounds (`Lemma \ref{abbounds}`), central-slice bound (`Lemma \ref{k0bound}`), linear comparison model `modelRight` ($b'$), `modelLeft` ($a'$), `modelRad` ($c$) (`\ref{propdefi2}`, `\eqref{bprimebound}`), order and crossing properties (`Proposition \ref{aborder}`), and the closed-interval flat-face witness `not_exists_closed_crossing_symmHalfCube2`.
- **`Papers/arxiv_2410_12072/EndpointBound.lean`**: Section 3 Grünbaum excess root `excessRoot` ($d$), tail $L^1$ lower bound (`\eqref{remember}`), first-moment evaluation and bound (`\eqref{intxhbound}`), halfline splitting (`\eqref{inthbound}`), and right-endpoint stability `IsNormalizedBody.modelRight_sub_supportMax_le` (`Proposition \ref{bprimebbound}`).
- **`Papers/arxiv_2410_12072/ComparisonCone.lean`**: Section 3 comparison cone `comparisonCone`, slice formula and radius `comparisonRad` ($s$), containment lemmas, symmetric-difference formula `IsNormalizedBody.volumeReal_symmDiff_comparisonCone`, and the denominator witness `erratum_comparison_point_bprime_not_zero_slice`.
- **`Papers/arxiv_2410_12072/MainTheorem.lean`**: Section 3 comparison profile bound `IsNormalizedBody.integral_abs_modelRad_pow_sub_comparisonRad_pow_le` (`Proposition \ref{intcsbound}`), normalized and general stability theorems (`IsNormalizedBody.aconicity_le`, `grunbaum_stability`, `grunbaum_stability_nonpos`, `grunbaum_stability_euclidean`, `Theorem \ref{maintheo}`), Groemer's theorem (`groemer_stability`, `Theorem \ref{groe_theo}`), dimension-one remark `aconicity_le_of_finrank_eq_one`, and concrete non-vacuity witnesses (`grunbaum_stability_symmHalfCube2`, `grunbaum_stability_closedBall_two`).

## Source Notes

Three localized proof/statement discrepancies encountered in `main.tex` are resolved and documented with compiling counterexamples in `## Formalization Notes`.
