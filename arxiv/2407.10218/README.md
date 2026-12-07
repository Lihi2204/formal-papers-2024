# Formalization of `arXiv:2407.10218v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luisa Malaguti and Elisa Sovrano, *"Wavefronts for a degenerate
reaction-diffusion system with application to bacterial growth models"* (`arXiv:2407.10218v1`,
published in *Journal of Differential Equations*, 2025, DOI:
`https://doi.org/10.1016/j.jde.2025.113593`).

## Source & Attribution

- **Title**: *Wavefronts for a degenerate reaction-diffusion system with application to bacterial growth models*
- **Author(s)**: Luisa Malaguti, Elisa Sovrano
- **Copyright**: Copyright © 2025 Luisa Malaguti, Elisa Sovrano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10218 (`arXiv:2407.10218v1`); DOI: https://doi.org/10.1016/j.jde.2025.113593; Journal of Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

The paper analyzes traveling-wave solutions `(n(x, t), b(x, t)) = (η(x - c t), β(x - c t))` of the
degenerate reaction-diffusion bacterial growth system (with `D_n = 1`, `D_b = D > 0`):

```text
η'' + c η' - η β = 0,
(D η β β')' + c β' + η β = 0,
```

connecting the equilibria `(η(-∞), β(-∞)) = (0, 1)` and `(η(+∞), β(+∞)) = (1, 0)`. The main
results formalized in `namespace Papers.arxiv_2407_10218` are:

1. **Theorem 1 (`th-1`, `theorem1_semiWavefront`)**: For every `D > 0` and every wave speed `c > 0`,
   there exists a unique (up to spatial shift) semi-wavefront `(η, β)` on `(-∞, 0]` satisfying
   `(η(-∞), β(-∞)) = (0, 1)`, with `η' > 0` and `β' < 0`.
2. **Theorem 2 (`th-2`, `theorem2_wavefront`)**: For every `D > 0`, there exists a threshold wave
   speed `c₀ > 0` with `max(0, √(D / 15) - 1) < c₀ ≤ 2 √(D e^D)` such that for every `c ≥ c₀`
   there is a unique (up to spatial shift) global wavefront `(η, β)` connecting `(0, 1)` to
   `(1, 0)`, and for every `c > c₀` the wavefront is classical (`IsClassicalWavefront`).

## Scope

- All theorems, propositions, lemmas, and corollaries in this formalization are proved under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
  axiomatized pillars and no open-conjecture assumptions.
- One repairable typographical discrepancy in the auxiliary boundary value problem `(eq-w2)`
  (`MS_2024_final.tex:1255`) is documented in [Formalization Notes](#formalization-notes), together with a formal
  disproof of the literal printed condition (`not_exists_singularBVP_strictAnti`) and full proofs
  of all downstream results under the intended sign condition `w(β) < 0` (`IsSingularBVP`).
- The paper's informal remark conjecturing existence of a sharp wavefront at a threshold speed
  (`MS_2024_final.tex:228`) is noted as an open problem by the authors and is not claimed as a
  theorem.

## Module Map

All declarations live in `namespace Papers.arxiv_2407_10218` and are re-exported by
`Papers/arxiv-2407.10218.lean`:

| Module | Paper correspondence (`MS_2024_final.tex`) | Key declarations |
|---|---|---|
| `Defs.lean` | Definitions `def-wave`, `def-2`; Eqs. `eq-sys-1`, `eq-bc`, `eq-weak`, `eq-tau`, `eq-sigma`, `e:defb` | `IsWavefront`, `IsSemiWavefrontNeg`, `IsSemiWavefrontPos`, `IsClassicalWavefront`, `IsSharpWavefront`, `waveThreshold`, `sigmaRate`, `sigmaTwo`, `waveBoundConst`, `kappaThreshold`, `IsWavefront.shift` |
| `OriginDichotomy.lean` | Singular first-order ODE slope dichotomy at `β = 0⁺` (Section 5) | `tendsto_div_self_zero_or_neg_of_ode` |
| `DesingCenterGraph.lean` | Center-manifold graph construction for the desingularized system (`eq-manifold`) | `centerGraph`, `lipschitzWith_centerGraph`, `centerGraph_eq_of_lpFixedPt` |
| `CenterManifold.lean` | Section 4.2 remark (`eq-manifold`, `equilibrium`) and center-manifold uniqueness | `IsDesingSol`, `eq_centerGraph_of_isDesingSol`, `isDesingSol_unique_up_to_shift` |
| `SingularBVP.lean` | Auxiliary singular BVP `(eq-w)` comparison, uniqueness, perturbed existence, and `eq-w2` erratum | `IsSingularBVPWeight`, `IsSingularBVP`, `lt_of_deriv_crossing_right`, `isSingularBVP_unique`, `isSingularBVP_strict_mono_param`, `exists_perturbed_singularBVP`, `not_exists_singularBVP_strictAnti`, `standardWeight_isSingularBVPWeight` |
| `PreliminaryProperties.lean` | Lemma `lem-1`, Remark `r:semi-w`, Lemma `lemma-2`, Remark `r:betaC2` | `lemma1_wavefront`, `wavefront_first_integral`, `wavefront_contDiffOn_two`, `semiWavefront_Iio_props`, `semiWavefront_Iic_props`, `semiWavefront_first_integral_Iic` |
| `NutrientHalfLine.lean` | Proposition `prop-EXUN` (existence and uniqueness of nutrient profile on `(-∞, 0]`) | `exists_unique_nutrient_negHalfLine`, `nutrientProfile`, `nutrientProfile_spec` |
| `BacteriaShooting.lean` | Propositions `prop-4`, `prop-6`, `prop-y`, and Corollary `prop-corbis` | `bacteriaIVP_strictMono_of_deriv_nonneg`, `bacteriaIVP_gt_one_of_eq_one`, `bacteriaIVP_hits_one_near_one`, `exists_unique_bacteriaIVP_shooting` |
| `AsymptoticBounds.lean` | Lemma `l:limits`, Propositions `prop-bound` and `est-c` | `lemma_limits_wavefront`, `wavefront_lower_bound`, `wavefront_speed_lower_bound` |
| `SemiWavefrontExistence.lean` | Remarks `r:sigma12`, `rem-b0`; Propositions `prop-2`, `prop-ex1` (Schauder fixed point) | `semiWavefront_Iic_exp_bounds`, `semiWavefront_beta0_lower_bound`, `exists_semiWavefront_Iic_with_eta0`, `exists_semiWavefront_Iic` |
| `SemiWavefrontUniqueness.lean` | Proposition `prop-uniq` and **Theorem 1 (`th-1`)** | `semiWavefront_Iic_unique_up_to_shift`, `theorem1_semiWavefront`, `wavefront_unique_up_to_shift` |
| `ThresholdRegularity.lean` | First-order reduction (`e:Nfun`, `e:z`, `e:zsist`), Lemma `l:beta'intau`, Remark `rem-yy`, Propositions `p:equilim`, `p:tau` | `semiWavefront_eta_le_sqrt_exp`, `beta_inv_reduction`, `wavefront_deriv_beta_at_threshold`, `wavefront_not_sharp_one`, `semiWavefront_univ_isClassicalWavefront`, `semiWavefront_finite_extension_iff`, `wavefront_finite_threshold_isSharp` |
| `SingularBVPThreshold.lean` | Proposition `p:sistw` (sharp threshold `σ* ∈ (0, 2√(D e^D)]` for `(eq-w)`) | `exists_singularBVP_of_gt_two_sqrt`, `singularBVP_threshold_pos_lower_bound`, `exists_unique_singularBVP_threshold` |
| `ForwardExtension.lean` | Maximal forward ODE extension of a semi-wavefront from `(-∞, 0]` to `(-∞, τ)` | `semiWavefront_of_first_integral_open`, `exists_forward_extension_semiWavefront` |
| `WavefrontExistence.lean` | Proposition `p:zbeta0` (`e-zbeta0`) and **Theorem 2 (`th-2`)** | `IsClassicalWavefront.shift`, `singularBVP_lt_z_profile`, `theorem2_wavefront` |

## Formalization Notes

This file records factual discrepancies found in the compiled LaTeX source
`MS_2024_final.tex` of `arXiv:2407.10218v1`
(Luisa Malaguti and Elisa Sovrano, *"Wavefronts for a degenerate reaction-diffusion system with
application to bacterial growth models"*).

### 1. Sign condition in equation `(eq-w2)` (`MS_2024_final.tex:1255`)

- **Location**: `MS_2024_final.tex:1253–1257` (auxiliary boundary value problem `(eq-w)`,
  specifically equation `(eq-w2)` at line 1255, `arXiv:2407.10218v1`).
- **Discrepancy**: The printed boundary value problem `(eq-w)` requires simultaneously
  `w(0) = w(2) = 0` (`eq-w3`, line 1256) and `\dot{w}(\beta) < 0` for all `\beta \in (0, 2)`
  (`eq-w2`, line 1255). By Rolle's theorem (strict antitonicity on `[0, 2]`), no continuous function
  `w` on `[0, 2]` can satisfy `w(0) = w(2) = 0` while having strictly negative derivative on
  `(0, 2)`, regardless of the parameter `\sigma` or weight function `g`.
- **Formal disproof (standard Lean axioms)**:
  `Papers.arxiv_2407_10218.not_exists_singularBVP_strictAnti` in
  `Papers/arxiv-2407.10218/SingularBVP.lean` proves that no function `w : ℝ → ℝ` satisfies the
  literal statement of `(eq-w1)`–`(eq-w3)` with `\dot{w}(\beta) < 0` on `(0, 2)`.
  Non-vacuity of the weight class `Papers.arxiv_2407_10218.IsSingularBVPWeight` is witnessed by
  `Papers.arxiv_2407_10218.standardWeight_isSingularBVPWeight` for every `D > 0`.
- **Repair and downstream status**: The intended condition in `(eq-w2)` is the sign constraint
  `w(\beta) < 0` for all `\beta \in (0, 2)`, which is used directly in the paper's own proof of
  Proposition `p:zbeta0` (`MS_2024_final.tex:1281`, writing `-w_{\sigma^*}(\beta) > 0`) and in the
  cited singular BVP literature. Under this repaired definition
  (`Papers.arxiv_2407_10218.IsSingularBVP`), Proposition `p:sistw`
  (`exists_unique_singularBVP_threshold`), Proposition `p:zbeta0` (`singularBVP_lt_z_profile`), and
  Theorem 2 (`theorem2_wavefront`) all hold and are proved under standard Lean axioms.
