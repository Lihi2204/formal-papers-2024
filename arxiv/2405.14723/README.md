# Competing Deterministic Growth Models in Two Dimensions (`arXiv:2405.14723v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Janko Gravner and David Sivakoff, *Competing deterministic growth models in two dimensions*, `main.tex` (`arXiv:2405.14723v1`), under `namespace Papers.arxiv_2405_14723` exported by `Papers/arxiv_2405_14723.lean`.

## Source & Attribution

- **Title**: *Competing deterministic growth models in two dimensions*
- **Author(s)**: Janko Gravner, David Sivakoff
- **Copyright**: Copyright © 2025 Janko Gravner, David Sivakoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14723 (`arXiv:2405.14723v1`); DOI: https://doi.org/10.1214/25-ejp1424; Electronic Journal of Probability (Rank #72)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and proof in `main.tex` (`arXiv:2405.14723v1`, Sections 1–5) is formalized in `Papers/arxiv_2405_14723/` with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems.
- Section 5 (`\section{Extensions and open problems}`) poses four open problems (`Open problem` blocks at `main.tex` lines 1219–1221, 1326–1332, 1336–1338, 1351–1354) and includes simulation illustrations (`1vs1eq.jpg`, `1vs1rw.jpg`, `2vs1bw.jpg`, `2vs1rw.jpg`, `2vs1vs1.jpg`, `2vs1vs1onesided.jpg`, `2vs2vs1.jpg`); those unproved open questions and torus simulation figures are outside the proved theorem set.
- Five proof-level discrepancies in `main.tex` (`arXiv:2405.14723v1`) have explicit Lean 4 counterexample disproofs and sharp repairs documented in `## Formalization Notes` below; all main theorems hold as stated under these repairs.
- Main results generalize the 1D and 2D speed assumptions from `r = 1` to arbitrary relative red period `r > 0` where applicable.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2405.14723v1`), five proof-level discrepancies were identified, accompanied by explicit Lean 4 counterexample disproofs and sharp repairs under standard Lean axioms. None of the five issues affects the truth of the main theorems (`thm:1d long-range`, `thm:1d three phases`, `thm:1vrho`, `thm:3-color`); every main result holds as stated under the corresponding repair below.

1. **`main.tex:480–484` (`lem:red wins`, eq. `(eq:GH)`, `arXiv:2405.14723v1`) — unguarded `G`-interval bound `ε τ r / p` when `2 τ r < 1`**:
   - **Compiled statement**: Event `G` requires no potentially blue site in `[-ε τ r / p, ε τ r / p] × {0}`, while event `H` places a red site at `(x, y) ∈ [0, ε / (2p)] × [0, ε / √p]` and clears potentially blue sites in `[x - 2 ε τ r / √p, x + 2 ε τ r / √p] × [0, ε / √p]`.
   - **Discrepancy**: When `2 τ r < 1`, the interval `[-ε τ r / p, ε τ r / p]` does not cover `[0, ε / (2p)]`, nor does it cover the blue travel margin `2 τ r · (x + y)` needed while red travels horizontally from `(x, 0)` to `(0, 0)`. Thus a potentially blue site at `(u, 0)` with `ε τ r / p < u < ε / (2p)` can lie between `(0, 0)` and `(x, 0)`, reach `(0, 0)` before red arrives, and prevent `(0, 0)` from turning red.
   - **Lean counterexample**: `Papers.arxiv_2405_14723.erratum_lemRedWins_GH_false` (using `errataGHConfig` in `Papers/arxiv_2405_14723/ErrataWitnesses.lean`), where with `r = 1/4`, `ε = 1`, `p = 1/100`, `ρ = 1`, `τ = 1`, both `G` and `H` hold literally (`(50, 0)` is red and `{30} × [-200, 200]` is blue), yet `(0, 0)` becomes blue and never red for every coin assignment.
   - **Sharp repair**: Replace the `G`-interval half-width by `M_G = ⌊ε (1 + 2 τ r) / p⌋` (incorporating the `ε / (2p)` start offset and horizontal step margin `τ` in `M_G` and `W`), formalized in `eventuallyRed_of_red_box_no_blue_barrier`, `liminf_eventuallyRed_oneVsRho_pos`, and `tendsto_liminf_eventuallyRed_oneVsRho` (`Papers/arxiv_2405_14723/Theorem1Part1AndRedWins.lean`).

2. **`main.tex:700` (Section 3.2, `arXiv:2405.14723v1`) — off-by-one lower index `ℓ ≥ 1` in shift `S_{ℓ+1} = S_ℓ - h_ℓ`**:
   - **Compiled statement**: Defines `S_0 = 0` and `S_{ℓ+1} = S_ℓ - h_ℓ` for `ℓ ≥ 1`, leaving `S_1` unshifted (`S_1 = 0`).
   - **Discrepancy**: With `S_1 = 0`, layer `1` boxes are not shifted left by `h_0` to match `[-h_0, f_0 + h_0]` from layer `0` (as drawn in Figure `fig:comparison`, lines 584–596, and used at line 764 with `[S_1, S_1 + f_1]`), leaving an unguarded gap on the left where a continuous HV-path can escape layer `1` in shorter length than `α (h_0 + h_1)`.
   - **Lean counterexample**: `Papers.arxiv_2405_14723.erratum_blockingS_ge_one_escape` (using `twoLayerContBlue` in `Papers/arxiv_2405_14723/ErrataWitnesses.lean`), showing for `α = 1`, `m = 3`, and `S_1 = 0` that the HV-path `[(0, 0), (-11 / 64, 0), (-11 / 64, 6)]` avoids both layers and reaches height `2m = 6` in length `11 / 64 < h_0 + h_1 = 9 / 32`.
   - **Sharp repair**: Enforce `S_{ℓ+1} = S_ℓ - h_ℓ` for all `ℓ ≥ 0` (`blockingS` and `blockingS_succ` in `Papers/arxiv_2405_14723/ContinuousComparison.lean`), yielding the two-layer barrier lower bound `repaired_two_layer_contBarrier` (`Papers/arxiv_2405_14723/ErrataWitnesses.lean`) and full inductive discrete barrier `successful_blocking_lemma` (`Papers/arxiv_2405_14723/DiscreteBlockingLemmas.lean`).

3. **`main.tex:973` (`lem:red-free area`, Section 3.2, `arXiv:2405.14723v1`) — missing `+ 1` per gap `Z_k` in deterministic area bound**:
   - **Compiled statement**: States that on `{Area(F) < ∞}`, `Area(F) ≤ 2 D ∑_{|k| ≤ 3 C / (r √p)} Z_k`.
   - **Discrepancy**: If every site `k` is a successful blocking center (`I_k = 1` for all `k ∈ ℤ`), then every gap satisfies `Z_k = 0` and the right-hand sum vanishes, whereas `F` still contains `[-3 C / (r √p), 3 C / (r √p)] × (-σ - g_1 / α, 0]` of positive finite area `≥ 2 R · (σ + g_1 / α)`.
   - **Lean counterexample**: `Papers.arxiv_2405_14723.erratum_redFree_area_formula_false` (`Papers/arxiv_2405_14723/RedFreeArea.lean`), showing on the all-`true` configuration that `volume (redFreeRegion I R_strip σCone ω)` is finite and strictly exceeds `ENNReal.ofReal (2 * D * ∑ k, (rightGap I k ω).toNat) = 0`.
   - **Sharp repair**: Replace `Z_k` by `Z_k + 1` in the deterministic area and lattice-count covers (`volume_redFreeRegion_le_ennreal` and `card_redFreeLatticeFinset_le_ennreal` in `Papers/arxiv_2405_14723/RedFreeArea.lean`), since the expectation of `Z_k + 1` remains bounded (`≤ M_gap + 1`), proving `red_free_area_rho_one` and `red_free_lattice_count_rho`.

4. **`main.tex:1052,1055–1056,1064–1076` (Section 4, proof of `thm:1vrho(3)` for `ρ ≥ 2`, `arXiv:2405.14723v1`) — untruncated blocking construction and threshold width condition `w B p < 1`**:
   - **Compiled statement**: Keeps the infinite-layer (`all ℓ ≥ 0`) blocking construction when `ρ ≥ 2` while also assuming `w B p < 1` for every activation box of width `w`.
   - **Discrepancy (a — infinite layers)**: For `ρ ≥ 2`, the rescaled box height `⌈p^{-ρ/(ρ+1)} / λ^{ℓ/2}⌉` drops to `1 < ρ` for all sufficiently large `ℓ`, making it impossible for any activation box in layer `ℓ` to contain `ρ` neighboring rows; hence untruncated blocking configurations have probability `0` and `rightGap = ∞` everywhere.
   - **Discrepancy (b — threshold width `w B p < 1`)**: At the cutoff layer `ℓ_max` where `L g_{ℓ_max} ≥ C / p`, the activation-box width `w = ⌈L (ᾱ - α) h_{ℓ_max - 1}⌉` satisfies `w B p ≍ C B`, which exceeds `1` for large `B, C` (rather than `w B p < 1`).
   - **Lean counterexamples**: `Papers.arxiv_2405_14723.erratum_untruncated_blocking_empty_of_two_le`, `Papers.arxiv_2405_14723.erratum_activation_wBp_ge_one`, and `Papers.arxiv_2405_14723.erratum_activation_wBp_gt_two_witness` (`Papers/arxiv_2405_14723/ErrataWitnesses.lean`), showing identically empty untruncated blocking (`E[rightGap] = ∞`) for `ρ ≥ 2`, and `w B p ≥ 2` uniformly for `0 < p ≤ 1` at the threshold layer.
   - **Sharp repair**: Truncate the blocking construction at the first layer `ℓ_max` satisfying `L g_{ℓ_max} > C / p` (`blockingUpToBoolInd` in `Papers/arxiv_2405_14723/BlockingGaps.lean`, where `layerBoxHeight ≥ ρ` holds on `0 ≤ ℓ ≤ ℓ_max` for small `p`), and use the general box-success lower bound `1 - (1 - B p)^w ≥ min(1/2, w B p / 2)` (replacing `w B p < 1`), yielding `finite_gaps_truncated_tail`, `finite_gaps_truncated`, `red_free_lattice_count_rho`, and `thm_1vrho`.

5. **`main.tex:1093` (Section 4, proof of `thm:1d long-range` lower bound, `arXiv:2405.14723v1`) — insufficient `x`-axis condition up to time `δ / (τ p)`**:
   - **Compiled statement**: States that to ensure `(0, 0)` turns blue it suffices to have an initially blue point in `[0, δ / p] × {0}` and no `τ` consecutive red points reaching this segment of the `x`-axis by time `δ / (τ p)`.
   - **Discrepancy**: Blue spreads along the `x`-axis at range `τ` and integer times `t = 1, 2, …`, so from a blue seed at `(x_0, 0)` with `0 ≤ x_0 ≤ M_0`, reaching `(0, 0)` requires `⌈x_0 / τ⌉` steps (so blue needs up to time `⌊M_0 / τ⌋ + 1` in general, and moreover red sites outside `x`-axis consecutive blocks at earlier times can reach `[0, M_0] × {0}` one by one after a staggered schedule without ever creating `τ` simultaneous consecutive red sites on the `x`-axis).
   - **Lean counterexample**: `Papers.arxiv_2405_14723.oneDimLongRange_erratum_tau_div_insufficient` (`Papers/arxiv_2405_14723/OneDimLongRangeBoxes.lean`), exhibiting for `ρ = 1`, `τ = 3`, `r = 1`, `M_0 = 8` an explicit initial configuration with `(8, 0)` blue and no `3` consecutive red sites on `ℤ × {0}` at any time `t ∈ ℝ`, yet `(0, 0)` becomes red at time `t = 3 > 8 / 3` and is never blue.
   - **Sharp repair**: Require that no `τ` consecutive columns in any protecting gap rectangle `[k_1 N, (k_2 + 1) N - 1] × [-H, H]` contain an initial red site and that blue has time `⌊M_0 / τ⌋ + 1` (equivalently `M_0` is chosen relative to `r`, `τ`, and the gap-rectangle height), formalized in `oneDimLongRange_eventuallyBlue_of_safe`, `oneDimLongRange_lower_pos`, and `oneDimLongRange_lower_tendsto_one` (`Papers/arxiv_2405_14723/OneDimLongRangeBoxes.lean` and `Papers/arxiv_2405_14723/OneDimLongRangeLower.lean`).

## Module Map (`Papers/arxiv_2405_14723/`)

| Module | Role | Primary Source Correspondence |
| :--- | :--- | :--- |
| `Model.lean` | Lattice colors `SiteColor`, neighborhoods, tick schedules, `stateAt`, eventual predicates | Sec. 1, 4 (`main.tex` ll. 245–260, 1212) |
| `ContinuousComparison.lean` | 1D barrier potentials, continuous HV-path comparison `contRedAt`, `compMatrix`, `(f_ℓ, g_ℓ, h_ℓ, S_ℓ)` | Sec. 3.1, `fig:comparison` (ll. 521–708) |
| `CausalLocality.lean` | Causal red/blue chains, monotonicity in `(ω, coin, r)`, finite-speed box locality, measurability, symmetries | Sec. 1, 3, 4 (ll. 253–277, 510, 1212) |
| `ProbabilityCouplings.lean` | `siteColorLaw`, `initConfigMeasure`, `fairCoinMeasure`, `growthMeasure`, two-stage & sprinkling couplings, disjoint blocks | Sec. 1, 2, 3.3, 4 (ll. 246–256, 427–505, 983–1009, 1212) |
| `Theorem1Part1AndRedWins.lean` | `thm:1vrho(1)`, `lem:red wins`, `thm:1vrho(2)` for general `ρ ≥ 1`, `τ ≥ 1`, `r > 0` | Sec. 1, 2, 4 (`thm:1vrho(1),(2)`, `lem:red wins`) |
| `DiscreteBlockingBoxes.lean` | Rescaled blocking/activation boxes, cones, `sigmaConst`, `Bool`/`SiteColor` success predicates | Sec. 3.2, 4, `fig:success` (ll. 687–750, 784–785, 1052–1054) |
| `DiscreteBlockingLemmas.lean` | `static_blocking_barrier`, `additive_lemma`, `successful_blocking_lemma` | Sec. 3.2, 4 (ll. 751–798, 1052–1054) |
| `DiscreteProtection.lean` | `exists_blocking_scale_threshold`, `protection_from_below_lemma`, `protection_lemma` | Sec. 3.2, 4, `fig:protection` (ll. 800–904, 1052–1054) |
| `BlockingGaps.lean` | `rightGap`, activation-region disjointness, `finite_gaps_rho_one`, truncated `finite_gaps_truncated` | Sec. 3.2, 4 (`lem:finite gaps`, ll. 912–950, 1052–1077) |
| `RedFreeArea.lean` | `redFreeRegion`, `redFreeLatticeFinset`, `red_free_area_rho_one`, `red_free_lattice_count_rho`, discrepancy disproof | Sec. 3.2, 4 (`lem:red-free area`, ll. 955–976, 1052–1077) |
| `BlueWins.lean` | `thm:1vrho(3)` via sprinkling (`ρ = 1` & `ρ ≥ 1`, arbitrary `r > 0`) and bundled `thm_1vrho` | Sec. 1, 3.3, 4 (`thm:1vrho`, ll. 318–336, 982–1077) |
| `OneDimLongRangeBoxes.lean` | 1D long-range boxes, disjointness, `oneDimLongRange_eventuallyBlue_of_safe`, line 1093 discrepancy disproof | Sec. 4, `fig:long range protection` (ll. 1091–1145) |
| `OneDimLongRangeLower.lean` | Moment bounds and `thm:1d long-range` lower bound (`oneDimLongRange_lower_pos`, `oneDimLongRange_lower_tendsto_one`) | Sec. 1, 4 (ll. 276–282, 1091–1145) |
| `OneDimLongRangeUpper.lean` | Stochastic monotonicity, 2-wall barrier, `thm:1d long-range` upper bound, `thm_1d_long_range`, `thm_1d_three_phases` | Sec. 1, 4 (`thm:1d long-range`, `thm:1d three phases`) |
| `ThreeColorModel.lean` | `SiteColor3`, uniform `Equiv.Perm (Fin 3)` tie-breaking, `growth3Measure`, 2-stage `(R, B)`-then-`G` coupling | Sec. 5 (ll. 1223–1255, 1310–1322) |
| `ThreeColorFences.lean` | `B3`, `R3`, `G3`, deterministic green box, `isRedFence`, `isBlueFence`, rectangle enclosure & transfer | Sec. 5 (ll. 1251–1322) |
| `ThreeColorTheorem.lean` | `fenceScale`, `thm_3color_green_wins`, `thm_3color_empty_wins`, `thm_3color`, non-vacuity witnesses | Sec. 5 (`thm:3-color`, ll. 1233–1322) |
| `ErrataWitnesses.lean` | Concrete counterexamples and sharp repairs for `main.tex` ll. 480–484, 700, 1052–1077 | Sec. 2, 3.2, 4 (`## Formalization Notes`) |

## Main Formalized Results

| Source Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_14723.*`) |
| :--- | :--- |
| Theorem `thm:1d long-range` (ll. 276–282) | `thm_1d_long_range`, `oneDimLongRange_lower_pos`, `oneDimLongRange_lower_tendsto_one`, `oneDimLongRange_upper_lt_one`, `oneDimLongRange_upper_tendsto_zero` |
| Corollary `thm:1d three phases` (ll. 292–300) | `thm_1d_three_phases` |
| Theorem `thm:1vrho` (1)–(3) (ll. 318–336) | `thm_1vrho`, `ae_forall_eventuallyNonempty_ballL1`, `liminf_eventuallyRed_oneVsRho_pos`, `tendsto_liminf_eventuallyRed_oneVsRho`, `limsup_eventuallyBlue_oneVsRho_lt_one`, `tendsto_limsup_eventuallyBlue_oneVsRho_zero`, `liminf_eventuallyBlue_oneVsRho_pos`, `tendsto_liminf_eventuallyBlue_oneVsRho_one` |
| Lemma `lem:red wins` (ll. 417–425) | `liminf_eventuallyRed_nearestNeighbors_pos`, `tendsto_liminf_eventuallyRed_nearestNeighbors`, `eventuallyRed_of_red_box_no_blue_barrier` |
| Lemma `successful_blocking_lemma` (ll. 751–753) | `successful_blocking_lemma`, `contBarrier_length_ge`, `repaired_two_layer_contBarrier` |
| Lemma `additive_lemma` (ll. 787–793) | `additive_lemma` |
| Lemma `protection from below lemma` (ll. 800–806) | `protection_from_below_lemma` |
| Lemma `protection lemma` (ll. 890–900) | `protection_lemma` |
| Lemma `lem:finite gaps` (ll. 914–919) | `finite_gaps_rho_one`, `sup_expectation_rightGap_rho_one_le`, `finite_gaps_truncated` |
| Lemma `lem:red-free area` (ll. 955–965) | `red_free_area_rho_one`, `red_free_lattice_count_rho` |
| Theorem `thm:3-color` (ll. 1251–1254) | `thm_3color`, `thm_3color_green_wins`, `thm_3color_empty_wins` |
