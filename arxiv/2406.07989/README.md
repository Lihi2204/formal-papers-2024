# Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split (`arXiv:2406.07989v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianyue Zheng, Mingyao Cui, Zidong Wu, and Linglong Dai, *"Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split"* (`arXiv:2406.07989v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement, formula, and asymptotic-approximation discrepancies observed in `rainbow.tex` (`arXiv:2406.07989v1`), together with the corresponding machine-checked counterexamples in [`Errata.lean`](Papers/arxiv_2406_07989/Errata.lean) and sharp amended theorems under `Papers.arxiv_2406_07989`.

1. **Missing `f_c²` factor in Proposition 1 angular curvature (Section IV-A and Appendix C)**
   - **Source text**: Both Proposition 1 (Section IV-A) and its Appendix C derivation state $\sigma_1 = \frac{1}{24} N_t^2 \pi^2 \frac{f^2}{f_c}$, missing one power of $f_c$ in the denominator (the argument of $\Xi_{N_t}$ is $(\theta - \bar{\theta}) f / f_c$, whose square scales as $f^2 / f_c^2$).
   - **Counterexample**: `errata_prop1_sigma1_missing_fc_sq` (`Errata.lean`) shows at `f = f_c = 10^{10}`, `N = 64` (`N_t = 129`), and `Δθ = 10^{-4}` (inside the 3 dB angular beamwidth where true `arrayGain ≥ 1 / √2`) that `1 - paperAngleCurvature 64 f f_c * Δθ² < 0` and that the un-repaired quadratic form fails to match `arrayGain` even to order `O(‖(Δθ, Δα)‖³)`.
   - **Formalized statement**: `angleCurvatureExact` (`FresnelTaylor.lean`) uses `(N_t² - 1) π² f² / (24 f_c²)` (with `ringCurvatureExact` using `(N_t² - 1)(N_t² - 4)`), and `proposition1_arrayGain_taylor` proves the `O(‖(Δθ, Δα)‖⁴)` Taylor expansion, while `tendsto_angleCurvatureExact_div_asymp` and `tendsto_ringCurvatureExact_div_asymp` prove convergence to the `N_t²` and `N_t⁴` large-array asymptotes.

2. **Empty parameter sets from universal wrap-index quantification and missing strip-coverage hypothesis in Lemma 1 (Section III-B, Eqs. (27), (28), and (32))**
   - **Source text**: Equations (27), (28), and (32) write the parameter sets with internal universal quantifiers $\forall p_m \in \mathbb{Z}$, $\forall p_M \in \mathbb{Z}$, and $\forall q \in \mathbb{Z}$, which make the sets empty (unlike their subsequent use in Eqs. (29) and (33) for fixed wrap integers). In addition, Lemma 1 (Section III-B) states its angular 3 dB coverage conclusion for an arbitrary direction $\bar{\theta}$ without constraining $\bar{\theta}$ to lie inside the strip interval spanned by the subcarriers.
   - **Counterexamples**: `errata_quantified_comprehension_empty` (`Errata.lean`) proves both universally quantified parameter sets are empty for every `d ≠ 0`; `errata_lemma1_unscanned_direction` (`Errata.lean`) exhibits at `f_c = 10` GHz, `B = 2` GHz, `N = 64`, `M = 512`, `θ_p' = 1 / 100`, `p = 0` that the uniform and per-subcarrier spacing inequalities hold while `θ̄ = -1 ∈ [-1, 1]` lies strictly outside the 3 dB beamwidth of every subcarrier.
   - **Formalized statement**: `lemma1_adjacent_spacing_iff`, `lemma1_uniform_bound`, and `strip_threeDB_coverage` (`BeamSplit.lean`) state the fixed-wrap spacing bounds and prove complete 3 dB angular coverage for every `θ̄` inside the strip interval `[θ_{m_b}, θ_{m_a}]`.

3. **Duplicate `1 / √N_t` normalization in `[w^{PS}]_n` (Section II-C, Eq. (13) vs. Eq. (14))**
   - **Source text**: Eq. (13) includes a normalizing factor `1 / √N_t` on `[w^{PS}]_n` alongside the `1 / √N_t` factors on `[w_m^{TD}]_n` (Eqs. (11)–(12)) and `[b_m]_n` (Eq. (8)), whereas Eq. (14) reduces `|(w_m^{TD} ⊙ w^{PS})^T b_m|` to `(1 / N_t) |∑ ...|` rather than `N_t^{-3/2} |∑ ...|`.
   - **Counterexample**: `norm_tdBeamformer_hadamard_psBeamformer` and `errata_psBeamformer_hadamard_scale` (`Errata.lean`) evaluate the Hadamard product with the `1 / √N_t`-scaled `psBeamformer` at `N = 64` (`N_t = 129`), obtaining `1 / √129 ≠ 1` at the aligned focus origin.
   - **Formalized statement**: `Defs.lean` separates the unit-modulus hardware phase-shifter vector `psPhaseShift` (used in `norm_tdpsTranspose_fresnelArrayResponse` to recover `arrayGain` with factor `1 / N_t`) from the unit-norm `psBeamformer`.

4. **Omitted absolute value in far-field Dirichlet gain formula (Section III-A, Eq. (17))**
   - **Source text**: Eq. (17) equates the nonnegative array gain `G(..., 0)` to the signed Dirichlet sinc quotient $\Xi_{N_t}(\cdots)$ without $|\cdot|$ (unlike the Appendix A far-field gain formula).
   - **Counterexample**: `errata_dirichlet_signed_sidelobe` (`Errata.lean`) shows at `N = 1` (`N_t = 3`) and `u = 1` that `dirichletKernelSinc 1 1 = -1 / 3 < 0` while `arrayGain 1 d (π / d) 0 = 1 / 3`.
   - **Formalized statement**: `arrayGain_zero_right_eq_abs_dirichletKernelSinc` (`Defs.lean`) establishes `arrayGain N d x 0 = |dirichletKernelSinc N (d * x / π)|`.

5. **Lower-band wrap step exceeding `[-1, 1]` (Section III-A, Remark 1 and Section III-B, Eq. (31))**
   - **Source text**: Remark 1 (Section III-A) and Eq. (31) (Section III-B) state that an integer `p_m` (specifically `p_1` at `f_L`) shifts $\theta_m = \theta_t' + (f_c / f_m)(\theta_p' + 2 p_m)$ into `[-1, 1]`. Because the integer lattice step `2 f_c / f_L` exceeds `2` whenever `f_L < f_c` (`B > 0`), no integer `p_1` need exist in `[-1, 1]` for general `(\theta_t', \theta_p')`.
   - **Counterexample**: `errata_lower_band_angle_wrap_gap` (`Errata.lean`) shows at `f_c = 10` GHz, `B = 2` GHz (`f_L = 9` GHz), `θ_t' = 0`, `θ_p' = 1` that no `p : ℤ` yields `tdpsFocusAngle ∈ [-1, 1]`.
   - **Formalized statement**: `abs_tdpsFocusAngle_designStartInt_le` proves `|θ_1| ≤ f_c / f_L` unconditionally, and `tdpsFocusAngle_designStartInt_mem_Icc_of_le` (`BeamSplit.lean`) proves `θ ∈ [-1, 1]` whenever `f_c ≤ f`.

6. **Half-period maximizer lattice of `G(x, y)` (Section III-A)**
   - **Source text**: Section III-A states that `(2 π p / d, 2 π q / d²)` for `p, q ∈ ℤ` are all optimal solutions maximizing `G(x, y)`. Because `n² ≡ n (mod 2)` for every `n : ℤ`, `G` is also invariant under `(π / d, π / d²)`.
   - **Counterexample**: `errata_half_period_extra_maximizer` (`Errata.lean`) proves `arrayGain 64 d (π / d) (π / d²) = 1` for every `d > 0`, even though `(π / d, π / d²)` is not in the `(2 p π / d, 2 q π / d²)` sublattice.
   - **Formalized statement**: `arrayGain_half_periodic` and `arrayGain_eq_one_iff` (`Defs.lean`) characterize the exact global maximizer lattice `{(a π / d, b π / d²) : a ≡ b (mod 2)}` for all `N ≥ 1`.

7. **Factor-of-two discrepancy in Appendix B Fresnel parameter `β` (Appendix B vs. Section III-B, Eq. (39))**
   - **Source text**: Appendix B writes $\beta = \sqrt{(N_t^2 d^2 / (2 \lambda))(\alpha - \bar{\alpha})}$ with an extra factor of `2` in the denominator inside the square root, whereas the subsequent inversion in Appendix B writes $|\alpha - \bar{\alpha}| = \beta^2 \lambda / (N_t^2 d^2) = 4 \beta^2 f_c^2 / (N_t^2 c f)$ (consistent with Eq. (39) in Section III-B and $\sigma_2$ in Proposition 1 / Appendix C).
   - **Counterexample**: `errata_appendixB_beta_factor_two` (`Errata.lean`) verifies that substituting `paperFresnelBeta N d λ Δα` into `β² λ / (N_t² d²)` yields `Δα / 2 ≠ Δα` for all positive `d, λ, Δα`.
   - **Formalized statement**: `abs_arrayGain_zero_left_sub_fresnelGain_le` (`ChannelTraining.lean`) and `distanceThreeDBWidth` (`BeamSplit.lean`) use `Δα = 2 π β² / (k N_t² d²) = β² λ / (N_t² d²)`.

8. **Finite-array Riemann-sum approximation to the Fresnel gain `F(β)` (Appendix B)**
   - **Source text**: Appendix B replaces the discrete finite-array sum for the distance-domain array gain `G(0, k_m Δα)` with the continuous Euler–Fresnel integral `F(β)` to derive the 3 dB distance beamwidth `η_α^f`.
   - **Formalized statement**: `abs_arrayGain_zero_left_sub_fresnelGain_le` (`ChannelTraining.lean`) makes this asymptotic passage explicit by proving an `O(1 / N_t)` midpoint Riemann-sum error bound between `arrayGain N d 0 ·` and the continuous Euler–Fresnel gain modulus `fresnelGain`, and `exists_pos_fresnelGain_eq_inv_sqrt_two` proves existence of a positive 3 dB Fresnel threshold.

## Source & Attribution

- **Title**: *Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split*
- **Author(s)**: Tianyue Zheng, Mingyao Cui, Zidong Wu, Linglong Dai
- **Copyright**: Copyright © 2024 Tianyue Zheng, Mingyao Cui, Zidong Wu, Linglong Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07989 (`arXiv:2406.07989v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical models, lemmas, propositions, algorithms, and bounds in `rainbow.tex` (`arXiv:2406.07989v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`:

- **Section II (System Model & Channel Formulations)**: OFDM subcarrier grid (`subcarrierFreq`), spherical-wave and Fresnel array response vectors (`sphericalArrayResponse`, `fresnelArrayResponse`) in `EuclideanSpace ℂ (Fin (2 * N + 1))`, multi-path Saleh–Valenzuela and single-path LoS channel vectors (`multipathChannel`, `losChannel`), polar-codebook exhaustive beam-training optimality (`exhaustiveObjective_noiseless_fresnelLoS_max`), TD-PS Hadamard beamforming (`Matrix.hadamard`) reduction to `arrayGain`, and distance-independent vs. distance-dependent focusing equations.
- **Section III & Appendices A–B (Distance-Dependent Beam Split & Algorithm 1)**: 2D array-gain periodicity (`(2π/d, 2π/d²)`) and half-period symmetry (`(π/d, π/d²)`), exact maximizer lattice characterization (`arrayGain_eq_one_iff`), Dirichlet sinc reduction via `AddCircle.circleDirichletKernel` and unconditional 3 dB angular beamwidth guarantee (`arrayGain_farField_threeDB_of_abs_le`), Lemma 1 spacing characterization and 3 dB strip coverage (`lemma1_adjacent_spacing_iff`, `strip_threeDB_coverage`), distance-ring coverage (`tdpsFocusRing_covers_of_mem_Icc`), interleaved pilot lower bound (`minPilotBound`, `interleavedGap_le_two_eta`), Algorithm 1 soundness (`algDesign_sound`), multi-pilot on-grid peak recovery (`onGridEstimate`), and fixed-TD `⌈log₂ K⌉`-bit switch indexing (`fixedTDSwitchIndex`).
- **Section IV & Appendix C (Off-Grid Methods & 2D Taylor Analysis)**: `O(1 / N_t)` midpoint Riemann-sum convergence of `arrayGain N d 0 ·` to the Euler–Fresnel gain modulus `fresnelGain` (using `Real.fresnelC` and `Real.fresnelS`), existence of a positive 3 dB Fresnel threshold (`exists_pos_fresnelGain_eq_inv_sqrt_two`), `O(‖(x, y)‖⁴)` multiplicative separability (`arrayGain_sub_mul_axes_isBigO`), repaired 2D second-order Taylor expansion of `arrayGain` (Proposition 1, `proposition1_arrayGain_taylor`) with `N → ∞` curvature asymptotics, third-order spherical-to-Fresnel distance expansion error (`abs_antennaDistance_sub_fresnel_le`), auxiliary beam-pair ellipse intersection and half-plane uniqueness (`auxEllipse_unique_on_open_halfplane`), 2D Newton quadratic convergence (`norm_auxNewtonStep_sub_le`), and matched-filter / normalized matched-filter optimality (`matchedFilterScore_le_self_of_norm_le`, `normalizedMatchedFilterScore_le_norm`).
- **Section V (Deterministic Configurations & Achievable Rate)**: wideband OFDM achievable rate and Perfect-CSI upper bound (`achievableRate_le_perfectCSIRate`, `achievableRate_matched_eq_perfectCSIRate`), together with exact parameter evaluations and joint soundness verifications (`sec5a_joint_soundness`, `sec5b_three_pilots_valid`) at the 10 GHz (`N = 64`, `N_t = 129`) and 30 GHz (`N = 128`, `N_t = 257`) XL-MIMO configurations.

Monte Carlo empirical curves (Figures 6–8 and Table I) and qualitative RF hardware insertion-loss discussions (Section III-C beyond the fixed-TD delay formula and `⌈log₂ K⌉`-bit switch addressing) are empirical/architectural illustrations outside theorem scope. In addition, Section II-A models an odd ULA antenna count `N_t = 2N + 1`, whereas Section V uses even illustration values `N_t = 128, 256`; the Section V parameter verifications in `Errata.lean` instantiate the odd-ULA formalization at `N = 64` (`N_t = 129`) and `N = 128` (`N_t = 257`). Several compiled formula discrepancies in `arXiv:2406.07989v1` are documented with machine-checked counterexamples and amended statements in `## Formalization Notes`.

## Modules

| Module | Contents |
|:--- |:--- |
| [`../arxiv_2406_07989.lean`](Papers/arxiv_2406_07989/) | Umbrella module re-exporting all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2406_07989/Defs.lean) | Subcarrier grid, spherical/Fresnel array responses, TD-PS beamformers, `arrayGain`, Dirichlet sinc reduction, 2D periodicity, maximizer lattice, and focusing equations |
| [`BeamSplit.lean`](Papers/arxiv_2406_07989/BeamSplit.lean) | Frequency-linearization remainders, distance coverage design, exact 3 dB Dirichlet beamwidth bound, Lemma 1, strip 3 dB coverage, and Algorithm 1 soundness |
| [`FresnelTaylor.lean`](Papers/arxiv_2406_07989/FresnelTaylor.lean) | Power sums, Dirichlet and Fresnel Taylor expansions, repaired 2D `arrayGain` expansion (Proposition 1), large-`N` asymptotics, and spherical-to-Fresnel error bound |
| [`ChannelTraining.lean`](Papers/arxiv_2406_07989/ChannelTraining.lean) | Multi-path channel, exhaustive polar-codebook optimality, focusing separation, fixed-TD switch quantization, Riemann-sum Fresnel limit, 3 dB Fresnel root, and separability |
| [`OffGridTraining.lean`](Papers/arxiv_2406_07989/OffGridTraining.lean) | Multi-pilot on-grid search, auxiliary ellipse intersection and 2D Newton quadratic convergence, matched filter optimality, and achievable rate bounds |
| [`Errata.lean`](Papers/arxiv_2406_07989/Errata.lean) | 10 GHz and 30 GHz XL-MIMO parameter verifications, joint soundness instantiation, and machine-checked counterexamples for source discrepancies |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_07989
lake exe axioms --module Papers.arxiv_2406_07989
```
