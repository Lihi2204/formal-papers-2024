# Formalization of `arXiv:2406.00300v3`: Learning-Theoretic Coded Computing (`LeTCC`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Title**: *Coded Computing for Resilient Distributed Computing: A Learning-Theoretic Framework*
- **Authors**: Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali
- **Source Version**: `arXiv:2406.00300v3` (`neurips_2024.tex`)

Below are mathematical discrepancies identified in the compiled statements and proof derivations of
`arXiv:2406.00300v3`, together with their mechanized counterexamples on the canonical carriers and
the amended statements proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
None of these items alter the paper's asymptotic convergence rates in `N`.

### 1. Interior Minimum Knot-Gap Bound `Δ_min ≤ 2 / N`

- **Location**: Appendix B.1 (Proof of Theorem 1) and Appendix B.2 (Proof of Theorem 2).
- **Source statement**: For `N` ordered worker knots `-1 < β_1 < … < β_N < 1` in `Ω = (-1, 1)`,
  the proof writes `Δ_min := min_{n ∈ [N - 1]} (β_{n + 1} - β_n) ≤ 2 / N`.
- **Analysis and counterexample**: Because `N` interior points in an interval of length `2` define
  `N - 1` interior consecutive gaps (plus two boundary gaps `β_1 - (-1)` and `1 - β_N` excluded from
  `Δ_min`), the sharp upper bound is `Δ_min < 2 / (N - 1)`. At `N = 2` with `β = (-9/10, 9/10)`,
  `Δ_min = 9/5 > 1 = 2/2` (`Papers.arxiv_2406_00300.erratum_betaDeltaMin_gt_two_div_N` in
  `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
- **Formalization**: `Papers.arxiv_2406_00300.betaDeltaMin_lt_two_div_sub_one` and
  `Papers.arxiv_2406_00300.betaDeltaMin_le_four_div` (`Papers/arxiv_2406_00300/SobolevPrelim.lean`)
  establish `Δ_min < 2 / (N - 1) ≤ 4 / N` for all `N ≥ 2`, giving `Δ_max ≤ 4 B / N` (`J = 4 B`).

### 2. Basepoint Shift in the Kimeldorf--Wahba Reproducing Kernel on `(a, b)`

- **Location**: Appendix A.1, Proposition 2 / Eq. (43).
- **Source statement**: For `Ω = (a, b)` equipped with the left-endpoint Kimeldorf--Wahba norm
  `‖g‖^2 = ∑_{i = 0}^{m - 1} |g^{(i)}(a)|^2 + ∫_a^b |g^{(m)}(t)|^2 dt` in Appendix A.1,
  Eq. (43) writes the polynomial nullspace kernel as `∑_{j = 0}^{m - 1} t^j s^j / (j!)^2`
  (the specialization to `a = 0`).
- **Analysis and counterexample**: When `a ≠ 0` — in particular on the paper's domain
  `(a, b) = (-1, 1)` — the Taylor basis dual to `(g(a), …, g^{(m - 1)}(a))` is `(t - a)^j / j!`,
  not `t^j / j!`. On `(-1, 1)` with `m = 2`, `s = 0`, and `u(t) = t`, the unshifted expression
  evaluates to `1` and has Kimeldorf--Wahba inner product `u(-1) · 1 = -1 ≠ 0 = u(0)`
  (`Papers.arxiv_2406_00300.erratum_kernel_unshifted_at_neg_one` in
  `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
- **Formalization**: `Papers.arxiv_2406_00300.prop2_sobolev_kernel_formula`
  (`Papers/arxiv_2406_00300/SobolevPrelim.lean`) proves the shifted Taylor--Peano kernel formula
  with `∑_{j = 0}^{m - 1} (t - a)^j (s - a)^j / (j!)^2` for arbitrary `a < b`.

### 3. Interval-Length Factor `(b - a)` in Ragozin's Scale Parameter `L`

- **Location**: Appendix A.2, Theorem 6 and Eq. (45).
- **Source statement**: For the unweighted sample-average smoothing-spline objective
  `(1 / n) ∑_{i = 1}^n (g(t_i) - y_i)^2 + λ ∫_a^b (g^{(m)}(t))^2 dt` (Eq. (45)),
  Theorem 6 writes `L = p_{2(m - 1)}(Δ_max / Δ_min) · (n Δ_max / (b - a)) · (λ / 2) + D(m) Δ_max^{2m}`
  with `p_{2(m - 1)}`, `D(m)`, and `H(m, j)` depending only on `(m, j)`.
- **Analysis and counterexample**: In Ragozin (1983), quadrature weights sum to `b - a`, whereas
  Eq. (45) normalizes the empirical sum by `1 / n`. Dividing by `b - a` makes the first term of
  `L` scale as `(b - a)^{2m - 1}` instead of `(b - a)^{2m}`. For `m = 1, j = 0` and any proposed
  interval-independent constants `(p_0, D_1, H_0)`, on `[0, K_0^4]` with `λ = K_0^6`, equispaced
  knots, and `f(x) = x`, the squared `L^2` error grows as `K_0^{12}` while `H_0 · L_paper · ‖f'‖_{L^2}^2`
  grows only as `K_0^{10}` (`Papers.arxiv_2406_00300.erratum_thm6_ragozinL_interval_scaling` in
  `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
- **Formalization**: `SmoothingSpline.ragozin_error_bound`
  (`PaperLib/NumericalAnalysis/Approximation/SmoothingSplineRates.lean`) and
  `Papers.arxiv_2406_00300.thm6_ragozin_noiseless`
  (`Papers/arxiv_2406_00300/NoiselessAndEncoder.lean`) prove Theorem 6 with the homogeneous scale
  parameter `ragozinL a b m t λ = p_{2(m - 1)}(Δ_max / Δ_min) · (n Δ_max) · (λ / 2) + D(m) Δ_max^{2m}`
  (differing only by a constant factor of `2` on `(-1, 1)`).

### 4. Pure-Noise Spline Variance Term and Large-`λ_0` Growth in Utreras's Bound

- **Location**: Appendix A.2 (smoothing-spline bias--variance decomposition and Theorem 7) and
  Appendix B.2 (noisy decoder variance decomposition).
- **Source statement**: The bias--variance decomposition in Appendix A.2, Theorem 7, and its
  application in Appendix B.2 write `f - S_{λ, n, m}[y](ε)` inside the noise-variance expectation
  instead of the linear noise spline `S_{λ, n, m}(ε)`, and Theorem 7 writes
  `Q(m, j, λ_0) = w(m, j) λ_0^{1/(2m)} + w̃(m, j)` for all `0 ≤ j ≤ m` and `λ_0 > 0`.
- **Analysis and counterexamples**:
  1. At `σ_0 = 0` (`ε = 0`) and constant target `f(x) = 1` on `(-1, 1)`, `S_{λ, 2, 2}(0) = 0`, so
     `‖f - S_{λ, 2, 2}(0)‖_{L^2}^2 = 2 > 0`, violating both the Appendix A.2 bias--variance
     decomposition (since `f - S(f) = 0`) and Theorem 7's `O(σ_0^2)` right-hand side
     (`Papers.arxiv_2406_00300.erratum_eq39_thm7_nonzero_target_at_zero_noise` in
     `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
  2. For `j ≥ 1` and unbounded `λ_0 > (b - a)^{2m}`, the unpenalized polynomial nullspace contributes
     a `λ`-independent variance floor: on `(-1, 1)` with `m = 2, n = 2, j = 1`, knots `(-1/2, 1/2)`,
     and unit-variance uncorrelated noise, `S_λ(ε)` is affine for every `λ > 0` with
     `𝔼[‖(S_λ(ε))'‖_{L^2}^2] = 4`, requiring `Q(2, 1, λ_0) ≥ 8 λ_0^{3/4}` as `λ_0 → ∞`
     (`SmoothingSpline.not_utreras_subcritical_lam0_growth` in
     `PaperLib/NumericalAnalysis/Approximation/SplineInfluenceSpectrum.lean`).
- **Formalization**: `Papers.arxiv_2406_00300.eq39_spline_bias_variance`
  (`Papers/arxiv_2406_00300/NoiselessAndEncoder.lean`), `Papers.arxiv_2406_00300.thm7_utreras_noisy`,
  and `Papers.arxiv_2406_00300.thm7_utreras_small_lam` (`Papers/arxiv_2406_00300/NoisyRates.lean`)
  establish the exact bias--variance identity with `S_{λ, n, m}(ε)`, the `w λ_0^{1/(2m)} + w̃`
  bound whenever `λ ≤ (b - a)^{2m}` (and at `j = 0` for all `λ_0 > 0`), and `utrerasQ` with
  `max(λ_0^{1/(2m)}, λ_0^{(2j+1)/(2m)})` for arbitrary `λ_0 > 0`.

### 5. Noisy Residual Zero-Crossing, `C(λ_0)` Monotonicity, and Surviving Mesh-Ratio `S`-Dependence in Theorem 2

- **Location**: Section 4, Theorem 2 (Eqs. (8)--(9)) and Section 4, Theorem 4; Appendix B, Lemma 4
  and the discrete-to-continuous quadrature bound; and Appendix B.2 (Proof of Theorem 2).
- **Source statement**: In Appendix B, the discrete-to-continuous quadrature bound estimates
  `𝔼[(2/K) ∑_k h(α_k)^2]` under worker noise via Appendix B, Lemma 5 (which assumes a zero crossing
  `h(x_0) = 0` proved in Appendix B, Lemma 4 only for noiseless residuals); Appendix B.2 applies
  Theorem 7 on surviving worker knots `ℱ` with `Δ_max^ℱ / Δ_min^ℱ ≤ (S + 1) B` while treating
  `Q_0(λ_0), Q_1(λ_0)` as `S`-independent constants (yielding `O(S^{8/5} N^{-3/5})` in Section 4,
  Theorem 4); and Appendix B.2 defines
  `C(λ_0) = max(4, λ_0)^{1/2} / max(λ_0^{1/4}, w̃_max / w_max)` while Section 4, Theorem 2 states
  that `C(λ_0)` in Eq. (8) is an increasing function of `λ_0`.
- **Analysis and counterexamples**:
  1. Under additive worker noise, `h = u_dec - f ∘ u_enc` need not vanish on `(-1, 1)`: for `g = 0`
     and noisy observations `y_sub = (1, 1)`, `u_dec(x) = 1` for all `x ∈ [-1, 1]`
     (`Papers.arxiv_2406_00300.erratum_lem4_noisy_constant_shift_no_zero_crossing` in
     `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
  2. When `w̃_max = w_max = 1`, the ratio `max(4, λ_0)^{1/2} / max(λ_0^{1/4}, 1)` equals `2` at
     `λ_0 = 1` and `√2 < 2` at `λ_0 = 4`, so it is strictly decreasing on `[1, 4]`
     (`Papers.arxiv_2406_00300.erratum_thm2_c_ratio_not_increasing` in
     `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`); in `a λ_d^{3/4} + b λ_d^{-1/2}`, both `a`
     and `b` grow with `λ_0`, so the optimized value `≍ a^{2/5} b^{3/5}` carries their product
     (monotone increasing in `λ_0`), whereas `λ_d^* = (2b / (3a))^{4/5}` carries their ratio.
  3. Because Utreras's variance constant `Q(m, j, B_surv, λ_0)` grows polynomially in the surviving
     grid mesh ratio `B_surv = Δ_max^ℱ / Δ_min^ℱ` (which can reach `(S + 1) B` under `S` consecutive
     stragglers on uniform grids `N ≥ S + 2`, and strictly exceeds `S` for some `|A| ≥ N - S` on
     *every* ordered grid `β` with `N ≥ 2S + 2`), no `S`-independent `B_surv` or `S`-independent
     Utreras constant `Q_0` holds across arbitrary `S`-straggler subsets: specifically, on
     `N = S + 2` equispaced knots (`B = 1`, `λ = ((N - S)^4)⁻¹ = 1/16`, `σ_0 = 1`) with surviving
     boundary workers `A = {S, S + 1}`, the spline interpolates the two surviving values affinely
     and `𝔼[‖S_λ(ε_A)‖_{L^2}^2] ≥ (S + 3)^2 / 3 → ∞` while `(Q_0 σ_0^2 / (N - S)) λ^{-1/4} = Q_0`
     (`Papers.arxiv_2406_00300.erratum_uniform_grid_consecutive_stragglers_ratio_ge_succ`,
     `erratum_arbitrary_grid_surv_ratio_gt_S`, and `erratum_utreras_surviving_Q0_unbounded` in
     `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
- **Formalization**: `Papers.arxiv_2406_00300.avg_eval_sq_le_l2_add_four_sqrt`
  (`Papers/arxiv_2406_00300/IntermediateBounds.lean`) bounds `(2/K) ∑_k h(α_k)^2` unconditionally by
  `‖h‖_{L^2}^2 + 4 ‖h‖_{L^2} ‖h'‖_{L^2}` without zero crossings; `thm2_conv_rate_noisy`
  (`Papers/arxiv_2406_00300/NoisyRates.lean`) and `thm4_conv_rate_noisy`
  (`Papers/arxiv_2406_00300/NoisyEncoderAndMultiOutput.lean`) prove the unconditional
  `O_S(N^{-3/5})` rate under `hB` alone with explicit `(S + 1)^{83/20}` dependence (`thm2CLam0_uncond_le`,
  `thm4NoisyConst_uncond_le`) and monotone increasing `thm2CLam0`; and the realization-scoped
  `*_of_survMeshRatio` variants prove the exact `O((S + 1)^{8/5} N^{-3/5})` scaling whenever all
  realized subsets `ℱ(ω)` satisfy `Δ_max^{ℱ(ω)} / Δ_min^{ℱ(ω)} ≤ B_surv` (witnessed for all
  `S ≥ 1` in `survMeshRatio_nonvacuous_arbitrary_S`).

### 6. Non-Degenerate Lipschitz Constant `q > 0`, Dimension Typo, and Natural-Spline Nullspace in Proposition 1 & Lemma 6

- **Location**: Section 4, Proposition 1 (Eqs. (11)--(12)) and Appendix B.4, Lemma 6.
- **Source statement**: Proposition 1(ii) asserts `‖u^*‖_{H̃^2}^2 ≤ M(α, x)` for the minimizer `u^*`
  of `\widetilde{R}(u)` (Eq. (12)) without stating `q > 0` (and `K ≥ 2`); Appendix B.4, Lemma 6
  prints `(\|\Phi\|_F^2 / K)^{K/2}` in its statement instead of dimension `d = K + 4` (which
  appears in its proof); and Appendix B.4 applies Lemma 6 (`< (2 / |det Φ|) (‖Φ‖_F^2 / d)^{d/2}`)
  to the full natural cubic spline basis `{b_k}` on `(-1, 1)` with
  `Φ_{ij} = ∫_{-1}^1 b_i''(t) b_j''(t) dt`.
- **Analysis and counterexamples**:
  1. When `q = 0`, the empirical data term in `\widetilde{R}(u)` vanishes identically, so every
     constant function `u(t) = c` (`u'' = 0`) globally minimizes `\widetilde{R}` with arbitrarily
     large `‖u‖_{H̃^2}^2 = c^2 > M`
     (`Papers.arxiv_2406_00300.erratum_prop1_zero_lipschitz_unbounded_minimizer` in
     `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
  2. Because the natural spline space on `(-1, 1)` contains the `2`-dimensional affine nullspace
     `{c_0 + c_1 t}` where `u'' = 0`, any spanning basis `{b_k}` has `det Φ = 0` (`¬ Φ.PosDef`), so
     `1 / |det Φ|` is undefined (`Papers.arxiv_2406_00300.erratum_natural_spline_gram_singular` in
     `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`); in addition, Lemma 6's strict `<`
     requires nonzero OLS projection `N^T x ≠ 0` (`ξ̃ ≠ 0`) and dimension `d = K + 4`.
- **Formalization**: `Papers.arxiv_2406_00300.lem6_ridge_weight_upperbound`
  (`Papers/arxiv_2406_00300/RidgeAndRepresenter.lean`) proves Lemma 6 for general dimension `d ≥ 1`,
  genuinely positive-definite `Φ ≻ 0`, and full-column-rank `N`, while
  `Papers.arxiv_2406_00300.prop1_encoder_optimal` (`Papers/arxiv_2406_00300/NoiselessAndEncoder.lean`)
  proves Proposition 1(i)--(ii) directly for all `q > 0`, `λ_e > 0`, and `K ≥ 2` with `prop1M α x`
  depending exclusively on `(α, x)`.

### 7. Berrut Coded Computing `S`-Exponent in Appendix C.1

- **Location**: Appendix C.1 (Comparison with Berrut Coded Computing).
- **Source statement**: From the uniform error bounds in Appendix C.1 with Lebesgue factor
  `R = (S + 1)(S + 3)π^2 / 4` and trigonometric factor `sin((S + 1)π / (2N))`, Appendix C.1 derives
  `‖f̂_{BACC} - f ∘ u_enc‖_{L^2}^2 ≤ ℒ(Ω) · ‖f̂_{BACC} - f ∘ u_enc‖_{L^∞}^2 ≤ O(S^4 N^{-2})`.
- **Analysis and counterexample**: Because `1 + R = Θ(S^2)` and `sin((S + 1)π / (2N)) = O((S + 1)/N)`,
  squaring the right-hand side yields `O((S + 1)^6 N^{-2})`, not `O(S^4 N^{-2})`. Along `N = 2(S + 1)`,
  the squared uniform envelope evaluates to `4 (1 + R)^2 ≥ 16 (S + 1)^4`, exceeding `C S^4 / N^2 ≤
  |C| (S + 1)^2 / 4` for every proposed constant `C: ℝ` (`Papers.arxiv_2406_00300.erratum_berrut_rate_exceeds_S4_inv_N2`
  in `Papers/arxiv_2406_00300/ErrataCounterexamples.lean`).
- **Formalization**: `Papers.arxiv_2406_00300.berrut_l2_error_bound_odd`,
  `berrut_l2_error_bound_even`, and `berrut_l2_error_bound`
  (`Papers/arxiv_2406_00300/RidgeAndRepresenter.lean`) prove the exact `O((S + 1)^6 / N^2)` squared
  `L^2((-1, 1))` bound (yielding `O(N^{-2})` for fixed `S`, strictly slower in `N` than `LeTCC`'s
  `O(N^{-3})`).

## Source & Attribution

- **Title**: *Coded Computing for Resilient Distributed Computing: A Learning-Theoretic Framework*
- **Author(s)**: Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali
- **Copyright**: Copyright © 2026 Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00300 (`arXiv:2406.00300v3`); 38th Conference on Neural Information Processing Systems (NeurIPS 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization (in `namespace Papers.arxiv_2406_00300`) of the mathematical framework, Sobolev/RKHS foundations, smoothing-spline decoder theory, ridge-regularized encoder theory, convergence rates, and multi-output extensions in `arXiv:2406.00300v3`.

- **Canonical Carriers**:
  - Euclidean spaces `Vec d := EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
  - Reproducing kernel Hilbert spaces `RKHS` (`Mathlib.Analysis.InnerProductSpace.Reproducing`) and positive-semidefinite kernel bridge (`PaperLib.Analysis.PositiveDefinite.Aronszajn`).
  - Second- and $m$-th-order interval Sobolev Hilbert spaces `SmoothingSpline.IntervalH2`, `SmoothingSpline.IntervalHm`, `SmoothingSpline.IntervalHm0`, reproducing kernels `intervalHmKernel` / `intervalHm0Kernel`, and smoothing-spline estimators `smoothingSplineHm` (`PaperLib.NumericalAnalysis.Approximation.IntervalSobolevRKHS`).
  - One-dimensional Gagliardo–Nirenberg–Sobolev interpolation (`MeasureTheory.leoni_interval_interp`, `PaperLib.Analysis.Sobolev.IntervalInterpolation`), Ragozin's noiseless spline error theory (`SmoothingSpline.ragozin_error_bound`, `PaperLib.NumericalAnalysis.Approximation.SmoothingSplineRates`), and Utreras's influence-matrix spectral variance bounds (`SmoothingSpline.utreras_variance_bound`, `PaperLib.NumericalAnalysis.Approximation.SplineInfluenceSpectrum`).
  - Probability independence `ProbabilityTheory.IndepFun` (`Mathlib.Probability.Independence.Basic`) and Hermitian eigenvalue spectra `Matrix.IsHermitian.eigenvalues` (`Mathlib.Analysis.Matrix.Spectrum`).

## Module Map

### Paper Modules (`Papers/arxiv_2406_00300/`)
- [`Papers/arxiv_2406_00300.lean`](Papers/arxiv_2406_00300/): Root umbrella re-exporting all modules in `namespace Papers.arxiv_2406_00300`.
- [`Defs.lean`](Papers/arxiv_2406_00300/Defs.lean): Stochastic worker-straggler and additive-noise model (`IsStragglerProcess`, `IsWorkerNoise`, `StragglerNoiseIndep`, `CanonicalSample`), empirical risk decomposition (`letccRisk`, `decLoss`, `encLoss`, Appendix B Lemma 2), and second-order smoothing-spline decoder (`optimalDecoder`, uniqueness, and representer form Eq. (5)).
- [`SobolevPrelim.lean`](Papers/arxiv_2406_00300/SobolevPrelim.lean): Worker knot spacing (`betaDeltaMax`, `betaDeltaMin`, surviving subset ratios `subBetaMeshRatio_le`, sharp `2 / (N - 1)` and `4 / N` bounds) and Appendix A.1 Sobolev definitions, Leoni interpolation corollaries, norm equivalence on `(a, b)` and `(-1, 1)`, and the shifted Kimeldorf–Wahba reproducing kernel formula (Proposition 2, Eq. (43)).
- [`IntermediateBounds.lean`](Papers/arxiv_2406_00300/IntermediateBounds.lean): Appendix B intermediate inequalities: composition closure $f \circ u_{\mathrm{enc}} \in \mathcal{H}^2((-1, 1); \mathbb{R})$ (Appendix B, Lemma 3), Poincaré inequality with zero crossing (Appendix B, Lemma 4), $L^\infty$ residual bounds (Appendix B, Lemma 5), and discrete-to-continuous quadrature bounds (the Appendix B quadrature bound and an unconditional noisy analogue).
- [`RidgeAndRepresenter.lean`](Papers/arxiv_2406_00300/RidgeAndRepresenter.lean): Positive-definite condition number bound via Guggenheimer's inequality, ridge-regression weight bound (Appendix B.4, Lemma 6), finite-dimensional kernel representer theorem for the encoder objective (`thm3_encoder_representer_span`), and Appendix C.1 Berrut rational coded computing $L^2$ error bounds (`berrut_l2_error_bound`).
- [`NoiselessAndEncoder.lean`](Papers/arxiv_2406_00300/NoiselessAndEncoder.lean): Appendix A.2 Ragozin noiseless spline bound (Theorem 6, Eq. (45)), exact bias–variance decomposition (Appendix A.2), noiseless decoder rate (Section 4, Theorem 1), noiseless optimal encoder representer theorem (Section 4, Theorem 3, $\sigma_0 = 0$), linear-encoder upper bound (Section 4, Proposition 1), and noiseless overall `LeTCC` convergence rate $O((S + 1)^3 N^{-3})$ (Section 4, Theorem 4, $\sigma_0 = 0$).
- [`NoisyRates.lean`](Papers/arxiv_2406_00300/NoisyRates.lean): Appendix A.2 Utreras noisy spline variance bounds and sharpness (Theorem 7), and Section 4, Theorem 2 noisy decoder rate with general and optimal $\lambda_{\mathrm{d}}^*$ (`thm2_decLoss_noisy_general_lam`, `thm2_conv_rate_noisy_general_lam`, `thm2_conv_rate_noisy`, and realization-scoped `*_of_survMeshRatio` variants).
- [`NoisyEncoderAndMultiOutput.lean`](Papers/arxiv_2406_00300/NoisyEncoderAndMultiOutput.lean): Section 4, Theorem 3 noisy optimal encoder representer theorem (`thm3_optimal_encoder_noisy`, `thm3_exists_kernel_optimal_encoder_noisy`), Section 4, Theorem 4 noisy overall `LeTCC` convergence rate (`thm4_conv_rate_noisy`, proving unconditional $O_S(N^{-3/5})$ with explicit $(S + 1)^{83/20}$ factor vs. $O((S + 1)^{8/5} N^{-3/5})$ under a realization-scoped surviving mesh-ratio bound `*_of_survMeshRatio`), Appendix G multi-output noisy risk bounds, and intended-domain non-vacuity witnesses (`joint_letcc_nonvacuity`, `survMeshRatio_nonvacuous_arbitrary_S`).
- [`MultiOutputNoiseless.lean`](Papers/arxiv_2406_00300/MultiOutputNoiseless.lean): Appendix G multi-output noiseless decoder and risk/rate extensions (`optimalVectorDecoder`, `multiOutput_thm1_conv_rate_noiseless`, `multiOutput_thm3_optimal_encoder_noiseless`, `multiOutput_thm4_conv_rate_noiseless`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2406_00300/ErrataCounterexamples.lean): Mechanized genuine-carrier counterexamples for the compiled discrepancies documented in [Formalization Notes](#formalization-notes).

### Reusable Library Leaves (`PaperLib/`)
- `PaperLib/Analysis/Sobolev/IntervalInterpolation.lean`: One-dimensional `IsIntervalACOn` Sobolev interpolation inequalities (`leoni_interval_interp`, `leoni_interval_interp_infty_l2`, `leoni_interval_interp_sub_min`).
- `PaperLib/NumericalAnalysis/Approximation/IntervalSobolevRKHS.lean`: $m$-th-order interval Sobolev Hilbert spaces `IntervalHm` / `IntervalHm0`, reproducing kernels, and smoothing-spline minimizers `smoothingSplineHm`.
- `PaperLib/NumericalAnalysis/Approximation/SmoothingSplineRates.lean`: Ragozin's smoothing-spline error bound (`ragozin_error_bound`) and exact bias–variance identity (`smoothingSpline_bias_variance`).
- `PaperLib/NumericalAnalysis/Approximation/SplineInfluenceSpectrum.lean`: Influence-matrix spectral trace bounds (`influenceMatrix_trace_le`), Utreras's noisy variance estimates (`utreras_variance_bound`, `utreras_variance_bound_small_lam`), combined MISE bound (`ragozin_utreras_mise_bound`), and large-$\lambda_0$ sharpness (`not_utreras_subcritical_lam0_growth`).

## Statement Correspondence

| Compiled Source Item (`neurips_2024.tex`) | Source Location | Lean Declaration (`Papers.arxiv_2406_00300.*`) | Module |
|:--- |:--- |:--- |:--- |
| Risk decomposition $\mathcal{R} \le \mathcal{L}_{\mathrm{enc}} + \mathcal{L}_{\mathrm{dec}}$ | Section 3.1, Eq. (2) | `letccRisk_le_decLoss_add_encLoss`, `letccRiskScalar_le_decLossScalar_add_encLossScalar` | `Defs.lean` |
| Decoder optimality & spline form | Section 4, Eqs. (4)–(5) | `isMinOn_optimalDecoder`, `optimalDecoder_unique`, `optimalDecoder_eq_affine_add_kernel` | `Defs.lean` |
| Theorem 1 (Noiseless decoder bound) | Section 4, Theorem 1 (Eq. (7)) | `thm1_decLoss_noiseless`, `thm1_conv_rate_noiseless` | `NoiselessAndEncoder.lean` |
| Theorem 2 (Noisy decoder bound) | Section 4, Theorem 2 (Eqs. (8)–(9)) | `thm2_decLoss_noisy_general_lam`, `thm2_conv_rate_noisy_general_lam`, `thm2_conv_rate_noisy`, `*_of_survMeshRatio` | `NoisyRates.lean` |
| Theorem 3 (Optimal encoder representer) | Section 4, Theorem 3 (Eq. (10)) | `thm3_optimal_encoder_noiseless`, `thm3_exists_kernel_optimal_encoder_noiseless`, `thm3_optimal_encoder_noisy`, `thm3_exists_kernel_optimal_encoder_noisy`, `*_of_survMeshRatio` | `NoiselessAndEncoder.lean`, `NoisyEncoderAndMultiOutput.lean` |
| Proposition 1 (Encoder norm upper bound) | Section 4, Proposition 1 (Eqs. (11)–(12)) | `prop1_encoder_optimal`, `prop1_letccRisk_le_encoderLinearUpperBound` | `NoiselessAndEncoder.lean` |
| Theorem 4 (Overall `LeTCC` convergence rate) | Section 4, Theorem 4 | `thm4_conv_rate_noiseless`, `thm4_conv_rate_noisy`, `thm4_conv_rate_noisy_of_survMeshRatio` | `NoiselessAndEncoder.lean`, `NoisyEncoderAndMultiOutput.lean` |
| Definition 1 ($W^{m,p}$) | Appendix A.1, Definition 1 | `sobolevNormLp`, `sobolevNormTop` | `SobolevPrelim.lean` |
| Definition 2 ($W_0^{m,p}$) | Appendix A.1, Definition 2 | `sobolevZeroNormLp`, `sobolevZeroNormTop` | `SobolevPrelim.lean` |
| Theorem 5 (Leoni Thm. 7.34) | Appendix A.1, Theorem 5 | `thm5_leoni_interp` | `SobolevPrelim.lean` |
| Corollary 1 ($L^2$–$L^\infty$) | Appendix A.1, Corollary 1 | `cor1_leoni_l2_infty` | `SobolevPrelim.lean` |
| Corollary 2 (Leoni Cor. 7.36) | Appendix A.1, Corollary 2 | `cor2_leoni_sub_min` | `SobolevPrelim.lean` |
| Corollary 3 ($W^{2,2}$ case) | Appendix A.1, Corollary 3 | `cor3_w22_interp` | `SobolevPrelim.lean` |
| Lemma 1 (Norm equivalence) | Appendix A.1, Lemma 1 | `lem1_norm_equiv` | `SobolevPrelim.lean` |
| Corollary 4 (On $(-1, 1)$) | Appendix A.1, Corollary 4 | `cor4_norm_equiv_unit` | `SobolevPrelim.lean` |
| Corollary 5 (Vector-valued) | Appendix A.1, Corollary 5 | `cor5_norm_equiv_vec` | `SobolevPrelim.lean` |
| Proposition 2 (Sobolev RKHS) | Appendix A.1, Proposition 2 (Eq. (43)) | `prop2_sobolev_rkhs`, `prop2_sobolev_kernel_formula` | `SobolevPrelim.lean` |
| Theorem 6 (Ragozin bound) | Appendix A.2, Theorem 6 (Eq. (45)) | `thm6_ragozin_noiseless`, `thm6_ragozin_decoder_bounds` | `NoiselessAndEncoder.lean` |
| Smoothing-spline bias–variance decomposition | Appendix A.2 | `eq39_spline_bias_variance`, `eq39_optimalDecoder_bias_variance` | `NoiselessAndEncoder.lean` |
| Theorem 7 (Utreras bound) | Appendix A.2, Theorem 7 | `thm7_utreras_noisy`, `thm7_utreras_small_lam`, `thm7_utreras_lam0_sharpness`, `thm7_optimalDecoder_mise_bounds` | `NoisyRates.lean` |
| Lemma 2 (Lipschitz $\mathcal{L}_{\mathrm{enc}}$) | Appendix B, Lemma 2 | `encLoss_le_of_lipschitz`, `encLoss_scalar_le_of_lipschitz` | `Defs.lean` |
| Lemma 3 ($f \circ u_{\mathrm{enc}} \in \mathcal{H}^2$) | Appendix B, Lemma 3 | `lem2_comp_sobolev` | `IntermediateBounds.lean` |
| Lemma 4 (Poincaré zero crossing) | Appendix B, Lemma 4 | `lem4_poincare_zero_crossing_sq`, `lem4_poincare_zero_crossing` | `IntermediateBounds.lean` |
| Lemma 5 ($L^\infty$ residual bound) | Appendix B, Lemma 5 | `lem5_noiseless_decoder_infty` | `IntermediateBounds.lean` |
| Lemma 6 (Ridge weight bound) | Appendix B.4, Lemma 6 | `lem6_ridge_weight_upperbound`, `lem6_ridge_weight_lt_of_mulVec_ne_zero` | `RidgeAndRepresenter.lean` |
| Berrut coded computing rate | Appendix C.1 | `berrut_l2_error_bound_odd`, `berrut_l2_error_bound_even`, `berrut_l2_error_bound` | `RidgeAndRepresenter.lean` |
| Multi-output `LeTCC` | Appendix G | `optimalVectorDecoder`, `multiOutput_thm1_conv_rate_noiseless`, `multiOutput_thm3_optimal_encoder_noiseless`, `multiOutput_thm4_conv_rate_noiseless`, `multiOutput_noisy_letccRisk_le_sum`, `multiOutput_noisy_letccRisk_opt_le_sum` | `MultiOutputNoiseless.lean`, `NoisyEncoderAndMultiOutput.lean` |

## Formalization Context

- **Non-theorem empirical and complexity sections**: Section 5 (Experimental Results, MNIST/CIFAR-10/ViT empirical plots), Appendix C.2 (complexity comparison), Appendix D (Lagrange coded computing numerical plots), Appendix E (hyperparameter sensitivity plots), and Appendix F (coded image visualizations) present empirical benchmarks and runtime discussions rather than mathematical theorems, and are therefore outside the formalized theorem inventory.
- **Noisy $S$-dependence**: Under only the base grid hypothesis $\Delta_{\max} / \Delta_{\min} \le B$, Section 4, Theorem 4 holds unconditionally at rate $O_S(N^{-3/5})$ with an explicit polynomial factor $(S + 1)^{83/20}$ (`thm4_conv_rate_noisy`), whereas the uniform $O((S + 1)^{8/5} N^{-3/5})$ scaling holds whenever all realized straggler subsets $\mathcal{F}(\omega)$ maintain bounded surviving mesh ratio $\Delta_{\max}^{\mathcal{F}(\omega)} / \Delta_{\min}^{\mathcal{F}(\omega)} \le B_{\mathrm{surv}}$ (`thm4_conv_rate_noisy_of_survMeshRatio`, witnessed for arbitrary $S \ge 1$ in `survMeshRatio_nonvacuous_arbitrary_S`).
- **Formalization notes**: Seven mathematical discrepancies in `arXiv:2406.00300v3` (interior minimum knot gap $2 / N$ vs. $2 / (N - 1)$, left-endpoint shift $(t - a)^j$ in the Kimeldorf–Wahba kernel, $(b - a)$ scaling in Ragozin's $L$, pure-noise spline $S_\lambda(\varepsilon)$ and large-$\lambda_0$ growth in Utreras's bound, noisy residual zero-crossing / $C(\lambda_0)$ ratio monotonicity / surviving-grid $S$-dependence in Theorem 2, $q > 0$ and $K + 4$ vs. $K$ nullspace positivity in Proposition 1 & Lemma 6, and $O(S^4 N^{-2})$ vs. $O((S + 1)^6 N^{-2})$ in Appendix C.1 Berrut coded computing) are documented with mechanized counterexamples and amended theorems in [Formalization Notes](#formalization-notes).
