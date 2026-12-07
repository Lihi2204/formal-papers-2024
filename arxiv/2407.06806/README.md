# Formalization of Spodarev (`arXiv:2407.06806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evgeny Spodarev, *A Fubini--type limit theorem for the integrated
hyperuniform infinitely divisible moving averages* (`arXiv:2407.06806v1`, submitted 2024-07-09;
compiled source `main.tex`).

## Formalization Notes

This note documents statement discrepancies found while formalizing Evgeny Spodarev,
*A Fubini--type limit theorem for the integrated hyperuniform infinitely divisible moving averages*
(`arXiv:2407.06806v1`, submitted 2024-07-09; compiled source `main.tex`).
All counterexamples and amended theorems are proved in Lean 4 without extra axioms (using only
standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1 (`thm:LTMA`, `main.tex` lines 218–222 and 236–261): Missing Upper-Endpoint Term in the 1D Limit

- **Statement in `main.tex` (`thm:LTMA`)**: Claims that for a stationary measurable ID
  moving average `X(t) = ∫_ℝ f(t - x) Λ(dx)` with `f = g'` a.e. (`g ∈ W^{1,1}(ℝ)`),
  `∫_ℝ |y| ν(dy) < ∞`, and Rajput–Rosiński `(iii)`, the finite-dimensional distributions of
  `S_{T,l} = ∫_l^{T+l} X(t) dt` converge weakly as `T → +∞` to those of the single-term
  moving average `{-∫_ℝ g(l - s) Λ(ds), l ∈ ℝ}`.
- **Reason for discrepancy**: In the proof (`main.tex` lines 245–246),
  `J_T(s) = ∑_j z_j ∫_{l_j - s}^{T + l_j - s} f(x) dx = ∑_j z_j (g(l_j - s + T) - g(l_j - s))`.
  Although `g(l_j - s + T) → 0` pointwise for each fixed `s`, the translated term `g(l_j - s + T)`
  moves to spatial infinity while preserving its `L^1(ds)` mass. In the Lévy–Khintchine exponent
  `∫_{ℝ × ℝ} (exp(i y ∑_j z_j (g(l_j - s + T) - g(l_j - s))) - 1) ds ν(dy)`, the two spatial
  bumps `l_j - s + T` and `l_j - s` separate as `T → +∞` so their cross-terms vanish by dominated
  convergence, leaving **twice** the real Lévy exponent (two independent copies of `Λ`), rather
  than one.
- **Formal counterexample (`Papers.arxiv_2407_06806.disproof_literal_thm_LTMA`)**:
  Take the centered unit-jump Lévy measure `ν = Measure.dirac 1` (`IsLevyMeasureReal ν`,
  `∫ |y| ν(dy) = 1 < ∞`, `∫_{|y|>1} y ν(dy) = 0`), kernel potential `g = realLineExpAbs`
  (`x ↦ exp (-|x|)` in `W^{1,1}(ℝ)`), `f(x) = -sign(x) exp (-|x|) =ᵐ g'(x)`, and
  `X = idMovingAverageRealJoint ν f`. All hypotheses of Theorem 1 hold (including centeredness
  `𝔼[X(t)] = 0` and strictly positive variance `0 < cov[X(0), X(0)]`), yet at `l = 0`, `z = 1`, the
  characteristic function of `S_{T,0}` converges in modulus to `exp (-2 I)`, whereas
  `-idMovingAverageReal ν (wholeLineEval g) 0` has modulus `exp (-I)`, with
  `I = ∫_ℝ (1 - cos(exp(-|s|))) ds > 0`.
- **Amended theorem (`Papers.arxiv_2407_06806.tendstoInDistribution_samplePathIntegralReal`)**:
  Under the full hypotheses of Theorem 1, the finite-dimensional distributions of `S_{T,l}`
  converge weakly as `T → +∞` to those of the two-endpoint difference field
  `cornerLimitFieldReal ν g l (θ₁, θ₂) = idMovingAverageReal ν (wholeLineEval g) l θ₁ - idMovingAverageReal ν (wholeLineEval g) l θ₂`
  under the product Poisson law `twoEndpointLimitMeasure ν = P_ν ⊗ P_ν` (two independent copies
  of `∫_ℝ g(l - s) Λ(ds)`).

### 2. Example Part (4) (`main.tex` lines 279–284): Reflection Identity and Single-Term Limit at `m = 1, l_1 = 0`

- **Statement in `main.tex` (lines 281–283)**: Sets `m = 1, l_1 = 0` and claims
  `S_{T,0} →ᵈ ∫_{ℝ^2} y g(s) η(ds, dy)` as `T → +∞`, justified by the reflection identity
  `-∫_{ℝ^2} y g(-s) η(ds, dy) =ᵈ ∫_{ℝ^2} y g(s) η(ds, dy)` via the substitution `s ↦ -s`.
- **Reason for discrepancy**:
  1. Negating a shot-noise integral changes the sign of the jump heights `y ↦ -y` (which is not
     invariant unless `ν` is symmetric, nor can it cancel the compensating drift `a_g` when `∫ g ≠ 0`
     and `∫_{-1}^1 y ν(dy) ≠ 0`).
  2. Even for a centered Lévy measure (`∫_{|y|>1} y ν(dy) = 0`), the single-term shot-noise and
     moving-average distributions do not match the two-endpoint limit `cornerLimitFieldReal ν g 0`
     at `m = 1, l_1 = 0`.
- **Formal counterexamples**:
  - `Papers.arxiv_2407_06806.disproof_literal_example4_reflection_shotNoise`: with the Dickman
    subordinator `ν = dickmanLevyMeasure` (`∫_{|y|>1} y ν(dy) = 0`) and `g = realLineExpAbs`,
    `-∫ y g(-s) η(ds, dy)` has expectation `-2` while `∫ y g(s) η(ds, dy)` has expectation `+2`.
  - `Papers.arxiv_2407_06806.disproof_literal_example4_reflection_idMovingAverage`: with centered
    `ν = Measure.dirac 1` and `g = realLineExpAbs`, `-idMovingAverageReal ν (fun s ↦ g(-s)) 0` and
    `idMovingAverageReal ν g 0` have conjugate characteristic functions at `z = 1` with distinct
    nonzero imaginary parts `± exp (a) sin (β)` (`0 < β = 2 - ∫_ℝ sin(exp(-|s|)) ds < π`).
  - `Papers.arxiv_2407_06806.disproof_literal_example4_convergence`: with centered
    `ν = Measure.dirac 1` and `g = realLineExpAbs`, `S_{T,0}` fails to converge in distribution to
    either `∫ y g(s) η(ds, dy)` or `idMovingAverageReal ν (wholeLineEval g) 0`.
- **Amended results**:
  - `Papers.arxiv_2407_06806.identDistrib_cornerLimitFieldReal_neg` and
    `Papers.arxiv_2407_06806.identDistrib_cornerLimitFieldReal_neg_vec`: the repaired two-endpoint
    limit field satisfies `-cornerLimitFieldReal ν g l =ᵈ cornerLimitFieldReal ν g l` for **every**
    `σ`-finite `ν` and `g ∈ W^{1,1}(ℝ)` (without assuming symmetry of `ν` or `g`), by swapping the
    two independent coordinates `(θ₁, θ₂) ↦ (θ₂, θ₁)`. (For a single copy without symmetry of `ν`,
    spatial reflection `s ↦ -s` still preserves the distribution when the minus sign is retained on
    both sides: `Papers.arxiv_2407_06806.identDistrib_neg_idMovingAverageReal_zero_reflect`.)
  - `Papers.arxiv_2407_06806.tendstoInDistribution_samplePathIntegralReal_zero` and
    `Papers.arxiv_2407_06806.tendstoInDistribution_neg_samplePathIntegralReal_zero`: both `S_{T,0}`
    and `-S_{T,0}` converge in distribution to `cornerLimitFieldReal ν g 0` under
    `twoEndpointLimitMeasure ν`.

### 3. Theorem 2 (`thm:LTMAd`, `main.tex` lines 291–297): `2^d`-Corner Limit in Dimension `d ≥ 1`

- **Statement in `main.tex` (`thm:LTMAd`)**: For `d > 1` (and generally `d ≥ 1`) with
  product kernel `f(x) = ∏_{j=1}^d f_j(x_j)`, `f_j = g_j'` a.e., `g_j ∈ W^{1,1}(ℝ)`, claims that
  all FDDs of `S_{T,l} = ∫_{[0,T]^d + l} X(t) dt` converge weakly as `T → +∞` to the single-term
  field `(-1)^d ∫_{ℝ^d} ∏_{j=1}^d g_j(l_j - x_j) Λ(dx_1, ..., dx_d)`.
- **Reason for discrepancy**: Integrating `∏_{j=1}^d g_j'(t_j - s_j)` over `[0, T]^d + l` produces
  the `d`-fold product `∏_{j=1}^d (g_j(l_j - s_j + T) - g_j(l_j - s_j))`. Expanding over all `2^d`
  corner subsets `I ⊆ {1, ..., d}` yields `2^d` signed kernels
  `(-1)^{d - |I|} ∏_j g_j(l_j - s_j)` translated along distinct corner directions
  `cornerShiftVec d I T ∈ {0, T}^d`. As `T → +∞`, any two distinct subsets `I ≠ J` separate in at
  least one coordinate by `+T`, so all cross-terms vanish and the `2^d` corners become
  asymptotically independent in the limit.
- **Formal counterexamples**:
  - `Papers.arxiv_2407_06806.disproof_literal_thm_LTMAd` (all `d ≥ 1`) and
    `Papers.arxiv_2407_06806.disproof_literal_thm_LTMAd_dim2` (`d = 2`): with centered
    `ν = Measure.dirac 1`, `g_j = realLineExpAbs`, and `f(x) = ∏_j (-sign(x_j) exp (-|x_j|))`,
    all hypotheses of Theorem 2 hold (including `IsAntipersistentKernel`,
    `IsHyperuniformCovariance`, centeredness of `Λ` and `X`, and `0 < cov[X(0), X(0)]`), yet at
    `l = 0`, `z = 1`, the true limit characteristic function has modulus `exp (-2^d I_d) < exp (-I_d)`
    where `I_d = ∫_{ℝ^d} (1 - cos(∏_j exp (-|s_j|))) ds > 0`.
- **Amended theorem (`Papers.arxiv_2407_06806.tendstoInDistribution_sampleBoxIntegral`)**:
  Under the hypotheses of Theorem 2 (`d ≥ 1`), the finite-dimensional distributions of `S_{T,l}`
  converge weakly as `T → +∞` to those of the `2^d`-corner independent sum
  `cornerLimitField d ν g l θ = ∑ I : Finset (Fin d), idMovingAverage d ν (cornerProductKernel g I) l (θ I)`
  under the product Poisson law `cornerLimitMeasure d ν` on `Finset (Fin d) → Measure (ℝ^d × ℝ)`.

## Source & Attribution

- **Title**: *A Fubini-type limit theorem for the integrated hyperuniform infinitely divisible moving averages*
- **Author(s)**: Evgeny Spodarev
- **Copyright**: Copyright © 2024 Evgeny Spodarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06806 (`arXiv:2407.06806v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers/arxiv_2407_06806/` and its supporting `PaperLib/` leaves is proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero additional axioms.

All sections of `main.tex` are formalized. Three literal statements
in `main.tex` (Theorem 1 `thm:LTMA`, Example Part (4), and Theorem 2 `thm:LTMAd`)
omit boundary/corner terms arising from the upper endpoint `T` of integration over `[0, T]^d + l`
and the sign/drift behavior of non-symmetric Lévy measures under spatial reflection. All three are
formally refuted under the full standing hypotheses in `ErrataCounterexamples.lean` and proved in
their repaired multi-corner form (`twoEndpointLimitMeasure` / `cornerLimitFieldReal` for `d = 1`
and `cornerLimitMeasure` / `cornerLimitField` with `2^d` independent corners for `d ≥ 1`); see
`## Formalization Notes`. Standing-hypothesis non-vacuity for the amended theorems is
also formally proved (`nonvacuity_thm_LTMA`, `nonvacuity_thm_LTMAd`).

## Scope Notes on Specific Examples

- **Example 1 (`main.tex` lines 149–159)**: Formalized in `PowerDensityExamples.lean` under a
  symmetric power-law Lévy density `ψ(x) ≤ C / |x|^{1+β}` (`0 < β < 2`) and two-regime kernel
  envelope off `0`, without extra compact-support assumptions.
- **Example (3b), Student `t_τ` Lévy measure (`main.tex` lines 272–278)**: Formalized in
  `StudentTExample.lean`. For `1 < τ`, `studentTLevyMeasure τ` is a valid Lévy measure
  (`isLevyMeasureReal_studentTLevyMeasure`), has finite large-jump first moment
  `∫_{|y| > 1} |y| ν(dy) < ∞` (`integrableOn_abs_studentTLevyMeasure_Ioi`, ensuring finite mean
  `𝔼|Λ(B)| < ∞`), and for `1 < τ ≤ 2` has infinite second moment
  (`not_integrable_sq_studentTLevyMeasure`). As also proved in
  `not_integrableOn_abs_studentTLevyMeasure_Icc`, the density behaves like `c |y|^{-2}` near `0`,
  so the small-jump first-moment integral `∫_{|y| ≤ 1} |y| ν(dy)` diverges and global
  `(eqNu)` (`∫_ℝ |y| ν(dy) < ∞`) does not hold near `0`.

## Module Map

### Supporting Reusable Modules (`PaperLib/`)

- `PaperLib/Analysis/Sobolev/RealLineSobolev.lean`: canonical continuous representative
  `TauCeti.W1p.wholeLineEval` on `W^{1,p}(ℝ)`, global FTC, vanishing at `±∞`, `∫ g' = 0`, sharp
  `L^∞` bound (`1/2 ‖g'‖_{L^1}`), FTC constructors, and concrete `W^{1,1}(ℝ)` witnesses
  (`realLineExpAbs`, `realLineExpNegPoly`, `realLineGaussianW11`, `(1 + x^2)^{-1/2}`
  counterexample).
- `PaperLib/Analysis/SpecialFunctions/BesselModulusBounds.lean`: integer-order
  formula, Lommel derivative Wronskian, strict positivity of `J_ν^2 + Y_ν^2`, small-argument
  pole asymptotics, Sonin–Pólya large-argument two-sided bounds, and spherical half-integer
  modulus identity for canonical `Real.besselY`.
- `PaperLib/Analysis/SpecialFunctions/ModifiedBessel/SecondKind.lean`: modified Bessel function
  `Real.besselK` used in the Student `t_τ` Lévy density evaluation.
- `PaperLib/Probability/LevyProcess/PoissonIntegral.lean`: compensated Poisson stochastic integral
  `ProbabilityTheory.poissonIntegral` and its characteristic function / integrability API.
- `PaperLib/Probability/CentralLimitTheorem/CharFunApproximation.lean`: filter-indexed Lévy
  continuity and characteristic-function weak-convergence transfer (`TendstoInDistribution`).

### Paper Modules (`Papers/arxiv_2407_06806/`)

- `Papers/arxiv_2407_06806/Defs.lean`: `IsLevyMeasureReal`, control measures, Rajput–Rosiński
  conditions `(i)`–`(iii)`, moving averages `idMovingAverage` / `idMovingAverageReal`, sample
  integrals, multi-corner limit fields, `IsAntipersistentKernel`, and `IsHyperuniformCovariance`.
- `Papers/arxiv_2407_06806/PoissonPrelims.lean`: Lévy–Khintchine formula `(eqCharFLambda)`,
  equivalence of `(ii)`–`(iii)` with `IsPoissonIntegrable`, Rosiński characteristic function, and
  jointly measurable modifications `idMovingAverageJoint` and `idMovingAverageRealJoint`.
- `Papers/arxiv_2407_06806/ShotNoise.lean`: `L^1` sufficiency for `(i)`–`(iii)`, simplified
  characteristic function `(eqCharfX(t))`, shot-noise representation `(eqX(t)SN)`,
  `L^1` integrability, and strict FDD stationarity.
- `Papers/arxiv_2407_06806/PowerDensityExamples.lean`: Example 1 (`BPTh20`) power-law Lévy
  densities and two-regime kernel envelopes.
- `Papers/arxiv_2407_06806/InverseGammaExample.lean`: Example (3a) Inverse Gamma `IG(α, β)` Lévy
  measure (`1 < α ≤ 2`: finite first moment, infinite variance).
- `Papers/arxiv_2407_06806/StudentTExample.lean`: Example (3b) Student `t_τ` Lévy measure
  (`K_{1/2}` evaluation, Lévy-measure check, large-jump first moment, infinite second moment,
  small-jump first-moment divergence).
- `Papers/arxiv_2407_06806/ExamplesKernels.lean`: Example Parts (1), (2), and (4): exponential and
  polynomial-exponential `W^{1,1}(ℝ)` kernels, signed two-sided Ornstein–Uhlenbeck splitting,
  `dickmanLevyMeasure` moments, `w11OfLeftTailIntegral`, and reflection symmetry of
  `cornerLimitFieldReal`.
- `Papers/arxiv_2407_06806/SecondOrder.lean`: `L^2` integrability, mean formulas, covariance
  `(eqCov)`, and sample path/box `L^1` bounds `𝔼|S_{T,l}| ≤ T^d 𝔼|X(0)|`.
- `Papers/arxiv_2407_06806/Hyperuniformity.lean`: Remark 1 and `d`-dimensional product-kernel
  antipersistence, centeredness, Fubini self-convolution, and covariance hyperuniformity.
- `Papers/arxiv_2407_06806/LimitTheorem1D.lean`: arbitrary-process FDD transfer, Poisson-integral
  Fubini identity, amended Theorem 1 (`tendstoInDistribution_samplePathIntegralReal`), Dickman
  corollary, and repaired Example (4) convergence at `m = 1, l_1 = 0`.
- `Papers/arxiv_2407_06806/LimitTheoremNd.lean`: repaired `d`-dimensional Theorem 2
  (`tendstoInDistribution_sampleBoxIntegral`) establishing weak convergence of FDDs to the
  `2^d`-corner independent sum `cornerLimitField`.
- `Papers/arxiv_2407_06806/ErrataCounterexamples.lean`: standing-hypothesis non-vacuity witnesses
  (`nonvacuity_thm_LTMA`, `nonvacuity_thm_LTMAd`) and formal counterexamples refuting the literal
  single-term statements in `thm:LTMA`, `Example (4)`, and `thm:LTMAd`.
