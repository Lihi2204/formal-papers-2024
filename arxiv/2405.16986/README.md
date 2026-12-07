# Lean 4 Formalization of `arXiv:2405.16986v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Emir Baysazan, Tolga Birkandan, and İsmail Eyüphan Ünver, *Analysis of scalar fields with series convolution* (`arXiv:2405.16986v2`, Eur. Phys. J. C 84, 995 (2024)).

## Source & Attribution

- **Title**: *Analysis of scalar fields with series convolution*
- **Author(s)**: Emir Baysazan, Tolga Birkandan, Ismail Eyuphan Unver
- **Copyright**: Copyright © 2024 Emir Baysazan, Tolga Birkandan, Ismail Eyuphan Unver (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16986 (`arXiv:2405.16986v2`); DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5; Eur. Phys. J. C 84, 995 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, coordinate transformation, formal power-series differential operator, recurrence relation, arbitrary-dimension and `13 × 13` lower-triangular matrix system, unit-disc convergence theorem, Poincaré rank-1 singularity limit, global separated 5D Klein–Gordon solution, and Appendix A coefficient formula in `baysazan_unver.tex` (`arXiv:2405.16986v2`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Six statement and typographical discrepancies in the source text are verified by counterexamples and repaired throughout the formalization; see [Formalization Notes](#formalization-notes). The numerical SageMath plots and curve tables in Figs. 1–16 and Appendices B–C (`baysazan_unver.tex:148–253, 346–433, 587–770`) are purely numerical visualizations; their mathematical content (convergence on `|u| < 1` via the Cauchy–Hadamard root test and the partial-sum Cauchy criterion) is proved analytically across `DCHSeries.lean`, `DDCHSeries.lean`, and `AngularTransforms.lean`.

## Module Structure

- [Papers/arxiv_2405_16986.lean](Papers/arxiv_2405_16986/): Root umbrella importing all paper modules.
- [NGKMetric.lean](Papers/arxiv_2405_16986/NGKMetric.lean): The five-dimensional Nutku–Ghezelbash–Kumar (NGK) spacetime on `ngkDomain` (`r > 0`) as a `ContMDiffNondegenerateMetric` with Lorentzian `(4, 1)` signature for `0 < a` and `0 ≤ c₂` (clarifying `a ≥ 0` in `baysazan_unver.tex`, since `r / a` in `H(r)` and `r = a sinh x` degenerate at `a = 0`), electromagnetic potential `ngkGaugePotential`, volume density, inverse metric, gauge-covariant massive charged Klein–Gordon operator `ngkKleinGordonOp`, and forward/converse separation into radial and angular ODEs.
- [DCHSeries.lean](Papers/arxiv_2405_16986/DCHSeries.lean): Double-confluent Heun (DCH) ODE (`IsDCHODESolOn`), seven-term recurrence (`dchCoeff`), `13 × 13` matrix formulation (`dchMatrix13`, `dchRhs13`), explicit `α = 0` coefficients `b₀..b₁₄`, analytic continuation on `|u| < 1`, root-test radius formula, and partial-sum Cauchy criterion.
- [DDCHSeries.lean](Papers/arxiv_2405_16986/DDCHSeries.lean): Deformed double-confluent Heun (DDCH) ODE (`IsDDCHODESolOn`, `IsDDCHComplexODESolOn`), Cauchy-product formal differential operator (`ddchDiffOp`) incorporating `(PowerSeries.artanh R)^k` (`k = 1, 2, 3`), unique formal series solution `ddchSeries`, `c₂ = 0` (`A₄ = A₅ = A₆ = 0`) collapse to DCH, and analytic convergence on `|u| < 1`.
- [RadialTransforms.lean](Papers/arxiv_2405_16986/RadialTransforms.lean): Radial coordinate transformations `r = a sinh x` and `x = artanh u` linking `IsNGKRadialODESolOn`, `IsNGKXRadialODESolOn`, `IsDDCHODESolOn`, and `IsDCHODESolOn` (`c₂ = 0`), plus source-erratum counterexamples for `baysazan_unver.tex:264` and `274`.
- [DDCHMatrix.lean](Papers/arxiv_2405_16986/DDCHMatrix.lean): Arbitrary-order `N × N` lower-triangular DDCH matrix system (`ddchMatrix`, `ddchRhs`), determinant nonvanishing, unique solvability, and repaired `13 × 13` matrix/vector (`ddchMatrix13`, `ddchRhs13`).
- [AngularTransforms.lean](Papers/arxiv_2405_16986/AngularTransforms.lean): `2π`-periodicity of `ngkSeparatedAnsatz` and `ngkMetricMatrix` in Killing/angular coordinates, angular NGK ↔ DCH (`α = 0`) correspondence under `u = i tan θ`, Poincaré rank-1 irregular singularity limits at `u = ±1`, `α = 0` five-term recurrence reduction, convergence-radius erratum refutations and `R = 1` sharpness (`dchSeries 0 0 0 0 0 1 = PowerSeries.artanh ℂ`, DDCH convergence at `9/10`), and global non-degenerate 5D Klein–Gordon separated solutions (`exists_ngkKleinGordon_separated_solution`).
- [DDCHCoefficients.lean](Papers/arxiv_2405_16986/DDCHCoefficients.lean): Exact Appendix A printed formulas (`ddchPrintedMatrix13`, `ddchPrintedRhs13`, `ddchPrintedCoeff`), verification that the printed coefficients solve the printed matrix equation, repaired explicit formulas `ddchCoeff_two`–`ddchCoeff_fourteen` with `A₄` difference terms `ddchDeltaB`, and physical NGK source-erratum counterexamples.
- [Formalization Notes](#formalization-notes): Verified source discrepancies and formalization repairs.

Reusable upstream prerequisites established for this formalization reside in:

- [DiskContinuation.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/ComplexLinear/DiskContinuation.lean) (global holomorphic linear ODE continuation on open disks `Metric.ball z₀ R` and `ℂ`),
- [OpenDiscCalculus.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/PowerSeries/OpenDiscCalculus.lean) (real/complex `PowerSeries.OnOpenDisc` derivative, analyticity, `PowerSeries.artanh` evaluation, and ODE bridge).

## Verification

```bash
lake build
```

## Formalization Notes

All entries below correspond to compiled source statements in `baysazan_unver.tex` (`arXiv:2405.16986v2`, Eur. Phys. J. C 84, 995 (2024)) and are accompanied by compiling counterexamples and verified repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_16986`.

### 1. Initial Conditions `(b₀, b₁) = (0, 1)` vs `(1, 0)` (`baysazan_unver.tex:123`, `326`)

- **Source text**: Both Section 3 (`baysazan_unver.tex:123`) and Section 4 (`baysazan_unver.tex:326`) state `b_0 = 0, b_1 = 1` in the prose describing the Maple DCH convention.
- **Discrepancy**: The explicit coefficients `b_2..b_5` (`baysazan_unver.tex:125–128`), the matrix right-hand vectors `v_DCH` and `v_DDCH` (`baysazan_unver.tex:491–520`), and all Appendix A series expansions `b_0..b_{14}` (`baysazan_unver.tex:527–580`) instead correspond to `(b₀, b₁) = (1, 0)`. Setting `(b₀, b₁) = (0, 1)` at `(α, β, γ, δ) = (0, 0, 0, 2)` yields `b_2 = 0 ≠ δ / 2 = 1`.
- **Lean witness & repair**: `Papers.arxiv_2405_16986.dch_init_zero_one_discrepancy` and `Papers.arxiv_2405_16986.ddch_init_zero_one_discrepancy`. All closed-form matrix right-hand sides and explicit coefficient formulas (`dchCoeff_two`–`dchCoeff_zero_fourteen`, `ddchRhs13`, `ddchCoeff_two`–`ddchCoeff_fourteen`) use `(b₀, b₁) = (1, 0)`.

### 2. DCH Radius of Convergence Stated as Always `R = 1` (`baysazan_unver.tex:147`)

- **Source text**: `baysazan_unver.tex:147` states that the radius of convergence of the local power series solution `H_D(α, β, γ, δ, u)` around `u = 0` "can be at most the distance to the closest singular point" at `u = ±1` and concludes `R = 1`.
- **Discrepancy**: Around an ordinary point `u = 0` of a linear ODE whose coefficients are analytic inside `|u| < 1`, the standard analytic continuation theorem yields a *lower* bound `1 ≤ R`, not an upper bound or equality `R = 1` for every initial condition and parameter tuple. In particular, when `(α, β, γ, δ, b₀, b₁) = (0, 0, 0, 0, 1, 0)`, the unique DCH series is the constant `1` with infinite convergence radius `⊤`.
- **Lean witness & repair**: `Papers.arxiv_2405_16986.dchSeries_zero_params_eq_one` and `Papers.arxiv_2405_16986.dchSeries_zero_params_radius_eq_top` refute universal `R = 1`, while `Papers.arxiv_2405_16986.dchSeries_one_le_radius` gives the valid general lower bound `1 ≤ radius`, and `Papers.arxiv_2405_16986.dchSeries_zero_params_artanh` with `Papers.arxiv_2405_16986.dchSeries_zero_params_artanh_radius_eq_one` establish that `R = 1` is sharp (`dchSeries 0 0 0 0 0 1 = PowerSeries.artanh ℂ`).

### 3. Transformed Radial Potential `F(x)` Typos (`baysazan_unver.tex:264`)

- **Source text**: Under `r = a sinh x` (`H(x) = 1 + a c_2 x`), `baysazan_unver.tex:264` prints the coefficient multiplying `(a^2 / 2) sinh(2x)` as `√6 q ω (H(x))^2 + ω^2 (H(x))^2 + (3/2) q^2 - μ^2`.
- **Discrepancy**: Direct substitution into the radial Klein–Gordon equation (`baysazan_unver.tex:92`, consistent with `baysazan_unver.tex:275` and `baysazan_unver.tex:304–306`) yields `√6 q ω (H(x))^2 + ω^2 (H(x))^3 + ((3/2) q^2 - μ^2) H(x)`, with exponent `3` on `H(x)` in the `ω^2` term and a factor `H(x)` on `(3/2) q^2 - μ^2`.
- **Lean witness & repair**: `Papers.arxiv_2405_16986.ngkPrintedCalF_ne_true_witness` separates `ngkPrintedCalF` from `ngkTrueCalF` at `(a, c₂, x) = (1, 1, 1)` for both terms; `Papers.arxiv_2405_16986.isNGKRadialODESolOn_iff_isNGKXRadialODESolOn` and `Papers.arxiv_2405_16986.neg_one_sub_sq_mul_ngkTrueCalF_artanh` prove the exact chain of transformations using `ngkTrueCalF`.

### 4. Sign Typo in `F₁(u)` (`baysazan_unver.tex:274`)

- **Source text**: `baysazan_unver.tex:274` prints `F_1(u) = [(m_1^2 + m_2^2) a^2 - λ] u^2 - a^2 (3/2 q^2 - √6 q ω + ω^2 - μ^2) u + λ`.
- **Discrepancy**: Consistent with `baysazan_unver.tex:92`, `264`, `285`, and `302` (`A_2`), the cross-term inside the `u`-coefficient carries `+√6 q ω`, not `-√6 q ω`.
- **Lean witness & repair**: `Papers.arxiv_2405_16986.ngkPrintedF1_ne_true_witness` shows `ngkPrintedF1 ≠ A₁ u² + A₂ u + A₃` at `(a, q, ω, μ, m₁, m₂, λ, u) = (1, 1, 1, 0, 0, 0, 0, 1/2)`. Downstream definitions and ODE equivalences use `ngkDDCHA₂`.

### 5. Suggested DDCH Convergence Domain `|u| < 0.7 ~ 0.8` (`baysazan_unver.tex:356`)

- **Source text**: Based on 400-term numerical truncation curves, `baysazan_unver.tex:356` suggests a radius of convergence `|u| < 0.7 ~ 0.8`.
- **Discrepancy**: By complex linear ODE continuation on the unit disc (since `(artanh u)^k` for `k = 1, 2, 3` are holomorphic on `|u| < 1`), every DDCH power series solution has convergence radius at least `1`.
- **Lean witness & repair**: `Papers.arxiv_2405_16986.ddchSeries_one_le_radius` proves `(1 : ℝ≥0∞) ≤ (ddchSeries A₁ ... A₆ b₀ b₁).radius`, and `Papers.arxiv_2405_16986.ddchSeries_converges_beyond_point_eight` proves `(4/5 : ℝ≥0∞) < radius` together with absolute summability, partial-sum convergence, and DDCH ODE satisfaction at `z = 9/10` (`|z| = 0.9 > 0.8`).

### 6. Appendix A `(artanh u)^3` Discrepancy in `M_DDCH`, `v_DDCH`, and `b₈, b₁₀..b₁₄` (`baysazan_unver.tex:481–581`)

- **Source text**: In Appendix A, the matrix `M_DDCH` (`baysazan_unver.tex:481–485`), the vector `v_DDCH` (`baysazan_unver.tex:513–519`), and the explicit series coefficients `b_8, b_{10}, b_{11}, b_{12}, b_{13}, b_{14}` (`baysazan_unver.tex:552–580`) use incorrect Taylor coefficients `(2/3, 28/45, 494/945, 257/525)` for `(artanh u)^3` at degrees `5, 7, 9, 11` (`u^5, u^7, u^9, u^{11}`), which after multiplication by `u` in `F_2(u, c_2)` (`ddchSeriesP0`) enter at degrees `6, 8, 10, 12` (`u^6, u^8, u^{10}, u^{12}`), affecting the `8`-th, `10`-th, and `12`-th subdiagonals of `M_DDCH` and the `v_DDCH` rows determining `b_8, b_{10}, b_{12}, b_{14}` (for `b_0..b_7` and `b_9`, the printed expressions are exact).
- **Discrepancy**: The true triple Cauchy product of `artanh u = ∑_{n=0}^∞ u^{2n+1}/(2n+1)` has coefficients `1` at `u^5`, `14/15` at `u^7`, `818/945` at `u^9`, and `141/175` at `u^{11}` (`coeff_five_artanh_pow_three`, `coeff_seven_artanh_pow_three`, `coeff_nine_artanh_pow_three`, `coeff_eleven_artanh_pow_three`), which enter `ddchSeriesP0` at `u^6, u^8, u^{10}, u^{12}`. Consequently, `M_DDCH`, `v_DDCH`, and the `A_4`-dependent terms of `b_8, b_{10}..b_{14}` differ strictly whenever `A_4 ≠ 0`.
- **Lean witnesses & repair**: `Papers.arxiv_2405_16986.ddchPrintedMatrix13_ne_true_witness`, `Papers.arxiv_2405_16986.ddchPrintedRhs13_ne_true_witness`, and `Papers.arxiv_2405_16986.ddchPrintedCoeffs_ne_true_witness` exhibit physical NGK parameters separating the printed formulas from the true values (while `ddchPrintedMatrix13_mulVec_eq_rhs` confirms the printed Appendix A formulas solve the printed linear system). The exact matrix, vector, `A_4`-correction terms `ddchDeltaB`, and repaired explicit formulas `ddchCoeff_two`–`ddchCoeff_fourteen` are proved in `DDCHMatrix.lean` and `DDCHCoefficients.lean`.
