# Lean 4 Formalization of `arXiv:2406.01454v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two types of series expansions valid at strong coupling*
- **Author(s)**: Ariel Edery
- **Copyright**: Copyright © 2024 Ariel Edery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01454 (`arXiv:2406.01454v1`); DOI: https://doi.org/10.1007/JHEP09(2024)063; JHEP 09 (2024) 063
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, analytical
identities, convergence proofs, continuum limits, and combinatorial expansion procedures in
Sections 2–6 and Appendix A of Ariel Edery, *Two types of series expansions valid at strong
coupling* (`arXiv:2406.01454v1`, compiled source `Path_Integral_QM_v28.tex`, JHEP 09 (2024) 063).

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2406_01454` and are
  re-exported by `Papers/arxiv-2406.01454.lean`, proved with zero `sorry`s under standard Lean
  axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical mathematical carriers**:
  - Modified Bessel function of the second kind `Real.besselK`
    (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`)
  - Lower incomplete gamma function `TauCeti.lowerIncompleteGamma`
    (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`)
  - Regularized generalized hypergeometric function `Complex.regularizedHGFun`
    (`Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric`,
    `TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric`)
  - Tridiagonal Toeplitz matrix `Matrix.tridiagUnit`
    (`PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz`) and Chebyshev polynomials
    `Polynomial.Chebyshev.S` (`Mathlib.RingTheory.Polynomial.Chebyshev`)
  - Multivariate Gaussian measure `ProbabilityTheory.multivariateGaussian` and density
    `TauCeti.Probability.multivariateGaussianPDFReal`
    (`TauCeti.Probability.Distributions.Gaussian.Density`)
  - Integer partitions `Nat.Partition` (`Mathlib.Combinatorics.Enumerative.Partition.Basic`,
    `TauCeti.Combinatorics.Enumerative.Partition.Basic`)
- **Scope notes**:
  - All mathematical definitions, derivations, convergence theorems, continuum limits, and general
    combinatorial expansions in Sections 2, 3, 4, 5, 6, and Appendix A are formalized, together
    with sharp repairs and formal counterexamples for five minor statement discrepancies detailed
    under `## Formalization Notes`.
  - Purely empirical numerical plots/tables (figures `A1`–`B3`, `Incomplete`, `KE_Table`,
    `Table_Lambda1`, `Table_Lambda10`, and the Section 5 numerical series evaluations computed from
    the separable-kernel values in eq. (`Coeff`)) and qualitative commentary (Sections 1, 7, and
    heuristic QFT remarks) are outside the theorem scope; key closed-form numerical checks (such
    as `FirstOrderNumeric` at `N = 4` and unit-parameter bounds for `a₁(0, 0)` and `K_{H_E}(0, 0)`)
    are formally verified.

## Module Map

| Module | Paper Sections | Key Results |
| :--- | :--- | :--- |
| `BasicIntegral.lean` | Sec. 2 (`PL`, `IL`, `CL`, `SNB`) | 1D/ND Gaussian integrals; `I(a, λ)` via `Real.besselK`; divergence of `F₁(n)`; ratio test & absolute convergence of `F₂(n)`; incomplete-gamma cutoff series `S(n, β)` for all `λ ∈ ℝ` (circumventing Dyson's argument); dual expansion & `β → ∞` weak-strong coupling duality. |
| `TridiagonalMatrix.lean` | Sec. 3.1 (`AnHarmonic`, `AHarmonic`, `AFHO` discrete) | Discretized action decomposition; `tridiagActionMatrix`; Chebyshev determinant `D(N)` recurrence, alternating binomial sum, Binet radical, trig/hyperbolic evaluations, positivity for `P ≥ 2`; explicit Green's inverse `A⁻¹`; `PosDef` in the Euclidean regime; discrete forced quadratic form & `ExpFH` diagonal counterexample. |
| `HarmonicKernel.lean` | Sec. 3.1.1, 3.1.2, Sec. 4 (`Euclid`) | Minkowski Chebyshev continuum limits (`sin(ω T) / ω`, `cos(ω T)`) and convergence to `K_H`; forced harmonic oscillator single and double Riemann-sum continuum limits (`K_FH`); exact `(N - 1)`-dimensional Euclidean Gaussian path-integral evaluation and convergence to `K_{FH_E}`; exact Wick rotation identity `t → -i τ`. |
| `FirstSeriesPerturbative.lean` | Sec. 5 (`SQuart`) | Functional-derivative kernels `G₁`, `G₂`; quadratic kernel identity for `G[J]` and iterated Gaussian derivatives; exact closed-form `a₁(x_a, x_b, τ_a, τ_b)` and its five symmetry/non-invariance properties; exact 8-term time-ordered `a₂(0, 0)` vs. separable-kernel `a₂(0, 0)` & `a₃(0, 0)` comparison; `AnZero`/`Coeff` counterexamples and unit-parameter bounds. |
| `FirstSeriesThirdOrder.lean` | Sec. 5 (`AnZero`, `Coeff` for `a₃`) | Exact 12th mixed trivariate Gaussian derivative deriving `wickThreePoly`; verbatim 18-term `printedCoeffThreeZero` and exact identity `separableCoeffThreeZero_eq`; strict inequality `firstSeriesCoeffThreeZero_lt_printedCoeffThreeZero` and unit-parameter counterexample `a3_timeOrdered_vs_printed_counterexample`. |
| `HypergeometricGenerating.lean` | Sec. 6 (`SQuad`, eqs. `IJ`–`Central`) | Generalized hypergeometric function `_pF_q` (`genHypergeom`), value at `0`, power series, and derivative identity; 1D quartic generating integral `I[J]` expressed via `_0F_2`; iterated derivatives at `J = 0` (odd vanishing, even `Real.Gamma` evaluation); `quarticMoment` and `quarticMomentRatio`. |
| `SecondSeriesConvergence.lean` | Sec. 6 (`SQuad`, eqs. `ZJ`–`SeriesForm`) | Multivariate generating functional `Z[J] = ∏ I[J_i]`; differential operators `Â`, `B̂`, `Q̂` and their exact action on exponential quartic integrals; commutativity, binomial expansion, and odd-`B̂` vanishing; absolute convergence of the second series to `discretizedEuclideanKernel`; alternating inverse-`√λ` form with strictly positive coefficients `b_n`. |
| `SecondSeriesLowOrder.lean` | Sec. 6.1, 6.2, 6.3 & eq. `A1B2` | Explicit closed-form evaluations of `Order1`, `FirstOrder`, `FirstOrderNumeric` (`N = 4`, unit parameters), `Order2A1`, `Order2A2`, repaired `Order2B` (+ counterexample), `Order2`, `SecondOrder`, `A31`–`A33`, `B31`–`B32`, `A1B2`, `Order3`, and `ThirdOrder`. |
| `SecondSeriesPartitions.lean` | Sec. 6.4.1 (`Amm`) & Sec. 6.4.2 foundations | General `Â^m` expansion over `Nat.Partition m` (`Am1`, `AAm`, `partitionFactor` and `{3, 1, 1}` benchmark); edge-multiplicity parity theorem; `f`-table rows, vertex-degree extraction, vertex-disjoint block placement counts via `Nat.descFactorial`, and `k = 12` symmetry-factor counterexample. |
| `SecondSeriesGeneral.lean` | Sec. 6.4.2 (`Bkk`) & Sec. 6.4.3 (`AmmBkk`) | General `B̂^{2r}` `f`-table master theorem (`BCont`); explicit `B̂^6` formula for `N ≥ 4` (`B66`, `B24`, `Cases`) with `N = 2, 3` counterexample; general `Â^m B̂^{2r}` indexed-position transfer master theorem (`TermAmBk`) with repeated-entries counterexample. |
| `FifthOrderAppendix.lean` | Appendix A | Exact `Q̂^5` decomposition (`Q5`), closed forms for `Â^5` (`A5`, `N ≥ 1`), `Â^3 B̂^2` (`A3B2`, `N ≥ 2`), `Â B̂^4` (`A1B4`, `N ≥ 3`, plus `N = 2` counterexample), and `secondSeriesTerm 5` (`Order5`, including `1 / 5!`, plus `kl` counterexample). |

## Formalization Notes

During formalization against the compiled LaTeX source `Path_Integral_QM_v28.tex` of
`arXiv:2406.01454v1`, five minor statement discrepancies were identified. In each case, the Lean 4
formalization proves both the repaired theorem(s) (where applicable) and a concrete standard-Lean-axiom
counterexample theorem inside `namespace Papers.arxiv_2406_01454`:

1. **Sec. 3.1.2, `Path_Integral_QM_v28.tex:652` & eq. (`ExpFH`) (`Path_Integral_QM_v28.tex:655–656`), `arXiv:2406.01454v1` — Diagonal Overcounting in the Discrete Double Sum**:
   - **Source statement**: For the symmetric inverse tridiagonal matrix `A⁻¹` with
     `A⁻¹_{ℓm} = D(N - ℓ) D(m) / D(N)` (`ℓ ≥ m`), the text writes
     `J_ℓ A⁻¹_{ℓm} J_m = 2 ∑_{ℓ=1}^{N-1} ∑_{m=1}^{ℓ} (D(N - ℓ) D(m) / D(N)) J_ℓ J_m`.
   - **Formalization & counterexample**: Including `m = ℓ` inside `2 ∑_{ℓ=1}^{N-1} ∑_{m=1}^{ℓ}`
     counts every diagonal term `ℓ = m` twice at finite `N`; the exact finite-`N` quadratic form is
     `2 ∑_{ℓ=1}^{N-1} ∑_{m=1}^{ℓ-1} A⁻¹_{ℓm} J_ℓ J_m + ∑_{ℓ=1}^{N-1} A⁻¹_{ℓℓ} J_ℓ²`, proved in
     `Papers.arxiv_2406_01454.forced_quadForm_exact` (`TridiagonalMatrix.lean`). The diagonal
     excess scales as `O(1 / N)`, so the continuum limit eqs. (`Cont2`) and (`FH`) is unaffected
     (`Papers.arxiv_2406_01454.tendsto_forced_double_sum_diag_zero`,
     `Papers.arxiv_2406_01454.tendsto_forced_double_sum_weak`). The finite-`N` discrepancy is
     witnessed by `Papers.arxiv_2406_01454.expFH_diagonal_counterexample` (`N = 3`, `ω = 1 / 2`,
     `ε = 1`, `J = (1, 1)`, yielding exact `8 / 3` vs. `48 / 11`).

2. **Sec. 5, eq. (`AnZero`) (`Path_Integral_QM_v28.tex:774–775`) & eq. (`Coeff`) (`Path_Integral_QM_v28.tex:780`), `arXiv:2406.01454v1` — `a₂` Transcription Slip and Time-Ordering of `a₂`, `a₃`**:
   - **Source statement**: At `x_a = x_b = 0`, eq. (`AnZero`) prints `a₂` with middle squared term
     `(288 u - 3 sinh(2 u) + 144 u cosh(2 u))²` (`u = ω 𝒯`) and an 18-term formula for `a₃`, while
     eq. (`Coeff`) reports unit-parameter values (`m = ω = ħ = 𝒯 = 1`) `a₂ = 0.314084` and
     `a₃ = 1.67012` (used in the numerical tables at lines `796–814`).
   - **Formalization & counterexamples**:
     - *Transcription slip in `a₂`*: In the middle term of `a₂` in eq. (`AnZero`), `72` was partially
       distributed inside the square, yielding `(288 u - 3 sinh(2 u) + 144 u cosh(2 u))²` (`> 100`
       at `u = 1`) rather than `72 (4 u - 3 sinh(2 u) + 2 u cosh(2 u))²` (`≈ 0.314084` at `u = 1`).
     - *Time-ordered vs. separable Green's kernel in `a₂`, `a₃`*: Even after factoring `72`, the
       printed `a₂` (`≈ 0.314084`) and 18-term `a₃` (`≈ 1.67012`) are the Wick integrals of the
       non-time-ordered separable kernel `separableGreenKernel` rather than the time-ordered
       Green's function `euclideanGreenKernel` of eq. (`FHE`), since
       `separableGreenKernel - euclideanGreenKernel = sinh(ω |τ - σ|) / (2 m ω ħ) > 0` for `τ ≠ σ`
       (`Papers.arxiv_2406_01454.separableGreenKernel_sub_euclideanGreenKernel`). Thus
       `firstSeriesCoeffTwoZero < separableCoeffTwoZero` and
       `firstSeriesCoeffThreeZero < printedCoeffThreeZero` strictly for all positive parameters
       (`Papers.arxiv_2406_01454.firstSeriesCoeffTwoZero_lt_separableCoeffTwoZero`,
       `Papers.arxiv_2406_01454.firstSeriesCoeffThreeZero_lt_separableCoeffThreeZero`,
       `Papers.arxiv_2406_01454.firstSeriesCoeffThreeZero_lt_printedCoeffThreeZero`).
     - *Verified theorems & counterexamples*: `Papers.arxiv_2406_01454.firstSeriesCoeffTwoZero_eq`
       proves the exact 8-term time-ordered closed form of `a₂(0, 0)` (which evaluates to `≈ 0.0398911`
       at unit parameters), while `Papers.arxiv_2406_01454.separableCoeffTwoZero_eq` and
       `Papers.arxiv_2406_01454.separableCoeffThreeZero_eq` prove that the separable-kernel
       integrals match the repaired `a₂` and the 18-term `a₃` of eq. (`AnZero`) identically.
       Concrete disproofs at unit parameters are `Papers.arxiv_2406_01454.a2_printed_transcription_counterexample`,
       `Papers.arxiv_2406_01454.a2_timeOrdered_vs_separable_counterexample`, and
       `Papers.arxiv_2406_01454.a3_timeOrdered_vs_printed_counterexample`. (For `a₃(0, 0)`,
       `Papers.arxiv_2406_01454.firstSeriesCoeffThreeZero` gives the true time-ordered integral
       definition; a separate closed-form hyperbolic expansion of time-ordered `a₃(0, 0)` is not
       derived because eq. (`AnZero`) instead evaluates `separableCoeffThreeZero`, and Sections 6 and
       Appendix A are independent of Section 5.)

3. **Sec. 6.2, eq. (`Order2B`) (`Path_Integral_QM_v28.tex:981`), `arXiv:2406.01454v1` — Lower Summation Index and Factor-of-4 Adjustment**:
   - **Source statement**: Eq. (`Order2B`) prints
     `∑_{i=1}^{N-1} (δ/δJ_i)² (δ/δJ_{i-1})² Z[J]|_{J=0} = (N - 2) Z[0] (Γ(3/4) / Γ(5/4))² (ħ / (4 ε λ))`.
   - **Formalization & counterexample**: Consistent with `Path_Integral_QM_v28.tex:978`, the sum runs
     over `i = 2, ..., N - 1` (`Fin (N - 2)`), and the raw sum equals
     `(N - 2) Z[0] (Γ(3/4) / Γ(5/4))² (ħ / (16 ε λ))` (denominator `16`, not `4`), proved in
     `Papers.arxiv_2406_01454.opB_sq_sum_exact` (`SecondSeriesLowOrder.lean`), while the factor `4`
     appears only after multiplying by `(-2)² = 4` from `B̂²` in
     `Papers.arxiv_2406_01454.opB_sq_generatingFunctional_zero`; downstream eqs. (`Order2`) and
     (`SecondOrder`) are exact. Witnessed by `Papers.arxiv_2406_01454.order2B_discrepancy_counterexample`
     (`N = 3`, `ħ = ε = λ = 1`).

4. **Sec. 6.4.2 (`Path_Integral_QM_v28.tex:1279`, eqs. `B24`, `Cases`, `Prods`, `BCont`), Sec. 6.4.3 (`Path_Integral_QM_v28.tex:1312–1317`), & App. A eq. (`A1B4`) (`Path_Integral_QM_v28.tex:1441`), `arXiv:2406.01454v1` — Small-`N` Placement Guard, General Symmetry Factor, and Indexed Transfers**:
   - *Small-`N` polynomial guard (`N < q - B`)*: Placement counts of `u = B + 1` vertex-disjoint
     blocks spanning `q` sites inside `{1, ..., N - 1}` equal `Nat.descFactorial (N - (q - B)) (B + 1)`
     (`Papers.arxiv_2406_01454.card_vertexDisjoint_placements`), which matches the unguarded signed
     polynomial `∏_{h=q-B}^{q} (N - h)` of eq. (`Prods`) for `N ≥ q - B` (`4 ≤ N` for `B̂⁶` in
     `Papers.arxiv_2406_01454.opB_six_generatingFunctional_zero`; `3 ≤ N` for `Â B̂⁴` in
     `Papers.arxiv_2406_01454.opA_opB_four_generatingFunctional_zero`) and equals `0` for smaller
     `N`, whereas the unguarded polynomials become nonzero/negative
     (`Papers.arxiv_2406_01454.b6_unguarded_polynomial_counterexample` at `N = 2, 3`;
     `Papers.arxiv_2406_01454.a1b4_N2_counterexample` at `N = 2`).
   - *Symmetry factor `S` for `k ≥ 12`*: `Path_Integral_QM_v28.tex:1279` writes `S = z!` for a
     single repeated length, which covers all partitions of `t ≤ 5` (`k ≤ 10`), whereas for `t = 6`
     (`k = 12`) the row `L = {2, 2, 1, 1}` has block-length multiplicity product
     `∏_ℓ (mult_L ℓ)! = 2! · 2! = 4 ≠ z!` for every `z : ℕ`
     (`Papers.arxiv_2406_01454.ftableSymmetryFactor`,
     `Papers.arxiv_2406_01454.ftable_symmetry_factor_k12_counterexample`).
   - *Indexed-position transfers over repeated entries in `P_A`*: `Path_Integral_QM_v28.tex:1312–1317`
     illustrates permutations over distinct-entry `P_A`; when `P_A` has repeated entries (e.g.
     `P_A = [2, 2, 2]` from `Q_A = {1, 1, 1}`), the exact transfer formula sums over indexed-position
     injections `I ↪ Fin q_B` (`Papers.arxiv_2406_01454.opA_iter_opB_iter_generatingFunctional_zero_eq_transfer_sum`),
     matching App. A eq. (`A3B2`) and contrasted by
     `Papers.arxiv_2406_01454.transfer_repeated_entries_counterexample`.

5. **Appendix A, eq. (`kl`) (`Path_Integral_QM_v28.tex:1446–1452`) vs. eq. (`Order5`) (`Path_Integral_QM_v28.tex:1414`), `arXiv:2406.01454v1` — Omitted `1 / 5!` Prefactor**:
   - **Source statement**: Eq. (`Order5`) correctly writes the fifth-order series term as
     `C (Q̂⁵ / 5!) Z[J]|_{J=0}`, whereas eq. (`kl`) omits `1 / 5! = 1 / 120` in the expanded display
     for `K_{E_{(n=5)}}`.
   - **Formalization & counterexample**: The exact fifth-order series term (including `1 / 120`, for
     `3 ≤ N`) is proved in `Papers.arxiv_2406_01454.secondSeriesTerm_five`, and the missing
     factorial discrepancy is witnessed by `Papers.arxiv_2406_01454.kl_missing_factorial_counterexample`
     (`N = 3`, `m = ω = ħ = ε = λ = 1`, ratio `120`).

## Building

```bash
lake build
```
