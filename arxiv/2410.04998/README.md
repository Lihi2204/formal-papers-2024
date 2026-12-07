# Formalization of `arXiv:2410.04998`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicholas DeFilippis, Shari Moskow, and John C. Schotland,
*Nonlinearity helps the convergence of the Inverse Born Series* (`arXiv:2410.04998`,
`nonlninearonly.tex`).

## Formalization Notes

The notes below record statement discrepancies observed in the compiled LaTeX source
`nonlninearonly.tex` (`arXiv:2410.04998`, DOI
`10.1088/1361-6420/ad92a1`), along with the corresponding repairs and machine-checked disproofs
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv-2410.04998/ErrataAndWitnesses.lean`.

### 1. Sign omission in the cubic forward Born bilinear operator `b(v, β)` (`nonlninearonly.tex:125`, `\label{beq}`)

- **Source location**: `nonlninearonly.tex:125` (label `beq`, Section 3).
- **Note**: In Section 2, the integral equation (`nonlninearonly.tex:89`, `\label{integralequation}`)
  and the nonlinear fixed-point operator `T` (`nonlninearonly.tex:98`, `\label{Tdef}`) carry a minus sign:
  $$u(x) = u_0(x) - k^2 \int_\Omega G(x, y) \beta(y) u^3(y)\,dy.$$
  In Section 3, `nonlninearonly.tex:125` (`\label{beq}`) writes
  $$b(v, \beta) = k^2 \int_\Omega G(x, y) \beta(y) v(y)\,dy$$
  omitting the minus sign. Iterating `T(u) = u_0 - k^2 \int_\Omega G(x, y) \beta(y) u(y)^3\,dy`
  produces alternating signs `(-1)^n` that are required for the forward Born series
  `u_0 + \sum_{n \ge 1} K_n(\beta, \dots, \beta)` to satisfy the integral equation
  (`nonlninearonly.tex:89`) and agree with the fixed point from Proposition 1 (`bounds`).
- **Formal disproof (`ErrataAndWitnesses.lean`)**:
  `Papers.arxiv_2410_04998.erratum_eq125_unsigned_disproof` (proved under standard Lean axioms)
  constructs explicit standing-hypothesis data on `Ω = Metric.ball 0 1 ⊂ ℝ²` (`k = 1`, `G = 1`,
  `u_0 = 1`, `β = 10^{-6}`, satisfying `‖β‖_\infty < 4 / (27 * μ * ‖u_0‖^2)`) such that the
  literal unsigned `nonlninearonly.tex:125` Born series converges, its first-order approximation
  disagrees with `T(u_0)`, and its full sum fails to be a fixed point of `T` (and differs from
  `kerrFixedPoint`).
- **Amended formalization**: `Papers.arxiv_2410_04998.bornBilinearSingleOp` and
  `Papers.arxiv_2410_04998.bornBilinearOp` (`DomainAndGreen.lean`) carry `-k^2`, yielding all
  downstream Section 3–4 norm bounds, fixed-point agreement (`bornSeriesSum_eq_kerrFixedPoint`,
  `born_corollary` in `BornSeries.lean`), and inverse Born series convergence and error bounds.

### 2. Sign omission in the Section 5 general polynomial bilinear operator `b^{(l)}(v, β⃗)` (`nonlninearonly.tex:247`, `\label{bleq}`)

- **Source location**: `nonlninearonly.tex:247` (label `bleq`, Section 5).
- **Note**: For the general polynomial PDE
  `\Delta u + k^2 u + k^2 \sum_{l=2}^L \beta^{(l)}(x) u^l = 0` (`nonlninearonly.tex:236`,
  `\label{generalpdeequation}`), the corresponding integral equation carries `-k^2` on the nonlinear
  integral terms (`IsNeumannHelmholtzGreenKernel.integralEquation_of_poly_solution`). Line 247
  (`nonlninearonly.tex:247`, `\label{bleq}`) prints
  `b^{(l)}(v, \vec{\beta}) = k^2 \int_\Omega G(x, y) \beta^{(l)}(y) v(y)\,dy`
  without the minus sign.
- **Formal disproof (`ErrataAndWitnesses.lean`)**:
  `Papers.arxiv_2410_04998.erratum_eq247_unsigned_disproof` (proved under standard Lean axioms)
  exhibits `L = 2` data on `Ω = Metric.ball 0 1 ⊂ ℝ²` (`k = 1`, `G = 1`, `u_0 = 1`, `β^{(2)} = 10^{-6}`,
  satisfying `polyK 2 u_0 * μ * ‖β⃗‖ < 1`) where the literal `nonlninearonly.tex:247` first-order Born term
  disagrees with the `-k^2` integral operator at `u_0`, the repaired Section 5 Born series solution
  does not satisfy the literal unsigned `nonlninearonly.tex:247` fixed-point equation, and the literal unsigned
  fixed-point equation admits a constant solution `(1 - \sqrt{1 - 4a}) / (2a)` distinct from every
  solution of the `-k^2` integral equation.
- **Amended formalization**: `Papers.arxiv_2410_04998.polyBornBilinearOp`
  (`GeneralPolynomial.lean`) and `Papers.arxiv_2410_04998.mixedPolyBornBilinearOp`
  (`MixedComplexPolynomial.lean`) carry `-k^2`, yielding the Section 5 integral-equation and
  classical PDE correspondence (`polyBornSeries_eq_integralEquation`,
  `polyBornSeries_eq_classicalPolySolution`, and `mixedPolyBornSeries_eq_integralEquation`).

## Source & Attribution

- **Title**: *Nonlinearity helps the convergence of the inverse Born series*
- **Author(s)**: Nicholas DeFilippis, Shari Moskow, John C Schotland
- **Copyright**: Copyright © 2024 Nicholas DeFilippis, Shari Moskow, John C Schotland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04998v1 (`arXiv:2410.04998v1`); DOI: https://doi.org/10.1088/1361-6420/ad92a1; Inverse Problems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem and definition is verified under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, no external megatheorems,
  and no conjecture axioms.
- **Namespace**: All declarations live strictly under `namespace Papers.arxiv_2410_04998`.
- **Completeness**: Covers 100% of the mathematical definitions, PDE-to-integral-equation bridges,
  propositions, theorems, corollaries, and analytical remarks in Sections 2–5 of
  `nonlninearonly.tex`. Section 6 (`Numerical Reconstructions`, FEniCS FEM experiments and plots)
  and Section 7 (`Discussion`) contain empirical numerical reconstructions and qualitative remarks
  rather than formalizable mathematical theorems.
- **Source Sign Repairs (`## Formalization Notes`)**: Two sign discrepancies at `nonlninearonly.tex:125`
  (`\label{beq}`) and `nonlninearonly.tex:247` (`\label{bleq}`) — omitting the minus sign `-k^2`
  present at `nonlninearonly.tex:89`, `98`, and `236` — are documented in
  `## Formalization Notes`, refuted under standard Lean axioms by
  `Papers.arxiv_2410_04998.erratum_eq125_unsigned_disproof` and
  `Papers.arxiv_2410_04998.erratum_eq247_unsigned_disproof`, and repaired with `-k^2` across the
  forward and inverse Born series formalization.
- **Minor Notational Notes**: `nonlninearonly.tex:113` mentions `C(\Omega \times \partial\Omega)` before using
  `C(\overline{\Omega} \times \partial\Omega)` throughout `nonlninearonly.tex:139`, `146`, and `193`
  (and `C(\overline{\Omega})` on lines 96 and 173); `nonlninearonly.tex:251` writes
  `P(x) = \sum_{i=1}^\infty \nu_i x^i` in Section 5 where `i = 0` is required for `P(0) = \nu_0` at
  `nonlninearonly.tex:252` (the Lean generating function `weightedPolyGenFun_*` sums from `n = 0`).

## Module Map & Paper Correspondence

All modules are re-exported by [`Papers/arxiv-2410.04998.lean`](Papers/arxiv_2410_04998/).

1. [`DomainAndGreen.lean`](Papers/arxiv_2410_04998/DomainAndGreen.lean) — **Domain setup, bilinear integral operators, and Neumann Green's identity (§2, §3, §5)**
   - Canonical carriers: `TauCeti.PDE.IsSmoothBoundedDomain Ω`, `LInfty Ω := Lp ℝ ⊤ (volume.restrict Ω)`, `C(closure Ω, ℝ)`, `C(closure Ω × frontier Ω, ℝ)`, `C(frontier Ω × frontier Ω, ℝ)`, `TauCeti.Laplacian.laplacian`, `TauCeti.PDE.boundaryOutwardUnitNormal`.
   - `IsL1ContinuousKernel`, `kernelMu` (`nonlninearonly.tex:106, 138, 257`; `kernelMu_eq_sSup`), `bornBilinearSingleOp` / `bornBilinearOp` (repaired `-k^2` operators) and `bornBilinearSingleOpUnsigned` / `bornBilinearOpUnsigned` (`+k^2`), `boundaryRestrictCLM`.
   - Classical PDE definitions (`IsClassicalVarLinearBackgroundNeumannSolution`, `IsClassicalBackgroundNeumannSolution`, `IsClassicalVarLinearKerrNeumannSolution`, `IsClassicalKerrNeumannSolution`, `IsClassicalPolyNeumannSolution`), Green's kernel definitions (`IsVarLinearNeumannGreenKernel`, `IsNeumannHelmholtzGreenKernel`), Green's integral-equation theorems (`integralEquation_of_kerr_solution` covering the Section 2 variable linear-coefficient remark, `integralEquation_of_solution`, `integralEquation_of_poly_solution`), and `one_le_kernelMu`.

2. [`ForwardFixedPoint.lean`](Papers/arxiv_2410_04998/ForwardFixedPoint.lean) — **Forward fixed-point operator `T` and Proposition 1 (§2)**
   - Fixed-point operator `kerrFixedPointOp` (`T`, `nonlninearonly.tex:98`), `isFixedPt_kerrFixedPointOp_iff_integralEquation`, and PDE fixed-point bridges `isFixedPt_kerrFixedPointOp_of_varLinear_solution` and `isFixedPt_kerrFixedPointOp_of_solution`.
   - Proposition 1 (`bounds`, `nonlninearonly.tex:102–109`): `bounds_proposition` (and non-division variant `bounds_proposition_of_mul_lt_one`) establishing contraction on `Metric.closedBall u₀ (‖u₀‖ / 2)`, unique fixed point `kerrFixedPoint` inside `Metric.ball u₀ (‖u₀‖ / 2)` (`existsUnique_fixedPoint_ball`, `existsUnique_fixedPoint_closedBall`), and convergence of iterates in `C(closure Ω, ℝ)` (`tendsto_iterate_kerrFixedPoint`), uniformly on `closure Ω` and `Ω`, and in `C(Ω, ℝ)`.

3. [`MultilinearBounds.lean`](Papers/arxiv_2410_04998/MultilinearBounds.lean) — **Multilinear tensor algebra and majorant sequences (§3, §5)**
   - `multilinearZero`, `extendLast`, `multilinearMul`, `multilinearMul3`, `multilinearProd`, and `opNorm_eq_iSup_nonzero` (`nonlninearonly.tex:135`).
   - Cubic and polynomial majorant recurrences `cubicSeq`, `polySeq`, `weightedPolySeq`, closed-form exponential bounds (`cubicSeq_le`, `polySeq_le`, `weightedPolySeq_le`), and analytic generating-function identities and ODEs (`cubicGenFun_poly_eq`, `cubicGenFun_lt`, `cubicGenFun_hasDerivAt`, `polyGenFun_poly_eq`, `weightedPolyGenFun_poly_eq_of_abs_lt`).

4. [`BornSeries.lean`](Papers/arxiv_2410_04998/BornSeries.lean) — **Forward Born operators, Proposition 2, and Born Corollary (§3)**
   - Recursive operators `bornInteriorOp`, `bornBoundaryOp`, `bornInteriorSingleOp` (and `*Unsigned` variants for formalization notes checks), operator norm bridge `bornBoundaryOp_opNorm_eq_iSup_nonzero` (`nonlninearonly.tex:135`).
   - Proposition 2 (`forwardopbounds`, `nonlninearonly.tex:137–140`): `cubicNu` (`(3/2) * ‖u₀‖`), `cubicK` (`(27/4) * ‖u₀‖^2`), `forwardopbounds` (`‖K_n‖ ≤ cubicNu u₀ * (cubicK u₀ * kernelMu Ω k G)^n`).
   - Section 3 Corollary (`nonlninearonly.tex:171–176`): `bornSeries_summable`, `bornBoundarySeries_summable`, `bornSingleSeries_summable`, fixed-point agreement `bornSeriesSum_eq_kerrFixedPoint`, boundary series identity `hasSum_bornBoundaryOp_of_fiber_fixedPt`, and `born_corollary`.

5. [`InverseBornAbstract.lean`](Papers/arxiv_2410_04998/InverseBornAbstract.lean) — **Abstract Banach-space Inverse Born Series (§4)**
   - Recursive inverse Born operators `inverseBornTerm` (`\mathcal{K}_m`, `nonlninearonly.tex:186–189`) on general Banach spaces via `ibsCompositions`, radii `ibsC`, `ibsRadius`, `ibsErrorRadius`, `ibsExactRadius` (`ibsRadius_lt_exact`).
   - Convergence and approximation error proofs: `inverseBornSeries_summable` and `inverseBornSeries_error_bound` (re-proving the cited Hoskins–Schotland bounds directly from majorant series, Fubini rearrangements, and telescoping estimates under standard Lean axioms).

6. [`InverseBornCubic.lean`](Papers/arxiv_2410_04998/InverseBornCubic.lean) — **Cubic Inverse Born Series Theorems 1–2 and Scaling (§4)**
   - Constants `cubicIbsC`, `cubicIbsRadius`, `cubicIbsErrorRadius` matching lines 197–206.
   - Theorem 1 (`thm:conv_inv`, lines 194–200): `cubic_ibs_converges`.
   - Theorem 2 (`thm:error`, lines 201–220): `cubic_ibs_error_bound`, `cubic_ibs_error_bound_of_kerr_forward`, `cubic_ibs_error_bound_of_prodSeries`.
   - Cubic scaling remark (line 229): `cubicIbs_dimless_smul`, `cubicIbsC_smul`, `tendsto_cubicIbsRadius_nhdsGT_zero`, `tendsto_cubicIbsErrorRadius_nhdsGT_zero`, `exists_cubic_ibs_converges_of_smul`, `exists_cubic_ibs_converges_of_scaled_data`, `exists_cubic_ibs_error_bound_of_small_smul`.

7. [`GeneralPolynomial.lean`](Papers/arxiv_2410_04998/GeneralPolynomial.lean) — **Section 5 general polynomial nonlinearities (`L ≥ 2`)**
   - `PolySusceptibility`, `polyBornBilinearOp`, `polyBornInteriorOp`, `polyBornBoundaryOp` (and `*Unsigned` variants), `polyNu`, `polyK`, forward operator bound `norm_polyBornBoundaryOp_le` (`nonlninearonly.tex:256`), forward convergence `polyBornSeries_summable`, integral-equation and PDE bridges `polyBornSeries_eq_integralEquation` and `polyBornSeries_eq_classicalPolySolution`.
   - Polynomial IBS radii (`polyIbsC`, `polyIbsRadius`, `polyIbsErrorRadius`), convergence `poly_inverseBornSeries_summable`, error bounds `poly_inverseBornSeries_error_bound` / `poly_inverseBornSeries_error_bound_of_forward`, and scaling limit `tendsto_polyIbsRadius_atTop`.

8. [`MixedComplexPolynomial.lean`](Papers/arxiv_2410_04998/MixedComplexPolynomial.lean) — **Section 5 Remark on mixed `(u, \overline{u})` complex polynomials**
   - `ComplexLInfty`, `bornBilinearComplexOp`, `conjContinuousMapCLM`, `MixedPolySusceptibility`, `mixedConjugateMask`, `monomialConjugateMask`, `mixedPolyBornBilinearOp`, `mixedPolyBornInteriorOp`, `mixedPolyBornBoundaryOp`.
   - Weighted majorants `weightedPolyNu`, `weightedPolyK`, same-constants theorem `same_constants_of_multiplicity_le_one`, forward bounds/convergence (`norm_mixedPolyBornBoundaryOp_le`, `mixedPolyBornSeries_summable`, `mixedPolyBornSeries_same_constants_summable`, `mixedPolyBornSeries_eq_integralEquation`), IBS convergence and error estimates (`mixedPoly_inverseBornSeries_summable`, `mixedPoly_same_constants_inverseBornSeries_summable`, `mixedPoly_inverseBornSeries_error_bound`), and small-data scaling (`mixedPoly_tendsto_ibsRadius_atTop`).

9. [`ErrataAndWitnesses.lean`](Papers/arxiv_2410_04998/ErrataAndWitnesses.lean) — **Intended-domain non-vacuity witnesses and formalization notes disproofs**
   - Concrete witnesses on `unitDisk := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` (`constKernel := 1`, `k = 1`, `kernelMu unitDisk 1 constKernel = Real.pi`): `witness_prop1_and_born`, `witness_cubic_ibs`, `witness_poly_ibs`, `witness_mixedPoly_ibs`, `witness_classicalBackgroundNeumann` (non-constant `u₀(x) = cos(x₀)`), `witness_classicalKerrNeumann`, and `witness_classicalPolyNeumann`.
   - Formal disproofs of literal unsigned `nonlninearonly.tex:125` and `247`: `erratum_eq125_unsigned_disproof` and `erratum_eq247_unsigned_disproof`.
