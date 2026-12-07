# Formalization of `arXiv:2411.19740v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marica Minucci and Rodrigo Panosso Macedo**, *"The Confluent Heun
functions in Black Hole Perturbation Theory: a spacetime interpretation"* (`arXiv:2411.19740v3`,
DOI [`10.1007/s10714-025-03364-7`](https://doi.org/10.1007/s10714-025-03364-7)).

## Source & Attribution

- **Title**: *The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation*
- **Author(s)**: Marica Minucci, Rodrigo Panosso Macedo
- **Copyright**: Copyright © 2024 Marica Minucci, Rodrigo Panosso Macedo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19740 (`arXiv:2411.19740v3`); DOI: https://doi.org/10.1007/s10714-025-03364-7; arXiv gr-qc (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, algebraic identities, ODE/PDE reductions,
  Tables 1–3, spacetime horizon/tetrad/Penrose/curvature results, minimal-gauge hyperboloidal
  constructions, and the beyond-minimal-gauge no-go theorem of Sections 2–5.2 of compiled
  `HypHeunC.tex` (`arXiv:2411.19740v3`, up to `\end{document}`,
  excluding Section 6 prose conclusions and post-`\end{document}`/draft text).
- **Upstream canonical carriers**:
  - `PaperLib.Analysis.QDifference.HeunODE`: `ODE.IsSecondOrderLinearODESolOn`,
    `ODE.IsConfluentHeunODESolOn`.
  - `PaperLib.Analysis.SpinTeukolskyEquations.RadialSeparation`: `TauCeti.kerrHorizonPoly`,
    `TauCeti.outerHorizonRadius`, `TauCeti.innerHorizonRadius`,
    `TauCeti.horizonAngularVelocity`, `TauCeti.outerSurfaceGravity`, `TauCeti.kerrTortoiseCoord`,
    `TauCeti.kerrRadialPhase`, `TauCeti.teukolskyRadialPotential`, and `TauCeti.teukolskyRadialOp`.
- **Source repairs and counterexamples**: Ten local statement discrepancies in
  `HypHeunC.tex` are disproved via public counterexample theorems
  under standard Lean axioms and repaired with full downstream proofs; see
  [Formalization Notes](#formalization-notes).
- **Non-vacuity**: Each section provides an explicit intended-domain non-vacuity witness on
  sub-extremal rotating Kerr `(M = 5, a = 3)` (`r_h = 9`, `r_c = 1`, `κ = 1/3`, `s = -2`,
  `ω = 1/3`, `m = 2`, `A_{lm} = 5`).

## Module Map

Root import module: [`Papers/arxiv_2411_19740.lean`](Papers/arxiv_2411_19740/) (`namespace Papers.arxiv_2411_19740`).

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`ConfluentHeun.lean`](Papers/arxiv_2411_19740/ConfluentHeun.lean) | Sec. 2 (`L318–L468`) | Canonical, generic, and compact CHEs; `s`-homotopic ODE equivalence; infinity regularity (`SatisfiesInfRegularity`); `eq416_printed_C_counterexample`, `eq430_printed_alpha_counterexample` |
| [`KerrGeometry.lean`](Papers/arxiv_2411_19740/KerrGeometry.lean) | Sec. 3.1 (`L473–L515`) | Spin ratio `κ`, `Ω_{h,c}`, `κ_{h,c}`, tortoise & angular phases, BL metric/inverse, Kinnersley null tetrad and completeness |
| [`KerrTeukolsky.lean`](Papers/arxiv_2411_19740/KerrTeukolsky.lean) | Sec. 3.2 (`L517–L586`) | BL Teukolsky PDE separation, `TauCeti.teukolskyRadialOp` equivalence, generic CHE reduction, `eq523_printed_sign_counterexample`, `eq585_printed_C_counterexample` |
| [`TeukolskyTables.lean`](Papers/arxiv_2411_19740/TeukolskyTables.lean) | Sec. 3.2 (`L587–L807`) | BL characteristic exponents, boundary modes, eight `(μ_c^±, μ_h^±, ν^±)` configs, verification of Tables 1 and 2 |
| [`OutgoingIngoingKerr.lean`](Papers/arxiv_2411_19740/OutgoingIngoingKerr.lean) | Secs. 4.1–4.2 (`L921–L1027`) | Outgoing `(--+)` and ingoing `(++-)` Kerr coords, regular tetrads, PDE/ODE transforms, spacetime factor proofs, `eq959_printed_radial_counterexample` |
| [`HeunSlices.lean`](Papers/arxiv_2411_19740/HeunSlices.lean) | Sec. 4.3 (`L1030–L1231`) | Table 3 parameters & constraints, regular null tetrads & horizon generators, Penrose limits, conformal norm `Ñ`, mean curvature `K`, `l1168_horizon_tComponent_counterexample`, `l1200_printed_conformalNorm_counterexample`, `l1189_l1200_meanCurvature_sign_counterexample` |
| [`Hyperboloidal.lean`](Papers/arxiv_2411_19740/Hyperboloidal.lean) | Sec. 5.1 (`L1233–L1341`) | Minimal gauge `ρ(σ)`, `Ω(σ)`, `ζ(σ)`, tortoise/phase log cancellation, complex Möbius ODE bridge, `l1269_l1282_inverse_normalization_counterexample` |
| [`RadialFixing.lean`](Papers/arxiv_2411_19740/RadialFixing.lean) | Sec. 5.1.1 (`L1342–L1460`) | Radial fixing (`ρ₁ = 0`), regular conformal null vectors, compact CHE equivalence, infinity irregularity, `l1380_1390_printed_rf_coeffs_counterexample` |
| [`CauchyFixing.lean`](Papers/arxiv_2411_19740/CauchyFixing.lean) | Sec. 5.1.2 (`L1462–L1523`) | Cauchy fixing (`ρ₁ = r_c/λ`), singular behavior as `σ → ∞`, Leaver ansatz, exterior exponents, compact CHE equivalence |
| [`BeyondMinGauge.lean`](Papers/arxiv_2411_19740/BeyondMinGauge.lean) | Sec. 5.2 (`L1524–L1534`) | Gauge transformation law and no-go theorem excluding bounded radial height perturbations from realizing any Table 3 Heun slice |

## Formalization Notes

This note records mathematical statement discrepancies and typographical slips observed in the
compiled LaTeX source (`HypHeunC.tex`, `arXiv:2411.19740v3`) during
formalization. Each mathematical discrepancy is local and repairable: every item below has a
public counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) together with a repaired definition and downstream proofs in `Papers/arxiv_2411_19740/`.

### 1. Statement Discrepancies with Verified Counterexamples and Repairs

1. **`eq:coef_trasfo` (`HypHeunC.tex:416`, `arXiv:2411.19740v3`) — sign on `μ_i A_j + μ_j A_i` in `C_i^{(z)}`.**
   - *Printed formula*: `C_i^{(z)} = (C_i^{(y)} + μ_i E^{(y)})(y_1 - y_0) + ν(A_i^{(y)} + 2μ_i) + (-1)^i (μ_i A_j + μ_j A_i) + (-1)^{i+1} 2 μ_i μ_j`.
   - *Repaired formula*: the cross-term `μ_i A_j + μ_j A_i` carries the sign `(-1)^{i+1}` (matching `(-1)^{i+1} 2 μ_i μ_j`, since `(1 - z) A_0^{(y)} μ_1 + (-z) A_1^{(y)} μ_0` shifts by `z ↦ z - 1` with sign `-` for `i = 0` and `+` for `i = 1`).
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.eq416_printed_C_counterexample` (`ConfluentHeun.lean`); repaired in `shomotopicCoeffs` and proved in `isGenericCheSolOn_shomotopic_iff`.

2. **`eq:canonical_par` (`HypHeunC.tex:430`, `arXiv:2411.19740v3`) — spurious division by `E^{(z)}` in `α`.**
   - *Printed formula*: `α = (C_0^{(z)} + C_1^{(z)}) / E^{(z)}`.
   - *Repaired formula*: `α = C_0^{(z)} + C_1^{(z)}` (consistent with `eq:canonoical_CHE_intro` where the `1 / (z (z - 1))` coefficient multiplies `α z - q = (C_0^{(z)} + C_1^{(z)}) z - C_0^{(z)}`, and with `η^+ = α / ε` in `eq:CharExp_sigeta`).
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.eq430_printed_alpha_counterexample` (`ConfluentHeun.lean`); repaired in `canonicalOfHomotopic` (`canonicalOfHomotopic_alpha`) and verified in `canonicalOfHomotopic_spec`.

3. **`eq:Teukolsky_BL` (`HypHeunC.tex:523`, `arXiv:2411.19740v3`) — sign of `(r + i a cos θ)` in the `Ψ_{,t}` coefficient.**
   - *Printed formula*: `2 s [ M (r^2 - a^2) / Δ(r) + (r + i a cos θ) ] Ψ_{,t}`.
   - *Repaired formula*: `2 s [ M (r^2 - a^2) / Δ(r) - (r + i a cos θ) ] Ψ_{,t}` (matching standard Boyer–Lindquist Teukolsky and the separated radial equation `eq:RadialTeuk_BL`, `L563–L564`).
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.eq523_printed_sign_counterexample` (`KerrTeukolsky.lean`); repaired in `teukolskyBLOp` and proved in `teukolskyBLOp_sep_mode`.

4. **`eq:coeff_C` (`HypHeunC.tex:584–585`, `arXiv:2411.19740v3`) — cross-term sign, negated `i = 0` `ω^2` polynomial, and denominator `(1 - κ)^2`.**
   - *Printed formula*: prints `+ 2 m κ r_h ω (1 + κ^2)^2`, writes the `ω^2` polynomial as `-(1 + i) - (4 - 9i) κ^2 - (5 - 9i) κ^4 + (2 - i) κ^6` (where `i ∈ {0, 1}` is the singular-point index, which yields the exact `-2 + 5κ^2 + 4κ^4 + κ^6` at `i = 1` but the negated `-(1 + 4κ^2 + 5κ^4 - 2κ^6)` at `i = 0`), and writes denominator `(1 - κ)^2`.
   - *Repaired formula*: in `teukolskyCheC`, the `m ω` cross term carries `-2 m κ r_h ω (1 + κ^2)^2`, the `ω^2` polynomial is `1 + 4κ^2 + 5κ^4 - 2κ^6` at `i = 0` (`-2 + 5κ^2 + 4κ^4 + κ^6` at `i = 1`), and the denominator is `(1 - κ^2)^2`.
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.eq585_printed_C_counterexample` (`KerrTeukolsky.lean`); repaired in `teukolskyCheC` and proved in `teukolskyRadialComplexOp_eq_zero_iff_genericChe` and `tauCeti_teukolskyRadialOp_eq_zero_of_genericChe`.

5. **`eq:RadialEq_OutKerr` (`HypHeunC.tex:959`, `arXiv:2411.19740v3`) — spurious inner `d/dr` operator.**
   - *Printed formula*: `2 i ( ω (r^2 + a^2) d/dr - a m ) d\hat{R}/dr`.
   - *Repaired formula*: `2 i ( ω (r^2 + a^2) - a m ) d\hat{R}/dr` (matching separation of `eq:WaveTeuk_OutKerr` and the CHE coefficients `L965–L968`).
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.eq959_printed_radial_counterexample` (`OutgoingIngoingKerr.lean`); repaired in `radialOutKerrOp` and proved in `teukolskyOutKerrOp_sep_mode`.

6. **Horizon `t̃`-component of the non-generating null vector (`HypHeunC.tex:1168`, `arXiv:2411.19740v3`).**
   - *Printed statement*: states that if `\tilde{ℓ}^a_-` generates a horizon then `\tilde{ℓ}^{\tilde{t}}_+ = 0` there (and dually `\tilde{ℓ}^{\tilde{t}}_- = 0` if `\tilde{ℓ}^a_+` generates it).
   - *Clarification & counterexample*: while vanishing holds for outgoing/ingoing Kerr `(--+)` and `(++-)`, for the other six Heun-slice configurations in Table 3 the regular non-generating null vector has `\tilde{ℓ}^{\tilde{t}} ≠ 0` at both `r_h` and `r_c`; the invariant horizon-generation characterization is vanishing of the radial component `\tilde{ℓ}^r = 0` for the generator versus `\tilde{ℓ}^r ≠ 0` (together with smooth horizon regularity of both vectors) for the transverse null vector.
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.l1168_horizon_tComponent_counterexample` (`HeunSlices.lean`); invariant characterization proved across all eight configurations in `heunSlice_horizon_generators`.

7. **Conformal normal norm `\tilde{N}` for `(--+)` / `(++-)` (`HypHeunC.tex:1200`, `arXiv:2411.19740v3`).**
   - *Printed formula*: `\tilde{N} = r^2 a^2 sin^2 θ / (r_h^2 Σ(r, θ))` and `\tilde{N}|_∞ = a^2 sin^2 θ / r_h^2`.
   - *Repaired formula*: `\tilde{N} = r^2 a^2 sin^2 θ / Σ(r, θ)` and `\tilde{N}|_∞ = a^2 sin^2 θ` (no `r_h^2` factor in the denominator, matching `g^{uu} = g^{vv} = a^2 sin^2 θ / Σ`).
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.l1200_printed_conformalNorm_counterexample` (`HeunSlices.lean`); repaired in `heunSliceConformalNorm_mmp_ppm`.

8. **Sign convention of the extrinsic mean curvature `K` (`HypHeunC.tex:1187, 1189, 1200`, `arXiv:2411.19740v3`).**
   - *Printed convention vs. asymptotics*: `L1187` defines `K = -∇_a n^a` with `n_a = ∇_a \tilde{t} / √|g^{\tilde{t}\tilde{t}}|`, under which `K` is positive (`+3 / (|a| |sin θ|)`) as `r → ∞` along `(--+)` (`u = const`) and negative (`-3 / (|a| |sin θ|)`) along `(++-)` (`v = const`), whereas `L1189` and `L1200` state `K|_∞ < 0` for `u = const` and `K|_∞ > 0` for `v = const` (which corresponds to `+∇_a n^a` or `K = -∇_a (-n^a)` with future-directed timelike unit normal `n^a = -∇^a \tilde{t} / √|g^{\tilde{t}\tilde{t}}|`).
   - *Counterexample & formalization*: `Papers.arxiv_2411_19740.l1189_l1200_meanCurvature_sign_counterexample` (`HeunSlices.lean`) establishes the exact signs under `L1187`'s formula; `heunSliceMeanCurvature_tendsto_mmp_ppm` and `heunSliceMeanCurvature_tendsto_i0_iPlusMinus` record the exact asymptotics for all eight slices.

9. **Master-function inverse normalization in hyperboloidal coordinates (`HypHeunC.tex:1269, 1276, 1281–1282`, `arXiv:2411.19740v3`).**
   - *Printed formulas*: `eq:TeukFunc_BL_HypRadial` (`L1269`) writes `\bar{Φ} = Ω Δ^{-s} Φ` and `L1276` uses time factor `e^{-i ω \bar{t}}`, which inverted via `t = λ(\bar{t} - H)` would produce `Φ = Ω^{-1} Δ^s e^{-iω H + im\bar{χ}} ...` rather than `eq:HyperRadialtransf` (`L1281–L1282`: `\bar{Z} = Ω Δ^{-s} e^{-i ω λ H + im\bar{χ}}`).
   - *Counterexample & repair*: `Papers.arxiv_2411_19740.l1269_l1282_inverse_normalization_counterexample` (`Hyperboloidal.lean`); exact transformation `\bar{Z}` formalized in `hypZBar` and verified across both minimal-gauge specializations.

10. **Radial-fixing compact CHE coefficients `A_0^{(σ)}, A_1^{(σ)}, C_0^{(σ)}, C_1^{(σ)}` (`HypHeunC.tex:1380–1390`, `arXiv:2411.19740v3`).**
    - *Printed formulas*: `A_0^{(σ)}` and `A_1^{(σ)}` negate `+ i(m Ω_{h,c} - ω) / κ_{h,c}`, and the printed `C_0^{(σ)}, C_1^{(σ)}` coefficients differ from the exact partial-fraction decomposition of the transformed radial Teukolsky ODE.
    - *Counterexample & repair*: `Papers.arxiv_2411_19740.l1380_1390_printed_rf_coeffs_counterexample` (`RadialFixing.lean`); exact coefficients formalized in `rfCompactCheCoeffs` and proved equivalent to the radial Teukolsky ODE in `rfCompactChe_iff_teukolskyRadialComplexOp` and `tauCeti_teukolskyRadialOp_eq_zero_of_rfCompactChe`.

### 2. Minor Notational and Indexing Notes

- **Tortoise derivative typo (`HypHeunC.tex:509`)**: prints `(r^2 + a^a) / Δ(r)` for `(r^2 + a^2) / Δ(r)`; formalized with `a^2`.
- **Azimuthal function typo (`HypHeunC.tex:1059`)**: `eq:GenRadialTrasfo` prints `e^{im ζ(r)}` for `e^{im ξ(r)}`; formalized with `heunSliceXi` (`ξ(r)`).
- **Subsubsection label/index slips (`HypHeunC.tex:1195, 1204, 1206`)**: `L1195` prints `c_h = c_h` (meaning `c_h = c_c`), and `L1204`/`L1206` refer to `(-++)`/`(+--)` where `(--+)`/`(++-)` are the outgoing/ingoing Kerr configurations; formalized consistently via `HeunConfig`.
- **Compact CHE index shift (`HypHeunC.tex:456–457` vs. `L1381–L1396, L1500–L1505`)**: Section 2.1 (`eq:CHE_compact`) uses 1-based `E_1, E_2` and `D_1..D_4`, whereas Sections 5.1.1–5.1.2 print 0-based `E_0, E_1` and `D_0..D_3`; our `CompactCheCoeffs` follows `eq:CHE_compact`'s 1-based fields throughout.
