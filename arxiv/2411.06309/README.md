# Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx,
*"Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems"* (`arXiv:2411.06309v2`,
main.tex).

All formal definitions, theorems, and proofs in this paper formalization are proved completely inside
`namespace Papers.arxiv_2411_06309` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Matteo
Nerini, Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant Modeling and Scaling Laws of
Multi-RIS Aided MIMO Systems"*, `arXiv:2411.06309v2` (`main.tex`),
under standard Lean axioms.

### 1. Phase-Alignment Sign and `π`-Shift in Section VI-A

- **Source location**: `main.tex`, Section VI-A
  (*Physics-Compliant Channel Model*), Equations `\label{eq:TL}`, and
  `\label{eq:Tell}` (lines 695–712).
- **Source statement**: To maximize `|K_ℓ|^2 = |bᵀ (Θ_ℓ - I) a|^2` for unit-modulus steering
  vectors `b, a ∈ ℂ^{N_I}` and diagonal scattering matrix
  `Θ_ℓ = diag(e^{j θ_{ℓ,1}}, ..., e^{j θ_{ℓ,N_I}})`, Equations `\label{eq:TL}`–`\label{eq:Tell}`
  prescribe
  ```text
  θ_{ℓ,n} = -arg(bᵀ a) - arg([b]_n) - arg([a]_n),
  ```
  and state that this choice yields `|K_ℓ|^2 = (|bᵀ a| + N_I)^2`.
- **Note**: Expanding `K_ℓ = ∑_{n=1}^{N_I} [b]_n [a]_n e^{j θ_{ℓ,n}} - bᵀ a`,
  the constant structural-scattering term is `-bᵀ a` (which has phase `arg(-bᵀ a)`, differing from
  `arg(bᵀ a)` by `π` whenever `bᵀ a ≠ 0`), and constructive alignment requires `+arg(-bᵀ a)` rather
  than `-arg(bᵀ a)`. Substituting the literal formula `-arg(bᵀ a) - arg([b]_n) - arg([a]_n)` gives
  `[b]_n [a]_n e^{j θ_{ℓ,n}} = e^{-j arg(bᵀ a)}`, so
  `K_ℓ = N_I e^{-j arg(bᵀ a)} - |bᵀ a| e^{j arg(bᵀ a)}`. In particular, whenever `bᵀ a` is positive
  real (`arg(bᵀ a) = 0`), the two terms subtract rather than add; for `N_I = 2` and `b = a = [1, 1]ᵀ`
  (`bᵀ a = 2`), the literal formula sets `Θ_ℓ = I` and yields `K_ℓ = 0` instead of `-(2 + 2) = -4`.
  Notably, in Section VII-A (`main.tex` line 822, following `\label{eq:prob3}`), the authors write
  the general single-RIS phase rule with `g_{RT,ℓ} = -u H_{RI,ℓ} H_{IT,ℓ} v` and
  `θ_{ℓ,n} = +arg(g_{RT,ℓ}) - arg([g_{RI,ℓ}]_n) - arg([g_{IT,ℓ}]_n)`, which incorporates both the
  leading `+` sign and the minus sign inside `g_{RT,ℓ}`.
- **Counterexample and adjusted formulation in Lean**:
  - **Counterexample**: `Papers.arxiv_2411_06309.losPaperLiteralPhase_counterexample` in
    `Papers/arxiv_2411_06309/LoSOptimization.lean` instantiates a non-degenerate `L = 2`,
    `N_R = N_T = N_I = 2`, unit-path-gain (`Λ = 1`) multi-RIS LoS system with unit-modulus steering
    vectors (`bᵀ a = 2 ≠ 0` on every hop) and proves that the literal phase formula
    `losPaperLiteralPhase` produces `‖H‖^2 = 0`, whereas the maximum channel gain in
    `\label{eq:proof2}` is `1024` (`0 ≠ 1024`).
  - **Formalization**: `Papers.arxiv_2411_06309.losOptPhase` defines
    `θ_{ℓ,n} = arg(-(bᵀ a)) - arg([b]_n) - arg([a]_n)` (which agrees with the Section VII-A rule
    specialized to rank-1 LoS channels and handles both `bᵀ a ≠ 0` and `bᵀ a = 0` uniformly), and
    `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_losOptPhase_sq` proves that it achieves the
    exact global maximum `|K_ℓ|^2 = (|bᵀ a| + N_I)^2` and optimal channel gain `\label{eq:proof2}`
    over all diagonal and unitary scattering configurations. All subsequent formulas in Sections VI
    and VIII-A hold
    verbatim as stated in the paper.

## Source & Attribution

- **Title**: *Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems*
- **Author(s)**: Matteo Nerini, Gabriele Gradoni, Bruno Clerckx
- **Copyright**: Copyright © 2025 Matteo Nerini, Gabriele Gradoni, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06309 (`arXiv:2411.06309v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

- **Formalized scope**: Every theoretical definition, derivation, proposition, optimization step,
  convergence argument, closed-form scaling law, upper bound, structural-scattering identity, and
  analytical benchmark in Sections II–VIII of `arXiv:2411.06309v2` is formalized under standard
  Lean axioms. (Empirical Monte Carlo simulation curves plotted in Figures 3–10 are outside the
  analytical claims, while all closed-form scaling curves, theoretical inequalities, and the
  analytical numerical thresholds quoted in the text—such as `L = 4` LoS relative differences
  exceeding `400%` / `80%` and normalized suboptimal gains near `25%` / `56%`—are proved.)
- **Statement repair (`## Formalization Notes`)**: Equations `\label{eq:TL}`–`\label{eq:Tell}` in Section VI-A
  print `-arg(bᵀ a)` instead of `arg(-(bᵀ a))` (a sign/`π`-shift discrepancy relative to the
  constant `-bᵀ a` structural-scattering term). A compiling `L = 2` counterexample
  (`losPaperLiteralPhase_counterexample`) and the sharp optimal phase rule (`losOptPhase`, matching
  the Section VII-A formula specialized to rank-1 LoS channels) are proved in `LoSOptimization.lean`
  and documented in `## Formalization Notes`.

## Module Map

- [`Papers.arxiv_2411_06309`](Papers/arxiv_2411_06309/) — Umbrella module re-exporting all nine
  paper submodules.
- [`BlockBidiagonal.lean`](Papers/arxiv_2411_06309/BlockBidiagonal.lean) — Block-matrix indexing (`blockEntry`,
  `ofBlockMatrix`, `colBlock`, `rowBlock`), descending ordered products `descProd`, and Proposition 1
  (`blockLowerBidiag_mul_inv`, `blockLowerBidiag_isUnit_and_inv`) inverting square block
  lower-bidiagonal matrices.
- [`ChannelModel.lean`](Papers/arxiv_2411_06309/ChannelModel.lean) — Section II `N`-port impedance partition
  (`fullImpedanceMatrix`, `IsReciprocalImpedance`), Section III Kirchhoff/Ohm derivation of the
  unilateral channel `channelImpedance`, block-admittance and cascade expansions, Section IV
  perfect-matching simplification, microwave scattering matrix `scatteringMatrix`, general
  `1 + L(L+1)/2`-path model `channelPhysicsFull`, obstructed multi-hop models `channelPhysics` and
  `channelWidelyUsed`, and D-RIS `diagPhase`.
- [`MultiSector.lean`](Papers/arxiv_2411_06309/MultiSector.lean) — Section V multi-sector, hybrid (`STAR-RIS`), and
  reflective RIS port partitioning (`sectorPortEquiv`), heterogeneous-dimension multi-hop cascades
  (`hetMultiHopChannel`, `channelMultiSectorPhysics`, `channelMultiSectorWidelyUsed`), exact
  sector-isolation reduction (`channelPhysics_eq_channelMultiSectorPhysics`), and transmissive-mode
  coincidence (`channelMultiSectorPhysics_eq_widelyUsed_of_transmissive`).
- [`LoSOptimization.lean`](Papers/arxiv_2411_06309/LoSOptimization.lean) — Section VI-A/B deterministic LoS factorization
  (`channelPhysics_los_eq`, `channelWidelyUsed_los_eq`), spectral-norm decomposition, repaired
  global D-RIS / unitary BD-RIS optimization (`losOptPhase`,
  `l2_opNorm_channelPhysics_losOptPhase_sq`), literal-formula counterexample
  `losPaperLiteralPhase_counterexample`, widely used optimum (`losWidelyUsedOptPhase`), and
  suboptimal channel gain `H^{Sub}`.
- [`LoSScaling.lean`](Papers/arxiv_2411_06309/LoSScaling.lean) — Section VI-A/B and Section VIII-A probabilistic LoS
  scaling laws: uniform-phase `[0, 2π)` CLT (`tendstoInDistribution_losInnerProd_properComplexGaussian`,
  `exists_iid_uniform_phase_clt_witness`), mutual hop independence (`iIndepFun_losHopInnerProd`),
  Bochner-integral `CN(0, N_I)` scaling formulas (`E[‖H‖^2]`, `E[‖H'‖^2]`, `E[‖H^{Sub}‖^2]`),
  closed forms for `η` (`losEta`) and `ρ` (`losRho`), strict monotonicity, asymptotics, and `L = 4`
  benchmarks.
- [`Multipath.lean`](Papers/arxiv_2411_06309/Multipath.lean) — Section VII-A/B single-RIS equivalent channel factorizations
  (`equivChannelRI`, `equivChannelIT`, `equivWidelyUsedRI`, `equivWidelyUsedIT`), bilinear
  unit-vector equivalences (`sSup_singleRIS_gain_eq_bilinear`,
  `sSup_singleRIS_widelyUsed_gain_eq_bilinear`), dominant singular-vector attainment, and closed-form
  Step (i) phase optimality (`multipathStepIPhase_optimal`, `widelyUsedStepIPhase_optimal`).
- [`MultipathBounds.lean`](Papers/arxiv_2411_06309/MultipathBounds.lean) — Section VII-A `2^L`-term binary expansion and
  segmented upper bounds (`binarySegmentBound`,
  `l2_opNorm_channelPhysics_sq_le_sum_segmentBounds_sq`, `L = 2`), Section VII-B widely used upper
  bound (`l2_opNorm_channelWidelyUsed_sq_le`), and Section VIII-B unitary BD-RIS tightness
  (`exists_unitary_channelWidelyUsed_sq_eq`).
- [`MultipathAlgorithm.lean`](Papers/arxiv_2411_06309/MultipathAlgorithm.lean) — Section VII-A and Section VII-B Algorithm 1
  inner alternating steps (`dRISInnerStep`, `widelyUsedDRISInnerStep`), cyclic multi-RIS coordinate
  sweeps over unitary BD-RIS / D-RIS constraint sets, monotone non-decrease, and objective
  convergence (`alg1Iter_tendsto_gain`, `alg1DRISIter_tendsto_gain`,
  `alg1WidelyUsedIter_tendsto_gain`, `alg1WidelyUsedDRISIter_tendsto_gain`).
- [`ScatteringStrength.lean`](Papers/arxiv_2411_06309/ScatteringStrength.lean) — Section VIII-B structural scattering
  analysis and non-vacuity: Frobenius and singular-value identities, SISO `L = 2` cascaded
  structural-scattering term, normalized scattering strength (`\label{eq:s1}`–`\label{eq:s4}`), LoS
  minimum `1 / N_I^2` and multipath strict increase, and the concrete joint intended-domain
  non-vacuity witness `exists_nondegenerate_multiRIS_witness`.
