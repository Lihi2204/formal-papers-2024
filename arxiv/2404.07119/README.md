# Open Reaction-Diffusion Systems Across Scales (`arXiv:2404.07119v3`)

Lean 4 formalization of Mauricio J. del Razo and Margarita Kostré,
*Open reaction-diffusion systems: bridging probabilistic theory and simulations across scales*,
`arXiv:2404.07119v3` (*J. Phys. A: Math. Theor.* 58 (2025)).

## Source & Attribution

- **Title**: *Open reaction-diffusion systems: bridging probabilistic theory and simulations across scales*
- **Author(s)**: Mauricio J. del Razo, Margarita Kostré
- **Copyright**: Copyright © 2025 Mauricio J. del Razo, Margarita Kostré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07119 (`arXiv:2404.07119v3`); DOI: https://doi.org/10.1088/1751-8121/adc520; J. Phys. A: Math. Theor. 58 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All declarations live in `namespace Papers.arxiv_2404_07119`, exported through
[`Papers/arxiv_2404_07119.lean`](Papers/arxiv_2404_07119/), and are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external megatheorems
and zero open-conjecture axioms.

The formalization covers all mathematical definitions, CDME conservation laws, boundary-layer
asymptotics, mean-field PDE derivations, Smoluchowski and Doi effective rates, numerical-scheme
identities, and spherical-cap/shell geometry across Sections 2–5, the analytical spherical jump-rate
claims of Section 6.1, and Appendix A–B of
`CDME_opensystems.tex`.

Two statement discrepancies identified during formalization are proved with explicit
counterexamples and repaired theorems in [Formalization Notes](#formalization-notes):
1. **Eq. (30) / Eq. (33) and Eqs. (36)–(37) radial reservoir delta weighting**
   (`CDME_opensystems.tex:387–443`):
   `literalSphericalPairing_counterexample` proves that placing `1 / (4 π r^2)` inside `∂_r` gives
   pairing limit `1 ≠ 4 π` at `R = 1, D = 1, c = id, c_R = 1`; the repaired spherical-shell
   pairing (`tendsto_spherical_reservoir_pairing_at_cR`) and `C¹` steady-state boundary-layer
   profile (`tendsto_smoluchowskiLayerProfile`) converge to `smoluchowskiSteady` with `c_ε(R) → c_R`.
2. **Section 5.3 fractional explicit injection** (`CDME_opensystems.tex:602–616`):
   `gillespieDeathProb_eq_binomial` confirms exact equivalence for integer reservoir counts
   `n_R ∈ ℕ`, while `fractional_injection_counterexample` proves strict inequality against the
   Gillespie waiting-time distribution at `n_R = 3 / 2` for every `γ > 0`, `τ > 0`.

Two heuristic/empirical items in the source text are explicitly scoped:
- **Section 4.2 heuristic closure (Eq. (41))**: the paper proposes the large-volume,
  zero-covariance numerical closure `-k_D(λ_0) c(t)^2` without analytical proof. We formalize the
  rigorous unclosed PDE (`mutAnnihCDME_implies_unclosed_pde`), the exact Doi pair-correlation
  integral identity (`mutAnnihReaction_doi_eq_pairCorrelation`), and the effective macroscopic rate
  `doiMacroRate` / `doiDiffRate`.
- **Section 6 numerical simulations (Eq. (48), Figures 8–9)**: the paper's particle/hybrid SIR
  plots and Monte Carlo error curves are numerical case studies rather than theorems; the
  analytical spherical jump-rate flux balance and `Δr → 0⁺` radial generator convergence from
  Section 6.1 (`tendsto_sphericalJump_generator`) are proved in full.

---

## Module Map

| Module | Source Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [`CDME.lean`](Papers/arxiv_2404_07119/CDME.lean) | Sec 2, 3.1, 4.2 | `IsSymmetricDensity`, `IsFockProbabilityHierarchy`, permutation/Fubini API, `degradLoss`/`degradGain`, `creatLoss`/`creatGain`, `bimolLoss`/`bimolGain`, `bimolAnnihLoss`/`bimolAnnihGain`, `interfaceRate`, `mutAnnihLoss`/`mutAnnihGain`, conservation laws (`integral_*Gain_eq_integral_*Loss`), Poisson Fock hierarchy non-vacuity witness (`isFockProbabilityHierarchy_unitInterval_poisson`). |
| [`OpenReservoirCDME.lean`](Papers/arxiv_2404_07119/OpenReservoirCDME.lean) | Sec 2.2, 3–3.1 | `IsTwoSpeciesFockHierarchy`, `IsThreeSpeciesFockHierarchy`, `bimolReactionOp`, `reservoirReactionOp`, `twoSpeciesReservoirOp`, total probability conservation (`integral_bimolReactionOp_hasSum_zero`, `integral_reservoirReactionOp_hasSum_zero`, `integral_twoSpeciesReservoirOp_hasSum_zero`), mean particle flux balance (`meanParticleFlux_reservoirReactionOp`), joint non-vacuity witness (`twoSpeciesReservoirOp_unitInterval_poisson_witness`). |
| [`ReservoirBoundary.lean`](Papers/arxiv_2404_07119/ReservoirBoundary.lean) | Sec 3 | `discreteOutRate`, `discreteInRate`, `generalOutRate`, `generalInRate`, `tentDelta`, `tentDeltaDeriv`, weak limits `tendsto_integral_tentDelta_mul` and `tendsto_integral_tentDeltaDeriv_mul`, `C¹` 1D steady-state layer `boundaryLayerProfile1D`, uniform `ε → 0⁺` convergence (`tendstoUniformlyOn_boundaryLayerProfile1D`) with `c(R) → c_R` (`tendsto_boundaryLayerProfile1D_at_R`). |
| [`MeanFieldDefs.lean`](Papers/arxiv_2404_07119/MeanFieldDefs.lean) | Sec 4.1–4.2, App A | `meanConcentration`, `expectedParticleCountIn`, ball-average limit (`tendsto_setAverage_closedBall_meanConcentration`), `pairCorrelation`, `doiRate`, `doiMacroRate`, `coordLaplacian`, `HasBoxNeumannBC`, Gauss divergence Neumann cancellation (`integral_laplacian_eq_zero_of_hasBoxNeumannBC`), `HasBoxDiffusionRegularity`, `diffusionMeanConcentration_eq`. |
| [`MeanFieldPDE.lean`](Papers/arxiv_2404_07119/MeanFieldPDE.lean) | Sec 4.1–4.2, App A.1–A.3 | `HasTimeDerivHierarchy`, `degradReactionSum_eq`, `degradCDME_implies_meanConcentration_pde`, `creatReactionSum_eq`, `creatCDME_implies_meanConcentration_pde`, `mutAnnihReactionSum_eq`, `mutAnnihCDME_implies_unclosed_pde`, `mutAnnihReaction_doi_eq_pairCorrelation`, joint non-vacuity witness (`degradCDME_poissonDecay_pde`, `degradCDME_poissonDecay_unit_pde`). |
| [`SmoluchowskiLimit.lean`](Papers/arxiv_2404_07119/SmoluchowskiLimit.lean) | Sec 4.3 | 3D radial Laplacian (`laplacian_radial_eq_of_contDiffOn`), radial IBP (`radial_ibp_on_Icc`), weak Robin/Dirichlet pairing (`weak_robin_bc_iff`, `tendsto_spherical_reservoir_pairing_at_cR`), Eq. (33) / Eqs. (36)–(37) counterexample (`literalSphericalPairing_counterexample`), `C¹` 3D shell profile `smoluchowskiLayerProfile` and `ε → 0⁺` limit (`tendsto_smoluchowskiLayerProfile`). |
| [`SmoluchowskiRates.lean`](Papers/arxiv_2404_07119/SmoluchowskiRates.lean) | Sec 4.3, Sec 6.1 | `smoluchowskiRate`, `diffInfluencedRate`, `smoluchowskiSteady`, uniqueness and joint witness (`smoluchowskiSteady_unique`, `smoluchowskiSteady_satisfies_bvp`), `R → ∞` and `κ → ∞` limits (`tendsto_smoluchowskiFlux_atTop`, `tendsto_diffInfluencedRate_atTop`), Doi effective rate `doiDiffRate` and steady profile `doiSteady` (`doiSteady_flux_eq`, `tendsto_doiDiffRate_atTop`), spherical jump-rate balance (`sphericalJumpRate_flux_balance`, `tendsto_sphericalJump_generator`). |
| [`ReservoirSchemes.lean`](Papers/arxiv_2404_07119/ReservoirSchemes.lean) | Sec 5.1–5.3, App B.1–B.3 | `firstOrderReactProb` & `expMeasure` CDF (`expMeasure_real_Iic_eq_firstOrderReactProb`), integer equivalence (`gillespieDeathProb_eq_binomial`), fractional counterexample (`fractional_injection_counterexample`), `tauLeapStepRate`, `explicitInjectionSampleCount`, 1D/2D product sampling normalizations (`integral_samplingDensity1D_eq_one`, `integral_samplingDensity2D_eq_one`), `timeDepReactProb_hasDerivAt_zero`. |
| [`InterfaceGeometry.lean`](Papers/arxiv_2404_07119/InterfaceGeometry.lean) | Sec 5.4, App B.3–B.4 | 1D/2D/3D spherical cap volumes (`integral_cap_1d`, `integral_cap_2d`, `integral_cap_3d`, `volume_closedBall_inter_halfspace_2d`, `volume_closedBall_inter_halfspace_3d`), spherical boundary shell (`volume_sphericalShell`, `integral_shellBoundaryRate`, `tendsto_shellVolume_div`), Doi integral matching (`integral_doiRate_eq_of_macroAvg`), spatially varying cell-average error bound (`spatialInterfaceRate_sub_const_le`). |

## Formalization Notes

Source paper: Mauricio J. del Razo and Margarita Kostré,
*Open reaction-diffusion systems: bridging probabilistic theory and simulations across scales*,
`arXiv:2404.07119v3` (*J. Phys. A: Math. Theor.* 58 (2025),
[arXiv:2404.07119](https://arxiv.org/abs/2404.07119),
DOI `10.1088/1751-8121/adc520`), `CDME_opensystems.tex`.

All counterexamples, repairs, and downstream proofs below are formalized in
`namespace Papers.arxiv_2404_07119` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Spherical Reservoir Rate Weighting at `r = R` (`CDME_opensystems.tex:387–443`)

**Compiled source statements (Eqs. (30), (33), and (36)–(37)):**
In Section 4.3, the source paper sets
`λ_out(r) = D ∂_r(δ(r - R) / (4 π r^2))` and `λ_in(r) = c_R D ∂_r(δ(r - R) / (4 π r^2))`
(`CDME_opensystems.tex:409–410`), and in the subsequent radial integration across `[R - ε, R + ε]`
against `4 π r^2 dr` (`CDME_opensystems.tex:426–443`) omits the `1 / (4 π r^2)` quotient-rule term
and states that the Heaviside contribution `(2 / R) (c_R - c(R, t)) - c'(R, t)` vanishes in the
limit `ε → 0⁺`, concluding `c(R, t) = c_R`.

**Mathematical discrepancy and literal counterexample:**
Differentiating `δ_ε(r - R) / (4 π r^2)` before multiplying by `4 π r^2` introduces an extra term
`-δ_ε(r - R) / (2 π r^3)` by the quotient rule. Paired with `(c_R - c(r)) * (4 π r^2)`, the
`ε → 0⁺` limit equals `D c'(R) - (2 D / R) (c_R - c(R))` rather than
`4 π R^2 D c'(R) - 8 π R D (c_R - c(R))`, and even when `c(R) = c_R` the literal pairing
converges to `D c'(R)` instead of `4 π R^2 D c'(R)`:
- `Papers.arxiv_2404_07119.literalSphericalOutRate`, `literalSphericalInRate`
  ([`SmoluchowskiLimit.lean`](Papers/arxiv_2404_07119/SmoluchowskiLimit.lean)):
  regularized literal rates `D ∂_r(δ_ε(r - R) / (4 π r^2))` and `c_R` times thereof.
- `Papers.arxiv_2404_07119.tendsto_literalSphericalPairing` and
  `tendsto_literalSphericalPairing_at_cR`
  ([`SmoluchowskiLimit.lean`](Papers/arxiv_2404_07119/SmoluchowskiLimit.lean)):
  prove the exact limits `D c'(R) - (2 D / R)(c_R - c(R))` and `D c'(R)`.
- `Papers.arxiv_2404_07119.literalSphericalPairing_counterexample`
  ([`SmoluchowskiLimit.lean`](Papers/arxiv_2404_07119/SmoluchowskiLimit.lean)):
  concrete counterexample at `R = 1`, `D = 1`, `c = id`, `c_R = 1`, proving that the literal
  pairing tends to `1` while the expected radial flux pairing `4 π R^2 D c'(R)` equals `4 π`,
  and `1 ≠ 4 π`.

Note also minor printed slips inside the same displayed derivation:
`CDME_opensystems.tex:420` omits `c` in `\partial_r (r,t)|_{r=\sigma}`,
`CDME_opensystems.tex:428` omits `4π` in `δ(x-R)/r^2`, and `CDME_opensystems.tex:428, 434` mix `x`
with `r`.

**Repaired formulation and downstream theorems:**
Placing the spherical surface-area normalization outside the radial derivative (equivalently pairing
`D δ'_ε(r - R) (c_R - c(r))` against `4 π r^2 dr`) recovers the `4 π R^2` Jacobian factor and the
true Robin/Dirichlet Smoluchowski limit:
- `Papers.arxiv_2404_07119.tendsto_spherical_reservoir_pairing` and
  `tendsto_spherical_reservoir_pairing_at_cR`
  ([`SmoluchowskiLimit.lean`](Papers/arxiv_2404_07119/SmoluchowskiLimit.lean)):
  prove convergence to `4 π R^2 D c'(R) - 8 π R D (c_R - c(R))` and `4 π R^2 D c'(R)` at
  `c(R) = c_R`.
- `Papers.arxiv_2404_07119.smoluchowskiLayerProfile` and
  `tendsto_smoluchowskiLayerProfile`, `tendsto_smoluchowskiLayerProfile_at_R`
  ([`SmoluchowskiLimit.lean`](Papers/arxiv_2404_07119/SmoluchowskiLimit.lean)):
  construct the exact `C¹` 3D spherical-shell steady-state boundary-layer solution on `[σ, R]` and
  prove pointwise convergence as `ε → 0⁺` to `smoluchowskiSteady` with `c_ε(R) → c_R`.
- All downstream steady-state uniqueness and effective reaction-rate theorems
  (`smoluchowskiSteady_unique`, `smoluchowskiSteady_satisfies_bvp`,
  `tendsto_smoluchowskiFlux_atTop`, `tendsto_diffInfluencedRate_atTop`, `doiSteady_flux_eq`) hold
  in full in [`SmoluchowskiRates.lean`](Papers/arxiv_2404_07119/SmoluchowskiRates.lean).

---

### 2. Exactness Claim for `InjectionExplicit` at Fractional `n_R` (`CDME_opensystems.tex:602–616`)

**Compiled source statement (Section 5.3, Figure 6 `InjectionExplicit`):**
In Section 5.3 (`CDME_opensystems.tex:604–616`) and Figure 6 (`InjectionExplicit` at
`CDME_opensystems.tex:532–561`), the paper decomposes the average
reservoir particle count as `n_R = [n_R] + ε` (`0 ≤ ε < 1`), draws `[n_R]` independent Bernoulli
trials with probability `p_1 = 1 - exp(-γ_in τ)` plus one extra Bernoulli trial with probability
`p_ε = 1 - exp(-ε γ_in τ)`, and writes (`CDME_opensystems.tex:616`):
> *"This algorithm is also exact as the Gillespie algorithm applied to Eq. (44)..."*

**Integer equivalence and fractional counterexample:**
When `n_R = n ∈ ℕ` (`ε = 0`), the pure-death process with rates `γ_in (n - k)` is indeed exactly
equivalent to `Binomial(n, 1 - exp(-γ_in τ))`, formalized in
`Papers.arxiv_2404_07119.gillespieDeathProb_eq_binomial`
([`ReservoirSchemes.lean`](Papers/arxiv_2404_07119/ReservoirSchemes.lean)).

However, when `n_R ∉ ℕ`, the explicit split does **not** have the same distribution as the
Gillespie pure-death process applied to `Λ(s) = γ_in (n_R - N(s))` (Eq. (44)). For
example, at `n_R = 3 / 2` (`m = 1`, `ε = 1 / 2`), two jumps occur in `InjectionGillespie` iff the
sum of two independent exponential waiting times `T₀ ~ Exp((3 / 2) γ_in)` and
`T₁ ~ Exp((1 / 2) γ_in)` satisfies `T₀ + T₁ ≤ τ`, whereas `InjectionExplicit` achieves `N = 2`
with probability `(1 - exp(-γ_in τ)) (1 - exp(-(1 / 2) γ_in τ))`:
- `Papers.arxiv_2404_07119.gillespieTwoStepProb_eq_prod_measure`
  ([`ReservoirSchemes.lean`](Papers/arxiv_2404_07119/ReservoirSchemes.lean)):
  verifies that `gillespieTwoStepProb γ nR τ` equals the exact `(Exp(nR γ) × Exp((nR - 1) γ))`
  product measure of `{(t₀, t₁) | t₀ + t₁ ≤ τ}` for all `γ > 0`, `nR > 1`, `τ ≥ 0`.
- `Papers.arxiv_2404_07119.fractional_injection_counterexample`
  ([`ReservoirSchemes.lean`](Papers/arxiv_2404_07119/ReservoirSchemes.lean)):
  proves for every `γ > 0` and `τ > 0` at `n_R = 3 / 2` that
  `explicitTwoStepProb γ (1 / 2) τ - gillespieTwoStepProb γ (3 / 2) τ =`
  `(1 / 2) exp(-(1 / 2) γ τ) (1 - exp(-(1 / 2) γ τ))^2 > 0`, hence the two jump distributions
  are strictly unequal.

**Resolution:**
The exact binomial identity `gillespieDeathProb_eq_binomial` holds whenever `n_R` is an integer
(`n : ℕ`), while general non-integer `n_R` requires sampling the sequential pure-death rates
`γ_in (n_R - k)` directly (as in `InjectionGillespie`).

---

### 3. Minor Notation Alignment Notes (Silent Fixes)

The following typographic slips in `CDME_opensystems.tex` were aligned directly in the formal
definitions without affecting mathematical content:
1. `CDME_opensystems.tex:218` (Eq. (11)): writes `\tilde{\Omega}` in `"volume of \tilde{\Omega}"` for the
   mirrored reservoir boundary layer `\hat{\Omega}` (`discreteInRate_eq_mirrored_sum` in
   [`ReservoirBoundary.lean`](Papers/arxiv_2404_07119/ReservoirBoundary.lean)).
2. `CDME_opensystems.tex:265–267` (Eq. (16)): writes `y_i^{(n)}` instead of
   `y_i^{(m)}`, `\rho_{n+1}(x^{(n)},;y^{(m)},y')` instead of `\rho_{n,m+1}(x^{(n)}; y^{(m)}, y')`,
   and omits `; y^{(m)}` in `\rho_{n+1,m}(x^{(n)}, y)` (formalized with exact `(n, m)` arities in
   `twoSpeciesReservoirOp` in
   [`OpenReservoirCDME.lean`](Papers/arxiv_2404_07119/OpenReservoirCDME.lean)).
3. `CDME_opensystems.tex:586` (Eq. (45)): writes `\tau_N = \tau` for the `M`-substep partition
   endpoint `\tau_M = \tau` (`tauLeapStepRate` in
   [`ReservoirSchemes.lean`](Papers/arxiv_2404_07119/ReservoirSchemes.lean)).
