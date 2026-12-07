# Formalization of `arXiv:2411.05428v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Kogelbauer and Ilya Karlin,
*Exact Non-Local Hydrodynamics Predict Rarefaction Effects* (`arXiv:2411.05428v1`).

## Source & Attribution

- **Title**: *Exact Non-Local Hydrodynamics Predict Rarefaction Effects*
- **Author(s)**: Florian Kogelbauer, Ilya Karlin
- **Copyright**: Copyright © 2024 Florian Kogelbauer, Ilya Karlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05428 (`arXiv:2411.05428v1`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, spectral results, distributional steady-state
identities, large-channel asymptotics, and closed-form planar Couette and thermal creep
calculations in the compiled text of `main.tex` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no `sorry`s and no additional axioms.

Four discrepancies in the compiled source equations (the boundary Dirac-delta factor in eq. (8)
and convolution exponent in eq. (6); the direct half-space flux balance of eq. (5) vs. eq. (15);
the divergent complex integral and leading coefficient in eq. (26); and the denominator sign in
the planar Couette stress eq. (25) vs. eq. (27)) are documented in
[Formalization Notes](#formalization-notes) together with formal counterexamples and sharp repairs proved under
standard Lean axioms. Figures 2 and 3 in the source compare the closed-form formulas against
tabulated numerical BGK data and carry no additional formal proof obligations.

## Module Structure

All declarations are placed in `namespace Papers.arxiv_2411_05428` and re-exported by
[`Papers/arxiv_2411_05428.lean`](Papers/arxiv_2411_05428/).

- [`Defs.lean`](Papers/arxiv_2411_05428/Defs.lean):
  - Global Maxwellian `maxwellian` and half-space Gaussian moments (`integral_maxwellian`,
    `integral_Ioi_maxwellian`, `integral_Ioi_mul_maxwellian`, `integral_Ioi_sq_mul_maxwellian`,
    `integral_Ioi_cube_mul_maxwellian`, `integral_Ioi_pow_four_mul_maxwellian`).
  - Maxwell reflective-diffusive kinetic boundary conditions `SatisfiesKineticBC` (eq. (5)),
    half-space flux multiplier `halfSpaceFluxMultiplier` (eq. (11)), conjugate symmetry
    `halfSpaceFluxMultiplier_neg` (eqs. (12)–(13)), boundary flux moments `boundaryFlux`
    (eq. (14)), and direct half-space moment derivation `SatisfiesKineticBC.halfSpaceFlux_balance`.
  - 2×2 boundary-value linear system `boundaryMatrix` (eq. (15)), explicit solution
    `meanFlowSol`/`stressSol` (`boundaryMatrix_mulVec_iff`, eq. (17)), and purely reflective
    non-uniqueness (`boundaryMatrix_reflective_nonunique`, `α = 0`).
  - Incomplete and full plasma dispersion functions `incompletePlasmaDispersion` (eq. (20)) and
    `plasmaDispersion`, critical wave number `bgkCriticalWaveNumber` (eq. (21)), Knudsen number
    `knudsenNumber` (eq. (22)), and Couette / thermal creep wall data (eqs. (24), (28)–(29)).
- [`BGKSpectrum.lean`](Papers/arxiv_2411_05428/BGKSpectrum.lean):
  - Full-line integral identity `plasmaDispersion_eq_full_integral` and imaginary-axis
    representation `plasmaDispersion_imag_eq` via `bgkDispersionFn`.
  - Monotonicity (`strictAntiOn_bgkDispersionFn`), boundary limits
    (`tendsto_bgkDispersionFn_zero_right`, `tendsto_bgkDispersionFn_atTop`), and two-sided
    algebraic expansion (`bgkDispersionFn_bounds`).
  - Existence and uniqueness of the BGK shear mode `bgkShearMode` iff `|k| < k_crit`
    (`existsUnique_bgkDispersion_root`, `bgkShearMode_dispersion`,
    `bgkShearMode_dispersion_of_ne_zero`, `bgkShearMode_unique_of_dispersion`,
    `bgkShearMode_unique_of_dispersion_of_ne_zero`), constant supercritical extension `-1 / τ`
    (`bgkShearMode_eq_neg_inv_of_ge`, eq. (3)), continuity (`continuous_bgkShearMode`), and
    Chapman–Enskog asymptotics `bgkShearMode_isBigO_sub_quad` (`λ̂(k) = -τ k² + O(k⁴)`).
  - BGK shear eigenfunction `bgkShearEigenfunction` (eq. (18)), normalization
    (`integral_maxwellian_mul_bgkShearEigenfunction`), conjugate symmetry
    (`bgkShearEigenfunction_neg_k`), and the 1D BGK eigenvalue equation
    (`bgkShearOp_eigenfunction`).
- [`SteadyState.lean`](Papers/arxiv_2411_05428/SteadyState.lean):
  - Admissible shear Fourier multipliers `IsShearMultiplier`, principal-value convergence of the
    smooth steady-state velocity (`tendsto_pv_steadyStateSmooth`, eqs. (7)–(8)), and continuity /
    boundedness (`continuous_steadyStateSmooth`, `bdd_steadyStateSmooth`).
  - Tempered-distribution steady state `steadyStateDist : 𝓢'(ℝ, ℂ)`, repaired smooth +
    Dirac-delta decomposition (`steadyStateDist_eq_smooth_add_deltas`,
    `steadyStateDist_pv_pairing`), disproof of the literal `(2π ν)⁻¹` factor in eq. (8)
    (`steadyStateDist_literal_eq8_ne`), and satisfaction of the boundary-forced Fourier
    multiplier equation (`steadyState_satisfies_fourierMultiplier_eq`, repaired eq. (6)).
- [`StressAndFlux.lean`](Papers/arxiv_2411_05428/StressAndFlux.lean):
  - Stress Fourier multiplier `stressMultiplier` (eq. (9)), `O(k)` small-wavenumber bound
    (`stressMultiplier_isBigO`), and exact Fourier inversion `tendsto_stress_integral_eq_const`
    proving `σ(x) = σ̄` on `(0, L)` (eq. (10)) and `0` outside `[0, L]`.
  - Direct principal-value half-space flux balance of eq. (5) (`kineticBC_halfSpaceFlux_equations`)
    and matrix comparison with eq. (15) (`boundaryMatrix_ne_directFluxMatrix`).
- [`FluxMultiplier.lean`](Papers/arxiv_2411_05428/FluxMultiplier.lean):
  - BGK half-space flux multiplier `bgkFluxMultiplier`, exact closed form in terms of `Z^+`
    (`bgkFluxMultiplier_eq_incompletePlasmaDispersion`, eq. (23)), supercritical reduction
    `bgkFluxMultiplier_re_of_ge` / `bgkFluxMultiplier_im_of_ge` (Fig. 1), continuity
    (`continuous_bgkFluxMultiplier`), `ŝ(0) = 1 / √(2π)` (`bgkFluxMultiplier_zero`), and
    small-`k` expansions (`bgkFluxMultiplier_re_isBigO_sub`, `bgkFluxMultiplier_im_isBigO_add`).
  - Boundary-condition integral coefficient `etaBGK` (eq. (16)), improper-integral convergence
    (`tendsto_etaBGK_truncation`), even/odd decompositions (`etaBGK_add_neg`, `etaBGK_sub_neg`),
    and strict negativity `etaBGK_add_neg_lt_zero` ensuring invertibility of the boundary system
    for all `τ > 0`, `α > 0`, and `L ≠ 0`.
- [`CouetteAndCreep.lean`](Papers/arxiv_2411_05428/CouetteAndCreep.lean):
  - Instantiation `bgkShearMode_isShearMultiplier` connecting the BGK shear mode to the
    distributional steady-state theory, together with the non-vacuous BGK half-space flux balance
    `bgk_kineticBC_halfSpaceFlux_equations` and inner-excision limit
    `tendsto_etaBGK_excised_to_zero`.
  - Sharp large-channel asymptotics `etaBGK_add_neg_asymptotics`,
    `tendsto_etaBGK_sub_neg_atTop`, `etaBGK_asymptotics`, and `tendsto_etaBGK_div_atTop`.
  - Planar Couette flow boundary fluxes (`boundaryFlux_couette0`, `boundaryFlux_couetteL`,
    eq. (24)), counterexamples for eqs. (25)–(27) (`not_integrableOn_Ioi_one_sub_cexp_div_sq`,
    `not_tendsto_etaBGK_div_sqrt_two_pi`, `tendsto_couetteStressLiteral_atTop`,
    `not_isBigO_couetteStressLiteral_navierStokes`), and sharp repair
    (`couetteStressRepaired_pos`, `couetteStressRepaired_asymptotics`) recovering eq. (27):
    `P_xz = √π (τ / L) + O(L⁻²)`.
  - Thermal creep flow (eqs. (28)–(31)): `boundaryFlux_thermalCreep`,
    `thermalCreep_stress_eq_zero`, `thermalCreep_meanFlow_eq` (`ū = 3 / (4 √(2π))`, eq. (30)),
    `thermalCreep_steadyStateSmooth_eq`, `thermalCreep_flowRate_eq`
    (`Q_T(L) = -(3 / (2 √(2π))) (τ / L)`, eq. (31)), and `thermalCreep_satisfiesKineticBC`.

## Formalization Notes

This section records mathematical discrepancies identified during the formalization of
Florian Kogelbauer and Ilya Karlin, *Exact Non-Local Hydrodynamics Predict Rarefaction Effects*
(`arXiv:2411.05428v1`, `main.tex`), together with the formal
counterexamples and sharp repairs proved under standard Lean axioms in
`namespace Papers.arxiv_2411_05428`.

### 1. Boundary Dirac-Delta Normalization in Eq. (8) (and Convolution Exponent in Eq. (6))

- **Location**: `main.tex:129-131` (eq. (6)) and `main.tex:140-145` (eq. (8)).
- **Discrepancy**:
  1. In eq. (6), the convolution kernel writes `e^{i k x}` instead of `e^{i k y}` and omits
     the inverse Fourier normalization `(2π)⁻¹`.
  2. Splitting eq. (7) (`main.tex:135`) via `1 / λ̂(k) = (1 / λ̂(k) + 1 / ν) - 1 / ν` produces
     the boundary term
     `-(σ̄ / (2π ν)) ∫_{-∞}^∞ (e^{-i L k} - 1) e^{i k x} dk = (σ̄ / ν)(δ(x) - δ(x - L))`,
     because `(2π)⁻¹ ∫_{-∞}^∞ e^{i k x} dk = δ(x)` already absorbs the factor `(2π)⁻¹`.
     Eq. (8) retains an extra factor `(2π)⁻¹`, writing `(σ̄ / (2π ν))(δ(x) - δ(x - L))`.
- **Counterexample**:
  `Papers.arxiv_2411_05428.steadyStateDist_literal_eq8_ne` (`SteadyState.lean`) proves in
  `𝓢'(ℝ, ℂ)` that for every `σ̄ ≠ 0`, `ν > 0`, and `L ≠ 0`,
  `(σ̄ / (2π ν)) • (δ₀ - δ_L) ≠ (σ̄ / ν) • (δ₀ - δ_L)`.
- **Repair**:
  `Papers.arxiv_2411_05428.steadyStateDist_eq_smooth_add_deltas` and
  `Papers.arxiv_2411_05428.steadyStateDist_pv_pairing` prove the exact tempered-distribution
  decomposition with coefficient `σ̄ / ν`, and
  `Papers.arxiv_2411_05428.steadyState_satisfies_fourierMultiplier_eq` verifies the repaired
  distributional Fourier-multiplier equation corresponding to eq. (6).

### 2. Direct Half-Space Flux Balance of Eq. (5) vs. Linear System Eq. (15)

- **Location**: `main.tex:117-122` (eq. (5)) and `main.tex:193-205` (eq. (15)).
- **Discrepancy**:
  Integrating the kinetic boundary conditions eq. (5) against `v f^{eq}(v)` over `v > 0` on
  the slow manifold with `f̂_λ(-v, k) = f̂_λ(v, -k) = f̂_λ(v, k)*` and even real `λ̂(k)` yields
  the 2×2 matrix
  `[[α ŝ(0), -(2π)⁻¹ η(L)], [α ŝ(0), (2π)⁻¹ η(L)]]`
  rather than eq. (15)'s `[[α, η(L)], [α, -η(-L)]]`: the first column carries the factor
  `ŝ(0) = 1 / √(2π)`, the second column carries `(2π)⁻¹`, and reversing `v ↦ -v` at `x = L`
  swaps `ŝ ↔ ŝ*` so both rows involve `η(L)` (with opposite signs) rather than `η(L)` and
  `-η(-L)`.
- **Counterexample & Verification**:
  `Papers.arxiv_2411_05428.kineticBC_halfSpaceFlux_equations` (`StressAndFlux.lean`) derives
  the exact direct principal-value half-space flux balance on symmetric cutoffs
  `[-R, -ε] ∪ [ε, R]`, `Papers.arxiv_2411_05428.bgk_kineticBC_halfSpaceFlux_equations` and
  `tendsto_etaBGK_excised_to_zero` (`CouetteAndCreep.lean`) instantiate it on the BGK model
  and link the truncated coefficient to `etaBGK`, and
  `Papers.arxiv_2411_05428.boundaryMatrix_ne_directFluxMatrix` (`StressAndFlux.lean`) proves
  that the two 2×2 matrices differ whenever `α ≠ 0` and `ŝ(0) = (√(2π))⁻¹`. The algebraic
  consequences of eq. (15) as written (eq. (17) and thermal creep eqs. (30)–(31)) are also
  formalized faithfully via `boundaryMatrix_mulVec_iff`.

### 3. Divergent Complex Integral and Leading Coefficient in Eq. (26)

- **Location**: `main.tex:274-279` (eq. (26)).
- **Discrepancy**:
  1. The complex integral `∫₀^∞ ((1 - e^{-i y}) / y²) dy` appearing in the first line of
     eq. (26) is not Lebesgue integrable on `(0, ∞)` because its imaginary part
     `(sin y) / y²` behaves like `1 / y` as `y → 0⁺`; only its real part
     `∫₀^∞ ((1 - cos y) / y²) dy = π / 2` converges.
  2. The remainder order is written `O(L²)` as `L → ∞` (which dominates the leading `O(L)` term)
     rather than `O(1)`.
  3. Under the BGK model (`τ > 0`, `α ∈ (0, 1]`), the actual leading coefficient of `η(L)` as
     defined by eq. (16) (`main.tex:208`) is `-α √(π / 2) / τ`, not `+√(2π) / τ`.
- **Counterexamples**:
  - `Papers.arxiv_2411_05428.not_integrableOn_Ioi_one_sub_cexp_div_sq` (`CouetteAndCreep.lean`)
    proves `¬ IntegrableOn (fun y => (1 - exp (-I * y)) / y²) (Ioi 0)`, while
    `integral_Ioi_re_one_sub_cexp_div_sq` evaluates the real part to `π / 2`.
  - `Papers.arxiv_2411_05428.not_tendsto_etaBGK_div_sqrt_two_pi` proves that for all `τ > 0`
    and `α ≥ 0`, `η(L) / L` does not tend to `√(2π) / τ` as `L → ∞`.
- **Repair**:
  `Papers.arxiv_2411_05428.etaBGK_asymptotics` and `tendsto_etaBGK_div_atTop` establish the
  sharp asymptotics `η(L) = -α √(π / 2) (L / τ) + O(1)` and
  `η(L) / L → -α √(π / 2) / τ` as `L → ∞`, together with
  `η(L) + η(-L) = -α √(2π) (L / τ) + O(1)` (`etaBGK_add_neg_asymptotics`) and
  `η(L) - η(-L) → -(2 - α) π` (`tendsto_etaBGK_sub_neg_atTop`).

### 4. Denominator Sign in Planar Couette Normalized Stress Eq. (25) vs. Eq. (27)

- **Location**: `main.tex:262-264` (eq. (25)) and `main.tex:281-283` (eq. (27)).
- **Discrepancy**:
  Eq. (25) writes `P_xz = 2 π α / (√2 [η(L) - η(-L)])` with a minus sign in the denominator
  instead of the sum `η(L) + η(-L)` appearing in eq. (17) (`main.tex:217`). Because the
  `O(L)` term of `η(L)` is even in `L`, it cancels completely in `η(L) - η(-L)`, which
  converges to the nonzero constant `-(2 - α) π` as `L → ∞`. Consequently, the literal
  expression eq. (25) converges to `-√2 α / (2 - α) ≠ 0` as `L → ∞` rather than satisfying
  the Navier–Stokes asymptotic `P_xz = √π (τ / L) + O(L⁻²)` of eq. (27).
- **Counterexample**:
  `Papers.arxiv_2411_05428.tendsto_couetteStressLiteral_atTop` and
  `Papers.arxiv_2411_05428.not_isBigO_couetteStressLiteral_navierStokes` (`CouetteAndCreep.lean`)
  prove that for every `τ > 0` and `0 < α < 2` (in particular all `0 < α ≤ 1`), the literal
  `couetteStressLiteral τ α L` converges to `-√2 α / (2 - α)` and fails to satisfy
  `P_xz(L) - √π (τ / L) = O(L⁻²)` as `L → ∞`.
- **Repair**:
  Using the denominator `-(η(L) + η(-L))` matching `stressSol` in eq. (17),
  `Papers.arxiv_2411_05428.couetteStressRepaired τ α L := -(2 * π * α) / (√2 * (η(L) + η(-L)))`
  satisfies `couetteStressRepaired_pos` (`> 0` for all `τ > 0`, `α > 0`, `L ≠ 0`) and
  `couetteStressRepaired_asymptotics`:
  `couetteStressRepaired τ α L - √π (τ / L) = O(L⁻²)` as `L → ∞` for all `τ > 0` and `α > 0`,
  recovering eq. (27) with accommodation independence in the continuum limit.
