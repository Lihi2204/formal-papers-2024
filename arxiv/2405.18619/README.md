# Formalization of `arXiv:2405.18619v1`: Fractional Rao–Nakra Sandwich Beam

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record discrepancies between compiled statements in
`AKSO-RAO-NAKRA-2023.tex` (`arXiv:2405.18619v1`) and their
formalized counterparts in `Papers/arxiv_2405_18619/`.

### 1. Discrete Mbodje energy identity Eq. (5.10) (Section 5.4, lines 932–960)

- **Source statement**: In `AKSO-RAO-NAKRA-2023.tex` (lines 932–960), the discrete Mbodje
  energy is written with a weight `μ_ℓ` inside the diffusive sum,
  `(ℭ / 2) ∑_{ℓ=1}^M μ_ℓ |Φ_ℓ|²` (line 939), and the step-difference right-hand side is written
  without the time step `δt` (line 956), while the expanded intermediate lines (944–946) also omit
  the kinetic term `(1/2) U̇ᵀ M U̇`.
- **Counterexample**: On a genuine 1-DOF symmetric positive-definite Newmark–Crank–Nicolson step
  satisfying all standing Mbodje relations (`M = K = I₁`, `α = 3 / 4`, `C = sin(απ) / π`, `δt = 2`,
  `ξ₁ = 16`, `η = 0`, `μ₁ = ξ₁^{(2α - 1)/2} = 2`),
  `Papers.arxiv_2405_18619.literal_ener_Mbodje_counterexample` proves that the literal
  Eq. (5.10) equality fails.
- **Formalized statement**: Removing `μ_ℓ` from the diffusive energy term
  (`Papers.arxiv_2405_18619.discreteMbodjeEnergy`, `(C / 2) ∑_ℓ ‖Φ_ℓ‖²`) and restoring the
  factor `δt` on the dissipation right-hand side yields the exact step identity
  `Papers.arxiv_2405_18619.discreteMbodjeEnergy_step_sub` and monotonicity
  `Papers.arxiv_2405_18619.discreteMbodjeEnergy_antitone`.

### 2. Section 5.5 initial-data regularity and boundary condition (Eq. (5.12), lines 1020–1029)

- **Source statement**: For `ℓ = 1` and the explicit initial profiles in Eq. (5.12) (lines
  1020–1029),
  `u(x, 0) = x (ℓ³ / 8 - |x - ℓ / 2|³)` and
  `w(x, 0) = x (x - ℓ / 2) (ℓ³ / 8 - |x - ℓ / 2|³)`,
  line 1029 states that `u(·, 0)` is `C¹(0, ℓ)` with a jump discontinuity in its second
  derivative at `x = ℓ / 2`, and that `U₀ ∈ D(A)` (requiring the clamped boundary condition
  `w'(ℓ, 0) = 0`).
- **Counterexamples**:
  - `Papers.arxiv_2405_18619.contDiff_two_exampleInitU` proves that `u(·, 0)` is globally
    `C²(ℝ)`, with the first jump discontinuity occurring in its third derivative at `x = ℓ / 2`
    (`Papers.arxiv_2405_18619.not_continuous_iteratedDeriv_three_exampleInitU`).
  - `Papers.arxiv_2405_18619.deriv_exampleInitW_length_ne_zero` proves that
    `w'(ℓ, 0) = -(3 / 8) ℓ⁴ ≠ 0` for every `ℓ > 0`, so `w(·, 0)` does not satisfy the right
    clamped boundary condition `w_x(ℓ, 0) = 0` (`Papers.arxiv_2405_18619.deriv_exampleInitW_length`).
- **Amended regularity summary**: `Papers.arxiv_2405_18619.contDiff_two_exampleInitU`,
  `Papers.arxiv_2405_18619.not_continuous_iteratedDeriv_three_exampleInitU`,
  `Papers.arxiv_2405_18619.contDiff_three_exampleInitW`,
  `Papers.arxiv_2405_18619.not_continuous_iteratedDeriv_four_exampleInitW`,
  `Papers.arxiv_2405_18619.deriv_exampleInitW_zero`, and
  `Papers.arxiv_2405_18619.deriv_exampleInitW_length`.

### 3. Outer shear factor `γ` in the `w`-coupling term (Eq. (3.5) and related equations)

- **Source statement**: In `AKSO-RAO-NAKRA-2023.tex`, the shear-strain energy in Eq. (3.2)
  (lines 337–338) and Eq. (3.8) (lines 484–485) is
  `k ∫_0^ℓ | -u + v + γ w_x |² dx`. Integration by parts in the `w`-component produces the
  coupling term `-k γ (-u + v + γ w_x)_x`, which appears with `k γ` in the definition of `D(𝒜)`
  (line 412) and in Eq. (3.10) (line 542), as well as with `γ` in the discrete coupling matrix
  `K_coupling` (lines 727–731). In Eq. (1.2)₃ (line 123), Eq. (1.3)₃ (line 163),
  Eq. (2.10) (line 296), Eq. (3.4) (line 390), Eq. (3.5) (line 439), Eq. (3.9)
  (line 523), and the stationary problem (line 615), the outer factor `γ` is omitted
  (`-k (-u + v + γ w_x)_x`).
- **Counterexample**: At `ℓ = 1`, `ϑ = χ = ζ = k = 1`, `γ = 2`,
  `Papers.arxiv_2405_18619.literal_raoNakra_missing_gamma_not_symmetric` exhibits explicit
  domain elements `X = (x²(1 - x), 0, 0)` and `Y = (0, 0, x²(1 - x)²)` in
  `D(A) = (H² ∩ H¹₀)² × (H⁴ ∩ H²₀)` for which the literal missing-`γ` operator fails both
  `L²`-symmetry (`⟨litOp X, Y⟩_{L²} = 1/210 ≠ 1/105 = ⟨X, litOp Y⟩_{L²}`) and energy symmetry
  (`⟨Y, litOp X⟩_{L²} = 1/210 ≠ 1/105 = ⟨Y, X⟩_V`).
- **Amended operator**: Restoring the outer factor `γ` (`-k γ (-u + v + γ w_x)_x`) yields
  `Papers.arxiv_2405_18619.raoNakraOperator` and `Papers.arxiv_2405_18619.raoNakraL2Operator`,
  satisfying energy symmetry (`raoNakraOperator_symm`), strict positivity
  (`raoNakraL2Operator_pos_definite`), and self-adjointness (`raoNakraL2Operator_isSelfAdjoint`).

### 4. Intersection norm on `D(H) ∩ R(H)` in Theorem 4.1 and Proposition 4.2 (Section 4.1, lines 636–664)

- **Source statement**: Theorem 4.1 (lines 636–652) states the decay estimate
  `‖𝒯(t) z‖_X ≤ (C / t^{1 / max(β, γ)}) ‖z‖_{D(H)}` for `z ∈ D(H) ∩ R(H)` using the graph norm
  `‖z‖_{D(H)} = ‖z‖ + ‖H z‖` rather than the `D(H) ∩ R(H)` intersection norm
  `‖w‖ + ‖H w‖ + ‖H² w‖` for `z = H w` (`w ∈ D(H²)`) from Batty–Chill–Tomilov (2016), Theorem 8.4.
  Similarly, Proposition 4.2 (lines 656–664; Eq. (4.2)) at `η = 0` states
  `‖e^{t 𝒜} U₀‖_ℋ ≤ (C / √t) ‖U₀‖_{D(𝒜)}` for `U₀ ∈ D(𝒜) ∩ R(𝒜)` using only `‖U₀‖_{D(𝒜)}`.
- **Counterexamples**:
  - `Papers.arxiv_2405_18619.literal_theorem41_graphNorm_only_counterexample` constructs the
    concrete scalar fractional-damped oscillator at `α = 1 / 2`, `η = 0` on `V = H = ℂ`, showing
    that all spectral and resolvent hypotheses of Theorem 4.1 hold (`ker 𝒜 = ⊥`, `0 ∉ ρ(𝒜)`,
    `iℝ \ {0} ⊆ ρ(𝒜)`, `‖R(iω, 𝒜)‖ = O(|ω|⁻¹)` as `ω → 0` with `β = 1`,
    `‖R(iω, 𝒜)‖ = O(|ω|^{1/2})` as `|ω| → ∞` with `γ = 1/2`, `max(β, γ) = 1`), yet no constant
    `C > 0` satisfies `‖e^{t 𝒜} U₀‖ ≤ (C / t) (‖U₀‖ + ‖𝒜 U₀‖)` on `D(𝒜) ∩ R(𝒜)`.
  - `Papers.arxiv_2405_18619.not_battyChillTomilov_graphNorm_only_fractionalDamped` and
    `Papers.arxiv_2405_18619.literal_raoNakra_eta_zero_graphNorm_only_counterexample` prove that
    for every `0 < α < 1` and every Rao–Nakra sandwich beam (`ℓ, ϑ, χ, ζ > 0`, `k ≥ 0`) at
    `η = 0`, no constant `C > 0` satisfies `‖e^{t 𝒜} U₀‖ ≤ (C / √t) (‖U₀‖ + ‖𝒜 U₀‖)` on
    `D(𝒜) ∩ R(𝒜)` (via odd-in-`ξ` diffusive modes supported near `|ξ| ∈ (ε, 2ε)` as `ε → 0⁺`).
- **Amended theorems**: Replacing `‖z‖_{D(H)}` with the `D(H) ∩ R(H)` intersection norm
  `‖w‖ + ‖H w‖ + ‖H² w‖` for `z = H w` (`w ∈ D(H²)`) — and `‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖` for
  `U₀ = 𝒜 w` (`w ∈ D(𝒜²)`) — yields `Papers.arxiv_2405_18619.theorem41_battyChillTomilov`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.battyChillTomilov_of_mem_domain_and_range`, and
  `Papers.arxiv_2405_18619.proposition42_raoNakra_eta_zero_decay` (together with the sharp
  `O((1 + t)⁻¹)` operator-norm and vector bounds).

### 5. Off-diagonal signs in the discrete coupling matrix `K_coupling` (Section 5.1, lines 727–731 vs. lines 948, 982)

- **Source statement**: In `AKSO-RAO-NAKRA-2023.tex` (lines 727–731), the discrete coupling
  stiffness matrix `K_coupling` is written with off-diagonal `(u, w)` and `(v, w)` blocks
  `(0, 2) = +k γ R`, `(1, 2) = -k γ R`, `(2, 0) = +k γ Rᵀ`, `(2, 1) = -k γ Rᵀ`, corresponding to
  the quadratic form `k ‖u - v + γ R w‖₂²`. However, the discrete energy identities in lines 948
  and 982 (matching the continuous shear-strain energy `k ‖-u + v + γ w_x‖²`) require the quadratic
  form `(k / 2) ‖-u + v + γ R w‖₂²`, whose Hessian `k Sᵀ S` with `S = [-I_J, I_J, γ R]` has
  opposite signs on the `(u, w)` and `(v, w)` blocks: `(0, 2) = -k γ R`, `(1, 2) = +k γ R`,
  `(2, 0) = -k γ Rᵀ`, `(2, 1) = +k γ Rᵀ`.
- **Counterexample**: On the 1-node system `J = 1`, `δx = 1`, `k = 1`, `γ = 1` with Cholesky factor
  `R = choleskyNegFdD2 1 one_ne_zero`, `Papers.arxiv_2405_18619.literal_couplingMatrix_counterexample`
  proves that `Papers.arxiv_2405_18619.literalCouplingMatrix` disagrees with
  `Papers.arxiv_2405_18619.couplingMatrix` at the `(0, 0), (2, 0)` entry and that its quadratic
  form disagrees with `k ‖-u + v + γ R w‖₂²` on the nonzero vector `U = (1, 0, 1)`.
- **Formalized statement**: Defining `Papers.arxiv_2405_18619.couplingMatrix` as `k • (Sᵀ * S)` with
  `S = Papers.arxiv_2405_18619.shearCouplingOp γ R = [-I_J, I_J, γ R]` yields the exact discrete
  potential-energy identity `Papers.arxiv_2405_18619.dotProduct_mulVec_couplingMatrix`,
  `Papers.arxiv_2405_18619.dotProduct_mulVec_stiffnessMatrix`, and positive definiteness
  `Papers.arxiv_2405_18619.stiffnessMatrix_posDef`.

### 6. Eliminated Newmark–Grünwald acceleration system Eq. (5.7) (Section 5.3, lines 827–852)

- **Source statement**: Substituting the fractional trapezoidal Caputo approximation
  Eqs. (5.5)–(5.6) (lines 814–826) at time level `n + 1` and the Newmark
  velocity update Eq. (5.2) (line 784) into Eq. (5.4) (lines 790–804) yields
  Eq. (5.7) (lines 828–852). The printed right-hand side (lines 846–850) places the history
  sum `∑_{k=0}^n a_{k, n+1} U̇^k` inside the parentheses multiplied by `δt^{1 - α} / Γ(3 - α)`,
  duplicating the prefactor `δt^{1 - α} / Γ(3 - α)` already built into `a_{k, n+1}` in Eq. (5.6)
  (line 819), and omits the exponential damping weight `e^{-η δt (n + 1 - k)}` from
  Eq. (5.5) (line 814).
- **Counterexample**: On genuine 1-DOF Newmark–Grünwald steps (`M = K = C = I₁`, `α = 1 / 2`,
  `β = 1 / 4`, `γ = 1 / 2`, `δt = 1`, `n = 0`),
  `Papers.arxiv_2405_18619.literal_Unmas1_counterexample` proves that literal Eq. (5.7)
  fails at `η = 0` (due to the duplicated `δt^{1 - α} / Γ(3 - α)` factor) and at `η = 1 > 0` (both
  literally and even after removing the duplicated prefactor, due to omitting
  `e^{-η δt (n + 1 - k)}`).
- **Amended theorems**: Pulling the history sum outside the `δt^{1 - α} / Γ(3 - α)` parentheses
  and retaining `e^{-η δt (n + 1 - k)}` gives the exact algebraic equivalence
  `Papers.arxiv_2405_18619.gl_explicit_step_equiv`, together with positive definiteness and
  invertibility of the effective system matrix (`Papers.arxiv_2405_18619.glEffectiveMatrix_posDef`
  and `Papers.arxiv_2405_18619.glEffectiveMatrix_isUnit`).

### 7. Eliminated Newmark–Mbodje acceleration system Eq. (5.9) (Section 5.3, lines 891–922)

- **Source statement**: Eliminating `Φ^{n+1}_ℓ` from Eq. (5.8) (lines 857–875)
  using Eq. (5.2) (line 784) yields Eq. (5.9) (lines 891–922). Three coefficients in
  the printed elimination are misstated:
  1. `C_{augm}` (line 922) uses `μ̃_ℓ²` instead of `μ_ℓ²`;
  2. the left-hand side damping coefficient (line 895) omits the midpoint factor `1 / 2` in
     `((γ̃ δt) / 2) C_{augm}`;
  3. the right-hand side acceleration term (lines 905–906) omits the midpoint factor `1 / 2` in
     `V^n + ((1 - γ̃) / 2) δt A^n`.
- **Counterexample**: On a genuine 1-DOF average-acceleration Newmark–Crank–Nicolson step
  satisfying all standing Mbodje relations (`M = K = I₁`, `α = 1 / 2`, `C = sin(απ) / π = π⁻¹`,
  `β = 1 / 4`, `γ = 1 / 2`, `δt = 1`, `ξ₁ = 1`, `η = 0`, `μ₁ = ξ₁^{(2α - 1)/2} = 1`) with
  `A⁰ ≠ 0` and `A¹ ≠ 0`, `Papers.arxiv_2405_18619.literal_ExplicitWay_counterexample` proves that
  the literal Eq. (5.9) equation fails, and that each of the three discrepancies
  independently breaks the elimination identity even when the other two are corrected.
- **Amended theorems**: Using `Papers.arxiv_2405_18619.mbodjeAugmScalar` (with `μ_ℓ²`) and
  restoring both midpoint factors `1 / 2` yields the exact algebraic equivalence
  `Papers.arxiv_2405_18619.mbodje_explicit_step_equiv`, positive definiteness
  `Papers.arxiv_2405_18619.mbodjeEffectiveMatrix_posDef`, and invertibility
  `Papers.arxiv_2405_18619.mbodjeEffectiveMatrix_isUnit`.

### 8. Discrete Grünwald–Letnikov energy identity Eq. (5.11) (Section 5.4, Remark 5.1, lines 967–993)

- **Source statement**: In Remark 5.1 (`AKSO-RAO-NAKRA-2023.tex`, lines 967–993), the midpoint
  energy identity Eq. (5.11) is derived implicitly for `η = 0` (no exponential weights
  `e^{-η δt (n - k)}` appear in the expansion) and omits the time-step factor `δt` multiplying the
  third sum `- ∑_{k=0}^{n-1} a_{k, n+1/2} (U̇^{n+1/2})ᵀ C U̇^k` (line 990), whereas the first two
  terms include `δt` via `δt^{2 - α} = δt · δt^{1 - α}` (lines 985–988).
- **Counterexample**: On a genuine 1-DOF average-acceleration Newmark + Grünwald–Letnikov midpoint
  step (`M = K = C = I₁`, `α = 1 / 2`, `η = 0`, `n = 1`, `δt = 2`),
  `Papers.arxiv_2405_18619.literal_ener_est_counterexample` proves that literal Eq. (5.11)
  without the factor `δt` on the third sum fails.
- **Formalized statement**: Restoring the factor `δt` on the third sum at `η = 0` yields the exact
  midpoint energy identity `Papers.arxiv_2405_18619.discreteGLEnergy_step_sub`, and
  `Papers.arxiv_2405_18619.gl_energy_strict_increase_witness` confirms Remark 5.1's qualitative
  conclusion that `E_Δ^{GL}` can strictly increase in a single step.

## Source & Attribution

- **Title**: *Stability of the Rao–Nakra sandwich beam with a dissipation of fractional derivative type: theoretical and numerical study*
- **Author(s)**: Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera
- **Copyright**: Copyright © 2024 Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18619 (`arXiv:2405.18619v1`); DOI: https://doi.org/10.1002/mma.10707; *Mathematical Methods in the Applied Sciences* (Wiley).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, well-posedness theorems, spectral and polynomial stability results, numerical discretizations, discrete energy laws, and initial-data regularity claims of `arXiv:2405.18619v1` (`AKSO-RAO-NAKRA-2023.tex`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Empirical finite-difference simulation figures and least-squares tables (Figures 1–4, Table 1) are outside mathematical theorem scope. Eight verified source discrepancies are recorded with compiling counterexamples and amended statements in `## Formalization Notes`.

### Formalized results

- **Section 2 (Diffusive fractional calculus)**:
  `PaperLib.Analysis.FractionalCalculus.{MbodjeRepresentation,MbodjeDiffusiveODE}` and `Papers/arxiv_2405_18619/RaoNakra/MainTheorems.lean` formalize the Mbodje diffusive representation (Theorem 2.1, `theorem21_mbodje_diffusive_representation`, `theorem21_mbodje_caputo_representation`) and complex shifted slit-plane resolvent identity (Lemma 2.2, `lemma22_mbodje_resolvent_integral`).
- **Sections 3 and 4.1–4.2 (Abstract fractional and auxiliary systems)**:
  - `Papers/arxiv_2405_18619/AbstractSystem/{Space,Generator,Semigroup}.lean`: `FractionalDampedSpace`, `fractionalDampedGenerator`, `m`-dissipativity, domain density, contraction semigroup generation (`fractionalDampedSemigroup`), and energy dissipation (Eq. (3.6), abstract form of Proposition 3.2 and Eqs. (3.13)–(3.14)).
  - `Papers/arxiv_2405_18619/AbstractSystem/AuxiliarySemigroup.lean`: `auxiliaryWaveGenerator`, `auxiliaryWaveSemigroup`, energy dissipation (Eq. (3.12)), and uniform exponential stability `‖e^{t 𝒜₀}‖ ≤ C e^{-δ t}` under Poincaré coercivity.
  - `Papers/arxiv_2405_18619/AbstractSystem/Resolvent.lean`: `ker 𝒜 = ⊥`, `0 ∉ ρ(𝒜)` when `η = 0`, and quantitative imaginary-axis resolvent bounds for both `η > 0` (`O(|ω|^{1 - α})`) and `η = 0` (`O(|ω|⁻¹)` as `ω → 0`, `O(|ω|^{1 - α})` as `|ω| → ∞`).
  - `Papers/arxiv_2405_18619/AbstractSystem/StabilityEtaZero.lean`: strong stability, operator-norm `O((1 + t)⁻¹)` decay, and Batty–Chill–Tomilov `D(𝒜) ∩ range 𝒜` decay (`O((1 + t)⁻¹)` and `O(t^{-1/2})`) via `PaperLib.Analysis.Semigroups.BattyChillTomilovScale.{FractionalPower,PolynomialDecay}`.
  - `Papers/arxiv_2405_18619/AbstractSystem/StabilityEtaPos.lean`: `η > 0` polynomial stability of order `(1 - α)⁻¹`, semigroup and energy decay, and the abstract `η = 0` odd-in-`ξ` graph-norm counterexample `not_battyChillTomilov_graphNorm_only_fractionalDamped`.
- **Sections 3–4 (Concrete Rao–Nakra sandwich beam PDE)**:
  - `Papers/arxiv_2405_18619/RaoNakra/Spaces.lean`: `RaoNakraStateSpace ℓ = (L²(0, ℓ; ℂ))³`, weighted energy space `RaoNakraEnergySpace` (`H¹₀(0, ℓ; ℂ)² × H²₀(0, ℓ; ℂ)`, Eq. (3.2)), compact dense-range embedding `raoNakraInclusion`, and Poincaré coercivity `raoNakraCoercivityConst_mul_norm_inclusion_le` using `PaperLib.Analysis.Sobolev.ComplexIntervalHigher.{RealFoundations,ComplexSpaces,ClampedDomains}`.
  - `Papers/arxiv_2405_18619/RaoNakra/Operator.lean`: classical domain `raoNakraDomain = (H² ∩ H¹₀)² × (H⁴ ∩ H²₀)`, variational stiffness operator `raoNakraOperator` (`raoNakraOperator_symm`, `raoNakraOperator_surjective`), unbounded self-adjoint strictly positive operator `raoNakraL2Operator` (Eq. (3.5), `raoNakraL2Operator_pos_definite`, `raoNakraL2Operator_isSelfAdjoint`), and the non-symmetry counterexample `literal_raoNakra_missing_gamma_not_symmetric` for the literal missing-`γ` formula.
  - `Papers/arxiv_2405_18619/RaoNakra/MainTheorems.lean`: concrete spaces `RaoNakraAugmentedSpace` / `RaoNakraAuxSpace`, `proposition31_raoNakra_aux_wellposed` (Proposition 3.1; Eq. (3.10)), `proposition32_raoNakra_wellposed` (Proposition 3.2), `raoNakraGenerator_eta_zero_spectral_properties`, `raoNakraSemigroup_eta_zero_stronglyStable`, `theorem41_battyChillTomilov` (Theorem 4.1), `proposition42_raoNakra_eta_zero_decay` (Proposition 4.2; Eq. (4.2)), `literal_theorem41_graphNorm_only_counterexample`, `literal_raoNakra_eta_zero_graphNorm_only_counterexample`, `raoNakraAuxSemigroup_exponentiallyStable`, `proposition43_raoNakra_eta_pos_decay` (Proposition 4.3), and intended-domain joint non-vacuity check `raoNakra_section55_params_nonvacuity` (`ℓ = 1`, `ϑ = χ = ζ = k = γ = 1`, `α = 1 / 2`).
- **Section 5 (Numerical study)**:
  - `Papers/arxiv_2405_18619/Numerical/SpatialDiscretization.lean`: `fdD2`, `fdD4`, Cholesky factorization `choleskyNegFdD2`, `stressMatrix`, `couplingMatrix`, and positive definiteness of `stiffnessMatrix` (Eq. (5.1) and Section 5.1 `D⁴`).
  - `Papers/arxiv_2405_18619/Numerical/MbodjeScheme.lean`: explicit Crank–Nicolson diffusive update `mbodje_cn_explicit_update`, discrete Mbodje energy identity and monotonicity `discreteMbodjeEnergy_step_sub` / `discreteMbodjeEnergy_antitone`, invertibility of `mbodjeEffectiveMatrix` (Eqs. (5.2)–(5.10)), and `literal_ener_Mbodje_counterexample`.
  - `Papers/arxiv_2405_18619/Numerical/GrunwaldAndInitialData.lean`: fractional trapezoidal weights `glTrapWeight`, discrete Grünwald–Letnikov energy balance `discreteGLEnergy_step_sub`, Remark 5.1 non-monotonicity witness `gl_energy_strict_increase_witness`, and Section 5.5 initial-data regularity and boundary analysis (Eq. (5.12)).

## Section-to-Module Mapping

| Source Section | Lean Module(s) |
|:--- |:--- |
| Section 2 (Theorem 2.1, Lemma 2.2) | `PaperLib.Analysis.FractionalCalculus.{MbodjeRepresentation,MbodjeDiffusiveODE}`, `Papers/arxiv_2405_18619/RaoNakra/MainTheorems.lean` |
| Section 3 (Eqs. (3.1)–(3.14), Props. 3.1–3.2) | `Papers/arxiv_2405_18619/AbstractSystem/{Space,Generator,Semigroup,AuxiliarySemigroup}.lean`, `Papers/arxiv_2405_18619/RaoNakra/{Spaces,Operator,MainTheorems}.lean` |
| Section 4.1 (`η = 0`, Theorem 4.1, Proposition 4.2) | `PaperLib.Analysis.Semigroups.BattyChillTomilovScale.{FractionalPower,PolynomialDecay}`, `Papers/arxiv_2405_18619/AbstractSystem/{Resolvent,StabilityEtaZero}.lean`, `Papers/arxiv_2405_18619/RaoNakra/MainTheorems.lean` |
| Section 4.2 (`η > 0`, `e^{t 𝒜₀}`, Proposition 4.3) | `Papers/arxiv_2405_18619/AbstractSystem/{AuxiliarySemigroup,Resolvent,StabilityEtaPos}.lean`, `Papers/arxiv_2405_18619/RaoNakra/MainTheorems.lean` |
| Section 5.1 (Eq. (5.1), `D⁴`) | `Papers/arxiv_2405_18619/Numerical/SpatialDiscretization.lean` |
| Section 5.2–5.4 (Eqs. (5.2)–(5.10)) | `Papers/arxiv_2405_18619/Numerical/MbodjeScheme.lean` |
| Section 5.2–5.5 (Eqs. (5.5)–(5.12)) | `Papers/arxiv_2405_18619/Numerical/GrunwaldAndInitialData.lean` |
