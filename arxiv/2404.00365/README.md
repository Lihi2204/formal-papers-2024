# Formalization of `arXiv:2404.00365v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record algebraic and inequality-direction discrepancies identified in the compiled LaTeX source (`paper.tex`, `arXiv:2404.00365v1`) during formalization, together with their amended statements and compiling counterexamples in `Papers/arxiv_2404_00365/WitnessesAndErrata.lean`.

### 1. Omitted `+ I₀` Term in `I(t)` and Eq. (4.8) (`paper.tex:592, 650`)

- **Source statement**: In Section 4.1 (`paper.tex:592`), the integral balance for `I(t)` is written without the initial infected cohort `I₀` as `I(t) = ∫_0^t J(ζ) dζ - R(t) - D(t)`. Propagating this through the Fubini rearrangement (`paper.tex:597–645`) and dividing by `S₀ - S_f > 0` yields Eq. (4.8) (`paper.tex:650`):
  $$\frac{\ln(S_0 / S_f)}{S_0 - S_f} \le \frac{\beta(1 - \rho_0)}{k}.$$
- **Note**: Conservation of total population (`IsGlobalAgeIndepEpidemicSolution.total_population_eq`) gives `I(t) = I₀ + ∫_0^t J(ζ) dζ - R(t) - D(t)`, so the denominator of the upper bound is `I₀ + S₀ - S_f` rather than `S₀ - S_f`. Whenever `I₀ > 0` and `0 < β (1 - ρ₀) S₀ / k ≤ 1`, `\frac{\ln(S_0/S_f)}{S_0 - S_f} \le \frac{\beta(1 - \rho_0)}{k}` fails strictly (and at `I₀ = 0`, `S_f = S₀` gives zero denominator `S₀ - S_f = 0`).
- **Counterexample (`WitnessesAndErrata.lean`)**: `erratum_finalSize_F_counterexample` constructs an explicit global solution with `S₀ = 1`, `I₀ = 1`, `β = 1/4`, `k = 1/2`, `ρ₀ = 0` (`r = d = 0`, `P ≡ k`), for which `S_f = 2 / (1 + e) ∈ (0, 1)` satisfies `(β (1 - ρ₀) / k) (S₀ - S_f) < ln(S₀ / S_f)` and `β (1 - ρ₀) / k < ln(S₀ / S_f) / (S₀ - S_f)`.
- **Amended statement (`FinalSizeBounds.lean`)**: `log_finalSusceptible_bound_repaired` and `finalSize_bound_repaired` prove for `I₀ > 0`:
  $$\frac{\ln(S_0 / S_f)}{I_0 + S_0 - S_f} \le \frac{\beta(1 - \rho_0)}{k}.$$

### 2. Sign Reversal in Eq. (4.9) (`paper.tex:652–656`)

- **Source statement**: Substituting `x = S_f / S₀ ∈ (0, 1)` and `Λ = β (1 - ρ₀) S₀ / k > 1` into Eq. (4.8) (`\frac{1}{S_0}\frac{\ln x}{x - 1} \le \frac{\beta(1 - \rho_0)}{k}`), the paper flips `≤` to `≥` and writes (`paper.tex:654–656`, Eq. (4.9)):
  $$\frac{\ln x}{x - 1} \ge \Lambda \implies x \le x^*,$$
  where `x* ∈ (0, 1)` is the unique root of `\ln x / (x - 1) = Λ`.
- **Note**: For `x ∈ (0, 1)`, `\ln(1/x) / (1 - x) = \ln x / (x - 1)`, so multiplying `\frac{1}{S_0}\frac{\ln x}{x - 1} \le \frac{\beta(1 - \rho_0)}{k}` by `S₀ > 0` preserves `≤`, giving `\frac{\ln x}{x - 1} \le \Lambda`. Because `x ↦ \ln x / (x - 1)` is strictly decreasing on `(0, 1)` (`strictAntiOn_finalSizeRatioFn`), `\frac{\ln x}{x - 1} \le \Lambda` implies `x^* \le x` (equivalently `1 - x \le 1 - x^*`, an upper bound on the fractional susceptible drop), rather than `x \le x^*`.
- **Counterexample (`WitnessesAndErrata.lean`)**: `erratum_finalSize_F2_counterexample` exhibits the explicit global solution with `S₀ = 1`, `I₀ = 1/1000`, `β = 2`, `k = 1/2`, `ρ₀ = 0`, where `Λ = 4 > 1`, `x = S_f / S₀ ∈ (4/5, 1)`, `ln x / (x - 1) < 5/4 < 4 = Λ`, and `x* < x`.
- **Amended statement (`FinalSizeTranscendental.lean`)**: `finalSize_lower_bound_withInit` establishes `finalSizeRootWithInit (I₀ / S₀) (β * (1 - ρ₀) * S₀ / k) ≤ S_f / S₀` (equivalently `S₀ * x^* ≤ S_f`) for all `I₀ > 0` and `Λ = β (1 - ρ₀) S₀ / k > 0`.

### 3. Reciprocal Expression `1 / Λ` (`paper.tex:658–659`)

- **Source statement**: Immediately after Eq. (4.9), `paper.tex:658–659` writes `x^* \propto \frac{1}{\Lambda} = \frac{\beta(1 - \rho_0) S_0}{k}` and describes `x^*` as an upper bound proportional to `k`.
- **Note**: Since `Λ = \frac{\beta(1 - \rho_0) S_0}{k}` (`paper.tex:652`), its reciprocal is `\frac{1}{\Lambda} = \frac{k}{\beta(1 - \rho_0) S_0}`, not `\frac{\beta(1 - \rho_0) S_0}{k}`. Moreover, `x^*` is a **lower** bound on `S_f / S_0` (as noted in Item 2) and is strictly increasing (not linear) in `k` on `(0, \beta(1 - \rho_0) S_0)`.
- **Formal verification (`WitnessesAndErrata.lean`)**: `erratum_finalSize_k_monotonicity` proves `(β * (1 - ρ₀) * S₀ / k₁)⁻¹ ≠ β * (1 - ρ₀) * S₀ / k₁` and `finalSizeRoot (β * (1 - ρ₀) * S₀ / k₁) < finalSizeRoot (β * (1 - ρ₀) * S₀ / k₂)` whenever `0 < k₁ < k₂ < β (1 - ρ₀) S₀`.

## Source & Attribution

- **Title**: *An age-distributed immuno-epidemiological model with information-based vaccination decision*
- **Author(s)**: Samiran Ghosh, Malay Banerjee, Vitaly Volpert
- **Copyright**: Copyright © 2024 Samiran Ghosh, Malay Banerjee, Vitaly Volpert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00365 (`arXiv:2404.00365v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_00365/Model.lean` | Sections 2, 3.1–3.2 | `IsAgeEpidemicSolution`, `SubunitaryRecoveryDeath`, conservation laws, integrating-factor identities, non-circular Grönwall positivity & bounds |
| `Papers/arxiv_2404_00365/BieleckiSpace.lean` | Appendix 1, Section 3.3 | Bielecki-weighted metric `d(Φ₁, Φ₂) = sup e^{-δ t} |Φ₁(a, t) - Φ₂(a, t)|`, completeness of `EpidemicDomain`, `IsCausalLipschitzInfo` |
| `Papers/arxiv_2404_00365/FixedPointOperator.lean` | Section 3.3 | Fixed-point operator `fixedPointMap`, self-mapping into `EpidemicDomain`, continuity, and differentiability |
| `Papers/arxiv_2404_00365/ContractionEstimate.lean` | Section 3.3 | `exists_delta_isBanachContraction_fixedPointMap` (contraction on `[0, A_max] × [0, T]` for large `δ > 0`) |
| `Papers/arxiv_2404_00365/WellPosedness.lean` | Section 3.3 | `existsUnique_fixedPoint_fixedPointMap`, `exists_and_uniqueOn_ageEpidemicSolution` (global existence, uniqueness, positivity, and bounds) |
| `Papers/arxiv_2404_00365/AgeIndependent.lean` | Section 4 | `IsAgeIndepEpidemicSolution`, `ageIndependent_reduction` (exact embedding into the age-distributed system) |
| `Papers/arxiv_2404_00365/GlobalAgeIndep.lean` | Section 4.1 | `IsGlobalAgeIndepEpidemicSolution`, uniform bounds on `[0, ∞)`, conservation, integrating factors, `antitoneOn_S` |
| `Papers/arxiv_2404_00365/FinalSizeBounds.lean` | Section 4.1 | `exists_tendsto_finalSusceptible`, `finalSusceptible_pos`, `log_finalSusceptible_bound_repaired`, `finalSize_bound_repaired` |
| `Papers/arxiv_2404_00365/FinalSizeTranscendental.lean` | Section 4.1 | `existsUnique_finalSizeRoot`, `finalSizeRoot`, `strictAntiOn_finalSizeRoot`, `finalSize_lower_bound_withInit` |
| `Papers/arxiv_2404_00365/SimulationKernels.lean` | Section 5 | Gamma recovery/death densities on `ProbabilityTheory.gammaPDFReal`, decay & acquisition-decay memory kernels, `isCausalLipschitzInfo_ageMemoryInfoIndex`, `vaccineUptakeProb` |
| `Papers/arxiv_2404_00365/WitnessesAndErrata.lean` | Sections 3.3, 4.1, 5 | Joint non-vacuity witnesses (`ageEpidemic_nonvacuity_witness`, `globalSIVaccSolution_isSolution`, `globalSIVacc_repaired_bounds_witness`) and compiling counterexamples for `## Formalization Notes` |

## Notes on Repaired Final-Size Inequalities

Three algebraic/direction discrepancies in Section 4.1 (`paper.tex:592, 650, 652–659` of `arXiv:2404.00365v1`) are documented with compiling counterexamples in `## Formalization Notes` and repaired in `FinalSizeBounds.lean` and `FinalSizeTranscendental.lean`:

1. Incorporating the initial infected cohort `+ I₀` in the bound `ln(S₀ / S_f) / (I₀ + S₀ - S_f) ≤ β (1 - ρ₀) / k` (`finalSize_bound_repaired`).
2. Preserving the inequality direction `ln x / (x - 1) ≤ Λ` on `x = S_f / S₀ ∈ (0, 1)`, yielding `finalSizeRootWithInit (I₀ / S₀) (β * (1 - ρ₀) * S₀ / k) ≤ S_f / S₀` (`finalSize_lower_bound_withInit`).
3. Recording the reciprocal `1 / Λ = k / (β (1 - ρ₀) S₀)` and the strict monotonicity of `x*(Λ)` with respect to the baseline vaccination rate `k` (`erratum_finalSize_k_monotonicity`).
