# Absence of Anomalous Dissipation for Weak Solutions of the Maxwell–Stefan System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Luigi C. Berselli, Stefanos Georgiadis, and Athanasios E. Tzavaras,
*Absence of anomalous dissipation for weak solutions of the Maxwell–Stefan system*
(`arXiv:2407.10134` (2024); *Nonlinearity* (2025)), from `main.tex`.

## Source & Attribution

- **Title**: *Absence of anomalous dissipation for weak solutions of the Maxwell–Stefan system*
- **Author(s)**: Luigi C Berselli, Stefanos Georgiadis, Athanasios E Tzavaras
- **Copyright**: Copyright © 2025 Luigi C Berselli, Stefanos Georgiadis, Athanasios E Tzavaras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10134 (`arXiv:2407.10134v1`v1, 2024); DOI: https://doi.org/10.1088/1361-6544/ada7b8; *Nonlinearity* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, lemma, theorem, and proof step in `main.tex`
is formalized in `namespace Papers.arxiv_2407_10134` (`Papers/arxiv-2407.10134.lean` and
`Papers/arxiv-2407.10134/*.lean`) strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms and zero conditional conjecture
hypotheses.

Spatial Sobolev functions (`W^{1,2}(Ω)`), time-evolution Gelfand triples
(`W^{1,2}(Ω) ↪ L²(Ω) ↪ (W^{1,2}(Ω))*`), smooth bounded domains, and linear Neumann parabolic
trajectories for the 3D non-degeneracy witness are represented using canonical shared carriers from
`TauCeti` (`TauCeti.W1p`, `TauCeti.EvolutionSpace`, `TauCeti.PDE`), `PaperLib`, and `Mathlib`.

## Compiled TeX Numbering & Correspondence

In `main.tex` (lines 40–45), `theorem`, `lemma`, `proposition`,
`remark`, and `corollary` share a single LaTeX `[theorem]` counter, while `definition` uses an
independent counter, and equations are numbered per section (`\numberwithin{equation}{section}`).
The compiled document numbering and correspondence are:

| Compiled TeX item | Source location | Lean 4 declaration(s) |
|:--- |:--- |:--- |
| Algebraic system & Bott–Duffin dissipation identity | Section 1.1, Eqs. (1.4)–(1.7) & Section 2, Eq. (2.8) (`main.tex` lines 129–163, 462–467) | `IsBinaryDiffusionMatrix`, `maxwellStefanMatrix`, `IsMaxwellStefanFlux`, `IsClassicalMaxwellStefanFlux`, `isMaxwellStefanFlux_iff_classical`, `maxwellStefanMatrix_quad_form`, `isMaxwellStefanFlux_dissipation_eq`, `sum_norm_sq_le_of_isMaxwellStefanFlux`, `eq_of_isMaxwellStefanFlux`, `flux_eq_zero_of_conc_eq_zero`, `isMaxwellStefanFlux_ae_eq_velocity_dissipation` |
| **Definition 1** (weak solution) | Section 1.1, Eq. (1.8) (`main.tex` lines 170–183) | `IsMaxwellStefanWeakPDE`, `IsWeakMaxwellStefanSolution`, `IsWeakMaxwellStefanSolution.exists_of_weakPDE` |
| **Remark 1** (boundary-term weak form) | Section 1.1 (`main.tex` lines 185–194) | `remark_1_boundary_weak_form`, `evolutionSpace_remark_ibp` |
| Temporal cut-off `η_σ` | Section 1.1, Eq. (1.9) (`main.tex` lines 195–202) | `timeCutoff`, `timeCutoffDeriv` |
| Flux `L²` integrability observation | Section 1.1 (`main.tex` line 206) | `IsMaxwellStefanWeakPDE.norm_sq_flux_le`, `IsMaxwellStefanWeakPDE.m_memLp` |
| Boltzmann entropy & entropy inequality | Section 1.1, Eqs. (1.10)–(1.11) (`main.tex` lines 212–223) | `boltzmannIntegrand`, `boltzmannEntropy`, `boltzmannEntropy_nonpos`, `entropy_inequality_of_weak_solution` |
| **Theorem 2** (absence of anomalous dissipation) | Section 1.2, Eq. (1.13) (`main.tex` lines 240–247, 473) | `theorem_2_entropy_identity`, `theorem_2_entropy_identity_all_pairs`, `theorem_2_entropy_identity_of_m`, `theorem_2_entropy_identity_of_weakPDE` |
| **Lemma 3** (`∂_t cᵢ ∈ L²(H¹*)` & `cᵢ ∈ C([0, T]; L²)`) | Section 2, Eqs. (2.1)–(2.2) (`main.tex` lines 256–283) | `IsMaxwellStefanWeakPDE.lemma_3_regularity`, `hasWeakLineDerivOn_evolution_of_bounded_weak_eq` |
| Mollified test identity & `ε → 0⁺` limit (Step 1) | Section 2, Eqs. (2.3)–(2.5) (`main.tex` lines 286–402) | `entropy_identity_step0_mollified`, `entropy_identity_step1_eps` |
| `σ → 0⁺` limit (Step 2), `δ → 0⁺` limit (Step 3), & total balance | Section 2, Eqs. (2.6)–(2.8) (`main.tex` lines 404–473) | `entropy_identity_step2_sigma`, `entropy_identity_step3_delta`, `entropy_identity_total` |
| 3D non-degenerate witness on `Ω = B(0, 1) ⊂ ℝ³` | `IsWeakMaxwellStefanSolution` & Theorem 2 non-vacuity (`n = 2`, `T = 1`, `D₀₁ = D₁₀ = 1`) | `exists_nondegenerate_weak_solution_3d` |

## Module Structure

- `Papers/arxiv-2407.10134.lean` — root export module re-exporting all 12 paper modules.
- `Papers/arxiv-2407.10134/AlgebraicSystem.lean` — pointwise algebraic Maxwell–Stefan matrix `A(c)`, classical vs. regularized flux equivalence, coercivity, uniqueness, zero-concentration guard, and quadratic dissipation identities.
- `Papers/arxiv-2407.10134/SobolevTools.lean` — Gelfand-triple density/injectivity, bounded `W^{1,2}(Ω)` chain rules for `u²` and `log (u + δ)`, and continuous `L²` clamped product operators.
- `Papers/arxiv-2407.10134/EvolutionTools.lean` — `TauCeti.EvolutionSpace` integration-by-parts bridge and proof of `∂_t c ∈ L²(0, T; (W^{1,2}(Ω))*)` and `c ∈ C([0, T]; L²(Ω))`.
- `Papers/arxiv-2407.10134/SpaceTimeTestCurves.lean` — realization of `C¹` space-time test functions as weakly differentiable `W^{1,2}(Ω)` curves and endpoint-trace integration by parts.
- `Papers/arxiv-2407.10134/TimeCutoff.lean` — piecewise-linear temporal cutoff `η_σ` and its weak derivative `η_σ'`, `HasWeakLineDerivOn` regularity, and endpoint averaging limits as `σ → 0⁺`.
- `Papers/arxiv-2407.10134/TimeMollification.lean` — symmetric normalized smooth temporal mollifier kernel `ρ_ε` and convolution `v^ε`, CLM commutation, smoothness, and `L²` / a.e. convergence.
- `Papers/arxiv-2407.10134/TimeMollificationDeriv.lean` — time derivatives of `v^ε`, `L²(0, T; H)` self-adjointness and weak-derivative duality, `[0, 1]` preservation, and temporal Lipschitz regularity.
- `Papers/arxiv-2407.10134/WeakSolution.lean` — `IsMaxwellStefanWeakPDE`, `IsWeakMaxwellStefanSolution`, flux `L²` bound, compiled Lemma 3 (`lemma_3_regularity`), compiled Remark 1 (`remark_1_boundary_weak_form`), time restriction on `(0, T]`, and Boltzmann entropy `H(c)`.
- `Papers/arxiv-2407.10134/LogarithmicTestCurve.lean` — `W^{1,2}(Ω)` continuity of Nemytskii composition, weak-derivative product rule, and the smooth regularized logarithm curve `ℓ(t) = ln(c^ε(t) + δ)`.
- `Papers/arxiv-2407.10134/EntropyIdentitySteps.lean` — mollified logarithmic test identity (Eq. (2.4)) and Step 1 (`ε → 0⁺`) convergence to Eq. (2.5).
- `Papers/arxiv-2407.10134/EntropyIdentity.lean` — Step 2 (`σ → 0⁺`, Eq. (2.6)), Step 3 (`δ → 0⁺`, Eq. (2.7)), total entropy balance (Eq. (2.8)), Theorem 2 (`theorem_2_entropy_identity*`, Eq. (1.13)), and entropy inequality (Eq. (1.11)).
- `Papers/arxiv-2407.10134/Witness3D.lean` — concrete non-degenerate 3D binary weak solution on the unit ball `B(0, 1) ⊂ ℝ³` from a linear homogeneous Neumann parabolic flow, exhibiting `m ≠ 0`, positive dissipation, and strict entropy decay `H(c(1)) < H(c⁰)`.
