# An Elementary Approach to Splittings of Unbounded Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arieh Iserles and Karolina Kropielnicka, *"An elementary approach to splittings of unbounded operators"* (`arXiv:2401.06635v1`).

## Formalization Notes

Notes on statement adjustments made during the Lean 4 formalization of Arieh Iserles and Karolina Kropielnicka, *"An elementary approach to splittings of unbounded operators"* (`arXiv:2401.06635v1`, submitted 2024-01-12, `Paper1.tex`).

### 1. Palindromic Lie–Trotter Error Bound in Section 3.2 (`Paper1.tex`, lines 416–425)

- **Source statement (`Paper1.tex`, lines 416–425)**: Starting from the expanded integral representation of `E_PLT(A, B; t)` in Eq. (2.6) (`Paper1.tex`, lines 298–306), Section 3.2 states the norm bound
  ```text
  ‖E_PLT(A, B; t)‖
    ≤ e^{t μ[A+B]} (1 + ½ ω t) ((1 + ½ ω t) e^{-ω t} - (1 - ½ ω t)) / ω³ (‖[A,[A,B]]‖ + ‖[B,[A,B]]‖)
      + (3 / ω⁴) [(1 + ω t + ⅓ ω² t²) e^{-ω t} - (1 - ⅙ ω² t²)] ‖[A,B]‖²,
  ```
  with `ω → 0` limit `(t³ / 12)(‖[A,[A,B]]‖ + ‖[B,[A,B]]‖) + (t⁴ / 8)‖[A,B]‖²`.
- **Note**: In Eq. (2.6), the first two integrals carry double commutators `[A,[A,B]]` and `[B,[A,B]]` with positive exponential weight `e^{(t - ξ) μ[A+B]} e^{ξ μ[A]} e^{ξ μ[B]} = e^{t μ[A+B]} e^{ω ξ}`:
  - `(1 / 4) ∫₀ᵗ (t² - ξ²) e^{ω ξ} dξ` (which equals `t³ / 6` at `ω = 0`), and
  - `(1 / 2) ∫₀ᵗ (∫₀^τ (τ - ξ) dξ) e^{ω τ} dτ = (1 / 2) ∫₀ᵗ (τ² / 2) e^{ω τ} dτ` (which equals `t³ / 12` at `ω = 0`).
  Their sum is `(t² / 4) ∫₀ᵗ e^{ω ξ} dξ = t² (e^{ω t} - 1) / (4 ω)` (`pltKernelLinear ω t`), whose `ω → 0` limit is `t³ / 6 + t³ / 12 = t³ / 4` rather than `t³ / 12`. Similarly, the third integral in Eq. (2.6) carries `e^{t μ[A+B]}` and positive exponent `+ω ξ`:
  - `(1 / 2) ∫₀ᵗ (t² - ξ²) ξ e^{ω ξ} dξ = ((2 ω² t² - 6 ω t + 6) e^{ω t} + ω² t² - 6) / (2 ω⁴)` (`pltKernelQuad ω t`),
  whereas the printed second term omits `e^{t μ[A+B]}` and evaluates the integral with `-ω ξ` in place of `+ω ξ`.
- **Formalized statement & witness**:
  - `Papers.arxiv_2401_06635.norm_palindromicLieTrotterError_apply_le` (`Papers/arxiv_2401_06635/ErrorBounds.lean`) proves the upper bound using `e^{t μ_C} * (pltKernelLinear ω t * ((‖Q_AAB‖ + ‖Q_BAB‖) * ‖u₀‖) + pltKernelQuad ω t * (‖Q_AB‖ ^ 2 * ‖u₀‖))`, with `ω → 0` limit `(t³ / 4)(‖Q_AAB‖ + ‖Q_BAB‖)‖u₀‖ + (t⁴ / 8)‖Q_AB‖² ‖u₀‖` (`norm_palindromicLieTrotterError_apply_le_zero`).
  - `Papers.arxiv_2401_06635.plt_paper_formula_erratum_witness` (`Papers/arxiv_2401_06635/Witnesses.lean`) formally verifies that the printed linear kernel converges to `t³ / 12` (strictly underestimating `pltKernelLinear ω t` for all `ω ≥ 0` and `t > 0`) and that the printed quadratic kernel equals `pltKernelQuad (-ω) t` (strictly underestimating `pltKernelQuad ω t` for all `ω > 0` and `t > 0`).

### 2. Positive-Time Semigroup Notation in Sections 2.1 and 2.3 (`Paper1.tex`, Eqs. (2.3) and (2.7))

- **Source statement (`Paper1.tex`, lines 206–214 and Eq. (2.7), lines 328–332)**: Intermediate conjugated-orbit steps and Theorem 2.3 write `e^{-η A} Q e^{η A}`, `e^{-½ η A} [A,[A,B]] e^{½ η A}`, and `e^{η B} [B,[A,B]] e^{-η B}`, which implicitly assume `A` and `B` generate `C₀`-groups (invertible at negative times) rather than general `C₀`-semigroups on `[0, ∞)`.
- **Formalized statement**: In Eq. (2.4) and Eq. (2.7), the outer semigroup factors `e^{τ A}`, `e^{½ τ A}`, and `e^{τ B}` combine with the negative exponents on `0 ≤ η ≤ τ` to yield nonnegative-time propagators `e^{(τ - η) A}`, `e^{½ (τ - η) A}`, and `e^{(τ - η) B}`. `Papers.arxiv_2401_06635.semigroup_conj_left_eq_sub_integral` (`Papers/arxiv_2401_06635/DuhamelCalculus.lean`) and `Papers.arxiv_2401_06635.strangError_eq_double_integral` (`Papers/arxiv_2401_06635/ErrorExpressions.lean`) state and prove these identities directly in positive-time semigroup form, so they hold for general strongly continuous semigroups without requiring group invertibility.

## Source & Attribution

- **Title**: *An elementary approach to splittings of unbounded operators*
- **Author(s)**: Arieh Iserles, Karolina Kropielnicka
- **Copyright**: Copyright © 2024 Arieh Iserles, Karolina Kropielnicka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06635v1 (`arXiv:2401.06635v1`, submitted 2024-01-12); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom footprint**: Every theorem in `Papers/arxiv_2401_06635/` and its supporting library modules is proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Strongly continuous semigroups are formalized on `TauCeti.Semigroups.StronglyContinuousSemigroup` and `TauCeti.Semigroups.ContractionSemigroup` with infinitesimal generators `S.generator : X →ₗ.[ℝ] X` (and complex-linear `S.complexGenerator` on complex Hilbert spaces), inhomogeneous variation-of-constants calculus from `PaperLib.Analysis.Semigroups.Duhamel`, and Lozinskii–Dahlquist logarithmic norms `ContinuousLinearMap.logNorm`, quasi-contractive growth bounds `HasGrowthBound ω 1`, and scalar exponential splitting kernels from `PaperLib.Analysis.Semigroups.LogarithmicNorm`.
- **Mathematical scope**: Formalizes all definitions, algebraic identities, bounded-operator symmetry and Taylor asymptotics (Section 1), double-integral Duhamel error representations for possibly unbounded commutator operators `[A, B]`, `[A, [A, B]]`, and `[B, [A, B]]` (Section 2), logarithmic-norm error bounds for bounded commutators and `ω → 0` limits (Section 3), and concrete infinite-dimensional Hilbert-space witnesses. In Section 3.2, the palindromic Lie–Trotter bound uses the exact integral kernels derived from the paper's Section 2 expansion (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2401_06635/Defs.lean`](Papers/arxiv_2401_06635/Defs.lean) — definitions and algebraic identities for `lieTrotterOp`, `palindromicLieTrotterOp`, `strangOp`, `lieTrotterError`, `palindromicLieTrotterError`, `strangError`, bounded-operator counterparts, `pmapApply`, `ContinuousAlongOn`, `IsGeneratorSumOn`, `IsCommutatorOn`, and `IsBoundedCommutatorOn`.
- [`Papers/arxiv_2401_06635/BoundedAsymptotics.lean`](Papers/arxiv_2401_06635/BoundedAsymptotics.lean) — Strang symmetry (`boundedStrangOp_comp_neg`), palindromic Lie–Trotter non-symmetry witness (`exists_boundedPalindromicLieTrotterOp_not_symmetric`), and Taylor remainder bounds (`boundedLieTrotterError_taylor_bound`, `boundedPalindromicLieTrotterError_taylor_bound`, `boundedStrangError_taylor_bound`) with `Asymptotics.IsBigO` corollaries.
- [`Papers/arxiv_2401_06635/DuhamelCalculus.lean`](Papers/arxiv_2401_06635/DuhamelCalculus.lean) — positive-time conjugated-orbit expansions (`semigroup_conj_left_eq_sub_integral`, `semigroup_conj_right_eq_add_integral`), Duhamel commutator formulas (`semigroup_commutator_eq_integral`, `commutator_semigroup_eq_integral`), evolution equations for splitting errors (`lieTrotterError_eq_integral_commutator`, `strangError_eq_integral_half_commutators`), and Fubini triangle-swap lemmas.
- [`Papers/arxiv_2401_06635/ErrorExpressions.lean`](Papers/arxiv_2401_06635/ErrorExpressions.lean) — main Section 2 integral error representations: `lieTrotterError_eq_double_integral`, `lieTrotterError_eq_first_second_order`, `palindromicLieTrotterError_eq_double_integral`, `commutedSemigroup_diff_eq_integral`, `palindromicLieTrotterError_eq_expanded_integral`, and `strangError_eq_double_integral`.
- [`Papers/arxiv_2401_06635/ErrorBounds.lean`](Papers/arxiv_2401_06635/ErrorBounds.lean) — main Section 3 logarithmic-norm error bounds (`norm_lieTrotterError_apply_le`, `norm_palindromicLieTrotterError_apply_le`, `norm_strangError_apply_le`), contraction (`ω = 0`) specializations, `ω → 0` limits, real and complex Hilbert-space dissipativity corollaries, and bounded-operator `logNorm` bounds.
- [`Papers/arxiv_2401_06635/Witnesses.lean`](Papers/arxiv_2401_06635/Witnesses.lean) — joint satisfiability and non-vacuity error-bound witnesses on the dense invariant domain `D = S_A.domain` of `ℓ²(ℕ, ℝ)` (`exists_unbounded_noncommuting_splitting_setup`, `exists_unbounded_noncommuting_splitting_error_bounds`) with an unbounded diagonal multiplication generator and skew-symmetric shift perturbation, plus a formal comparison witness (`plt_paper_formula_erratum_witness`) for the Section 3.2 palindromic Lie–Trotter bound.
