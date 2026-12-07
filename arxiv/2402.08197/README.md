# Explicit Periodic Solutions in a Delay Differential Equation (`arXiv:2402.08197`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anatoli Ivanov and Sergiy Shelyag, *Explicit Periodic Solutions in a Delay Differential Equation* (`arXiv:2402.08197`).

## Source & Attribution

- **Title**: *Explicit Periodic Solutions in a Delay Differential Equation*
- **Author(s)**: Anatoli Ivanov, Sergiy Shelyag
- **Copyright**: Copyright © 2024 Anatoli Ivanov, Sergiy Shelyag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08197 (`arXiv:2402.08197v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, and theorems are formalized and machine-checked in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Two statement discrepancies in the preprint were identified and repaired with formal counterexample witnesses (see [Formalization Notes](#formalization-notes)):
1. **Shape-ordering hypotheses in Theorems 1 and 2**: Without the ordering constraints $t_1^* + 2 < p_1 < t_1^* + 3 < p_1 + p_2$ used in Section 3.1 (`main.tex:162--165`), the literal parameter assumptions of Theorems 1 and 2 fail at `(a₁, a₂, p₁, p₂) = (4, 1, 5 / 2, 1 / 2)` (`Papers.arxiv_2402_08197.literal_theorem1_counterexample`, `Papers.arxiv_2402_08197.literal_theorem2_counterexample`). Under the repaired admissibility condition `FixedShapeAdmissible`, both Theorem 1 (`theorem1_repaired`) and Theorem 2 (`theorem2_repaired`) are proved in full.
2. **Fifth-branch offset in equation `\label{A0d}`**: `main.tex:240` prints `t - (p₂ - δ)` instead of `t - (p₁ + p₂ - δ)` in the fifth branch of `a_δ` on `[p₁ + p₂ - δ, p₁ + p₂ + δ]`. The formalization uses the continuous `(p₁ + p₂)`-periodic extension `aDelta` and includes the discrepancy witness `literal_aDelta_fifth_branch_discrepancy`.

Additionally, in Table 1 (`main.tex:275--294`), rows 6, 8, and 9 list two-decimal rounded approximations (`0.31`, `1.94`, `1.88`) of the exact rational fixed heights `5 / 16 = 0.3125`, `35 / 18 ≈ 1.9444`, and `15 / 8 = 1.875`; `Examples.lean` proves both the exact rational values and proximity to the printed decimals.

## Module Map

- [`Papers/arxiv_2402_08197.lean`](Papers/arxiv_2402_08197/): Top-level public export module importing all six leaf modules.
- [`Defs.lean`](Papers/arxiv_2402_08197/Defs.lean): Negative-feedback nonlinearities (`f₀`, `fDelta`, `fParam`), periodic coefficients (`a₀`, `aDelta`, `aParam`), return-map algebra (`slopeM`, `shiftB`, `returnMap`, `fixedHeight`, `smoothedShiftB`, `smoothedReturnMap`, `smoothedFixedHeight`), and admissibility predicates (`IsPositiveParams`, `ShapeAdmissible`, `FixedShapeAdmissible`).
- [`StepMethod.lean`](Papers/arxiv_2402_08197/StepMethod.lean): Solution predicates (`IsForwardDDESol`, `IsC1ForwardDDESol`, `IsPeriodicDDESol`, `IsC1PeriodicDDESol`), slow oscillation (`IsSlowlyOscillating`), asymptotic stability (`IsAsymptoticallyStablePeriodicSol`), step-method existence and uniqueness (`stepSol`, `eqOn_of_isForwardDDESol`, `isForwardDDESol_stepSol_a₀`, `isC1ForwardDDESol_stepSol`), trivial zero solution, odd symmetry, and periodic-extension theorems.
- [`ExplicitPeriodic.lean`](Papers/arxiv_2402_08197/ExplicitPeriodic.lean): Explicit piecewise-affine solution `explicitPiece` on `[0, p₁ + p₂]` matching `stepSol` for all positive continuous histories, repaired Theorem 1 (`theorem1_repaired`, `fixed_periodic_solution_exists`, `fixed_periodic_solution_slowly_oscillating`, `fixed_periodic_solution_asymptotically_stable`, `fixed_periodic_solution_generated_by_const`), symmetric solution `-fixedPeriodicSol` (`fixed_periodic_solution_symmetric`), and `literal_theorem1_counterexample`.
- [`SmoothedPeriodic.lean`](Papers/arxiv_2402_08197/SmoothedPeriodic.lean): Normalized smoothed drive `baseDrive`, smoothed trajectory `smoothedPiece`, uniform Lipschitz bound, `C¹` periodic solutions `smoothedFixedPeriodicSol`, slow oscillation, and asymptotic stability for small `δ > 0` (`exists_smoothedFixedPeriodicSol`).
- [`SmoothedConvergence.lean`](Papers/arxiv_2402_08197/SmoothedConvergence.lean): Unified family `smoothedFamily` (`δ ∈ [0, δ₀]`), explicit `O(δ)` uniform bound (`smoothedFixedPeriodicSol_sub_fixedPeriodicSol_le`), `sup_{t ∈ ℝ} |x_δ(t) - x_{h_*}(t)| → 0` as `δ → 0⁺` (`tendsto_sSup_smoothedFamily_sub`), repaired Theorem 2 (`theorem2_repaired`), and `literal_theorem2_counterexample`.
- [`Examples.lean`](Papers/arxiv_2402_08197/Examples.lean): Openness of `FixedShapeAdmissible` in `ℝ⁴` (`isOpen_fixedShapeAdmissible`), verification of all nine parameter rows of Table 1 (`table1_row1`–`table1_row9`), joint non-vacuity witness (`nonvacuity_witness_row1`), and fifth-branch discrepancy witness (`literal_aDelta_fifth_branch_discrepancy`).

## Key Formalized Results

| Source item | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Negative feedback & trivial solution (`Intro`, `main.tex:96--98`) | `mul_f₀_neg`, `mul_fDelta_neg`, `isPeriodicDDESol_zero`, `isC1PeriodicDDESol_zero` | `x · f(x) < 0` for `x ≠ 0`; `x ≡ 0` is periodic |
| Step-method existence & uniqueness (`Prelim`, `main.tex:120--139`) | `stepSol`, `eqOn_of_isForwardDDESol`, `isForwardDDESol_stepSol_a₀`, `stepSol_eq_explicitPiece_on_Icc` | Unique piecewise-affine solution depending only on `φ(0)` |
| Theorem 1 (`ExplicitPS`, `main.tex:199--203`) | `theorem1_repaired`, `fixed_periodic_solution_exists`, `fixed_periodic_solution_slowly_oscillating`, `fixed_periodic_solution_asymptotically_stable`, `fixed_periodic_solution_generated_by_const` | Repaired with `FixedShapeAdmissible`; literal parameter version refuted by `literal_theorem1_counterexample` |
| Odd symmetry (`ExplicitPS`, `main.tex:205--207`) | `fixed_periodic_solution_symmetric` | `-x_{h_*}` generated by `φ ≡ -h_*` |
| Smoothed coefficient `a_δ` (`Smooth`, `main.tex:234--243`) | `aDelta`, `continuous_aDelta`, `periodic_aDelta` | Repaired fifth branch; discrepancy witnessed by `literal_aDelta_fifth_branch_discrepancy` |
| Theorem 2 (`Smooth`, `main.tex:247--253`) | `theorem2_repaired`, `exists_smoothedFixedPeriodicSol`, `tendsto_sSup_smoothedFamily_sub` | `C¹` persistence for `δ > 0` and uniform `O(δ)` convergence under `FixedShapeAdmissible` |
| Parameter openness & Table 1 (`Numer`, `main.tex:266--294`) | `isOpen_fixedShapeAdmissible`, `table1_row1`–`table1_row9`, `nonvacuity_witness_row1` | Openness in `ℝ⁴` and all 9 rows verified |

## Formalization Notes

This document records statement discrepancies encountered while formalizing Anatoli Ivanov and Sergiy Shelyag, *Explicit Periodic Solutions in a Delay Differential Equation* (`arXiv:2402.08197`, `main.tex`), together with the machine-checked counterexamples and sharp repairs in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Shape-Ordering Hypotheses in Theorems 1 and 2

- **Source location**: `main.tex`, Subsection `\label{ExplicitPS}`, Theorem `\label{Thm1}` (lines 199--203), and Subsection `\label{Smooth}`, Theorem `\label{Thm2}` (lines 247--253).
- **Literal statement vs. construction**: Section `\label{Prelim}` (line 134) assumes `a₁, a₂, p₁, p₂ > 0` and `p₁ + p₂ > 1`, and Subsection `\label{ExplicitPS}` (lines 162--165) introduces the trajectory shape conditions `t₁ + 2 < p₁ < t₁ + 3 < p₁ + p₂` (printing only the necessary condition `p₁ > 2` on line 163). However, Theorem `\label{Thm1}` states only inequality `(\ref{b})` (`b > 0`) and `a₁ > a₂`, without explicitly carrying forward the ordering conditions `t₁* + 2 < p₁ < t₁* + 3 < p₁ + p₂` at `t₁* = h_* / a₁`. Theorem `\label{Thm2}` inherits "the assumptions of Theorem `\ref{Thm1}`".
- **Formal counterexample**: At `(a₁, a₂, p₁, p₂) = (4, 1, 5 / 2, 1 / 2)`:
  - All standing positivity hypotheses (`IsPositiveParams 4 1 (5 / 2) (1 / 2)`), `p₁ > 2`, `t₁* + 2 = 29 / 12 < 5 / 2`, `a₁ > a₂`, and `b = 5 / 2 > 0` hold, with `h_* = 5 / 3` and `t₁* = 5 / 12`.
  - However, `t₁* + 3 = 41 / 12 > 3 = p₁ + p₂`, violating `t₁* + 3 < p₁ + p₂`.
  - Consequently, every forward solution `x` with `φ ≡ 5 / 3` satisfies `x 3 = 5 / 6 ≠ 5 / 3 = x 0` and fails `(5 / 2 + 1 / 2)`-periodicity (`Papers.arxiv_2402_08197.literal_theorem1_counterexample`, `Papers.arxiv_2402_08197.literal_theorem1_counterexample_p1_gt_two`). Similarly, for all `δ ∈ [0, 1 / 10)`, every forward solution of the smoothed system from `φ ≡ h_*(δ)` satisfies `x 3 < x 0` and fails `(5 / 2 + 1 / 2)`-periodicity (`Papers.arxiv_2402_08197.literal_theorem2_counterexample`).
- **Sharp repair**: `Papers.arxiv_2402_08197.FixedShapeAdmissible` adjoins `t₁* + 2 < p₁ < t₁* + 3 < p₁ + p₂` to `0 < a₂ < a₁`, `0 < p₁`, `0 < p₂`, and `0 < b`. Under `FixedShapeAdmissible`, Theorem 1 (`Papers.arxiv_2402_08197.theorem1_repaired`), odd symmetry (`Papers.arxiv_2402_08197.fixed_periodic_solution_symmetric`), Theorem 2 (`Papers.arxiv_2402_08197.theorem2_repaired`), parameter openness (`Papers.arxiv_2402_08197.isOpen_fixedShapeAdmissible`), and all nine parameter tuples of Table 1 (`Papers.arxiv_2402_08197.table1_row1`--`table1_row9`) are proved in full.

### 2. Fifth-Branch Translation Typo in `a_δ`

- **Source location**: `main.tex`, Subsection `\label{Smooth}`, equation `\label{A0d}` (lines 234--243, specifically lines 240--241).
- **Literal formula vs. intended periodic smoothing**: Line 240 prints the fifth branch on `[p₁ + p₂ - δ, p₁ + p₂ + δ]` as `a₂ + ((a₁ - a₂) / (2δ)) [t - (p₂ - δ)]` (missing `p₁` in the shift), and line 241 refers to periodic extension outside `[0, p₁ + p₂)` even though the first branch begins at `-δ`.
- **Formal discrepancy witness**: At `t = p₁ + p₂ - δ`, the literal expression evaluates to `a₂ + ((a₁ - a₂) / (2δ)) p₁ ≠ a₂` whenever `a₁ ≠ a₂`, `p₁ ≠ 0`, and `δ > 0` (e.g., `77 / 8 ≠ 1 / 4` at `(1, 1 / 4, 5 / 2, 3 / 2, 1 / 10)`), breaking continuity at `p₁ + p₂ - δ` (`Papers.arxiv_2402_08197.literal_aDelta_fifth_branch_discrepancy`, `Papers.arxiv_2402_08197.literal_aDelta_fifth_branch_example`).
- **Sharp repair**: `Papers.arxiv_2402_08197.aDelta` uses the period-shifted offset `t - (p₁ + p₂ - δ)` and is proved globally continuous (`continuous_aDelta`) and `(p₁ + p₂)`-periodic (`periodic_aDelta`) for `0 < δ`, `2δ < p₁`, and `2δ < p₂`.
