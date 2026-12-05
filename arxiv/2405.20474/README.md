# Structural Analogy of Solutions for Nonlinear PDEs and Delay PDEs

## Formalization Notes

None.

All numbered statements (Statements 1, 2, 2a, 3, 4, 4a, 5, 6), remarks (Remarks 1–2), illustrative examples (Examples 1–5), and Table 1 solution families in `main.tex` (`arXiv:2405.20474v1`) hold as stated when supplemented by the standard local regularity, nonvanishing-denominator, and domain-positivity conditions required for classical derivatives, logarithms, and fractional powers to be well-defined.

Minor formalization notes:
- In Example 2 (`\eqref{xeq12:08}`), the paper notes that replacing `b` by `b(t)` fails because `cos(√b x)` depends explicitly on `b`; this non-preservation property is formalized explicitly in `example2_time_dependent_b_counterexample`.
- In Table 1, rows involving `ln φ`, `φ^k`, `ln u`, or `1 / f'(u)` (Rows 2, 5, 6, 7, 8, 9, 10, 11) are stated over open spatial/temporal domains where the arguments of `Real.log` and `Real.rpow` are positive and `f'(u) ≠ 0`, and Row 4/6/8 square-root branch conditions (`a ≠ 0` and nonnegativity of the radicand) are made explicit.
- In Table 1 Row 11 (`\eqref{tab1}` final row), the source uses `φ(t)` and `ψ(t)` for the two time-dependent coefficient functions in `f(u) = φ(t) x + ψ(t)`, formalized directly as `φ ψ : ℝ → ℝ` in `table1_row11`.

## Source & Attribution

- **Title**: *Principle of structural analogy of solutions and its application to nonlinear PDEs and delay PDEs*
- **Author(s)**: Andrei D. Polyanin
- **Copyright**: Copyright © 2024 Andrei D. Polyanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20474 (`arXiv:2405.20474v1`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all mathematical statements, illustrative examples, remarks, and tabulated reaction-diffusion solution families in Sections 2–4 and Table 1 of `arXiv:2405.20474v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or conjectures.

Two mild regularity hypotheses make the invariant-subspace deduction rigorous without changing the content of the theorems:
- For **Statements 1–4** (`NonAutonomousPDE.lean`), deducing spatial subspace invariance from autonomous ODE reductions assumes the ODE right-hand side `f(ψ; a)` is `C¹` in `ψ` and the spatial basis `φ_k` is `Cⁿ`, so Picard–Lindelöf produces local solutions through every initial vector `c ∈ ℝ^m`.
- For **Statements 5–6** (`VariableDelayPDE.lean`), deducing two-argument delay subspace invariance from constant-delay reductions assumes `τ₀ > 0`, `f(ψ; ψ̄)` is `C¹`, `F(x, ·, ·)` is continuous in the spatial jets, and `φ_k` is `C^{max(n, q)}`, using a linear history `h(s) = c + (s / τ₀)(c - c̄)` and Picard–Lindelöf on `(0, min(ε₁, τ₀))`.

All 11 rows (16 explicit and implicit solution branches) of Table 1 are formalized directly over open domains where all logarithmic, fractional-power, and implicit-derivative expressions remain non-degenerate.

## Module Map

- `Papers/arxiv_2405_20474.lean` — Root import module re-exporting all formalization modules.
- `Papers/arxiv_2405_20474/Defs.lean` — Spatial derivative jets (`spatialJet`, `spatialJetOfFun`), generalized/polynomial/functional separable ansätze, autonomous/non-autonomous and delay PDE/ODE classical solution predicates (`SolvesAutonomousPDE`, `SolvesNonAutonomousPDE`, `SolvesConstDelayPDE`, `SolvesVarDelayPDE`, etc.), invariant-subspace predicates, linear time-differential operators, and linearity lemmas.
- `Papers/arxiv_2405_20474/NonAutonomousPDE.lean` — Section 3:
  - `invariantSpatialSubspace_of_autonomous_reduction`: Picard–Lindelöf reduction to `IsInvariantSpatialSubspace`.
  - `statement2_invariant`, `statement2`, `statement2a`, `statement1`, `statement2_remark1`: generalized, span-induced (`LinearIndependent.repr`), polynomial, and general-time-operator separable solutions for non-autonomous PDEs.
  - `statement4_invariant`, `statement4`, `statement4a`, `statement3`: functional separable solutions `u = U(z)` for non-autonomous PDEs via `transformedOperator`.
  - `example1_autonomous`, `example1_nonautonomous`, `example2_autonomous`, `example2_nonautonomous`, `example2_time_dependent_b_counterexample`, `example3_autonomous`, `example3_nonautonomous`: Examples 1–3, including the explicit counterexample showing failure when replacing `b` by `b(t)` in Example 2.
- `Papers/arxiv_2405_20474/VariableDelayPDE.lean` — Section 4:
  - `invariantDelaySubspace_of_constDelay_reduction`: method-of-steps + Picard–Lindelöf bridge to `IsInvariantDelaySubspace`.
  - `statement5_invariant`, `statement5`, `statement5_remark2`: generalized separable solutions for variable-delay PDEs (including general linear time-differential operators).
  - `statement6_invariant`, `statement6`: functional separable solutions for variable-delay PDEs via `transformedSpatialOperator`.
  - `example4_constDelay`, `example4_varDelay`, `example5_constDelay`, `example5_varDelay`: Examples 4–5.
- `Papers/arxiv_2405_20474/ReactionDiffusionTable.lean` — Table 1:
  - `table1_row1_trig`, `table1_row1_exp`, `table1_row1_linear`
  - `table1_row2`, `table1_row3`, `table1_row4_trig`, `table1_row4_exp`, `table1_row5`
  - `table1_row6_trig`, `table1_row6_exp`, `table1_row6_gaussian`, `table1_row6_general`
  - `table1_row7`, `table1_row8_trig`, `table1_row8_exp`, `table1_row8_general`
  - `table1_row9`, `table1_row10`, `table1_row11`
