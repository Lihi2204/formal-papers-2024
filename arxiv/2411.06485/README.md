# New random compiler for Hamiltonians via Markov Chains (`arXiv:2411.06485`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Benoît Dubus, Joseph Cunningham, and Jérémie Roland, *New random compiler for Hamiltonians via Markov Chains* (`arXiv:2411.06485`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New random compiler for Hamiltonians via Markov Chains*
- **Author(s)**: Benoît Dubus, Joseph Cunningham, Jérémie Roland
- **Copyright**: Copyright © 2024 Benoît Dubus, Joseph Cunningham, Jérémie Roland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06485 (`arXiv:2411.06485v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Root export: [`Papers/arxiv_2411_06485.lean`](Papers/arxiv_2411_06485/) (all declarations live under `namespace Papers.arxiv_2411_06485`).

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2411_06485.SchattenMatrix` | Finite-dimensional Schatten `p`-norms (`1 ≤ p ≤ ∞`) via `TauCeti.UnitarilyInvariantSeminorm.schatten`, unitary invariance, ideal/commutator bounds, block-diagonal matrix algebra, Rastegin partial-trace inequality, Hölder source inequality, pure-state and Uhlmann Fuchs–van de Graaf bounds, and induced `p → p` superoperator norms. |
| `Papers.arxiv_2411_06485.Model` | Sections 2–3: classical CTMC rate matrices, quantum Lindblad embedding of a CTMC, controlled quantum–Markov system, balanced rate matrices, exact integral CTMC solution (Eqs. (1)–(12)), time-ordered unitary propagators via `TauCeti.dysonSeriesLeft`, exact evolution channel `E_t`, coupled state `𝓟(t)`, and simulation channel `S_t`. |
| `Papers.arxiv_2411_06485.Duhamel` | Section 3: projection `Π_w`, residual state `𝓡(t)`, Properties 3–5, residual master equations (Eqs. (14)–(15), (18)), universal unitary-interaction Duhamel comparison bound (Eq. (17)), and the Master Contraction Theorem for `S_t`. |
| `Papers.arxiv_2411_06485.TwoNodeError` | Section 4.1: 2-node balanced reduction, effective Hamiltonian `H̃`, `ρ̃(t)` ODE, double-integral error bound (Eqs. (19)–(24)), and the unbiased `λ → ∞` limit. |
| `Papers.arxiv_2411_06485.QNodeError` | Section 4.2 and Appendix A: `Q`-node source commutator bounds, time-dependent and constant-parameter residual bounds, induced `p → p` bounds (Eqs. (25)–(26), (36)–(40)), `p = 1` and uniform-weight simplifications, and slowly varying `w(t)`. |
| `Papers.arxiv_2411_06485.PoissonHelpers` | Uniformized Poisson-jump series identities, `Matrix.PosSemidef` closure under interval integrals and series, recursive `n`-jump compiler terms `poissonTerm`, `compilerChannel`, and density-matrix preservation (`Cslib.Quantum.IsDensityMatrix`). |
| `Papers.arxiv_2411_06485.CompilerChannel` | Exact equivalence between Algorithm 1's Poisson-jump channel and `S_t`, density-matrix preservation of `S_t`, and the `(1 + λ T) ε₁` imperfect-gate perturbation bound (Section 5.2). |
| `Papers.arxiv_2411_06485.Complexity` | Section 5: perfect-gate complexity (**Theorem 1**, initial-segment repair and counterexample), renormalization, **Corollary** and Table 1 / Informal Theorem scalings, imperfect-gate complexity (**Theorem 2**, Eq. (34), Eq. (35) verification and small-regime counterexample), and non-commuting Pauli-`X` / Pauli-`Z` joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

All line references point to `main.tex` (`arXiv:2411.06485`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2411_06485` |
| :--- | :--- |
| Target Hamiltonian `H = ∑ w_i H_i` (Eq. (1), `main.tex:148`) | `targetHam`, `targetHam_eq_sum`, `isHermitian_targetHam` |
| Algorithm 1 Poisson-jump channel (`main.tex:186-203`) | `avgStep`, `poissonTerm`, `compilerChannelApply`, `compilerChannel`, `exactSegChannel`, `compilerChannel_exact_eq_simChannel`, `isDensityMatrix_compilerChannelApply`, `isDensityMatrix_simChannel_const` |
| Classical CTMC & quantum embedding (Eqs. (2)–(5), `main.tex:209-230`) | `IsRateMatrix`, `jumpOp`, `ctmcQuantOp`, `ctmcDissipator`, `ctmcDissipator_diagonal_eq` |
| Controlled coupled system & Lindbladian (Eqs. (6)–(8), `main.tex:238-259`) | `controlledHam`, `coupledJumpOp`, `coupledDissipator`, `totalLindbladian`, `coupledDissipator_blockDiag`, `totalLindbladian_blockDiag`, `partialTraceRight_coupledDissipator`, `partialTraceLeft_totalLindbladian_blockDiag` |
| Balanced scheme, ODE solution & simplified Lindbladian (Eqs. (9)–(12), `main.tex:266-286`) | `balancedRateMatrix`, `isRateMatrix_balancedRateMatrix`, `balancedRateMatrix_transpose_mulVec`, `balanced_ctmc_explicit_solution`, `totalLindbladian_balanced_blockDiag` |
| Exact channel `E_t`, coupled state `𝓟(t)`, simulation channel `S_t`, residual `𝓡(t)` (Eqs. (13)–(16), `main.tex:293-336`) | `unitaryPropagator`, `exactChannel`, `coupledState`, `simChannel`, `projPi`, `residualState`, `hasDerivAt_exactChannel`, `hasDerivAt_simChannel`, `hasDerivAt_residualState_general` |
| Properties 3–5 (`main.tex:305-343`) | `residualState_zero`, `residualState_eq_blockDiag`, `partialTraceRight_residualState`, `partialTraceLeft_coupledState_eq_weightDiag`, `trace_diagBlock_residualState` |
| Channel error integral bound (Eq. (17), `main.tex:316`) & contraction | `unitarilyInvariantSeminorm_exact_sub_sim_le`, `unitarilyInvariantSeminorm_simChannel_le`, `schattenNorm_simChannel_le` |
| Balanced residual ODE (Eq. (18), `main.tex:347`) | `hasDerivAt_residualState_balanced` |
| 2-node reduction, `ρ̃` ODE, Eqs. (19)–(24) & `λ → ∞` limit (`main.tex:355-380`) | `twoNode_isRateMatrix_eq_balanced`, `twoNodeEffHam`, `rhoTilde`, `residualState_twoNode_eq`, `unitarilyInvariantSeminorm_exact_sub_sim_twoNode_le`, `hasDerivAt_rhoTilde`, `unitarilyInvariantSeminorm_rhoTilde_le`, `schattenNorm_exact_sub_sim_twoNode_double_integral`, `inducedSchattenNorm_exact_sub_sim_twoNode_le`, `tendsto_inducedSchattenNorm_twoNode_zero` |
| Appendix A Rastegin & Hölder bounds, Eqs. (36)–(40) (`main.tex:526-584`) | `schattenNorm_partialTraceRight_blockDiag_le`, `rpow_sum_mul_le_holder`, `schattenNorm_source_commutator_le_moment`, `schattenNorm_source_commutator_le_holder`, `schattenNorm_source_commutator_le`, `schattenNorm_residualState_le_integral`, `schattenNorm_residualState_const_le_sharp`, `schattenNorm_residualState_const_le` |
| `Q`-node error bounds (Eqs. (25)–(26), `main.tex:386-390`) | `inducedSchattenNorm_exact_sub_sim_qNode_le_sharp`, `inducedSchattenNorm_exact_sub_sim_qNode_le`, `inducedSchattenNorm_one_exact_sub_sim_le`, `inducedSchattenNorm_one_exact_sub_sim_lt`, `inducedSchattenNorm_uniform_exact_sub_sim_le`, `inducedSchattenNorm_one_timeDep_exact_sub_sim_le` |
| Pure-state & Uhlmann Fuchs–van de Graaf (`main.tex:404-408`) | `pureStateFidelity`, `one_sub_pureStateFidelity_le_traceDistance`, `one_sub_pureStateFidelity_le_half_schattenNorm_one`, `one_sub_rootFidelity_le_half_schattenNorm_one`, `pureStateFidelity_error_lt_of_inducedNorm_lt`, `rootFidelity_error_lt_of_inducedNorm_lt` |
| Perfect-gate count (Eq. (27)) & **Theorem 1** (`main.tex:399-417`) | `expectedJumpGateCount`, `expectedSegmentGateCount`, `expectedJumpGateCount_balanced_le`, `expectedSegmentGateCount_balanced_le`, `theorem_1_perfect_gates`, `theorem_1_initial_segment_counterexample` |
| Renormalization, **Corollary**, Informal Theorem & Table 1 (`main.tex:161-172, 420-467`) | `renormNormSum`, `renormWeights`, `renormHams`, `targetHam_renorm_eq_sum`, `corollary_unweighted_sum`, `informal_theorem_table1_scalings` |
| Imperfect-gate perturbation, Eqs. (32)–(35) & **Theorem 2** (`main.tex:470-508`) | `inducedSchattenNorm_compilerChannel_sub_le`, `inducedSchattenNorm_one_exact_sub_imperfect_lt`, `imperfectJumpGateCount`, `imperfectSegmentGateCount`, `paperLambda`, `imperfect_error_constraint_iff`, `theorem_2_imperfect_gates`, `theorem_2_paper_lambda`, `eq35_small_regime_counterexample` |
| Joint non-vacuity witness (non-commuting 1-qubit `X, Z`) | `pauliX`, `pauliZ`, `pauliX_mul_pauliZ_ne_comm`, `pauliXZ_joint_nonvacuity_witness` |

## Upstream Libraries Reused

- **`Mathlib`**: complex matrix algebra, `Matrix.Norms.L2Operator`, `Matrix.PosSemidef`, spectral theorem (`Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`), polar decomposition (`Matrix.exists_unitary_polar`), Bochner/interval integration, real exponential and logarithmic calculus, and Hölder's inequality (`Real.inner_le_Lp_mul_Lq`).
- **`TauCeti`**: `TauCeti.UnitarilyInvariantSeminorm.schatten` (Schatten `p`-norms, unitary invariance, ideal inequalities, and endpoint characterizations) and `TauCeti.dysonSeriesLeft` / `TauCeti.dysonSeries` (time-ordered ODE propagators, uniqueness, and unitarity).
- **`Cslib`**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.rootFidelity`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.one_sub_rootFidelity_le_traceDistance`, and `Matrix.traceNorm`.

## Formalization Notes

Two small-parameter boundary nuances in Section 5 of `arXiv:2411.06485` (`main.tex`) are made explicit in `Papers.arxiv_2411_06485.Complexity` while preserving both the paper's stated bounds and sharp repaired forms:

1. **Initial segment cost `+ α` in Eq. (27) and Theorem 1 (`main.tex:399-417`):**
   On a positive simulation horizon `T > 0`, Algorithm 1 samples an initial node at `t = 0` and executes `1 + N_jumps` elementary segments, so the expected gate cost over all segments is `Ḡ_seg = α + ∑_i w_i (α (λ - a_i) + β C) T = α + Ḡ_jumps`. Eq. (27) counts `Ḡ_jumps` only (`≤ T (α λ + β C)`), which omits the initial `+ α` segment cost whenever the self-transition discount `α λ T ∑_i w_i²` is smaller than `α` (for example in the small-`C T` regime).
   - `Papers.arxiv_2411_06485.theorem_1_initial_segment_counterexample` constructs a 2-node uniform instance (`w = (1/2, 1/2)`, `C = 1/10`, `T = 1`, `ε₀ = 1`, `α = 1`, `β = 0`) where `Ḡ_seg ≥ 1 > 6/25 = 4 α C² T² / ε₀ + (2 α + β) C T` for every `λ ≥ 0` (and equals `28/25` at the paper's rate `λ = 6/25`).
   - `Papers.arxiv_2411_06485.theorem_1_perfect_gates` proves BOTH the literal Eq. (27)/(29) jump bound `Ḡ_jumps ≤ 4 α C² T² / ε₀ + (2 α + β) C T` and the sharp full-segment bound `Ḡ_seg ≤ α + 4 α C² T² / ε₀ + (2 α + β) C T` unconditionally (`expectedSegmentGateCount_balanced_le_of_selfTrans` also records that the literal bound holds for `Ḡ_seg` whenever `1 ≤ λ T ∑_i w_i²`).

2. **Asymptotic domain `8 C² T² / ε₀ > 1` of Eq. (35) and Theorem 2 (`main.tex:475-508`):**
   - In the imperfect-gate perturbation analysis (`main.tex:475-478`), including the initial segment gives perturbation `(1 + λ T) ε₁` rather than `λ T ε₁`; `inducedSchattenNorm_compilerChannel_sub_le` and `inducedSchattenNorm_one_exact_sub_imperfect_lt` prove the exact `(1 + λ T) ε₁` bound rigorously via the uniformized Poisson expansion.
   - Eq. (35) (`main.tex:500`) sets `λ = (4 C² T / ε₀) (1 + (ln(8 C² T² / ε₀))⁻¹) + 2 C`, which requires `8 C² T² / ε₀ > 1` so that `ln(8 C² T² / ε₀) > 0`. `Papers.arxiv_2411_06485.eq35_small_regime_counterexample` proves that `ln(8 C² T² / ε₀) = 0` at `(C, T, ε₀) = (1, 1/4, 1/2)` and that `paperLambda 1 1 (8 * exp(1/2)) < 2 * 1` (violating `λ > 2 C`).
   - `Papers.arxiv_2411_06485.theorem_2_imperfect_gates` proves the Theorem 2 asymptotic bound `O(C T (α C T / ε₀ + β) ln(C T / ε₀))` cleanly with explicit constants (`54` for jump cost, `57` including the initial segment) under `1 ≤ C T` and `2 ≤ C T / ε₀`, and `Papers.arxiv_2411_06485.theorem_2_paper_lambda` additionally verifies the paper's exact Eq. (35) choice `paperLambda` under `exp 1 ≤ 8 C² T² / ε₀`, `ε₀ ≤ 1`, `1 ≤ C T`, and `2 ≤ C T / ε₀`.
   - Furthermore, the proof of Eq. (38) in Appendix A (`main.tex:537-554`) differentiates `‖𝓟‖_p^p` under the simplifying assumption that `𝓟` is positive definite; our proof in `QNodeError.lean` avoids that assumption completely by applying the universal unitary-interaction Duhamel comparison lemma (`unitarilyInvariantSeminorm_le_of_hasDerivAt_commutator_damped`) directly to the residual ODE on arbitrary (non-positive-definite, traceless) matrices `𝓡(t)`.
