# Noncommuting Common Causes Revisited (`arXiv:2411.05468v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gábor Hofer-Szabó and Szilárd Szalay, *"Noncommuting common causes revisited"* (`arXiv:2411.05468v1`).

## Source & Attribution

- **Title**: *Noncommuting common causes revisited*
- **Author(s)**: Gábor Hofer-Szabó, Szilárd Szalay
- **Copyright**: Copyright © 2024 Gábor Hofer-Szabó, Szilárd Szalay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05468 (`arXiv:2411.05468v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Verification scope**: Every sound definition, proposition, lemma, corollary, and example in `Papers/arxiv_2411_05468/` is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.
- **Namespace**: All formalized declarations reside inside `namespace Papers.arxiv_2411_05468`.
- **Canonical carriers**: General algebraic results are formalized over `CStarAlgebra`, `PartialOrder`, `StarOrderedRing`, and `TauCeti`'s `VonNeumannAlgebra` and `StarProjection.IsMinimalProjection`; discrete finite and two-qubit sections use finite-dimensional Hilbert spaces (`H →L[ℂ] H`, `InnerProductSpace.rankOne`, `Qubit = EuclideanSpace ℂ (Fin 2)`, `TwoQubitSpace = Qubit ⊗[ℂ] Qubit`, and `TensorProduct.IsDecomposable`).
- **Formalization scope & source divergences**: Proposition 2 (`\label{prop:commatomicCCSwtriv}`, `2025_NoncommutingCCS.tex:446-452`, `arXiv:2411.05468v1`) claims that any weakly commuting atomic partition is a weakly trivial CCS; this claim is refuted under all standing and local hypotheses by `Papers.arxiv_2411_05468.prop2_refutation_full`, while both sharp repairs (`Papers.arxiv_2411_05468.isCCS_of_weaklyCommuting_projVec` and `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_of_commuting_projVec`) and all downstream results in the paper hold independently or under the repaired hypotheses and are formalized with zero `sorry`s. Additional counterexamples and sharp characterizations for specific example, appendix, and summary-table formulas are documented in `## Formalization Notes`.

## Module Map

| Module | Sections / Contents | Key Declarations |
| --- | --- | --- |
| [`../arxiv-2411.05468.lean`](Papers/arxiv_2411_05468/) | Umbrella export | `public import` of all 12 submodules |
| [`Defs.lean`](Papers/arxiv_2411_05468/Defs.lean) | Secs. 2.1, 4.1, 5.1 | `IsQuantumState`, `IsPartition`, `IsCCS`, `IsDeterministicCCS`, `IsWeaklyCommuting`, `IsWeaklyTrivialCCS`, `IsStronglyTrivialCCS`, `ObeysLTP`, `IsMaximallyCorrelated`, `IsPerfectlyCorrelated` |
| [`GeneralTheory.lean`](Papers/arxiv_2411_05468/GeneralTheory.lean) | Secs. 2.1, 4.1, 5.1 | `corrDelta_bounds`, `isPartition_of_sum_eq_one`, `isCCS_iff_balanced`, `isDeterministicCCS_iff_jointAtom`, `weaklyCommuting_zero_sum_mul_eq_zero`, `weaklyCommuting_zero_sum_mul_eq_zero_vna`, `isWeaklyTrivialCCS_binary_left`, `isWeaklyTrivialCCS_jointAtom`, `obeysLTP_iff_condExpect`, `isMaximallyCorrelated_iff_atoms`, `isPerfectlyCorrelated_iff_sum_diag_eq_one` |
| [`DiscreteFinite.lean`](Papers/arxiv_2411_05468/DiscreteFinite.lean) | Sec. 2.2 | `IsAtomicPartition`, `projVec`, `densityState`, `pureState`, `commute_projVec_iff`, `isCCS_of_weaklyCommuting_isAtomicPartition`, `isWeaklyTrivialCCS_of_commuting_isAtomicPartition`, `isStronglyTrivialCCS_of_comm_isAtomicPartition`, `diagBasisVonNeumannAlgebra`, `isStronglyTrivialCCS_diagBasisAtomicPartition`, `condProb_pureState`, `condProb_atomic_densityState`, `isWeaklyTrivialCCS_projVec_iff`, `isCCS_and_not_isWeaklyTrivialCCS_of_zero_prob_failure` |
| [`Bipartite.lean`](Papers/arxiv_2411_05468/Bipartite.lean) | Secs. 2.2, 3.1 | `bipartiteLeftEvent`, `bipartiteRightEvent`, `IsSeparablePureState`, `IsProductAtomicPartition`, `IsBipartiteStronglyTrivialCCS`, `isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition`, `isCommutingPartition_of_tmul` |
| [`TwoQubit.lean`](Papers/arxiv_2411_05468/TwoQubit.lean) | Sec. 2.3 | `twoQubitBasis`, `twoQubitLeftEvent`, `twoQubitRightEvent`, `commute_twoQubitEvents_iff_diagonal`, `ampDet`, `probDet`, `isDecomposable_iff_ampDet_eq_zero`, `isCCS_twoQubit_atomic_iff_probDet`, `diagPhaseOp`, `corrDelta_twoQubit_pureState` |
| [`TwoQubitFamilies.lean`](Papers/arxiv_2411_05468/TwoQubitFamilies.lean) | Secs. 2.3, 3.2 | `Qubit`, `TwoQubitSpace`, `stdEventA`, `stdEventB`, `bell0Vec`, `ccsClassVec`, `ccsGaborVec`, `ccsClassUVec`, `ccsTwistVec`, `ccsBellVec`, `ccsHyperVec`, `ccsNtratVec`, `ccsNtratUVec`, `ccs22Ntrat`, `ccs22NtratU` |
| [`TrivialityWitnesses.lean`](Papers/arxiv_2411_05468/TrivialityWitnesses.lean) | Secs. 2.2, 3.2 | `isStronglyTrivialCCS_diagAtomicPartition`, `binary_stdEventA_properties`, `not_isSeparablePureState_bell0Vec`, `corrDelta_bell0Vec`, `not_isStronglyTrivialCCS_triv_partitions`, `ccsClassVec_properties`, `ccsGaborVec_properties`, `ccsClassUVec_properties` |
| [`TrivialityExamples.lean`](Papers/arxiv_2411_05468/TrivialityExamples.lean) | Secs. 3.2, 5.2 | `ccsTwistVec_properties`, `ccsBellVec_properties`, `ccsHyperVec_properties`, `ccsNtratVec_properties`, `prop2_counterexample_ccsNtratVec`, `prop2_refutation_full`, `probDet_ccsNtratUVec_1_and_2`, `probDet_ccsNtratUVec_pi_div_two_ne`, `ccsNtratUVec_properties`, `isBipartiteStronglyTrivialCCS_ccsNtratUVec_iff`, `ccs22Ntrat_properties`, `ccs22NtratU_properties`, `isWeaklyTrivialCCS_ccs22NtratU_iff`, `condProb_and_determinism_ccsClassU_and_Twist`, `condProb_and_indeterminism_ccsBell_and_Hyper`, `determinism_stateSpecificExamples_bell0Vec` |
| [`TotalProbability.lean`](Papers/arxiv_2411_05468/TotalProbability.lean) | Secs. 4.1, 4.2 | `obeysLTP_of_isWeaklyCommuting`, `obeysLTP_densityState_iff_trace`, `obeysLTP_twoQubit_pureState_iff`, `obeysLTP_twoQubit_diagPhaseOp_iff`, `cltpVec`, `cltpStateVec`, `cltpStateVec_properties`, `not_isDeterministicCCS_binary_cltpStateVec`, `obeysLTP_ccsClassVec`, `obeysLTP_ccsGaborVec_iff_uniform`, `not_obeysLTP_bell0Vec_ccsGaborVec` |
| [`TotalProbabilityExamples.lean`](Papers/arxiv_2411_05468/TotalProbabilityExamples.lean) | Sec. 4.2, App. A.2 | `ccsClassULTPStateVec`, `ccsTwistLTPStateVec`, `obeysLTP_ccsClassUVec_iff_quadr`, `obeysLTP_ccsTwistVec_iff_quadr`, `ltpParamA`, `ltpParamB`, `ltpStateAngle`, `obeysLTP_ccsClassUVec_ltpParam`, `not_obeysLTP_ccsClassUVec_ltpParam_of_sin_neg`, `exists_ltpStateAngle_of_obeysLTP`, `ltpStateAngle_surjOn_Icc`, `ltpParam_boundary_and_midpoint`, `pi_div_four_ltp_specialization`, `obeysLTP_bell0Vec_ccsNtratVec`, `obeysLTP_bell0Vec_ccs22Ntrat`, `not_obeysLTP_bell0Vec_ccsNtratUVec`, `not_obeysLTP_bell0Vec_ccs22NtratU` |
| [`PerfectCorrelations.lean`](Papers/arxiv_2411_05468/PerfectCorrelations.lean) | Sec. 5.1 | `phi_eq_of_isPerfectlyCorrelated`, `isDeterministicCCS_of_isPerfectlyCorrelated_of_isWeaklyCommuting`, `isPerfectlyCorrelated_densityState_iff`, `perfCorrBlochDensity`, `existsUnique_perfCorrBlochDensity_of_isPerfectlyCorrelated`, `perfCorrPureVec`, `exists_unit_pure_eq_perfCorrBlochDensity_iff` |
| [`AtomicLimitations.lean`](Papers/arxiv_2411_05468/AtomicLimitations.lean) | Secs. 6.1, 6.2 | `isDeterministicCCS_of_isPerfectlyCorrelated_of_obeysLTP`, `isWeaklyCommuting_of_isPerfectlyCorrelated_of_obeysLTP_atomic`, `isWeaklyCommuting_of_isPerfectlyCorrelated_of_obeysLTP_projVec`, `ccsNtratCVec`, `norm_sq_inner_ccsNtratCVec_ne`, `isCCS_ccsNtratCVec_iff_isPerfectlyCorrelated`, `exists_ccsNtratCVec_of_atomic_ccs_obeysLTP`, `not_complete_ccsNtratCVec_at_r3_eq_one`, `not_complete_ccsNtratCVec_at_r3_eq_neg_one`, `ccs22NtratC`, `ccs22NtratC_properties`, `isCCS_ccs22NtratC_iff_isPerfectlyCorrelated`, `ccs22NtratC_commuting_and_triviality_iff`, `not_isWeaklyCommuting_ccs22NtratC` |

## Formalization Notes

Nine compiled statements and summary-table entries in `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`) do not hold as stated under all standing hypotheses; each is formalized with an explicit Lean 4 counterexample theorem and a sharp repaired theorem:

1. **Proposition 2 (`\label{prop:commatomicCCSwtriv}`, `2025_NoncommutingCCS.tex:446-466`, recalled at `line 589`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Any *weakly commuting* (`\eqref{eq:wcommutCCS}`) atomic partition `{C_k = |γ_k⟩⟨γ_k|}_k` is a *weakly trivial* atomic CCS of `A` and `B` across all states `ρ`.
   - *Mathematical divergence*: Weak commutativity `\eqref{eq:wcommutCCS}` depends on the state `ρ`, requiring `[A, C_k] = [B, C_k] = 0` only when `Tr(ρ C_k) ≠ 0`. In another state `σ` assigning nonzero probability to an element `C_k` that had zero probability in `ρ`, commutativity and screening-off can fail.
   - *Counterexamples & sharp repairs*: `Papers.arxiv_2411_05468.prop2_refutation_full`, `Papers.arxiv_2411_05468.prop2_counterexample_ccsNtratVec`, and `Papers.arxiv_2411_05468.not_isWeaklyTrivialCCS_ccsNtratVec_pi_div_two` (`TrivialityExamples.lean`) refute weak triviality at `ccsNtratVec (π / 2)` (which weakly commutes wrt `pureState bell0Vec` yet fails screening-off in `pureState (ccsNtratVec (π / 2) 1)`). State-dependent CCS and determinism under weak commutativity are proved in `Papers.arxiv_2411_05468.isCCS_of_weaklyCommuting_isAtomicPartition` and `Papers.arxiv_2411_05468.isCCS_of_weaklyCommuting_projVec`, while state-independent weak triviality under full commutativity (`\eqref{eq:commutCCS}`) is proved in `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_of_commuting_isAtomicPartition` and `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_of_commuting_projVec` (`DiscreteFinite.lean`).

2. **Section 3.2, Example 6 (`\label{eq:CCSntratU}`, `2025_NoncommutingCCS.tex:1113`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Prints `\det_{ij}(|⟨ij | γ_1⟩|^2) = \det_{ij}(|⟨ij | γ_2⟩|^2) = -c^2 s^2 / 4 ≠ 0` (`c = cos(θ/2)`, `s = sin(θ/2)`).
   - *Mathematical divergence*: Using `c^2 + s^2 = 1`, the exact probability determinants are `((c+s)^4 - (c-s)^4) / 16 = cs / 2` for `γ_1` and `-cs / 2` for `γ_2` (preserving the vanishing locus `θ ∈ πℤ`).
   - *Counterexample & sharp repair*: `Papers.arxiv_2411_05468.probDet_ccsNtratUVec_pi_div_two_ne` (showing `1/4 ≠ -1/16` at `θ = π / 2`) and `Papers.arxiv_2411_05468.probDet_ccsNtratUVec_1_and_2` (`TrivialityExamples.lean`).

3. **Section 3.2, Example 8 (`\label{eq:CCS22ntratU}`, `2025_NoncommutingCCS.tex:1170`) & Table 1, Row 11 (`lines 2138-2140`, `arXiv:2411.05468v1`)**:
   - *Source statement*: States unconditionally over `θ ∈ ℝ` that `{C_+, C_-}` is a nontrivial (not weakly trivial) CCS (`trivial: non-` in Table 1 row 11).
   - *Mathematical divergence*: When `θ ∈ πℤ`, `{C_+, C_-}` collapses to `{P_{|±⟩} ⊗ I}` or `{I ⊗ P_{|±⟩}}`, which is a weakly trivial CCS.
   - *Counterexample & sharp repair*: `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_ccs22NtratU_zero` and `Papers.arxiv_2411_05468.isWeaklyTrivialCCS_ccs22NtratU_iff` (`TrivialityExamples.lean`), establishing weak triviality iff `∃ m : ℤ, θ = m * π`.

4. **Table 1, Row 1 (`\label{eq:CCStrivAB.2}`, `2025_NoncommutingCCS.tex:2098-2100`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Classifies `{A, A^\perp}` unqualifiedly as `deterministic: yes`.
   - *Mathematical divergence*: While `φ(A | A) = 1` and `φ(A | A^\perp) = 0`, `φ(B | A) = φ(AB) / φ(A)` depends on the state `φ` and need not lie in `{0, 1}`.
   - *Counterexample & sharp repair*: `Papers.arxiv_2411_05468.not_isDeterministicCCS_binary_cltpStateVec` (`TotalProbability.lean`, giving `condProb = 2 / 3` in `pureState cltpStateVec`) and `Papers.arxiv_2411_05468.isDeterministicCCS_binary_of_isPerfectlyCorrelated` (`TrivialityWitnesses.lean`).

5. **Table 1, Row 3 (`\label{eq:CCSGabor}`, `2025_NoncommutingCCS.tex:2106-2108`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Classifies `ccsGaborVec` unqualifiedly as `law of total prob.: yes`.
   - *Mathematical divergence*: The Lüders conditional expectation of `ccsGaborVec` maps every joint atom `P_{ij}` to `(1/4) I`, so `ObeysLTP` holds in `φ` iff `φ(P_{ij}) = 1/4` for all `i, j`, forcing `Δ_φ(A, B) = 0`.
   - *Counterexamples & sharp characterization*: `Papers.arxiv_2411_05468.not_obeysLTP_bell0Vec_ccsGaborVec`, `Papers.arxiv_2411_05468.not_isCorrelated_of_obeysLTP_ccsGaborVec`, and `Papers.arxiv_2411_05468.obeysLTP_ccsGaborVec_iff_uniform` (`TotalProbability.lean`).

6. **Appendix A.2 (`\label{eq:theta}`, `2025_NoncommutingCCS.tex:2305-2312`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Equates `\sqrt{(1 ± v / \sqrt{u² + v²}) / 2}` with `\sqrt{(1 ± 2 cos³ θ / \sqrt{1 + 3 cos² θ}) / 2}` for general `θ`.
   - *Mathematical divergence*: Simplifying `\sqrt{u² + v²} = (1/2) sin θ \sqrt{1 + 3 cos² θ}` drops `sgn(sin θ)`. The displayed pair `(ltpParamA θ, ltpParamB θ)` solves LTP for `sin θ ≥ 0`, whereas for `sin θ < 0` and `cos θ ≠ 0` one must swap `(ltpParamB θ, ltpParamA θ)`.
   - *Counterexample & sharp theorems*: `Papers.arxiv_2411_05468.not_obeysLTP_ccsClassUVec_ltpParam_of_sin_neg`, `Papers.arxiv_2411_05468.ltpParam_eq_gen_of_sin_pos`, `Papers.arxiv_2411_05468.obeysLTP_ccsClassUVec_ltpParam`, and `Papers.arxiv_2411_05468.obeysLTP_ccsTwistVec_ltpParam` (`TotalProbabilityExamples.lean`).

7. **Section 6.2, Example 1 (`\label{eq:CCSntratC}`, `2025_NoncommutingCCS.tex:1984-1987, 2002`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Writes `|⟨γ_k | ρ | γ_k⟩|^2 = (1 ± r_3)/2` for `k ∈ {0, 3}`.
   - *Mathematical divergence*: For a density operator `ρ`, the Born probability is linear in `ρ`, `Tr(ρ C_k) = ⟨γ_k | ρ | γ_k⟩ = (1 ± r_3)/2`, whereas `|⟨γ_k | ρ | γ_k⟩|^2 = ((1 ± r_3)/2)^2 ≠ (1 ± r_3)/2` on `-1 < r_3 < 1`.
   - *Counterexample & sharp repair*: `Papers.arxiv_2411_05468.norm_sq_inner_ccsNtratCVec_ne` and `Papers.arxiv_2411_05468.densityState_ccsNtratCVec` (`AtomicLimitations.lean`).

8. **Table 1, Row 14 (`\label{eq:CCS22ntratC}`, `2025_NoncommutingCCS.tex:2148-2150`, `arXiv:2411.05468v1`)**:
   - *Source statement*: Classifies `\eqref{eq:CCS22ntratC}` under `commuting` as `"weakly, yes iff c or s = 0"`.
   - *Mathematical divergence*: As shown in Section 6.2 Example 2 (`lines 2020-2023, 2042-2043`), when `c ≠ 0` and `s ≠ 0`, `ccs22NtratC c s` is *not* weakly commuting for any state `\eqref{eq:2x2perfcorrABstate.gen}` since at least one of `C_+`, `C_-` has nonzero probability `(1 ± r_3)/2` and neither commutes with `A` or `B`.
   - *Counterexample & sharp characterization*: `Papers.arxiv_2411_05468.not_isWeaklyCommuting_ccs22NtratC` and `Papers.arxiv_2411_05468.ccs22NtratC_commuting_and_triviality_iff` (`AtomicLimitations.lean`).

9. **Section 6.2, Example 1 (`\label{eq:CCSntratC}`, `2025_NoncommutingCCS.tex:1973-1992`, `arXiv:2411.05468v1`)**:
   - *Source statement*: States that for all states `ρ` of `\eqref{eq:2x2perfcorrABstate.gen}` (`r_1^2 + r_2^2 + r_3^2 ≤ 1`), the atomic CCSs obeying LTP are *exactly* those given by `\eqref{eq:CCSntratC}`.
   - *Mathematical divergence*: Exhaustiveness of `ccsNtratCVec c s` holds iff `-1 < r_3 < 1` (`IsCorrelated`). At `r_3 = ±1` (`ρ = |00⟩⟨00|` or `|11⟩⟨11|`), `ker ρ` is 3-dimensional, admitting atomic LTP-obeying CCSs outside `ccsNtratCVec`.
   - *Counterexamples & sharp characterization*: `Papers.arxiv_2411_05468.not_complete_ccsNtratCVec_at_r3_eq_one`, `Papers.arxiv_2411_05468.not_complete_ccsNtratCVec_at_r3_eq_neg_one`, and `Papers.arxiv_2411_05468.exists_ccsNtratCVec_of_atomic_ccs_obeysLTP` (`AtomicLimitations.lean`).
