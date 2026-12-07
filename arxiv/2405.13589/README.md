# Hamiltonian Simulation in Zeno Subspaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hamiltonian simulation in Zeno subspaces* by Kasra Rajabzadeh Dizaji,
Ariq Haqq, Alicia B. Magann, and Christian Arenz (`arXiv:2405.13589`).

Every definition, lemma, and theorem is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_13589`,
building on canonical matrix, spectral-norm, trace-norm, and bipartite quantum-state carriers
from `Mathlib`, `TauCeti`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Hamiltonian simulation in Zeno subspaces*
- **Author(s)**: Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia B. Magann, Christian Arenz
- **Copyright**: Copyright © 2024 Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia B. Magann, Christian Arenz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13589 (`arXiv:2405.13589v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2405_13589.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2405_13589/Identities.lean`: Appendix A operator identities — telescoping product
  expansion (`pow_sub_pow_eq_sum`, `norm_pow_sub_pow_le`, `norm_pow_sub_pow_le_mul`), integral
  remainder of the exponential Taylor series (`exp_sub_taylorSum_eq_integral`,
  `norm_exp_sub_taylorSum_le`, `exp_smul_apply_sub_taylorSum_eq_integral`), orthogonal projection
  API (`IsOrthogonalProj`), unitary and Kronecker spectral-norm bounds, and the commutator
  (`adOp`) and anticommutator (`acOp`) superoperators with Baker–Campbell–Hausdorff identities.
- `Papers/arxiv_2405_13589/Defs.lean`: Core Zeno-simulation constructions from Sections 2, 2.1,
  and 2.3 — Hamiltonian decomposition `H = ∑ h_j H_j` (`totalHamiltonian`), commuting extended
  Hamiltonian `H̃ = ∑ H_j ⊗ |j⟩⟨j|` (`extendedHamiltonian`), ancilla preparation state `|φ⟩`
  (`prepareState`), projectors `P = |φ⟩⟨φ|` (`ancillaProj`) and `P̃ = 1 ⊗ P` (`extendedProj`),
  `SELECT` (`selectUnitary`) and `PREPARE` (`exists_prepareUnitary`), exact Trotterization
  (`selectUnitary_eq_trotterProd`), Zeno subspace identity `λ P̃ H̃ P̃ = H ⊗ P`, LCU block encoding
  (`blockEncode_selectUnitary`), first-order truncated Taylor approximation
  (`norm_lcuStep_sub_firstOrder_le`), and reflection `R̃ = 1 ⊗ (2 P - 1)` (`extendedReflection`).
- `Papers/arxiv_2405_13589/FirstOrder.lean`: General Zeno error bound and limit
  (`general_zeno_error_bound`, `tendsto_general_zeno`), rank-1 frozen dynamics
  (`frozen_zeno_dynamics`), first-order Zeno gate error `t^2 λ^2 / N` (`firstOrder_zeno_error_bound`)
  and state limit (`tendsto_firstOrder_zeno_state`), single-step and `N`-step success probability
  lower bounds `1 - 2 λ^2 t^2 / N` (`firstOrderStepSuccessProb_ge`, `firstOrder_successProb_pow_ge`,
  `firstOrder_multiStepSuccessProb_ge`), Algorithm 1 correctness (`algorithm_correctness`), and the
  mutually unbiased basis (MUB) projector variant (`mub_zeno_subspace_eq`, `mub_zeno_error_bound`).
- `Papers/arxiv_2405_13589/SecondOrder.lean`: Reflection-assisted second-order Zeno sequence
  `P̃ Ũ(Δt/2) R̃ Ũ(Δt/2) P̃` (`secondOrderZenoStep`), Appendix C.1 remainder bounds (`secondOrderMk`,
  `secondOrderJ0`, `secondOrderJ1`, `secondOrderJ2`, `secondOrderJTail`) and success probability
  `1 - 4 λ^3 t^3 / (3 N^2)` (`secondOrderStepSuccessProb_ge_of_step`,
  `secondOrder_successProb_pow_ge`, `secondOrder_multiStepSuccessProb_ge`), Appendix C.2
  anticommutator expansion (`secondOrder_ac_taylor_terms`, `secondOrderZenoStep_approx`), gate error
  `λ^3 t^3 / (3 N^2)` (`secondOrder_zeno_error_bound`), and quadratic step-count scaling
  (`secondOrder_stepCount_scaling`).
- `Papers/arxiv_2405_13589/UnitaryKicks.lean`: Unconditional proof of the Burgarth et al. (2022)
  Corollary 4 unitary-kick Zeno bound (`unitaryKicks_general_error_bound`), specialization to
  `R̃ = P̃₁ - P̃₂` (`unitaryKicks_zeno_error_bound`), subspace decoupling
  (`unitaryKicks_target_action`), state error and limit (`unitaryKicks_zeno_state_error_bound`,
  `tendsto_unitaryKicks_zeno_state`), rank-1 `H^⊥` identity for `L = 2`
  (`rankOne_perp_hamiltonian_eq`), and non-rank-1 theorem for `L ≥ 3`
  (`complementProj_ne_pureState_of_three_le_card`).
- `Papers/arxiv_2405_13589/QDriftDiamond.lean`: Matrix Hölder inequalities, stabilized trace norm
  and unrestricted completely bounded diamond norm `‖Φ‖_◇` (`diamondNorm`), unitary channel
  diamond-norm identity (`diamondNorm_unitaryChannel_eq_one`), QDRIFT CPTP channel `ℳ_{Δt}`
  (`qdriftChannel`, `qdriftChannel_isDensityMatrix`), partial-trace equivalence with pre-measurement
  Zeno states (`partialTraceRight_zenoPostSelectState_eq_qdrift`), and diamond-distance bound
  `4 λ^2 t^2 / N` (`qdrift_diamondDistance_le`, `tendsto_qdrift_diamondDistance`).
- `Papers/arxiv_2405_13589/Witnesses.lean`: Non-degenerate joint witness on non-commuting Pauli
  `X, Z` with non-uniform weights `(1, 2)` (`witness_joint_nonvacuity`) and compiling
  formalization-note counterexamples (`witness_complementProj_ne_pureState_fin3`,
  `counterexample_appendixB2_unscaled_time`).

## Claim-by-Claim Mapping

All declarations below live in `namespace Papers.arxiv_2405_13589`.

| Paper reference (`main.tex`) | Mathematical statement | Lean declaration(s) |
| :--- | :--- | :--- |
| Sec. 2, Eq. `eq:original` (L119–123) | Hamiltonian decomposition `H = ∑ h_j H_j`, `‖H‖ ≤ λ` | `totalHamiltonian`, `totalWeight`, `l2_opNorm_totalHamiltonian_le` |
| Sec. 2, Eq. `eq:ZenoLimit` (L124–128) | General Zeno limit `lim (P e^{-i H t/N} P)^N = e^{-i P H P t} P` & rank-1 freezing | `general_zeno_error_bound`, `tendsto_general_zeno`, `frozen_zeno_dynamics` |
| Sec. 2, Eq. `eq:ExtendedH` (L132–135) | Commuting extended Hamiltonian `H̃ = ∑ H_j ⊗ \|j⟩⟨j\|`, `‖H̃‖ = 1` | `extendedHamiltonian`, `extendedTerm_commute`, `l2_opNorm_extendedHamiltonian_eq_one` |
| Sec. 2, Eq. `eq:preparestate`–`eq:Zenosequence` (L137–147) | `\|φ⟩ = ∑ √p_j \|j⟩`, `λ P̃ H̃ P̃ = H ⊗ P`, first-order Zeno state limit | `prepareState`, `totalWeight_smul_extendedProj_mul_extendedHamiltonian_mul_extendedProj`, `tendsto_firstOrder_zeno_state` |
| Sec. 2, Eq. `eq:ZenoError` & App. B.2 (L149–156, L431–455) | First-order Zeno gate error `ε ≤ t^2 λ^2 / N` | `firstOrder_zeno_error_bound` |
| Sec. 2, Eq. `eq:stateZeno`–`eq:success` & App. B.1 (L159–172, L381–419) | Measurement success probability `p_{succ,0} ≥ 1 - 2 λ^2 t^2 / N^2`, `p_{succ} ≥ 1 - 2 λ^2 t^2 / N`, step count | `firstOrderStepSuccessProb_eq_measProb`, `firstOrderStepSuccessProb_ge`, `firstOrder_successProb_pow_ge`, `firstOrder_multiStepSuccessProb_ge`, `firstOrder_stepCount_of_successProb` |
| Sec. 2, Eq. `eq:secondorder` & App. C (L176–184, L457–642) | Second-order Zeno step expansion, success probability `1 - 4 λ^3 t^3 / (3 N^2)`, gate error `λ^3 t^3 / (3 N^2)`, `N ≥ (λ t)^{3/2} / √(3 ε)` | `secondOrder_ac_taylor_terms`, `secondOrderZenoStep_approx`, `secondOrder_successProb_pow_ge`, `secondOrder_multiStepSuccessProb_ge`, `secondOrder_zeno_error_bound`, `secondOrder_stepCount_scaling` |
| Sec. 2.1, Eq. `eq:selectop` & Alg. 1 (L188–225) | `SELECT`/`PREPARE` representations and Algorithm 1 correctness (`N = ⌈t^2 λ^2 / ε⌉`) | `selectUnitary_eq_sum_kronecker`, `exists_prepareUnitary`, `algorithm_correctness` |
| Sec. 2.1, MUB variant (L228) | MUB projector `P_a = \|a⟩⟨a\|`: `L P̃_a H̃_a P̃_a = H ⊗ P_a`, error `≤ t^2 L^2 Λ^2 / N` | `mub_zeno_subspace_eq`, `mub_zeno_error_bound` |
| Sec. 2.1 & App. D, Eq. `eq:errorboundKicks` (L231–236, L645–666) | Unitary-kick Zeno bound (Burgarth et al. Cor. 4), `R̃` specialization, state limit | `unitaryKicks_general_error_bound`, `unitaryKicks_zeno_error_bound`, `unitaryKicks_target_action`, `unitaryKicks_zeno_state_error_bound`, `tendsto_unitaryKicks_zeno_state` |
| Sec. 2.2, Eq. `eq:CPTP` & App. E (L239–250, L669–699) | QDRIFT channel `ℳ_{Δt}`, partial-trace identity `Tr_a(\|ψ(Δt)⟩⟨ψ(Δt)\|) = ℳ_{Δt}(\|ψ₀⟩⟨ψ₀\|)`, diamond distance `≤ 4 λ^2 t^2 / N` | `qdriftChannel`, `qdriftChannel_isDensityMatrix`, `partialTraceRight_zenoPostSelectState_eq_qdrift`, `qdrift_diamondDistance_le`, `tendsto_qdrift_diamondDistance` |
| Sec. 2.3 (L254–264) | Exact Trotterization `Ũ(Δt) = ∏ e^{-i λ H̃_j Δt}`, LCU block encoding, first-order Taylor approximation | `selectUnitary_eq_trotterProd`, `extendedProj_mul_selectUnitary_mul_extendedProj`, `blockEncode_selectUnitary`, `norm_lcuStep_sub_firstOrder_le` |
| App. A.1–A.3, Eqs. `eq:a07`, `eq:id1`, `eq:id3` (L314–374) | Spectral/diamond norm properties, exponential Taylor integral remainder, telescoping identities | `exp_sub_taylorSum_eq_integral`, `pow_sub_pow_eq_sum`, `norm_pow_sub_pow_le`, `diamondNorm_add_le`, `diamondNorm_mul_le` |

## Formalization Notes

1. **Complementary eigenprojector rank in Appendix D (`main.tex:654-662`, `arXiv:2405.13589`)**:
   In Appendix D, the reflection operator `R = 2 |φ⟩⟨φ| - 1` on an `L`-dimensional ancilla space is
   written as `|φ⟩⟨φ| - |φ^⊥⟩⟨φ^⊥|`, with complementary eigenprojector `P̃₂ = 1 ⊗ |φ^⊥⟩⟨φ^⊥|` and
   effective Hamiltonian `H^⊥ ⊗ |φ^⊥⟩⟨φ^⊥|`. When `L = 2`, the orthogonal complement `1 - P` is
   indeed rank-1, and we verify this formula verbatim in `Papers.arxiv_2405_13589.rankOne_perp_hamiltonian_eq`
   (witnessed on `h = (1, 2)` by `Papers.arxiv_2405_13589.complement_ancillaProj_witnessWeights2`).
   For `L ≥ 3`, however, `1 - P` has trace `L - 1 ≥ 2` and therefore cannot equal a rank-1 pure
   state `|φ^⊥⟩⟨φ^⊥|` for any ancilla vector `φ^⊥`; this is proved unconditionally in
   `Papers.arxiv_2405_13589.complementProj_ne_pureState_of_three_le_card` (with concrete `L = 3`
   witness `Papers.arxiv_2405_13589.witness_complementProj_ne_pureState_fin3`). Using the full
   orthogonal complement projector `P̃₂ = 1 - P̃` (`Papers.arxiv_2405_13589.extendedComplementProj`),
   the unitary-kick Zeno error bound (`Papers.arxiv_2405_13589.unitaryKicks_zeno_error_bound`),
   subspace decoupling (`Papers.arxiv_2405_13589.unitaryKicks_target_action`), and state convergence
   limit (`Papers.arxiv_2405_13589.tendsto_unitaryKicks_zeno_state`) all hold unconditionally for
   every `L ≥ 1`.

2. **Missing `1/N` step-size factor in displayed quote in Appendix B.2 (`main.tex:428`, `arXiv:2405.13589`)**:
   The displayed citation of Hahn et al. writes `‖(P e^{-i H t} P)^N - e^{-i P H P t} P‖ ≤ t^2 ‖H‖^2 / N`
   without dividing `t` by `N` inside the iterated Zeno step, whereas Eq. `eq:ZenoLimit` (line 126)
   and the proof starting at line 433 use `Δt = t / N`. Without the `1/N` scaling factor, the
   unscaled display fails already for `d = 1`, `P = H = 1`, `t = π`, `N = 2` (distance `2`),
   proved in `Papers.arxiv_2405_13589.counterexample_appendixB2_unscaled_time`. With `Δt = t / N`,
   the sharp bound `‖(P e^{-i H (t/N)} P)^N - e^{-i P H P t} P‖ ≤ t^2 ‖H‖^2 / N` is proved in
   `Papers.arxiv_2405_13589.general_zeno_error_bound`.

3. **Multi-step survival probability alongside `p_{succ,0}^N`**:
   In addition to the independent-step product `p_{succ,0}^N` analyzed in Section 2 and Appendices
   B.1/C.1 (`Papers.arxiv_2405_13589.firstOrder_successProb_pow_ge`,
   `Papers.arxiv_2405_13589.secondOrder_successProb_pow_ge`), the formalization also proves the
   same `1 - 2 λ^2 t^2 / N` and `1 - 4 λ^3 t^3 / (3 N^2)` lower bounds directly for the exact
   `N`-step consecutive projective survival probability `‖(P̃ Ũ(t/N) P̃)^N (|ψ₀⟩ ⊗ |φ⟩)‖^2` and
   `‖(P̃ Ũ(t/(2N)) R̃ Ũ(t/(2N)) P̃)^N (|ψ₀⟩ ⊗ |φ⟩)‖^2`
   (`Papers.arxiv_2405_13589.firstOrder_multiStepSuccessProb_ge`,
   `Papers.arxiv_2405_13589.secondOrder_multiStepSuccessProb_ge`).

## Upstream Libraries Reused

- **`Mathlib`**: `Matrix`, `Matrix.Norms.L2Operator`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`,
  `Matrix.kroneckerMap`, `NormedSpace.exp`, `EuclideanSpace`, `taylor_integral_remainder`,
  `intervalIntegral`, and `Filter.Tendsto`.
- **`TauCeti`**: `TauCeti.Analysis.Matrix.L2OpNorm` and `TauCeti.Analysis.Matrix.TraceNorm`
  (`Matrix.traceNorm` and its spectral/singular-value API).
- **`CslibFrontier`**: `CslibFrontier.Foundations.Quantum.Bipartite` and
  `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.ket`,
  `Cslib.Quantum.pureState`, `Cslib.Quantum.prodState`, `Cslib.Quantum.partialTraceRight`,
  `Cslib.Quantum.IsDensityMatrix`).
