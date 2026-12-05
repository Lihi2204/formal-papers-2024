# Learning EFSM Models with Registers in Guards (`arXiv:2406.07040`)

Lean 4 (`v4.36.0`) formalization of *Learning EFSM Models with Registers in Guards* (`arXiv:2406.07040`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Learning EFSM Models with Registers in Guards*
- **Author(s)**: Germán Vega, Roland Groz, Catherine Oriat, Michael Foster, Neil Walkinshaw, Adenilso Simão
- **Copyright**: Copyright © 2024 Germán Vega, Roland Groz, Catherine Oriat, Michael Foster, Neil Walkinshaw, Adenilso Simão (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07040 (`arXiv:2406.07040`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The source workshop paper (LearnAut / ICALP 2024) introduces the *ehW-inference* active learning algorithm for Extended Finite State Machines (EFSMs) without reset where transition guards may depend on internal registers. Rather than numbered theorem environments, the paper specifies formal automata models (Section 3), concrete running examples and a 39-step execution trace (Sections 2, 4, 5), four algorithms (`Home`, `Backbone`, `Transfer`, and the outer `ehW` MAT loop in the Annex), and key structural claims (homing-reset replay reachability, finiteness of the register-indexed state space, non-uniqueness of minimal FSM reductions, Turing completeness, and undecidability of EFSM equivalence).

This formalization models every definition, example, trace, and algorithm faithfully inside `namespace Papers.arxiv_2406_07040` using canonical `Cslib` labelled transition systems (`Cslib.LTS`, `Cslib.LTS.Bisimilarity`, `Cslib.LTS.TraceEq`), transducers (`Cslib.Automata.Transducer`), Unlimited Register Machines (`Cslib.URM`), and Mathlib computability (`ComputablePred.halting_problem`, `Nat.Partrec.Code.evaln`), and establishes soundness, termination bounds, non-vacuity, and computability results under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2406_07040/Defs.lean) | `EFSM`, `Transition`, `ControlNFSM`, `SampledFSM`, `RegConfig` projections (`R_w ⊆ R_g ⊆ R`), `Cslib.LTS` & `Cslib.Automata.Transducer` bridges, `Observable`, `StronglyConnected`, `IsNullOutput` (`Ω`, `ω`). |
| [Theory.lean](Papers/arxiv_2406_07040/Theory.lean) | Register-projection invariance (`EFSM.exec_agree_of_closed`), register homing (`IsRegisterHomingSeq`), homing-reset replay reachability (`homing_replay_reachability`) and sharpness witness (`homing_replay_fails_without_updatesClosed`), characterization-set state injectivity (`EFSM.charStateOf_state_injective`), inferred state space finiteness & cardinality bound (`EFSM.inferredStates_finite_and_ncard_le`), and premature transfer guard discovery (`transfer_exact_or_discovers_guard`, `guard_depends_on_registers_of_same_concrete_input`). |
| [Algorithms.lean](Papers/arxiv_2406_07040/Algorithms.lean) | Algorithm 1 (`homeIter`, `homeExec`, `homeIter_preserves_sound`, `home_terminates_and_sound`, `home_from_empty_terminates_in_bound`); Algorithms 2–3 (`BackboneState`, `BackboneInvariant`, `backboneHomeStep_preserves_inv`, `backboneOmegaStep_preserves_inv`, `backboneSampleKnownStep_preserves_inv`, `backboneCompleteTailStep_preserves_inv`, `backbone_progress_bound`); `reduceFSM` (`reduceFSM_bisimilar`, `sulKernel_isCompatibleReduction`, `exists_nonunique_minimal_compatible_reduction`); Algorithm 4 (`MATOracle`, `ehW_termination_sound`, `dataCounterexample_refutes_consistent_hypothesis`). |
| [Examples.lean](Papers/arxiv_2406_07040/Examples.lean) | Running-example vending machine (`vendingEFSM`, `fig:runningexample`), joint non-vacuity witness (`vendingEFSM_joint_nonvacuity`), 6-step example trace (`vendingEFSM_example_trace`, `fig:example-trace`), full 39-step `ehW` trace (`vendingEFSM_full_39step_trace`, `fig:trace-a`–`c`), ICFEM model separation (`icfemVendingEFSM`, `vendingEFSM_not_traceEq_icfem`, `fig:icfem-efsm`), and Section 5 guard-traversing EFSM audit (`sec5EFSM`, `sec5EFSM_not_observable`, `sec5EFSM_W_from_s3_outputs`, `sec5EFSM_W_from_s0_outputs`, `fig:ades-bb-2`). |
| [Undecidability.lean](Papers/arxiv_2406_07040/Undecidability.lean) | Step-by-step compilation of `Cslib.URM.Program` to register-guarded EFSMs (`urmToEFSM`, `urmToEFSM_step_running`, `urmToEFSM_step_of_running`, `urmToEFSM_halts_iff`) and undecidability of EFSM trace equivalence and bisimilarity (`not_computablePred_finitaryEFSM_traceEq`, `not_computablePred_finitaryEFSM_bisimilar`). |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| EFSM `(Q, R, I, O, T)` (§3, `main.tex:311-320`) | `Transition`, `EFSM`, `EFSM.Step`, `EFSM.toLTS`, `instTransducerConfigEFSM` |
| Control NFSM `(Q, I, O, Δ, Δ*)` (§3, `main.tex:322-324`) | `ControlNFSM`, `ControlNFSM.deltaStar`, `ControlNFSM.toLTS`, `EFSM.controlNFSM` |
| Determinism, strong connectivity, observability, `Ω`/`ω` (§2–3, `main.tex:265, 346`) | `EFSM.Deterministic`, `ControlNFSM.StronglyConnected`, `EFSM.Observable`, `EFSM.IsNullOutput` |
| Sampled FSM `(Q, I, O, Δ, Λ)` (§3, `main.tex:358-364`) | `Sample`, `SampledFSM`, `SampledFSM.TransitionSound`, `SampledFSM.SampleSound`, `EFSM.ConsistentWithSamples` |
| Register hierarchy `R_w ⊆ R_g ⊆ R` & finite inferred states (§3–4, `main.tex:356, 534`) | `RegConfig.restrict`, `CharState`, `EFSM.charStateOf_state_injective`, `EFSM.inferredStates_finite_and_ncard_le` |
| Homing-reset replay reachability (§4, `main.tex:918`) | `IsRegisterHomingSeq`, `homing_replay_reachability`, `homing_replay_fails_without_updatesClosed` |
| Algorithm 1 `Home` (`main.tex:1012-1044`) | `HomingTable`, `homeIter`, `homeExec`, `home_terminates_and_sound`, `home_from_empty_terminates_in_bound` |
| Algorithm 2 `Backbone` (`main.tex:1049-1132`) | `BackboneState`, `BackboneInvariant`, `backboneHomeStep_preserves_inv`, `backboneOmegaStep_preserves_inv`, `backboneSampleKnownStep_preserves_inv`, `backboneCompleteTailStep_preserves_inv`, `backbone_progress_bound` |
| Algorithm 3 `Transfer` & guard discovery (`main.tex:1139-1230`) | `transfer_exact_or_discovers_guard`, `guard_depends_on_registers_of_same_concrete_input` |
| `reduceFSM` & non-unique minimal reduction (§4, Alg. 4, `main.tex:920, 1302-1304`) | `reduceFSM`, `reduceFSM_bisimilar`, `sulKernel_isCompatibleReduction`, `exists_nonunique_minimal_compatible_reduction` |
| Algorithm 4 `ehW` MAT loop (`main.tex:389, 1236-1322`) | `MATOracle`, `ehW_termination_sound`, `dataCounterexample_refutes_consistent_hypothesis` |
| Vending machine (`fig:runningexample`, `fig:example-trace`, `fig:trace-a`–`c`) | `vendingEFSM`, `vendingEFSM_joint_nonvacuity`, `vendingEFSM_example_trace`, `vendingEFSM_full_39step_trace` |
| ICFEM vending machine (`fig:icfem-efsm`, `main.tex:245-263`) | `icfemVendingEFSM`, `icfemVendingEFSM_guards_register_independent`, `vendingEFSM_not_traceEq_icfem` |
| Guard-traversing EFSM (`fig:ades-bb-2`, `main.tex:928-964`) | `sec5EFSM`, `sec5EFSM_not_observable`, `sec5EFSM_W_from_s3_outputs`, `sec5EFSM_W_from_s0_outputs` |
| Turing completeness & undecidable EFSM equivalence (§1, §6, `main.tex:186, 969`) | `urmToEFSM`, `urmToEFSM_halts_iff`, `not_computablePred_finitaryEFSM_traceEq`, `not_computablePred_finitaryEFSM_bisimilar` |

## Upstream Declarations Reused

- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.traces`, `Cslib.LTS.Deterministic`
- `Cslib.Foundations.Semantics.LTS.TraceEq`: `Cslib.LTS.TraceEq`
- `Cslib.Foundations.Semantics.LTS.Bisimulation`: `Cslib.LTS.IsBisimulation`, `Cslib.LTS.Bisimilarity`, `Cslib.LTS.IsBisimulation.traceEq`, `Cslib.LTS.Bisimilarity.deterministic_bisim_eq_traceEq`
- `Cslib.Computability.Automata.Transducers.Transducer`: `Cslib.Automata.Transducer`
- `Cslib.Computability.URM.{Defs,Basic,Execution}`: `Cslib.URM.Program`, `Cslib.URM.Instr`, `Cslib.URM.Regs`, `Cslib.URM.State`, `Cslib.URM.Step`, `Cslib.URM.Steps`, `Cslib.URM.Halts`
- `Mathlib.Computability.{Halting,PartrecCode,Primrec.List}`: `ComputablePred.halting_problem`, `Nat.Partrec.Code`, `Nat.Partrec.Code.evaln`, `Nat.Partrec.Code.evaln_sound`, `Nat.Partrec.Code.evaln_complete`, `Primcodable.ofEquiv`

## Formalization Notes

1. **Guard-Traversing Example (`fig:ades-bb-2`, `main.tex:930-962`, `arXiv:2406.07040`)**:
   - In the TikZ specification of `fig:ades-bb-2` (`main.tex:953-954`), both outgoing guarded transitions from state `s₃` on input `b(i_b)` emit the same abstract output `B` while leading to distinct control states (`s₂` when `i_b < r_a`, `s₃` when `i_b ≥ r_a`). Consequently, the literal diagram does not satisfy the observability assumption of Section 3 (`main.tex:346`); this is recorded in `sec5EFSM_not_observable`.
   - Evaluating `W = {b(0).a(0)}` on the literal transitions of `fig:ades-bb-2` from `s₃` yields abstract output sequence `B.A` when `r_a ≤ 0` and `B.B` when `r_a > 0` (rather than `A.B` / `B.A` as stated in the caption and prose at `main.tex:957, 960`), and from `s₀` unconditionally yields `B.A` (rather than `B.B` as stated at `main.tex:962`). These exact behaviors are verified in `sec5EFSM_W_from_s3_outputs` and `sec5EFSM_W_from_s0_outputs`; notably, `W` still produces two distinct register-dependent abstract outputs from `s₃`, confirming the qualitative phenomenon illustrated by Section 5.

2. **Closure Condition for Homing-Reset Replay (`main.tex:918`, `arXiv:2406.07040`)**:
   - Section 4 (`main.tex:918`) states that replaying a path from a homing tail that resets all registers in `R_g` always re-reaches the previously visited state and `R_g`-configuration. This holds unconditionally whenever transition updates to registers in `R_g` depend only on `R_g` and input parameters (`EFSM.UpdatesClosed Rg`, which is automatic when `R_g = R` or when `R_g` contains only input registers), proved in `homing_replay_reachability`. When `R_g ⊊ R` contains an output register updated from a register outside `R_g` that `h` does not reset, replaying the same input word after the same homing output can diverge (`homing_replay_fails_without_updatesClosed`).

3. **Running-Example Trace Label & Pseudocode Detail (`main.tex:808, 1068`, `arXiv:2406.07040`)**:
   - All 39 concrete I/O steps of `fig:trace-a`, `fig:trace-b`, and `fig:trace-c` execute faithfully on `vendingEFSM` (`vendingEFSM_full_39step_trace`). After step 16 (`select(coffee)/Pay(0)`), the reference annotation at `main.tex:808` displays `s₀` although the SUL is in `s₁` (matching step 17's `Display(100)` output; verified in `vendingEFSM_step16_state_is_s1`).
   - In Algorithm 2 (`main.tex:1068`), the `Ω`/`ω` self-loop branch writes `Λ(q', π(X), ω) ← {r', X, Y, r₁}` (overwriting the `ω` bucket); the formalization (`backboneOmegaStep_preserves_inv`) inserts the new sample into `Λ(q', π(X), π(Y))` by set union so prior samples and `Ω` observations are preserved.
