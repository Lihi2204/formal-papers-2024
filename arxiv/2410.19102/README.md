# Generalized Compare and Swap (`arXiv:2410.19102`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generalized Compare and Swap* by Vassos Hadzilacos, Myles Thiessen, and
Sam Toueg, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Compare and Swap*
- **Author(s)**: Vassos Hadzilacos, Myles Thiessen, Sam Toueg
- **Copyright**: Copyright © 2024 Vassos Hadzilacos, Myles Thiessen, Sam Toueg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19102 (`arXiv:2410.19102v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes the complete correctness proof of the wait-free universal
construction from Generalized Compare-and-Swap (`GCAS`) and Fetch-and-Increment (`F&I`) objects in
an asynchronous infinite-arrival shared-memory model (arbitrary process type `P : Type u`, without
any `[Finite P]` assumption):

1. **Base primitives (`Defs.lean`)**: Formalizes `GCAS` (`gcasObj`) and `F&I` (`fetchIncObj`) on
   `Cslib.Distributed.SharedMemory.ObjSpec`, proves that equality `GCAS` recovers standard `CAS`
   (`gcasObj_eq_recovers_casObj`, matching `Cslib.Distributed.SharedMemory.casObj`), and embeds
   arbitrary nondeterministic sequential types `(OP, RES, Q, δ)` (`ObjectType`) into
   `Cslib.Distributed.ConcurrentObjects.SeqSpec` (`ObjectType.toSeqSpec`).
2. **Algorithm 1 (`Defs.lean`, `Invariants.lean`, `BasicFacts.lean`)**: Formalizes the 14-line
   universal construction `DoOp(o)` as a `Cslib.Distributed.ConcurrentObjects.ProgressSystem P`
   (`universalSystem`), proves the master inductive trace invariant (`traceInv_holds`), and
   proves all Section 4 observations and lemmas.
3. **Wait-freedom (`WaitFreedom.lean`)**: Formalizes all Section 5 lemmas, observations, claims,
   and subclaims, proving `universalSystem_isWaitFree` (`theorem:wait_free`) directly for
   `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree`.
4. **Linearizability (`Linearizability.lean`)**: Formalizes all Section 6 uniqueness and
   linearization-point lemmas and corollaries, proving `trace_linearizable` and
   `universalSystem_isLinearizable` (`theorem:linearizable`) directly for
   `Cslib.Distributed.ConcurrentObjects.IsLinearizable` (Herlihy–Wing linearizability with the
   amended L2 condition).
5. **Non-vacuity witnesses (`Examples.lean`)**: Instantiates `universalSystem` over infinite
   process type `ℕ` (`Infinite ℕ`) and an unbounded nondeterministic counter (`counterType`),
   verifying a concrete 52-step concurrent execution with cross-process helping that jointly
   witnesses wait-freedom and linearizability (`universalSystem_nonvacuous`), alongside a
   strict-inequality `GCAS` witness (`gcasObj_gt_witness`).

## Upstream Declarations Reused

* `Cslib.Distributed.SharedMemory.ObjSpec`, `Cslib.Distributed.SharedMemory.casObj`
* `Cslib.Distributed.ConcurrentObjects.Event`, `Cslib.Distributed.ConcurrentObjects.History`,
  `Cslib.Distributed.ConcurrentObjects.OpCall`, `Cslib.Distributed.ConcurrentObjects.OpId`,
  `Cslib.Distributed.ConcurrentObjects.SeqSpec`,
  `Cslib.Distributed.ConcurrentObjects.IsLinearizable`,
  `Cslib.Distributed.ConcurrentObjects.StepLabel`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem`,
  `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree`
* `Cslib.Distributed.ConcurrentObjects.opIdAt`,
  `Cslib.Distributed.ConcurrentObjects.countProcCalls`,
  `Cslib.Distributed.ConcurrentObjects.prec_flatMap_toEvents_opIdAt_iff`,
  `Cslib.Distributed.ConcurrentObjects.exists_opIdAt_of_lt_countProcCalls`

## Module Organization

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2410_19102` | Root umbrella importing all submodules |
| `Papers.arxiv_2410_19102.Defs` | `GCAS`/`F&I` objects, `ObjectType`, `ApplySpec`, Algorithm 1 `universalSystem`, `Trace`, Section 4 definitions |
| `Papers.arxiv_2410_19102.Invariants` | Step uniqueness, clock monotonicity, `observation:unique_timestamps`, master inductive invariant `TraceInv` |
| `Papers.arxiv_2410_19102.BasicFacts` | Section 4 observations and lemmas (`doneAt_mono` through `state_change_implies_done`) |
| `Papers.arxiv_2410_19102.WaitFreedom` | Section 5 wait-freedom lemmas, claims, and `universalSystem_isWaitFree` (`theorem:wait_free`) |
| `Papers.arxiv_2410_19102.Linearizability` | Section 6 uniqueness lemmas, corollaries, `trace_linearizable`, and `universalSystem_isLinearizable` (`theorem:linearizable`) |
| `Papers.arxiv_2410_19102.Examples` | Non-equality `GCAS` witness and infinite-process concurrent helping witness (`universalSystem_nonvacuous`) |

## Paper-to-Lean Declaration Map

All declarations live in `namespace Papers.arxiv_2410_19102`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1: `GCAS` & `F&I` objects (`main.tex:142–157`) | `GCASOp`, `GCASResp`, `gcasObj`, `gcasObj_eq_recovers_casObj`, `gcasObj_step_const_true`, `fetchIncObj` |
| Section 2: Sequential type `(OP, RES, Q, δ)` & linearizability (`main.tex:158–185`) | `ObjectType`, `ObjectType.evalRel`, `ObjectType.toSeqSpec`, `Cslib.Distributed.ConcurrentObjects.IsLinearizable` |
| Section 3: Algorithm 1 (`alg:wait-free-simple`), `apply_T`, & Assumption 1 (`assumption:1`, `main.tex:186–264`) | `ApplySpec`, `RespVal`, `RespPtr`, `RespEntry`, `AnnounceEntry`, `StateEntry`, `ProcPhase`, `Config`, `initConfig`, `invokeRel`, `stepFn`, `universalSystem` |
| Definition: invocation & response steps (`main.tex:274–276`) | `IsInvokeStep`, `IsOpDoneStep` |
| Definition `def:op_state` (`main.tex:278–280`) | `OpExec`, `opRespPtr`, `opTime`, `opTime_noop` |
| Definition `def:complete` (`main.tex:282–284`) | `CompleteAt` |
| Definition `def:done` (`main.tex:286–288`) | `DoneAt` |
| Observation `observation:if_once_done_then_always_done` (`main.tex:293–295`) | `doneAt_mono` |
| Observation `observation:unique_timestamps` (`main.tex:299–301`) | `opTime_ne_iff`, `opTime_injective` |
| Observation `observation:g_a_is_well_formed` (`main.tex:306–310`) | `StoredInAnnounce`, `announce_well_formed` |
| Observation `observation:g_r_is_well_formed` (`main.tex:317–321`) | `StoredInState`, `state_well_formed` |
| Observation `observation:help_pointer_cas_is_well_formed` (`main.tex:325–328`) | `CopyRespFor`, `copyResp_well_formed` |
| Observation `observation:only_owner_changes_times_of_help_struct` (`main.tex:330–337`) | `respObj_time_only_reset`, `respObj_time_reset_unique`, `respObj_time_mono` |
| Lemma `lemma:once_response_is_not_null_only_owner_sets_to_null` (`main.tex:341–344`) | `respObj_fixed_of_non_null` |
| Lemma `lemma:complete_implies_done` (`main.tex:356–358`) | `completeAt_implies_doneAt_lt` |
| Lemma `lemma:help_struct_change_implies_done` (`main.tex:369–371`) | `respObj_time_change_implies_done` |
| Lemma `lemma:copy_help_struct_implies_done` (`main.tex:381–383`) | `copyResp_implies_done` |
| Lemma `lemma:non_null_help_struct_response` (`main.tex:412–415`) | `state_change_implies_done` |
| Definition: Wait-freedom (`main.tex:433–435`) | `Cslib.Distributed.ConcurrentObjects.ProgressSystem.IsWaitFree` |
| Lemma `lemma:not_done_implies_help_struct_fixed` (`main.tex:439–441`) | `not_done_implies_respObj_fixed` |
| Lemma `lemma:if_observed_done_wont_try_to_do` (`main.tex:453–456`) | `if_observed_done_wont_try_to_do` |
| Definition `def:stuck` (`main.tex:479–481`) | `StuckOps` |
| Definition `def:omin` (`main.tex:483–485`) | `IsMinStuckOp` |
| Observation `observation:stuck_implies_not_done` (`main.tex:493–495`) | `stuck_implies_not_done` |
| Claim `claim:stuck_implies_done` & subclaims `claim:o_help_struct_fixed`, `claim:always_trytodo`, `claim:eventually_no_other_ops`, `claim:g_r_cas_true_implies_done` (`main.tex:505–592`) | `o_help_struct_fixed`, `always_trytodo`, `eventually_no_other_ops`, `g_r_cas_true_implies_done`, `stuck_implies_done_of_announce_stable` |
| Definition `def:less_than_omin` (`main.tex:596–598`) | `OpsBelow` |
| Observation `observation:crash_and_done` (`main.tex:603–605`) | `opsBelow_eventually_inactive` |
| Claim `claim:o_min_always` & subclaims `claim:all_in_o_get_out`, `claim:o_min_writes` (`main.tex:607–692`) | `all_in_o_get_out`, `o_min_writes`, `o_min_eventually_always_in_announce` |
| Theorem `theorem:wait_free` (`main.tex:471–473`) | `trace_wait_free`, `universalSystem_isWaitFree` |
| Lemma `lemma:done_implies_help_struct_form` (`main.tex:705–707`) | `done_implies_respObj_ne_null` |
| Lemma `lemma:double_execution_implies_concurrent` (`main.tex:718–726`) | `double_execution_implies_concurrent` |
| Lemma `lemma:sequence_is_unique` (`main.tex:758–762`) | `linStepsUpTo`, `stateCASSucc_seq_unique` |
| Lemma `lemma:linearized_once_implies_never_again` (`main.tex:821–823`) | `linearized_once_implies_never_again` |
| Corollary `corollary:linearized_at_most_once` (`main.tex:837–839`) | `linearized_at_most_once` |
| Lemma `lemma:complete_implies_linearized` (`main.tex:841–843`) | `complete_implies_linearized` |
| Corollary `corollary:complete_implies_linearized_exactly_once` (`main.tex:857–859`) | `complete_implies_linearized_exactly_once` |
| Lemma `lemma:response_is_from_linearization` (`main.tex:861–866`) | `response_is_from_linearization` |
| Theorem `theorem:linearizable` (`main.tex:880–882`) | `trace_linearizable`, `universalSystem_isLinearizable` |

## Modeling Remarks

* **Algorithm 1 control-flow reconstruction**: The LaTeX source (`main.tex`) references all 14 lines of Algorithm 1 via `\cref{line:...}` across Sections 3–6, while omitting the boxed algorithm float itself. Each of the 13 non-idle constructors of `ProcPhase` plus `invokeRel` (`line:op_start`) corresponds 1-to-1 to the exact line semantics specified by the Section 3 walkthrough and Sections 4–6 proofs, including the `>` timestamp comparator in `line:g_a_gcas` (`cur.time > t`, keeping the smallest announced timestamp as established in Sections 1, 3, and 5).
* **Discrete trace indexing**: Execution traces `Trace` use 0-based step indices where step `k` transitions `states k` to `states (k + 1)` (with optional stuttering `steps k = none`), unifying finite reachability (`Trace.exists_of_reachable`) and infinite schedules (`Trace.exists_of_infiniteExec`) without arithmetic subtraction.
