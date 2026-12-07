# Sequential Choice Functions and Stability Problems (`arXiv:2401.00748v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir I. Danilov, *"Sequential choice functions and stability problems"*
(`arXiv:2401.00748v2`), in `namespace Papers.arxiv_2401_00748`.

## Formalization Notes

- **Title**: *Sequential choice functions and stability problems*
- **Author**: Vladimir I. Danilov
- **Source**: `arXiv:2401.00748v2` (`sequent-3.tex`)

None.

## Source & Attribution

- **Title**: *Sequential choice functions and stability problems*
- **Author(s)**: Vladimir I. Danilov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.00748 (`arXiv:2401.00748v2`); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every compiled definition, lemma, proposition, theorem, corollary, proof argument, and illustrative
diagram or counterexample in `arXiv:2401.00748v2` (`sequent-3.tex`,
Sections 2–6) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms, external megatheorems, or conditional conjecture hypotheses.

Standard modeling conventions made explicit in type signatures:
- Ground sets and agent/contract types are universe-polymorphic (`Type*`), with `[Finite ...]`
  typeclass hypotheses supplied where finite maximization, finite lattice meets, or finite
  cardinality arguments are used, and extended cardinalities (`Set.encard`) used in
  `ChoiceFunction.IsCardinallyMonotone` and `ChoiceFunction.IsQuotable` (with equivalence lemmas to
  `Set.ncard` on finite types).
- Contracts in a network `Frame N E` represent agreements between agents and therefore involve at
  least two distinct participating agents (`Frame.exists_ne_participates`).
- A sequential choice function `F₁ * ⋯ * F_q` has a positive number of linear stages (`0 < q`),
  matching its replacement by a nonempty ordered family of `q` linear subagents.

## Module Structure

- `Papers/arxiv_2401_00748.lean` — Top-level umbrella exporting all modules of the formalization.
- `Papers/arxiv_2401_00748/ChoiceFunction.lean` — Section 2: Plott choice functions, consistency and
  substitution vs. path independence, Blair's revealed-preference preorder and acceptable-menu
  lattice, desirability, linear and quotable/responsive choice functions, sequential composition
  `F * G` (Proposition 1), multi-stage sequential choice functions, and fiber integration along
  `π : Y → X` (lexicographic linear orders, projection identity, Lemma 1, and Proposition 2).
- `Papers/arxiv_2401_00748/ContractNetwork.lean` — Sections 3 and 4: network frames `Frame`, Plott
  stability problems `Problem`, acceptable and blocking contracts, stable contract systems
  `StableSystem`, non-interacting worker/firm partitions, bipartite frames, and the firm-side and
  worker-side Blair orders on stable systems.
- `Papers/arxiv_2401_00748/WorkerInsertion.lean` — Sections 3 and 5: worker deletion `I(-w₀)`,
  Situations 0–2 of Gale–Shapley worker insertion, termination via strict firm-Blair improvement,
  inductive existence of stable contract systems, and the three-contract initiator-loner diagram
  example (including strict expansion of `St` upon deleting an unmatched worker).
- `Papers/arxiv_2401_00748/BipartiteLattice.lean` — Sections 4 and 5: collective firm/worker choice
  operators, Fleiner's monotone fixed-point operator and extremal stable systems, Rural Hospitals
  contract-count and unmatched-worker invariance, and the explicit Alkan–Fleiner join
  `(S ∨ T)(m) = C_m(S(m) ∪ T(m))` and lattice structure on `(St(I), ≼_M)` for linear workers and
  cardinally monotone firms.
- `Papers/arxiv_2401_00748/Disaggregation.lean` — Sections 4 and 6: single-worker two-stage
  disaggregation (`DisaggAgent`, `DisaggContract`, `Problem.disaggProblem`), Lemmas 2–4 and
  Corollary, Theorem 1 (`Problem.bijOn_proj_and_isStable_of_disaggProblem`), Theorem 2
  (`Problem.bijective_disaggPiStar`, `Problem.disaggStableEquiv`), and single-worker Proposition 3
  (`Problem.agentLe_of_disaggProblem_inl`).
- `Papers/arxiv_2401_00748/MultiDisaggregation.lean` — Sections 4 and 5: simultaneous multi-stage
  disaggregation of non-interacting workers (`MultiDisaggWorker`, `MultiDisaggContract`,
  `Problem.multiDisaggProblem`), Theorem 3 (`Problem.multiDisaggStableEquiv`,
  `Problem.linearizeSequentialWorkers`, `Problem.linearizeSequentialWorkers_stableEquiv`),
  multi-worker Proposition 3 and firm-Blair monotonicity, and preservation of firm linearity.
- `Papers/arxiv_2401_00748/SequentialReduction.lean` — Sections 4 and 5: Proposition 4 poset and
  lattice isomorphism (`Problem.multiDisaggStableOrderIso`,
  `Problem.linearizeSequentialWorkers_stableOrderIso`), transferred existence, Alkan–Fleiner join,
  and Rural Hospitals invariance for sequential workers, symmetric firm-side disaggregation
  (`Problem.linearizeSequentialFirms`), reduction to all-linear matching when one side is linear and
  the other is sequential, and the concrete intended-domain joint benchmark
  `intendedBenchmarkProblem_joint_witness`.
- `Papers/arxiv_2401_00748/DiscussionExamples.lean` — Sections 2.2 and 5: the six-element
  Chambers–Yenmez `2`-quotable non-sequential Plott choice function, the seven-contract weak-order
  diagram example (`weakOrderProblem`) with four stable systems where `S̄ = S_l ∨ S_r` is not
  contained in `S_l ∪ S_r` and differs from `C_M(S_l ∪ S_r)`, the two-agent quota-`2` simultaneous
  cloning counterexample (`simulCloneProblem`), and the counterexample (`firmNonQuotableDisagg`)
  where a modified firm avatar ceases to be quotable or sequential.

## Summary of Main Source Results

| Source item (`sequent-3.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2.1, Eq. (1) (Plott iff path-independent) | `ChoiceFunction.isPlott_iff_isPathIndependent` |
| Section 2.1, Eq. (2) (Blair order & acceptable-menu lattice) | `ChoiceFunction.AcceptableMenu.instPartialOrder`, `ChoiceFunction.AcceptableMenu.instSemilatticeSup`, `ChoiceFunction.AcceptableMenu.instLattice` |
| Section 2.2, Proposition 1 (`F * G` is Plott) | `ChoiceFunction.IsPlott.seq`, `ChoiceFunction.IsPlott.seqFin` |
| Section 2.2, Definition & quota properties of sequential CFs | `ChoiceFunction.IsSequential`, `ChoiceFunction.IsSequentialWithQuota.isQuotable`, `ChoiceFunction.IsPlott.isLinear_of_isQuotable_one`, `ChoiceFunction.IsQuotable.seq` |
| Section 2.3, Example (lexicographic linear integral) | `ChoiceFunction.integrate_ofLinearOrder_eq`, `ChoiceFunction.IsLinear.integrate` |
| Section 2.3, Eq. (5) (`π(D(B)) = C(π(B))`) | `ChoiceFunction.image_integrate_eq`, `ChoiceFunction.bijOn_integrate`, `ChoiceFunction.IsCardinallyMonotone.integrate` |
| Section 2.3, Lemma 1 | `ChoiceFunction.integrate_eq_self_iff` |
| Section 2.3, Proposition 2 (`D` is Plott) | `ChoiceFunction.IsPlott.integrate` |
| Section 3, Definition of stability & inductive worker insertion | `Problem.IsStable`, `Problem.insertWorker`, `Problem.firmLe_insertWorker`, `Problem.nonempty_stableSystem_of_bipartite`, `lonerProblem_insertWorker_r_trace_and_loner` |
| Section 4, Theorem 1 | `Problem.bijOn_proj_and_isStable_of_disaggProblem` |
| Section 4, Theorem 2 | `Problem.bijective_disaggPiStar`, `Problem.disaggStableEquiv` |
| Section 4, Theorem 3 | `multiAgentFirmEquiv`, `ncard_multiAgentWorkerFiber`, `Problem.choice_multiDisaggProblem_inr`, `Problem.multiDisaggStableEquiv`, `Problem.linearizeSequentialWorkers_stableEquiv` |
| Section 4, Proposition 3 | `Problem.agentLe_of_disaggProblem_inl`, `Problem.agentLe_of_multiDisaggProblem_inl`, `Problem.monotone_multiDisaggStableEquiv` |
| Section 4, Proposition 4 | `Problem.multiDisaggStableOrderIso`, `Problem.linearizeSequentialWorkers_stableOrderIso`, `StableSystem.linearizeSequentialWorkers_stableOrderIso_map_sup` |
| Section 5, Weak-order diagram & cloning/quotability counterexamples | `weakOrderProblem_isStable_iff`, `isLUB_weakLeftSystem_weakRightSystem`, `not_weakTopContracts_subset_union`, `weakTopContracts_ne_firmJoinContracts`, `not_isStable_image_simulCloneProj`, `not_isQuotable_modifiedFirmAvatar`, `not_isSequential_modifiedFirmAvatar` |
| Section 5, All-linear reduction & firm-side symmetry | `Problem.linearizeSequentialWorkers_isLinearAgent`, `Problem.linearizeSequentialFirms`, `Problem.linearizeSequentialFirms_stableEquiv`, `Problem.linearizeSequentialFirms_isLinearAgent` |
| Section 6, Lemmas 2, 3, 4 & Corollary | `Problem.isAcceptableFor_disaggProblem_inl_iff`, `Problem.isAcceptableFor_disaggProblem_inr_iff`, `Problem.disagg_stage_one_choice_union_singleton_eq`, `Problem.disagg_stage_menus_eq` |
