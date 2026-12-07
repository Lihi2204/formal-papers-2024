# Proof Theory and Decision Procedures for Deontic STIT Logics (`arXiv:2402.03148v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-checked Lean 4 formalization of Tim S. Lyon and Kees van Berkel, *Proof Theory and Decision Procedures for Deontic STIT Logics* (`arXiv:2402.03148v2`).

## Source & Attribution

- **Title**: *Proof Theory and Decision Procedures for Deontic STIT Logics*
- **Author(s)**: Tim S. Lyon, Kees van Berkel
- **Copyright**: Copyright © 2024 Tim S. Lyon, Kees van Berkel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03148 (`arXiv:2402.03148v2`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, lemma, theorem, corollary, algorithm, example, and diagrammed construction in `arXiv:2402.03148v2` (`main.tex` including `logical-preliminaries.tex`, `calculi.tex`, `proofsearch_new.tex`, and `application.tex`) is formalized inside `namespace Papers.arxiv_2402_03148` and exported via `Papers/arxiv_2402_03148.lean`.

Two local discrepancies in the literal formulation of `alg:ProveDSk-logical` and the saturation conditions (`proofsearch_new.tex:435–470, 607–626, 749–756, 782–808`) are refuted via explicit counterexamples (`litProve_nonterminating` and `litCounter_falsifies_truth_lemma`) and resolved via sharp active-unblocked saturation repairs (`IsRepStable` and `proveRepaired`), preserving all main results (Theorem 23 / `thm:correctness-prove`, Lemma 25 / `lem:termination-label-intro`, Theorem 26 / `thm:termination-prove`, Corollary 27 / `cor:fmp`, and Theorem 7 / `thm:completness-gtdsn`); see [Formalization Notes](#formalization-notes).

## Module Overview

- [`Papers/arxiv_2402_03148.lean`](Papers/arxiv_2402_03148/): Root umbrella re-exporting all 14 modules.
- [`Semantics.lean`](Papers/arxiv_2402_03148/Semantics.lean): Language $\mathcal{L}_n$ in negation normal form (`Formula`), $\mathsf{DS}_n^k$-frames and models (`DSFrame`, `DSModel`), satisfaction (`Satisfies`), validity (`DSValid`), and the two-agent Jade/Kai cycling example (`fig:model-example`).
- [`Sequent.lean`](Papers/arxiv_2402_03148/Sequent.lean): Labeled sequents (`Sequent`), label substitution (`Sequent.subst`), $R^i$-path equivalence relations (`RiPath`), sequent semantics (`SatSeq`, `ValidSeq`), and sequent graphs (`SequentGraph`).
- [`Calculus.lean`](Papers/arxiv_2402_03148/Calculus.lean): Labeled sequent calculi $\mathsf{G3DS}_n^k$ (`Derives`, `Provable`), soundness (`derives_sound`, `provable_sound`), generalized initial sequents (`derives_generalized_id`), height-preserving $\mathsf{Wk}$ and $\mathsf{Sub}$ admissibility (`derives_wk_hp`, `derives_sub_hp`), and the Ought-implies-Can derivation (`ought_implies_can_derivable`).
- [`CutElim.lean`](Papers/arxiv_2402_03148/CutElim.lean): Height-preserving invertibility of all rules of $\mathsf{G3DS}_n^k$ and syntactic cut admissibility (`cut_admissible`, `provable_cut`).
- [`AdmissibleRules.lean`](Papers/arxiv_2402_03148/AdmissibleRules.lean): Admissibility of $\mathsf{Sym}$, $\mathsf{Trans}$, $[i]_{lc}$, $\Box_{lc}$, $\langle i\rangle_{lc}$, and $\otimes_{i,lc}$ (`fig:admiss-rules-for-proof-search`, Lemma 13 / `lem:admissible-rules`).
- [`ProofSearchDefs.lean`](Papers/arxiv_2402_03148/ProofSearchDefs.lean): Proof-search threads (`Thread`), $\mathsf{IOA}^{\mathcal{T}}$-tuples (`IsIoaTuple`, `IoaTupleSatisfied`, `IoaSequentSatisfied`), and $\mathtt{IoaOp}$ (`ioaOp`, `ioaOp_satisfied`).
- [`GenTreeBlocking.lean`](Papers/arxiv_2402_03148/GenTreeBlocking.lean): Generation trees (`GenTree`, `Thread.genTree`, `Thread.genTree_invariants`), direct and indirect blocking (`DirectlyBlocked`, `IndirectlyBlocked`, `Blocked`, `Unblocked`), literal saturation (`IsStable`), and repaired active-unblocked saturation (`IsActiveUnblocked`, `EligibleAgBoxTarget`, `IsRepStable`).
- [`StabilityModel.lean`](Papers/arxiv_2402_03148/StabilityModel.lean): Stability models (`stabilityFrame`, `stabilityModel`, `litStabilityModel`, `repStabilityModel`), $R^i$-path reachability (`stability_riPath_rel`), and the repaired Truth Lemma (`stability_truth_lemma`).
- [`ProofSearchDecidable.lean`](Papers/arxiv_2402_03148/ProofSearchDecidable.lean): Computable decision procedures for generation-tree ancestors, $R^i$-components, blocking, and `IsRepStable` (`decideRepStable`).
- [`ProofSearchTermination.lean`](Papers/arxiv_2402_03148/ProofSearchTermination.lean): Subformula closure (`Formula.subformulas`), label-introduction bounds (`SearchState.label_intro_bounds`), and well-founded decreasing measure (`SearchState.measure`) on `SearchState`.
- [`ProofSearch.lean`](Papers/arxiv_2402_03148/ProofSearch.lean): Repaired terminating decision procedure `proveRepaired` (`proveStateCert`), correctness (`proveRepaired_true_provable`, `proveRepaired_true_valid`, `proveRepaired_false_countermodel`, `proveRepaired_false_invalid`), decidability (`decidableDSValid`), finite model property (`ds_finite_model_property`), and completeness of $\mathsf{G3DS}_n^k$ (`gtdsnk_complete`, `provable_singleton_iff_dsValid`).
- [`LiteralErrata.lean`](Papers/arxiv_2402_03148/LiteralErrata.lean): Unguarded proof-search loop (`unguardedLoop_unbounded`, `fig:loop`) and counterexample `litCounter_falsifies_truth_lemma` to the literal Truth Lemma in Theorem 23 / `thm:correctness-prove` (ii).
- [`LitProveNonTerm.lean`](Papers/arxiv_2402_03148/LitProveNonTerm.lean): Faithful transition system `LitProveStep` for literal `alg:ProveDSk-logical` and proof `litProve_nonterminating` that literal $\mathtt{Prove}_2^0$ diverges on $\Diamond[0]p \lor \Diamond[1]q$.
- [`Applications.lean`](Papers/arxiv_2402_03148/Applications.lean): Section 5 normative reasoning applications: Duty Checking (`dutyCountermodel`, `dutyQueryFormula_not_valid`, `dutyStrengthened_derivable`, `trafficViolationModel_satisfies`), Compliance Checking (`complianceModel`, `compliance_not_valid`), and Joint Fulfillment Checking (`jointFulfillmentCore_derivable`, `jointFulfillmentFull_derivable`, `jointFulfillmentFull_unsatisfiable`).

## Source Correspondence

| Source label (`file:line`) | Lean declaration(s) |
| :--- | :--- |
| `def:language` (`logical-preliminaries.tex:27-33`) | `Formula`, `Formula.neg`, `Formula.imp`, `Formula.iff`, `Formula.top`, `Formula.bot`, `Formula.complexity` (`Semantics.lean`) |
| `def:frames-models` (`logical-preliminaries.tex:66-84`) | `DSFrame`, `DSModel` (`Semantics.lean`) |
| `def:semantics` (`logical-preliminaries.tex:104-131`) | `Satisfies`, `DSValid` (`Semantics.lean`) |
| `fig:model-example` (`logical-preliminaries.tex:152-229`) | `cyclingExampleFrame`, `cyclingExampleModel` (`Semantics.lean`) |
| `def:language_seq` (`calculi.tex:10-11`) | `Sequent`, `Sequent.labels`, `Sequent.restrict`, `Sequent.subst` (`Sequent.lean`) |
| `fig:calculus` (`calculi.tex:39-177`) | `Derives`, `Provable` (`Calculus.lean`) |
| Example Ought-implies-Can (`calculi.tex:185-210`) | `ought_implies_can_derivable` (`Calculus.lean`) |
| `def:sequent-semantics-dsn` (`calculi.tex:222-238`) | `SatSeq`, `ValidSeq` (`Sequent.lean`) |
| `fig:structural-rules` (`calculi.tex:262-290`) | `derives_sub_hp`, `derives_wk_hp` (`Calculus.lean`), `cut_admissible` (`CutElim.lean`) |
| Theorem 7 / `thm:gtdsnk-properties` item 1 (`calculi.tex:298`) | `derives_generalized_id`, `provable_generalized_id` (`Calculus.lean`) |
| Theorem 7 / `thm:gtdsnk-properties` item 2 (`calculi.tex:302`) | `derives_sub_hp`, `derives_wk_hp`, `provable_sub`, `provable_wk` (`Calculus.lean`) |
| Theorem 7 / `thm:gtdsnk-properties` item 3 (`calculi.tex:304`) | `derives_conR_inv_left_hp`, `derives_conR_inv_right_hp`, `derives_disR_inv_hp`, `derives_boxR_inv_hp`, `derives_agBoxR_inv_hp`, `derives_oughtR_inv_hp`, `derives_*_inv_hp` (`CutElim.lean`) |
| Theorem 7 / `thm:gtdsnk-properties` item 4 (`calculi.tex:306`) | `cut_admissible`, `provable_cut` (`CutElim.lean`) |
| Theorem 7 / `thm:gtdsnk-properties` item 5 / `thm:soundness-gtdsn` (`calculi.tex:308`) | `derives_sound`, `provable_sound` (`Calculus.lean`) |
| Theorem 7 / `thm:gtdsnk-properties` item 6 / `thm:completness-gtdsn` (`calculi.tex:310`) | `gtdsnk_complete`, `provable_singleton_iff_dsValid` (`ProofSearch.lean`) |
| `def:Ri-path` (`proofsearch_new.tex:18-19`) | `RiStep`, `RiPath` (`Sequent.lean`) |
| Lemma 9 / `lem:ripath-equiv-rel` (`proofsearch_new.tex:23-25`) | `riPath_refl`, `riPath_symm`, `riPath_trans` (`Sequent.lean`) |
| `def:thread` (`proofsearch_new.tex:35-47`) | `ThreadKind`, `NonGenStep`, `ThreadStep`, `Thread`, `Thread.height` (`ProofSearchDefs.lean`) |
| `def:ioa-terminology-operation` (`proofsearch_new.tex:59-70`) | `IsIoaLabel`, `IsIoaTuple`, `IoaTupleSatisfied`, `IoaSequentSatisfied`, `ioaOp` (`ProofSearchDefs.lean`) |
| Lemma 12 / `lem:IOA-sat` (`proofsearch_new.tex:84-87`) | `ioaOp_satisfied` (`ProofSearchDefs.lean`) |
| `fig:admiss-rules-for-proof-search` & Lemma 13 / `lem:admissible-rules` (`proofsearch_new.tex:108-166`) | `provable_stitsym`, `provable_stittrans`, `provable_stitlc`, `provable_settlc`, `provable_stitdialc`, `provable_oilc` (`AdmissibleRules.lean`) |
| `def:generation-tree` & Lemma 15 / `lem:gen-tree-is-tree` (`proofsearch_new.tex:378-402`) | `GenTree`, `Thread.genTree`, `Thread.genTree_invariants` (`GenTreeBlocking.lean`) |
| `def:blocking` & `rmk:ioat-label-unblocked` (`proofsearch_new.tex:419-428`) | `DirectlyBlockedBy`, `DirectlyBlocked`, `IndirectlyBlocked`, `Blocked`, `Unblocked` (`GenTreeBlocking.lean`) |
| Saturation Conditions & `alg:ProveDSk-logical` (`proofsearch_new.tex:435-628`) | `IsStable`, `IsRepStable` (`GenTreeBlocking.lean`), `LitProveStep`, `litProve_nonterminating` (`LitProveNonTerm.lean`), `proveStateCert`, `proveRepaired` (`ProofSearch.lean`) |
| `def:stability-model` (`proofsearch_new.tex:633-645`) | `stabilityWorlds`, `stabilitySRel`, `stabilityRel`, `stabilityIdeal`, `stabilityVal`, `litStabilityModel`, `repStabilityModel` (`StabilityModel.lean`) |
| Lemma 21 / `lem:reacability-is-equiv-rel` (`proofsearch_new.tex:648-649`) | `stability_riPath_rel` (`StabilityModel.lean`) |
| Lemma 22 / `lem:stability-model-is-DSn` (`proofsearch_new.tex:660-662`) | `stabilityFrame`, `stabilityModel`, `litStabilityFrame`, `repStabilityFrame` (`StabilityModel.lean`) |
| Theorem 23 / `thm:correctness-prove` (`proofsearch_new.tex:704-712`) | `litCounter_falsifies_truth_lemma` (`LiteralErrata.lean`), `stability_truth_lemma` (`StabilityModel.lean`), `proveRepaired_true_provable`, `proveRepaired_true_valid`, `proveRepaired_false_countermodel`, `proveRepaired_false_invalid`, `proveRepaired_eq_true_iff_dsValid` (`ProofSearch.lean`) |
| `def:subformula` (`proofsearch_new.tex:768-778`) | `Formula.subformulas` (`Semantics.lean`), `Formula.subformulaList` (`ProofSearch.lean`) |
| Lemma 25 / `lem:termination-label-intro` (`proofsearch_new.tex:782-796`) | `litProve_nonterminating` (`LitProveNonTerm.lean`), `SearchState.label_intro_bounds` (`ProofSearchTermination.lean`) |
| Theorem 26 / `thm:termination-prove` (`proofsearch_new.tex:807-808`) | `litProve_nonterminating` (`LitProveNonTerm.lean`), `SearchState.measure`, `proveStateCert`, `proveRepaired` (`ProofSearchTermination.lean`, `ProofSearch.lean`) |
| Corollary 27 / `cor:fmp` (`proofsearch_new.tex:815-817`) | `decidableDSValid`, `ds_finite_model_property` (`ProofSearch.lean`) |
| `fig:loop` & Sequent Graph (`proofsearch_new.tex:822-914`) | `SequentGraph`, `Sequent.toGraph` (`Sequent.lean`), `loopFormula`, `unguardedLoopThread`, `unguardedLoop_unbounded` (`LiteralErrata.lean`) |
| Section 5.1 Duty Checking & `fig:countermodel_1` (`application.tex:27-160`) | `dutyCountermodel`, `dutyCountermodel_not_satisfies`, `dutyQueryFormula_not_valid`, `dutyQueryFormula_not_provable`, `dutyStrengthened_derivable`, `dutyStrengthened_valid`, `trafficViolationModel_satisfies` (`Applications.lean`) |
| Section 5.2 Compliance Checking (`application.tex:164-187`) | `complianceModel`, `complianceModel_not_satisfies`, `compliance_not_valid`, `compliance_not_provable` (`Applications.lean`) |
| Section 5.3 Joint Fulfillment Checking (`application.tex:193-278`) | `jointFulfillmentCore_derivable`, `jointFulfillmentFull_derivable`, `jointFulfillmentCore_unsatisfiable`, `jointFulfillmentFull_unsatisfiable` (`Applications.lean`) |

## Formalization Notes

This section records two local statement discrepancies and two minor source-text conventions/typos identified while formalizing Tim S. Lyon and Kees van Berkel, *Proof Theory and Decision Procedures for Deontic STIT Logics* (`arXiv:2402.03148v2`), together with machine-checked counterexamples and sharp repairs that preserve all main theorems (Theorem 23 / `thm:correctness-prove`, Lemma 25 / `lem:termination-label-intro`, Theorem 26 / `thm:termination-prove`, Corollary 27 / `cor:fmp`, and Theorem 7 / `thm:completness-gtdsn`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Non-Termination of Literal `Prove_n^k` on Unanchored `Ioa^T`-Labels and Blocked Anchors

- **Source location**: `proofsearch_new.tex:607–626` (`alg:ProveDSk-logical` / `alg:with-loop-check`, lines 51–60), `proofsearch_new.tex:782–796` (Lemma 25 / `lem:termination-label-intro`, claims 4–5), and `proofsearch_new.tex:807–808` (Theorem 26 / `thm:termination-prove`).
- **Discrepancy**:
  1. In `alg:with-loop-check` lines 51–57 (`proofsearch_new.tex:607–620`), when $w : [i]\phi \in \Gamma$ with $w$ unblocked in $G_\Lambda^{\mathcal{T}}$, the algorithm branches on whether $w$ is an $\mathsf{IOA}^{\mathcal{T}}$-label:
     - If $w$ is an $\mathsf{IOA}^{\mathcal{T}}$-label introduced with $R_{[i]}vw \in \mathcal{R}$ (`proofsearch_new.tex:614–619`), it applies $[i]_{lc}$ to attach a fresh child $z$ to $v$ without checking whether the anchor $v$ is itself blocked in $G_\Lambda^{\mathcal{T}}$.
     - Even when $v$ is blocked in $G_\Lambda^{\mathcal{T}}$, its $\mathsf{IOA}^{\mathcal{T}}$-child $w$ lies outside $G_\Lambda^{\mathcal{T}}$ and hence remains unblocked (`rmk:ioat-label-unblocked`, `proofsearch_new.tex:427–428`), so $[i]_{lc}$ continues attaching children to blocked anchors $v$.
  2. In `alg:with-loop-check` lines 58–60 (`proofsearch_new.tex:622–626`), $\mathtt{IoaOp}(\Lambda)$ quantifies over *all* $n$-tuples $(w_1, \ldots, w_n)$ of non-$\mathsf{IOA}^{\mathcal{T}}$-labels in $\mathrm{Lab}(\Lambda)$, including labels that are already blocked in $G_\Lambda^{\mathcal{T}}$. Each fresh child added by $[i]$ or $[i]_{lc}$ forms new tuples with existing labels, triggering fresh $\mathsf{IOA}^{\mathcal{T}}$-labels whose own $[i]$-formulae re-trigger $[i]_{lc}$ indefinitely.
- **Machine-checked counterexample**:
  - `Papers.arxiv_2402_03148.LitProveStep` (`Papers/arxiv_2402_03148/LitProveNonTerm.lean:202`) faithfully formalizes the priority transition system of literal `alg:ProveDSk-logical`.
  - `Papers.arxiv_2402_03148.litProve_nonterminating` (`Papers/arxiv_2402_03148/LitProveNonTerm.lean:1473`) proves that on the `fig:loop` formula $\varphi_{\mathrm{loop}} := \Diamond[0]p \lor \Diamond[1]q$ with $n = 2$ and $k = 0$, literal $\mathtt{Prove}_2^0$ admits an infinite priority-respecting execution `litProve_exec` along which the number of labels, the number of $[i]_{lc}$ applications, and the number of $\mathtt{IoaOp}$ applications grow without bound, refuting literal `lem:termination-label-intro` (claims 4–5) and `thm:termination-prove`.
- **Sharp repair**:
  - Track the anchor tuple $\mathrm{anchor}(w) : \mathrm{Fin}\,n \to \mathbb{N}$ of every $\mathsf{IOA}^{\mathcal{T}}$-label $w$, and define `IsActiveUnblocked` (`Papers/arxiv_2402_03148/GenTreeBlocking.lean:656`): a non-$\mathsf{IOA}^{\mathcal{T}}$ label $w$ is active-unblocked iff $w$ is unblocked in $G_\Lambda^{\mathcal{T}}$, whereas an $\mathsf{IOA}^{\mathcal{T}}$-label $w$ is active-unblocked iff every anchor $\mathrm{anchor}(w, i)$ ($i \in \mathrm{Ag}$) is unblocked in $G_\Lambda^{\mathcal{T}}$.
  - Restrict the $[i]$ / $[i]_{lc}$ expansion rule (`SatCAgBoxRep`, `Papers/arxiv_2402_03148/GenTreeBlocking.lean:696`) to active-unblocked labels $w$, and restrict $\mathtt{IoaOp}$ (`RepIoaSatisfied`, `Papers/arxiv_2402_03148/GenTreeBlocking.lean:739`) to $n$-tuples of active-unblocked labels. Because every non-$\mathsf{IOA}^{\mathcal{T}}$ anchor is unblocked in $G_\Lambda^{\mathcal{T}}$, the number of active-unblocked non-$\mathsf{IOA}^{\mathcal{T}}$ labels is bounded by `maxTreeVerts n φ₀`, bounding both `[i]`/`[i]_lc` applications and `IoaOp` applications (`SearchState.label_intro_bounds`, `Papers/arxiv_2402_03148/ProofSearchTermination.lean:841`).

---

### 2. Indirectly Blocked `[i]`-Witnesses in the Literal Stability Truth Lemma

- **Source location**: `proofsearch_new.tex:435–470` (Saturation Conditions, specifically $\mathbf{(C_{[i]})}$ at line 450, $\mathbf{(C_{\Box})}$ at line 446, $\mathbf{(C_{\otimes_i})}$ at line 458, and $\mathbf{(C_{D2})}$ at line 460) and `proofsearch_new.tex:704–760` (Theorem 23 / `thm:correctness-prove` part (ii), specifically the $[i]\xi$ case at lines 749–756).
- **Discrepancy**:
  - In the proof of `thm:correctness-prove` (ii) (`proofsearch_new.tex:749–756`), given $u \in W^\Lambda$ (so $u$ is unblocked) with $u : [i]\xi \in \Gamma$, literal saturation $\mathbf{(C_{[i]})}$ provides a witness $v \in \mathrm{Lab}(\Lambda)$ such that $R_{[i]}uv \in \mathcal{R}$ and $v : \xi \in \Gamma$.
  - The proof splits into two cases: "(i) $v$ is a loop node or (ii) $v$ is not" (`proofsearch_new.tex:751`), assuming in case (ii) that $v$ must be unblocked (`v \in W^\Lambda`, line 755).
  - However, $v$ can be *indirectly* blocked in $G_\Lambda^{\mathcal{T}}$ (i.e., $v$ is a proper descendant of a directly blocked loop node, so $v$ is neither unblocked nor directly blocked, and therefore neither belongs to $W^\Lambda$ nor has a direct loop ancestor in $G_\Lambda^{\mathcal{T}}$), or $v$ can be an $\mathsf{IOA}^{\mathcal{T}}$-label whose anchor is blocked. Similarly, if an $\mathsf{IOA}^{\mathcal{T}}$-label with a blocked anchor witnesses $\mathbf{(C_{\Box})}$, $\mathbf{(C_{\otimes_i})}$, or $\mathbf{(C_{D2})}$, that witness is excluded from the active worlds of $M^\Lambda$.
- **Machine-checked counterexample**:
  - `Papers.arxiv_2402_03148.litCounter_falsifies_truth_lemma` (`Papers/arxiv_2402_03148/LiteralErrata.lean:1201`) constructs a valid $n = 1, k = 0$ proof-search thread `litCounterThread` from $\emptyset \Rightarrow 0 : \varphi_{\mathrm{ce}}$ (where $\varphi_{\mathrm{ce}} := \Diamond[0]\neg p \lor \Diamond[0]q \lor \Box[0]q$) to a literally stable sequent `litCounterSeq` (`litCounter_isStable`).
  - In the literal stability model `litStabilityModel` of `litCounterSeq`, the $[0]$-witness for $(1, [0]\neg p) \in \Gamma$ is an indirectly blocked descendant (`4`, a child of loop node `3` blocked by `2`), leaving no unblocked world in the choice-cell of `1` where $p$ holds. Consequently, `litStabilityModel` satisfies $[0]\neg p$ at unblocked world `1` despite $(1, [0]\neg p) \in \Gamma$, and satisfies the root formula $\varphi_{\mathrm{ce}}$ at `0` despite $(0, \varphi_{\mathrm{ce}}) \in \Gamma$.
- **Sharp repair**:
  - Require $\mathbf{(C_{\Box})}$, $\mathbf{(C_{\otimes_i})}$, and $\mathbf{(C_{D2})}$ witnesses to satisfy `IsActiveUnblocked` (`SatCBoxRep`, `SatCOiRep`, `SatCD2Rep`, `Papers/arxiv_2402_03148/GenTreeBlocking.lean:682–735`).
  - Define `EligibleAgBoxTarget` (`Papers/arxiv_2402_03148/GenTreeBlocking.lean:670`): a label $u$ is an eligible $[i]$-witness iff either `IsActiveUnblocked` holds at $u$, or $u \notin \mathsf{IOA}^{\mathcal{T}}$ is directly blocked and *not* indirectly blocked (so its unique loop ancestor in $G_\Lambda^{\mathcal{T}}$ is unblocked and therefore active-unblocked). Require $\mathbf{(C_{[i]})}$ witnesses (`SatCAgBoxRep`, `Papers/arxiv_2402_03148/GenTreeBlocking.lean:696`) to satisfy `EligibleAgBoxTarget`.
  - Under `IsRepStable` (`Papers/arxiv_2402_03148/GenTreeBlocking.lean:753`), `stability_truth_lemma` (`Papers/arxiv_2402_03148/StabilityModel.lean:331`) holds unconditionally for all formulae in $\mathcal{L}_n$, and the prioritized decision procedure `proveRepaired` (`Papers/arxiv_2402_03148/ProofSearch.lean:1080`) achieves full soundness, countermodel completeness, termination, decidability, the finite model property, and completeness of $\mathsf{G3DS}_n^k$ (`Papers/arxiv_2402_03148/ProofSearch.lean:1090–1165`).

---

### 3. Minor Source-Text Conventions and Typos

- **Agent indexing convention (`calculi.tex:8, 12, 172, 294`)**: `def:language_seq` writes `Ag = {0, 1, ..., n}` (which would have $n + 1$ elements), whereas the surrounding text, `fig:calculus`, and Theorem 7 (`thm:gtdsnk-properties`) specify `|Ag| = n`. The formalization follows `|Ag| = n` via `Fin n` (indexing agents by `0, ..., n - 1`).
- **`fig:model-example` caption typo (`logical-preliminaries.tex:152–229`)**: The caption of `fig:model-example` (the two-agent Jade/Kai cycling example) contains the typographical slip `R_{[y]}`.
