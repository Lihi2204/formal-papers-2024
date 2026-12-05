# Formalization of `arXiv:2412.00459`

This directory contains a Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Fatemeh Shirmohammadzadeh Maleki, *Natural Deduction systems for some weak Subintuitionistic Logics* (`arXiv:2412.00459` / `arXiv:2412.00459v1`). It formalizes Section 2 (Hilbert systems, the Weak Deduction Theorem, and bounded distributive lattice algebraic models), all 17 Section 3 equivalence theorems (incorporating four repaired clerical discrepancies), and Section 4 normalization, canonical forms, and the disjunction property for `WFI` and `F` (Theorems 4.12 and 4.13), while formally refuting Section 4 normalization Theorems 4.5–4.11 (`WF`, `WF_N`, `WF_{N_2}`, `WF\widehat{C}`, `WF\widehat{D}`, `WFC`, and `WFD`) under Definition 4.1; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Natural Deduction systems for some weak Subintuitionistic Logics*
- **Author(s)**: Fatemeh Shirmohammadzadeh Maleki
- **Copyright**: Copyright © 2024 Fatemeh Shirmohammadzadeh Maleki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00459 (`arXiv:2412.00459`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under the literal definition of normality in Definition 4.1 (`Final-natural_deduction.tex:788–790`, `NatDedDeriv.IsNormal`), normalization fails for every logic lacking the transitive implication rule $(\to_{tr} I)$ — even for closed theorems ($\Gamma = \varnothing$) and over countably infinite alphabets `[Countable P] [Infinite P]` (`standing_hypotheses_nonvacuous` witnesses joint satisfiability on `ℕ`). Each theorem below is formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [Errata.lean](Papers/arxiv_2412_00459/Errata.lean) and detailed in [Formalization Notes](#formalization-notes):

- **Theorem 4.5 (`Final-natural_deduction.tex:819`, `arXiv:2412.00459v1`) — Normalization for `WF`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WF` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WF`, `Papers.arxiv_2412_00459.not_normalizable_WF_of_nonempty`).
- **Theorem 4.6 (`Final-natural_deduction.tex:872`, `arXiv:2412.00459v1`) — Normalization for `WF_N`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WFN` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WFN`, `Papers.arxiv_2412_00459.not_normalizable_WFN_of_nonempty`).
- **Theorem 4.7 (`Final-natural_deduction.tex:965`, `arXiv:2412.00459v1`) — Normalization for `WF_{N_2}`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WFN2` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WFN2`, `Papers.arxiv_2412_00459.not_normalizable_WFN2_of_nonempty`).
- **Theorem 4.8 (`Final-natural_deduction.tex:975`, `arXiv:2412.00459v1`) — Normalization for `WF\widehat{C}`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WFHatC` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WFHatC`, `Papers.arxiv_2412_00459.not_normalizable_WFHatC_of_nonempty`).
- **Theorem 4.9 (`Final-natural_deduction.tex:1017`, `arXiv:2412.00459v1`) — Normalization for `WF\widehat{D}`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WFHatD` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WFHatD`, `Papers.arxiv_2412_00459.not_normalizable_WFHatD_of_nonempty`).
- **Theorem 4.10 (`Final-natural_deduction.tex:1026`, `arXiv:2412.00459v1`) — Normalization for `WFC`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WFC` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WFC`, `Papers.arxiv_2412_00459.not_normalizable_WFC_of_nonempty`).
- **Theorem 4.11 (`Final-natural_deduction.tex:1102`, `arXiv:2412.00459v1`) — Normalization for `WFD`**: refuted by `Papers.arxiv_2412_00459.not_normalizable_WFD` (and `Papers.arxiv_2412_00459.not_closed_normalizable_WFD`, `Papers.arxiv_2412_00459.not_normalizable_WFD_of_nonempty`).

Downstream results not formalized (depend on refuted Theorems 4.5–4.11): None (Section 5 contains no theorems depending on Theorems 4.5–4.11; Theorems 4.12 and 4.13 for `WFI` and `F` hold unconditionally and are formalized in `Normalization.lean`).

## Modules and Mathematical Overview

All Lean declarations reside strictly inside `namespace Papers.arxiv_2412_00459`, are universe-polymorphic over the propositional variable type `P : Type u`, reuse the canonical syntax carrier `IntFormula` from `PaperLib.Logic.Intuitionistic.Lindenbaum`, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2412_00459.lean`](Papers/arxiv_2412_00459/): Root module exporting all six submodules.
- [`Hilbert.lean`](Papers/arxiv_2412_00459/Hilbert.lean) *(Section 2)*: Extension principles `ExtPrinciple`, the nine Hilbert systems (`extWF`–`extF`), assumption-tracking derivations `HilbertDeriv`, Weak Deduction Theorems (`hilbertProves_singleton_iff`, `hilbertProves_setOf_mem_cons_iff`, `hilbertProves_pair_iff`, `HilbertProves.orElim`), and bounded distributive lattice semantics `WFModel` with concrete finite separating models (`boolWFModel`, `orderWFModel`, `dualOrderWFModel`, `fin3NonTransWFModel`, `fin3SepN2WFModel`).
- [`NatDed.lean`](Papers/arxiv_2412_00459/NatDed.lean) *(Sections 3 & 4 definitions)*: The nine natural deduction calculi `SubintLogic` / `NatDedDeriv`, capture-avoiding assumption substitution `NatDedDeriv.subst`, Boolean soundness and syntactic consistency (`not_natDedClosed_bot`), and proof-theoretic invariants (`IsAssumptionOrNonOrElim`, `IsNormal`, `cutFormulas`, `logicalDepth`, `formulaRank`, `cutRank`, `cutRank_subst_le`).
- [`Segments.lean`](Papers/arxiv_2412_00459/Segments.lean) *(Section 4, Definition 4.4)*: Tree-position formula occurrences `NatDedDeriv.Occurrence`, positional minor-premise predicates (`IsMinorPremiseOf`, `IsMinorPremiseIn`), and `NatDedDeriv.IsSegment` with duplicated-subtree unit checks.
- [`Equivalence.lean`](Papers/arxiv_2412_00459/Equivalence.lean) *(Section 3)*: Extension-set map `SubintLogic.extSet`, derived natural deduction rules, unified equivalence (`natDedProves_iff_hilbertProves`, `natDedClosed_iff_hilbertClosed`), and all 17 explicit Section 3 equivalence theorems (Theorems 3.3–3.19).
- [`Normalization.lean`](Papers/arxiv_2412_00459/Normalization.lean) *(Section 4 positive theorems)*: Proof that closed normal derivations contain no `impElim` (`NatDedDeriv.not_isAssumptionOrNonOrElim_of_empty`, `IsNormal.noImpElim`), constructive normalizer `NatDedDeriv.normalize` for `L.hasImpTr = true`, normalization Theorems 4.12 (`NatDedProves.exists_normal_of_WFI`) and 4.13 (`NatDedProves.exists_normal_of_F`), closed conjunction inversion, and the disjunction property (`NatDedClosed.disjunction_property_WFI`, `NatDedClosed.disjunction_property_F`).
- [`Errata.lean`](Papers/arxiv_2412_00459/Errata.lean) *(Section 3 errata & Section 4 refutations)*: Counterexamples for the four clerical Section 3 discrepancies (`not_consistent_natDedLitOrDeriv`, `not_hilbert_to_natDedLitN`, `not_hilbert_to_natDedLitN2`, `not_natDedProves_WFN2_to_hilbertProves_WFN`, `not_natDedProves_WFC_to_hilbertProves_WFD`), standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`), and the standard-Lean-axiom refutations of Section 4 normalization for all seven logics lacking $(\to_{tr} I)$.
- [Formalization Notes](#formalization-notes): Detailed log of the four repaired clerical discrepancies and the seven refuted Section 4 normalization claims.

## Verification

Build the formalization with:

```bash
lake build
```

## Formalization Notes

This document records the compiled-source statement discrepancies identified and formally verified during the Lean 4 formalization of Fatemeh Shirmohammadzadeh Maleki, *Natural Deduction systems for some weak Subintuitionistic Logics* (`Final-natural_deduction.tex`, `arXiv:2412.00459v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### A. Clerical Discrepancies (Repaired in the Formalization)

### 1. Disjunction introduction conclusion in Figure 2
- **Compiled source**: Figure 2 (`Final-natural_deduction.tex:222`, `arXiv:2412.00459v1`).
- **Discrepancy**: The rule schema $(\vee I)_i$ ($i \in \{1, 2\}$) prints $A_1 \wedge A_2$ below the inference line instead of $A_1 \vee A_2$.
- **Formal counterexample**: Under the literal printed rule (`Papers.arxiv_2412_00459.NatDedLitOrDeriv`), falsum $\bot$ is derivable from no assumptions (`Papers.arxiv_2412_00459.not_consistent_natDedLitOrDeriv`), refuting consistency.
- **Repair**: `NatDedDeriv.orIntroLeft` and `NatDedDeriv.orIntroRight` (`NatDed.lean`) use the intended disjunction `A.or B`.

### 2. Omitted discharged assumptions in $(\to_N I)$ and $(\to_{N_2} I)$
- **Compiled source**: `Final-natural_deduction.tex:486–510`, proof line `534`, and `543–559` (`arXiv:2412.00459v1`).
- **Discrepancy**:
  - The rule display for $(\to_N I)$ (`lines 486–510`) prints only $[D]$ above $\mathcal{D}_1$ and $[B]$ above $\mathcal{D}_3$ (and proof line `534` similarly writes $D \vdash B$ and $B \vdash D$), whereas the accompanying side condition (`line 512`) permits assumptions from $\{A, B, C, D\}$ and the derivation of rule $N$ in Theorem 3.5 (`lines 521–523`) discharges both $[A, D]$ in $\mathcal{D}_1$ and $[C, B]$ in $\mathcal{D}_3$.
  - Analogously, the rule display for $(\to_{N_2} I)$ (`lines 543–559`) prints only $[B]$ above $\mathcal{D}_1$, whereas `line 560` permits assumptions from $\{C, B\}$ and deriving rule $N_2$ discharges $[C, B]$ in $\mathcal{D}_1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_00459.NatDedLitNDeriv` is algebraically sound in the 4-element bounded distributive lattice model `orderWFModel` (`Papers.arxiv_2412_00459.natDedLitNDeriv_le_eval`), whereas `HilbertClosed extWFN` proves $(p \to q) \to (p \to p \wedge q)$ (`Papers.arxiv_2412_00459.not_hilbert_to_natDedLitN` for $p \ne q$).
  - `Papers.arxiv_2412_00459.NatDedLitN2Deriv` is algebraically sound in `orderWFModel` (`Papers.arxiv_2412_00459.natDedLitN2Deriv_le_eval`), whereas `HilbertClosed extWFN2` proves $(\top \to p) \to (q \to p \wedge q)$ (`Papers.arxiv_2412_00459.not_hilbert_to_natDedLitN2` for $p \ne q$).
- **Repair**: `NatDedDeriv.impIntroN` permits $\Delta_1 \subseteq \{A, D\}$ and $\Delta_3 \subseteq \{C, B\}$, and `NatDedDeriv.impIntroN2` permits $\Delta_1 \subseteq \{C, B\}$ (`NatDed.lean`), recovering Theorems 3.5, 3.6, 3.7, and 3.8 (`Equivalence.lean`).

### 3. Target logic in Subsection 3.3 converse equivalence theorem (Theorem 3.8)
- **Compiled source**: `Final-natural_deduction.tex:573` (`arXiv:2412.00459v1`).
- **Discrepancy**: The converse theorem prints $\Gamma \vdash_{N\!{\sf WF_{N_2}}} A \implies \Gamma \vdash_{H{\sf WF_N}} A$ instead of $\Gamma \vdash_{H{\sf WF_{N_2}}} A$.
- **Formal counterexample**: For pairwise distinct atoms $p, q, r$, $(p \to q) \to ((p \wedge r) \to q)$ is provable in $N{\sf WF_{N_2}}$ yet unprovable in $H{\sf WF_N}$ via `fin3SepN2WFModel` (`Papers.arxiv_2412_00459.not_natDedProves_WFN2_to_hilbertProves_WFN`, `Papers.arxiv_2412_00459.exists_natDedClosed_WFN2_not_hilbertClosed_WFN`).
- **Repair**: `Papers.arxiv_2412_00459.natDedProves_WFN2_to_hilbertProves` (`Equivalence.lean`) proves soundness into `extWFN2`.

### 4. Premise logic in Subsection 3.7 converse equivalence theorem (Theorem 3.16)
- **Compiled source**: `Final-natural_deduction.tex:727` (`arXiv:2412.00459v1`).
- **Discrepancy**: The converse theorem prints $\Gamma \vdash_{N\!{\sf WFC}} A \implies \Gamma \vdash_{H{\sf WFD}} A$ instead of $\Gamma \vdash_{N\!{\sf WFD}} A$.
- **Formal counterexample**: For distinct atoms $p \ne q$, `axiomCSchema (.var p) (.var p) (.var q)` is provable in $N{\sf WFC}$ yet unprovable in $H{\sf WFD}$ via `orderWFModel` (`Papers.arxiv_2412_00459.not_natDedProves_WFC_to_hilbertProves_WFD`, `Papers.arxiv_2412_00459.exists_natDedClosed_WFC_not_hilbertClosed_WFD`).
- **Repair**: `Papers.arxiv_2412_00459.natDedProves_WFD_to_hilbertProves` (`Equivalence.lean`) proves soundness from `.WFD`.

---

### B. Irreparably Refuted Claims — Section 4 Normalization for Weak Systems Lacking $(\to_{tr} I)$

### Compiled statements affected (`arXiv:2412.00459v1`)
Under Definition 4.1 (`Final-natural_deduction.tex:788–790`, formalized as `NatDedDeriv.IsNormal`), the seven normalization claims for subintuitionistic systems lacking transitive implication introduction $(\to_{tr} I)$ do not hold (even when restricted to closed derivations $\Gamma = \varnothing$ and over a countably infinite variable alphabet):

| Theorem | Compiled source location | Logic | Lean refutation (`Papers.arxiv_2412_00459.*`) |
| :--- | :--- | :--- | :--- |
| Theorem 4.5 | `Final-natural_deduction.tex:819` | `WF` | `Papers.arxiv_2412_00459.not_normalizable_WF`, `Papers.arxiv_2412_00459.not_closed_normalizable_WF`, `Papers.arxiv_2412_00459.not_normalizable_WF_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WF_of_nonempty` |
| Theorem 4.6 | `Final-natural_deduction.tex:872` | `WF_N` | `Papers.arxiv_2412_00459.not_normalizable_WFN`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFN`, `Papers.arxiv_2412_00459.not_normalizable_WFN_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFN_of_nonempty` |
| Theorem 4.7 | `Final-natural_deduction.tex:965` | `WF_{N_2}` | `Papers.arxiv_2412_00459.not_normalizable_WFN2`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFN2`, `Papers.arxiv_2412_00459.not_normalizable_WFN2_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFN2_of_nonempty` |
| Theorem 4.8 | `Final-natural_deduction.tex:975` | `WF\widehat{C}` | `Papers.arxiv_2412_00459.not_normalizable_WFHatC`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFHatC`, `Papers.arxiv_2412_00459.not_normalizable_WFHatC_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFHatC_of_nonempty` |
| Theorem 4.9 | `Final-natural_deduction.tex:1017` | `WF\widehat{D}` | `Papers.arxiv_2412_00459.not_normalizable_WFHatD`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFHatD`, `Papers.arxiv_2412_00459.not_normalizable_WFHatD_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFHatD_of_nonempty` |
| Theorem 4.10 | `Final-natural_deduction.tex:1026` | `WFC` | `Papers.arxiv_2412_00459.not_normalizable_WFC`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFC`, `Papers.arxiv_2412_00459.not_normalizable_WFC_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFC_of_nonempty` |
| Theorem 4.11 | `Final-natural_deduction.tex:1102` | `WFD` | `Papers.arxiv_2412_00459.not_normalizable_WFD`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFD`, `Papers.arxiv_2412_00459.not_normalizable_WFD_of_nonempty`, `Papers.arxiv_2412_00459.not_closed_normalizable_WFD_of_nonempty` |

### Standing-hypothesis non-vacuity and counterexample mechanism
- **Non-vacuity**: `Papers.arxiv_2412_00459.standing_hypotheses_nonvacuous` exhibits `(ℕ : Type)` satisfying `[Countable ℕ]`, `[Infinite ℕ]`, `NatDedClosed (P := ℕ) L .top`, and `¬ NatDedClosed (P := ℕ) L .bot` for every logic `L : SubintLogic`. Each refutation is proved both under `[Infinite P]` (hence in particular any countably infinite alphabet `[Countable P] [Infinite P]`) and more generally under `[Nonempty P]` (`*_of_nonempty`).
- **Counterexample witness**: For any propositional atom $p$, set
  $$B := (p \to \bot) \vee \bot, \qquad D := \bot \vee (p \to \bot), \qquad X := (p \to B) \wedge \top, \qquad F := X \to (p \to D).$$
  In all seven logics with `L.hasImpTr = false`, `F` is provable from $\varnothing$ (`natDedClosed_badClosedFormula`) by applying $(\to I_1)$ / $(\to_N I)$ / $(\to_{N_2} I)$ to equivalence $B \leftrightarrow D$, eliminating against `andElimLeft (hyp X)` via $(\to E)$, and discharging $X$ with $(\to I)$.
- **Why no normal derivation exists**: By `NatDedDeriv.not_isAssumptionOrNonOrElim_of_empty`, no closed normal derivation can end with an assumption or elimination rule, so no normal derivation anywhere contains $(\to E)$ (`impElim`). When `L.hasImpTr = false`, any normal derivation of `F` from $\varnothing$ must apply $(\to I)$ to a normal derivation of $p \to D$ from $\Delta \subseteq \{X\}$, which is impossible (`not_normal_natDedDeriv_badOpenGoal`, `not_normal_natDedDeriv_badClosedFormula`): $(\wedge E)$ chains from $X$ produce only $X$, $p \to B$, or $\top$ (never $p \to D$ since $B \ne D$, and never a disjunction), `{X} ⊬ \bot` (`boolEval` with $v \equiv \mathrm{false}$), `{p} ⊬ D` (`boolEval` with $v \equiv \mathrm{true}$), and no congruence/distribution/transitivity implication rule applies.
- **Scope impact and downstream results**: Section 5 (`Conclusion`, `Final-natural_deduction.tex:1229–1235`) contains no formal theorems, lemmas, or corollaries depending on Theorems 4.5–4.11. By contrast, Theorems 4.12 (`WFI`, `line 1156`) and 4.13 (`F`, `line 1220`) hold unconditionally under Definition 4.1 and are proved in `Normalization.lean` via structural recursion on normal closed major premises.
