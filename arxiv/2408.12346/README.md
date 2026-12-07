# A Logical Framework for Data-Driven Reasoning (`arXiv:2408.12346v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Paolo Baldi, Esther Anna Corsi, and Hykel Hosni,
*A logical framework for data-driven reasoning* (`arXiv:2408.12346`, version `v1`,
2024-08-22).

## Source & Attribution

- **Title**: *A logical framework for data-driven reasoning*
- **Author(s)**: Paolo Baldi, Esther Anna Corsi, Hykel Hosni
- **Copyright**: Copyright © 2024 Paolo Baldi, Esther Anna Corsi, Hykel Hosni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12346 (`arXiv:2408.12346`, `v1`, 2024-08-22); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations reside inside `namespace Papers.arxiv_2408_12346` and are verified
  **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero external axioms.
- Propositional syntax and semantics (`PropForm`, `PropForm.eval`, `PropForm.SemanticEntails`,
  `PropForm.SatisfiesTheory`, `PropForm.IsSatisfiable`, `PropForm.varSet`) reuse the canonical
  library carriers from `PaperLib.Logic.ProofTheory.HilbertCompleteness`, combined with
  `Multiset`, `Finset`, `ℝ`, and `ℝ≥0∞` from `Mathlib`.
- Every numbered definition, lemma, proposition, theorem, corollary, and concrete worked example
  in `main.tex` (Sections 2–5 and the Appendix) is formalized,
  together with compiling counterexamples and repaired statements where statements in
  `arXiv:2408.12346v1` omit side conditions (documented in
  [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2408.12346.lean`](Papers/arxiv_2408_12346/) | Umbrella re-export | Imports all six paper modules |
| [`Defs.lean`](Papers/arxiv_2408_12346/Defs.lean) | §2 (`def:degrej`, `rem:empty`, `def:Rj`, `prop:rj-explosive`) | `partitionTheory`, `hypValuation`, `InLang`, `IsDegreeOfRejection`, `IsAdditiveDegreeOfRejection`, `maxh`, `rjConseq`, `canonicalReject` |
| [`BlueprintRules.lean`](Papers/arxiv_2408_12346/BlueprintRules.lean) | §2 (`tab:mr`, `genmon`, `tab:rjaddrules`, supraclassicality) | `rj_rwe`, `rj_and`, `rj_lle`, `rj_not_amon_and_not_mmon`, `rj_ref`, `rj_rmo_repaired`, `rj_cut_repaired`, `rj_cmo_repaired`, `rj_supraclassical`, `fin3_intended_domain_witness` |
| [`LikelihoodRJ.lean`](Papers/arxiv_2408_12346/LikelihoodRJ.lean) | §3.1–3.2 (`prop:rl`, `def:prj`, `lemma:prj-soundness`, `failsxor`) | `IsProbFunc`, `valuationProb`, `condProb`, `lReject`, `prjConseq`, `lReject_isAdditiveDegreeOfRejection`, `prj_satisfies_systemLRJ`, `prj_not_xor`, `prj_not_or` |
| [`AlphaRJ.lean`](Papers/arxiv_2408_12346/AlphaRJ.lean) | §3.3 & §5 (`def:degarj`, `genincl`, `def:arj`, NHST, `tab:summary`, `\Fourthprop`) | `IsFormulaClosureOp`, `IsTCompatibleClosureOp`, `alphaReject`, `arjConseq`, `alphaReject_isAdditiveDegreeOfRejection`, `nhst_arj_neg_iff_pvalue_le`, `arj_lle`, `arj_not_and_left_and_and_left_con` |
| [`UlamRenyi.lean`](Papers/arxiv_2408_12346/UlamRenyi.lean) | §4.1–4.3 (USI game, `ex:ulam1`, `def:urj`, `lemma:urj-soundness`, `soundmr`, `lemma:vee`, `mt`) | `uSingleReject`, `uRawSum`, `uReject`, `urjConseq`, `exUlam_conseq_all`, `secret_iff_exists_identifying_multiset`, `urj_and_left_mod`, `urj_umo`, `urj_or`, `urj_mt` |
| [`Completeness.lean`](Papers/arxiv_2408_12346/Completeness.lean) | §4.4 (`normalform`, `ex:NF`, `thm:iminimal`, `ex:thm`) | `normalFormFormula`, `normalFormMultiset`, `urjConseq_iff_normalForm`, `exNF_fin3_and_fin4`, `UrjDerivable`, `UrjDerivable.sound`, `urj_completeness`, `example7_derivable_cases`, `example8_derivable_conj` |

## Formalization Notes

The items below record statement discrepancies identified while formalizing
`main.tex` (`arXiv:2408.12346v1`, 2024-08-22) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each mathematical discrepancy is
verified by a compiling counterexample on genuine propositional/probabilistic models satisfying
the manuscript's standing assumptions, alongside a repaired Lean theorem in
`namespace Papers.arxiv_2408_12346`.

### 1. Conditional Multiset Additivity in Definition 1 (`def:degrej`)

- **Source location**: `main.tex`, Section 2, Definition 1
  (`def:degrej`, item 4), Proposition 1 (`lemma:rj-soundness` / Table
  `tab:mr`), and Proposition 3 (`prop:rjaddrules` / Table `tab:rjaddrules`).
- **Discrepancy**: Item 4 of Definition 1 constrains $r_\Delta(H) = \sum_{\delta \in \Delta}
  r_{\{\delta\}}(H)$ only when $r_\Delta(H) \neq \infty$. Because $r_\Delta(H) = \infty$ is left
  unconstrained even when every singleton summand $r_{\{\delta\}}(H)$ is finite, a function
  satisfying `IsDegreeOfRejection` and `IsBotInfinite` can assign $\infty$ at a single multiset
  $\Delta_0$ of size $\ge 2$ without preserving `(LLE)` (for $\Delta \neq 0$), `(CUT)`, `(RMO)`,
  or `(CMO)`.
- **Counterexamples**:
  - `exists_isDegreeOfRejection_not_lle` (`BlueprintRules.lean`),
  - `exists_isDegreeOfRejection_not_cut` (`BlueprintRules.lean`),
  - `exists_isDegreeOfRejection_not_rmo` (`BlueprintRules.lean`),
  - `exists_isDegreeOfRejection_not_cmo` (`BlueprintRules.lean`).
- **Repair**: Strengthening item 4 to unconditional multiset additivity over `ℝ≥0∞`
  (`IsAdditiveDegreeOfRejection`) restores `(LLE)`, `(RMO)`, `(CUT)`, and `(CMO)` (`rj_lle`,
  `rj_rmo_repaired`, `rj_cut_repaired`, `rj_cmo_repaired`, `rj_satisfies_systemRJ_repaired`,
  `rj_satisfies_addRules_repaired`).

### 2. Missing $P(T(\mathcal{H})) = 1$ Hypothesis in Proposition 4 (`prop:rl`)

- **Source location**: `main.tex`, Section 3.2, Proposition 4
  (`prop:rl`).
- **Discrepancy**: Proposition 4 asserts that $r^l_\delta(H) = P(\neg\delta \mid H)$ is a degree
  of rejection without requiring $P(T(\mathcal{H})) = 1$. Its proof appeals to $H \models \delta$
  giving $P(\delta \mid H) = 1$, whereas Condition (2) of Definition 1 asks for $T(\mathcal{H}), H
  \models \delta \implies r^l_\delta(H) = 0$. When $P(T(\mathcal{H})) < 1$, Condition (2) can
  fail even with $0 < P(H)$ for every $H \in \mathcal{H}$.
- **Counterexample**: `exists_probFunc_lReject_not_isDegreeOfRejection` (`LikelihoodRJ.lean`,
  where $P(T(\mathcal{H})) = 1/2$ and $P(H) = 3/4 > 0$ on $\mathcal{H} = \{0, 1\}$).
- **Repair**: Adding `P (partitionTheory ℋ) = 1` restores `IsAdditiveDegreeOfRejection` and
  `IsDegreeOfRejection` (`lReject_isAdditiveDegreeOfRejection`, `lReject_isDegreeOfRejection`).

### 3. Closure-Operator Hypotheses for $r^\alpha$ in Section 3.3 Lemma (`genincl`)

- **Source location**: `main.tex`, Section 3.3, equation `(eq:t)`
  and Lemma `genincl`.
- **Discrepancy**: Even under $P(T(\mathcal{H})) = 1$, $0 < P(T(\mathcal{H}) \land H)$ for all
  $H \in \mathcal{H}$, and $\alpha_H \in [0, 1)$, the axioms `(eq:t)`
  (`IsFormulaClosureOp`) do not suffice to make $r^\alpha$ a degree of rejection:
  1. Classical monotonicity ($\gamma \models \delta \implies t_H(\gamma) \models t_H(\delta)$)
     does not imply $T(\mathcal{H})$-monotonicity ($T(\mathcal{H}), \gamma \models \delta \implies
     T(\mathcal{H}), t_H(\gamma) \models t_H(\delta)$), so Condition (1) (`antitone_mod`) can
     fail.
  2. Even when $t_H$ is a $T(\mathcal{H})$-monotone closure operator (for instance $t_H(\delta) =
     \top$), Condition (3) (`pos_of_entails_neg`) fails unless $t_H$ keeps refutation p-values
     within $\alpha_H$ ($P(t_H(\delta) \mid T(\mathcal{H}) \land H) \le \alpha_H$ when
     $T(\mathcal{H}), \delta \models \neg H$).
- **Counterexamples**: `exists_alphaReject_closureOp_not_antitone` and
  `exists_alphaReject_closureOp_not_pos_of_entails_neg` (`AlphaRJ.lean`).
- **Repair**: Assuming $0 < P(T(\mathcal{H}) \land H)$, $\alpha_H \in [0, 1)$,
  $T(\mathcal{H})$-extensiveness, $T(\mathcal{H})$-monotonicity on $\mathrm{Fm}_{\mathcal{D}}$,
  and the refutation tail bound restores `IsAdditiveDegreeOfRejection` and `IsDegreeOfRejection`
  (`alphaReject_isAdditiveDegreeOfRejection`, `alphaReject_isDegreeOfRejection`,
  `alphaReject_isAdditiveDegreeOfRejection_of_compatible`).

### 4. `(REF)` for $\prj$ and $\arj$ on $T(\mathcal{H})$-Contradictory Formulas (`tab:summary`)

- **Source location**: `main.tex`, Section 5 (line 1435,
  commenting on rules omitted from Table `tab:summary`).
- **Discrepancy**: The concluding summary lists `(REF)` among the rules satisfied by $\prj$,
  $\arj$, and $\urj$. Because $r^l$ and $r^\alpha$ take values in $[0, 1] \subseteq [0, \infty)$,
  they do not assign $\infty$ when $T(\mathcal{H}) \models \neg\varphi$. For any classically
  satisfiable formula $\varphi \in \mathrm{Fm}_{\mathcal{H}} \cap \mathrm{Fm}_{\mathcal{D}}$
  inconsistent with $T(\mathcal{H})$ (such as $H_0 \land H_1$), every $H \in \mathcal{H}$
  receives rejection degree $1$, leaving $\hat{\mathcal{H}}_{\{\varphi\}} = \mathcal{H} \neq
  \emptyset$ and falsifying $\{\varphi\} \nm \varphi$.
- **Counterexample**: `exists_contradictory_not_prj_ref_and_not_arj_ref` (`AlphaRJ.lean`).
- **Repair**: Requiring `¬ PropForm.SemanticEntails {partitionTheory ℋ} φ.neg` restores `(REF)`
  (`prj_ref`, `arj_ref`).

### 5. Nonzero Lie Bound $1 \le m$ in Section 4.1 Lemma (`genincl` for $r^u$)

- **Source location**: `main.tex`, Section 4.1, lines 867 and
  949 (`genincl`).
- **Discrepancy**: Section 4.1 allows $0 \le m < \infty$ lies, and Lemma `genincl`
  asserts without restriction that $r^u$ is a degree of rejection. When $m = 0$, any formula
  $\delta$ satisfying $T(\mathcal{H}), H_{s^*} \models \neg\delta$ and $T(\mathcal{H}), H_k
  \models \delta$ ($k \neq s^*$) exceeds the lie bound $0$ on $H_{s^*}$, forcing
  $r^u_{\{\delta\}}(H_k) = \infty$ in violation of Condition (2) (`zero_of_entails`).
- **Counterexample**: `exists_uReject_zero_lies_not_isDegreeOfRejection` (`UlamRenyi.lean`).
- **Repair**: Assuming `1 ≤ m` yields both `uReject_isDegreeOfRejection` and
  `uReject_isBotInfinite`.

### 6. Side Condition for $(\mathrm{AND})_l^{\mathrm{con}}$ in Table `tab:ruleswiththeory` (`lemma:urj-soundness`)

- **Source location**: `main.tex`, Section 4.1, Table
  `tab:ruleswiththeory` and Lemma `lemma:urj-soundness`.
- **Discrepancy**: The converse rule $(\mathrm{AND})_l^{\mathrm{con}}$ is stated under
  $T, \neg\gamma, \neg\delta \models \bot$ alone. When $T \models \neg(\gamma \land \delta)$
  (even for satisfiable $\gamma, \delta$ such as $\gamma = H_0$, $\delta = H_1$),
  $r^u_{\{\gamma \land \delta\}}(H) = \infty$ for all $H \in \mathcal{H}$, so
  $\Delta, \gamma \land \delta \urj \varphi$ holds vacuously while $\Delta, \gamma, \delta \urj
  \varphi$ can fail.
- **Counterexample**: `exists_urj_not_and_left_con_mod` (`UlamRenyi.lean`).
- **Repair**: Adding `¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.and δ).neg` yields
  `urj_and_left_con_mod`.

### 7. Explosion Guards and Multi-Hypothesis Rejection in Table `tab:urj` (`soundmr`), `(OR)`, and `(MT)`

- **Source location**: `main.tex`, Sections 4.2–4.3, Proposition
  `soundmr` (Table `tab:urj`), Lemma `lemma:vee`, and Lemma `mt`.
- **Discrepancy**:
  1. `(CUT)`, `(OR)`, and `(MT)` are stated without guarding against the explosive case
     $\hat{\mathcal{H}}_{\varphi, \Delta} = \emptyset$ caused by $H_{s^*}$ exceeding $m$ temporary
     rejections.
  2. `(UMO)` is stated for arbitrary premise multisets $\Delta$, whereas when formulas in $\Delta$
     reject multiple hypotheses simultaneously, every hypothesis in $\Delta$ and all single-item
     erasures $\Delta \setminus \{\delta\}$ can entail $\psi$ while $\Delta, \gamma \not\urj \psi$.
- **Counterexamples**: `exists_urj_not_cut`, `exists_urj_not_umo`, `exists_urj_not_or`, and
  `exists_urj_not_mt` (`UlamRenyi.lean`, all using classically satisfiable and
  $T(\mathcal{H})$-consistent formulas).
- **Repairs**:
  - `urj_cut` and `urj_mt` add `(maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty`.
  - `urj_or` adds nonemptiness of `maxh` on both `γ ::ₘ Δ` and `δ ::ₘ Δ`.
  - `urj_umo` requires each $\delta \in \Delta$ to reject at most one hypothesis in $\mathcal{H}$
    modulo $T(\mathcal{H})$.

### 8. Normal Form Lemma (`normalform`), Example `ex:NF`, and Theorem 1 (`thm:iminimal`)

- **Source location**: `main.tex`, Section 4.4, Lemma
  `normalform`, Example `ex:NF`, and Theorem 1 (`thm:iminimal`).
- **Discrepancies**:
  1. **Lemma `normalform`**: If $\Delta$ contains a classically satisfiable formula $\delta$
     such that $T(\mathcal{H}) \models \neg\delta$, then $\Delta \urj \psi$ holds explosively
     whereas its flattened negated-hypothesis normal form yields finite rejection degrees and a
     nonempty $\hat{\mathcal{H}}$. Counterexample: `exists_urj_not_normalform_of_t_unsat`
     (`Completeness.lean`); repaired under `∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ}
     δ.neg` (`urjConseq_iff_normalForm`).
  2. **Example `ex:NF`**: For $\mathcal{H} = \{H_1, H_2, H_3, H_4\}$ and $\Delta' =
     \{H_1 \lor H_2, H_1 \lor H_3\}$, the flattened multiset normal form is
     $\{\neg H_3, \neg H_4, \neg H_2, \neg H_4\}$ (with multiplicity $2$ on $\neg H_4$, omitting
     the second $\neg H_4$ in the printed $\Delta'_{\land}$), and both the exact normal form and
     the printed $\Delta'_{\land} = \{\neg H_3, \neg H_2, \neg H_4\}$ satisfy
     $\hat{\mathcal{H}} = \{H_1\}$ and $\Delta'_{\land} \urj H_1$, contrary to the closing
     statement $\Delta'_{\land} \not\urj H_1$. Verified in `exNF_fin3_and_fin4`
     (`Completeness.lean`).
  3. **Theorem 1 (`thm:iminimal`)**: Every inference rule in Tables
     `tab:ruleswiththeory` and `tab:urj` (together with `(AND)`) has a nonempty
     premise multiset (`UrjDerivable.nonempty`), so $\Delta = \emptyset$ has finite rejection
     degrees and valid $T(\mathcal{H})$-tautological consequences $\emptyset \urj \psi$ yet no
     derivation (`exists_urj_empty_not_derivable`). In addition, deriving arbitrary conclusions
     from the normal form uses `(AND)` (Table `tab:mr`, also used in Section 4.4) alongside
     Tables `tab:ruleswiththeory` and `tab:urj`. Adding `Δ ≠ 0` and `(AND)` recovers
     completeness (`urj_completeness`).

### 9. Minor Typographical Notes

Formalized in their intended mathematical sense:
- Section 3 (`sec:prj`, line 510) prints $P(\varphi \vee \varphi) = P(\varphi) +
  P(\theta)$ for $P(\varphi \vee \theta) = P(\varphi) + P(\theta)$, and `(eq:additivity-conditional)`
  (line 522) prints $P(\neg\delta \vee \neg\gamma \mid H) = P(\delta \mid H) + P(\gamma \mid H)$
  for $P(\delta \vee \gamma \mid H) = P(\delta \mid H) + P(\gamma \mid H)$.
- Section 4.4 (`ex:thm`, lines 1343 and 1369) has minor display typos in intermediate
  annotations ($\Delta' \setminus \{\neg H_4\} \urj \neg H_4$ for $\neg H_1$ in case (1), and
  $\maxh_{\Delta' \setminus \{\neg H_3\}}$ for $\maxh_{\Delta' \setminus \{\neg H_2\}}$ in
  case (2a')).
