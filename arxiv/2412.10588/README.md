# Analytic Proofs for Logics of Evidence and Truth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Analytic proofs for logics of evidence and truth* (`arXiv:2412.10588`).

## Formalization Notes

Compiled source checked: `letf.tableaux.final.tex` (with `def.main1.tex`), version `arXiv:2412.10588v1` (submitted 2024-12-13).

### 1. Tableau termination requires a finite initial branch

- **Source location**: Section 4.1, Theorem 8 (lines 642–650 of `letf.tableaux.final.tex`).
- **Source statement**: *"Every $LET_F$-tableau terminates: after a finite number of steps no more rules can be applied."*
- **Note**: Definition 5 (item 1, line 538) defines a tableau for an arbitrary set $\Delta$ of signed formulas, and Theorem 6 (lines 575–586) explicitly allows infinite premise sets $\Gamma$ in $\Gamma \vdash A$. When the initial set $\Delta$ is infinite, non-redundant rule applications never exhaust the branch in finitely many steps, so no finite tableau rooted at $\Delta$ is terminated.
- **Lean counterexample**: In [Termination.lean](Papers/arxiv_2412_10588/Termination.lean), `infiniteBranchPremises` defines the infinite set $\Gamma = \{ p_{i+1} \land p_{i+1} \mid i \in \mathbb{N} \}$. Theorem `not_isTerminated_of_initialSet_infiniteBranchPremises` proves that no finite tableau `T : Tableau (initialSet infiniteBranchPremises (.atom 0))` satisfies `T.IsTerminated`, `not_exists_isTerminated_tableau_infinite` packages the existential negation, and `exists_infinite_branchStep_chain` exhibits an infinite chain of non-redundant `BranchStep` transitions from `initialSet infiniteBranchPremises (.atom 0)`.
- **Formalized statement**: Under the hypothesis that the initial branch `b` (respectively, premise set `Γ`) is finite, non-redundant expansion is well-founded (`wellFounded_revBranchStep_of_finite`), every tableau has uniformly bounded depth (`Tableau.depth_le_of_finite`, `Tableau.depth_le_initialSet`), and a terminated tableau always exists (`exists_isTerminated_tableau_of_finite`, `exists_isTerminated_tableau_initialSet` in [Termination.lean](Papers/arxiv_2412_10588/Termination.lean)).

### 2. Termination appeal in Soundness and Completeness proofs for infinite $\Gamma$

- **Source location**: Section 4.1 (Theorem 11, Soundness proof, lines 733–746) and Section 4.2 (Theorem 14, Completeness, lines 924–938).
- **Note**: Both proof texts invoke termination of the tableau rooted at $\{ 0(A) \} \cup \{ 1(B) \mid B \in \Gamma \}$ (e.g., *"there is a terminated $LET_F$-tableau with at least one open branch $b$"* when $\Gamma \nvdash A$). As shown by `not_isTerminated_of_initialSet_infiniteBranchPremises`, such a terminated finite tableau need not exist when $\Gamma$ is infinite.
- **Validity of the theorem statements**: Both Soundness and Completeness remain true without restriction on the cardinality of $\Gamma$:
  - `soundness` ([Termination.lean](Papers/arxiv_2412_10588/Termination.lean)) proceeds directly by induction on any given closed tableau `T : Tableau (initialSet Γ A)` (which is already a finite tree), showing that any satisfiable root forces at least one satisfiable leaf branch (`Tableau.exists_branchSatisfiable_mem_branches`).
  - `completeness` ([Completeness.lean](Papers/arxiv_2412_10588/Completeness.lean)) establishes `completeness_of_finite` via a terminated tableau for finite `Γ`, and obtains full completeness for arbitrary `Γ` by combining `completeness_of_finite` with Tychonoff semantic compactness (`semanticEntails_iff_exists_finset_subset` in [Semantics.lean](Papers/arxiv_2412_10588/Semantics.lean)) and monotonicity (`tableauProves_mono` in [Tableau.lean](Papers/arxiv_2412_10588/Tableau.lean)).

### 3. Sign transposition in Lemma 13, case (8.2)

- **Source location**: Section 4.2, Lemma 13 (lines 904–905 of `letf.tableaux.final.tex`).
- **Note**: In case (8.2), assuming $0(\bullet A)$ is in an open terminated branch $b$ (so $1(\circ A) \in b$ by Rule 13), the proof text writes $v(\bullet A) = 1$ and $v(\circ A) = 0$.
- **Amended values**: By Definition 12, clause (3), when $1(\circ A) \in b$, the induced semi-valuation assigns $s(\circ A) = 1$ and $s(\bullet A) = 0$ (`inducedSemiValuation_cons_incon_of_mem`), so the induced valuation gives $v(\circ A) = 1$ and $v(\bullet A) = 0$ (`inducedValuation_cons_eq_true_iff`, `inducedValuation_incon_eq_true_iff`, and `inducedValuation_eq_false_of_zero_mem` in [Completeness.lean](Papers/arxiv_2412_10588/Completeness.lean)), matching $0(\bullet A) \in b$.

## Source & Attribution

- **Title**: *Analytic proofs for logics of evidence and truth*
- **Author(s)**: Walter Carnielli, Lorenzzo Frade, Abilio Rodrigues
- **Copyright**: Copyright © 2024 Walter Carnielli, Lorenzzo Frade, Abilio Rodrigues (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10588 (`arXiv:2412.10588v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, lemmas, and worked examples from `letf.tableaux.final.tex` (with macros from `def.main1.tex`) are formalized inside `namespace Papers.arxiv_2412_10588` entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Statement discrepancies discovered during formalization—specifically the omitted finiteness hypothesis in the tableau termination theorem (and its appeal in the soundness/completeness proofs for infinite premise sets) as well as a sign transposition in one proof case of the induced-valuation lemma—are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Lean Module | Main Content |
|:--- |:--- |:--- |
| §§1–2, §4.2, §5 | [Semantics.lean](Papers/arxiv_2412_10588/Semantics.lean) | Syntax `Formula`, connectives, `complexity`, `IsLETFValuation`, `SemanticEntails`, Tychonoff compactness, `mkLETFValuation`, 12-column quasi-matrix |
| §3 | [Tableau.lean](Papers/arxiv_2412_10588/Tableau.lean) | `SignedFormula`, 13 rules (`LinearRule`, `BranchRule`), `Tableau`, `IsClosed`, `IsTerminated`, pruning, syntactic compactness, rule `0(◦A) ↦ 1(•A)` elimination |
| §4.1, §4.3 | [Termination.lean](Papers/arxiv_2412_10588/Termination.lean) | `IsSubformula`, `IsGenSubformula`, finite-branch termination & depth bounds, infinite-premise counterexample `infiniteBranchPremises`, branch satisfiability, `soundness` |
| §4.1–4.2 | [Completeness.lean](Papers/arxiv_2412_10588/Completeness.lean) | Rule 11 remark, `inducedSemiValuation`, `inducedValuation`, `completeness_of_finite`, `completeness`, `tableauProves_iff_semanticEntails` |
| §4.3 | [Decidability.lean](Papers/arxiv_2412_10588/Decidability.lean) | `SignedFormula.IsIrreducible`, computable search `decideTableau`, `Decidable` instances for `TableauProves` and `SemanticEntails` |
| §§1, 3, 5 | [Examples.lean](Papers/arxiv_2412_10588/Examples.lean) | Inferential laws (1)–(6), bottom particle, modus ponens recovery, proofs by cases, non-equivalence of `¬ ◦`/`•`, quasi-negations `∼`/`≈`, classical propagation |
| Umbrella | [../arxiv_2412_10588.lean](Papers/arxiv_2412_10588/) | Public re-export of all modules |
