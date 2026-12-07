# Nested Sequents for Quasi-Transitive Modal Logics (`arXiv:2406.09300v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sonia Marin and Paaras Padhiar, *"Nested Sequents for Quasi-transitive
Modal Logics"* (`arXiv:2406.09300v1`). Every definition, proposition, lemma, theorem, corollary,
and proof from the paper is formalized inside `namespace Papers.arxiv_2406_09300` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture hypotheses.

## Formalization Notes

The notes below record minor statement and typographic discrepancies encountered while formalizing
Sonia Marin and Paaras Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"*
(`arXiv:2406.09300v1`, `main.tex`). Each item cites the exact
compiled location and links to a compiling Lean 4 counterexample inside
`Papers.arxiv_2406_09300`.

### 1. Modal Degree vs. Structural Formula Complexity in Cut-Rank (`main.tex:124-130, 243-249, 853-860`)

- **Compiled location**: Definition 2 (`main.tex:124-130`), Definition 8 (`main.tex:243-249`),
  Proposition 10 (`main.tex:300-364`), Lemma 16 (`main.tex:737-851`), and Theorem 17
  (`main.tex:853-860`).
- **Note**: Definition 2 defines the degree of a formula by
  $\mathrm{deg}(p) = \mathrm{deg}(\bar{p}) = 0$,
  $\mathrm{deg}(B \wedge C) = \mathrm{deg}(B \vee C) = \mathrm{deg}(B) + \mathrm{deg}(C)$, and
  $\mathrm{deg}(\Box B) = \mathrm{deg}(\Diamond B) = 1 + \mathrm{deg}(B)$, omitting $+1$ on
  propositional connectives. Under this definition:
  1. Compound propositional formulas such as $p \wedge q$ have $\mathrm{deg}(p \wedge q) = 0$, so
     a proof in $\mathsf{nK} + \Diamond_{\mathsf{k}\hat{\mathsf{X}}} + \mathsf{cut}_0$ (maximal
     cut-rank $0$) need not be cut-free (`main.tex:857`).
  2. In the proof of $\mathsf{gid}$ admissibility (`main.tex:302, 330`) and propositional cut
     reduction (`main.tex:765`, citing Brünnler 2009), decomposing $B \wedge C$ into $B$ and $C$
     does not strictly decrease $\mathrm{deg}$ when $\mathrm{deg}(B) = 0$ or
     $\mathrm{deg}(C) = 0$.
- **Counterexample and formalization**: `erratum1_degree_zero_compound` (`Modularity.lean`) verifies that
  `(Formula.and (.var p) (.var q)).degree = 0` while `1 < (Formula.and (.var p) (.var q)).size`,
  and exhibits a derivation with a cut on `Formula.and (.var p) (.var q)` whose `Deriv.cutRank` is
  `0`. `Formula.degree` and `Deriv.cutRank` preserve Definitions 2 and 8 verbatim, while
  `Formula.size` (`1` on literals, `1 + size B + size C` on binary connectives, `1 + size B` on
  modalities) parameterizes the cut-complexity bound `cutBound : Option ℕ` in `Deriv` and
  `NKCutSizeProves` so `some 0` characterizes cut-free derivations and subformula cuts strictly
  reduce `r + 1` to `r`.

### 2. Stage Subscript Typo in System Completion (`main.tex:512, 955`)

- **Compiled location**: Definition 12 (`main.tex:512`) and the proof of Lemma 21 (`main.tex:955`).
- **Note**: Line 512 writes
  $\mathsf{X}_{p+1} \colonequals \mathsf{X}_p \cup \{ m + n - 1 : m, n \in \mathsf{X}_n \}$,
  indexing the stage set by the bound variable $n$ rather than the recursion parameter $p$ (and
  similarly line 955 writes $m, l \in \mathsf{X}_n$ immediately before applying the stage-$p$
  induction hypothesis to $\mathsf{X}_p$). As confirmed by line 951 ("$n \in \mathsf{X}_p$, or
  $n = m + l - 1$ for some $m, l \in \mathsf{X}_p$"), the intended stage recurrence is
  $\mathsf{X}_{p+1} \colonequals \mathsf{X}_p \cup \{ m + n - 1 : m, n \in \mathsf{X}_p \}$.
- **Counterexample and formalization**: `erratum2_completion_index_typo` (`Modularity.lean`) shows that for
  $\mathsf{X} = \{3\}$ at $p = 0$, $5 = 3 + 3 - 1$ belongs to stage $1$ under $m, n \in
  \mathsf{X}_p$, whereas indexing by $\mathsf{X}_n$ on a family with $Y_0 = \{3\}$ and
  $Y_3 = \varnothing$ excludes $5$. `completionStage` (`Completion.lean`) uses `m, n ∈
  completionStage X p`.

### 3. Innermost Sequent Index Typo in Figure 5 and Proof of Lemma 16 (`main.tex:536, 796, 799`)

- **Compiled location**: Figure 5 (`main.tex:536`) and the proof of Lemma 16 (`main.tex:796, 799`).
- **Note**: In Figure 5, the premise of $\boxtimes_{\mathsf{k}n}$ writes an unbound
  sequent variable $\Delta_j$ at depth $n$ (`[\Delta_1, [\dots, [\Delta_{n-1}, [\Delta_j]] \dots]]`)
  while the conclusion writes $\Delta_n$ (`[\Delta_1, [\dots, [\Delta_{n-1}, [\Delta_n, \Delta]] \dots]]`).
  Similarly, lines 796 and 799 write $\Delta_{j-1}, [\Delta_j]$ where lines 778, 795, and 840
  have $\Delta_{n-1}, [\Delta_n]$.
- **Counterexample and formalization**: `erratum3_unbound_inner_sequent_unsound` (`Modularity.lean`) shows
  that if $\Delta_j$ is allowed to differ from $\Delta_n$ (e.g. $n = 2$, $\Delta = \varnothing$,
  $\Delta_1 = \varnothing$, $\Delta_j = \{p_0, \bar{p_0}\}$, $\Delta_n = \{p_0\}$), the premise of
  $\boxtimes_{\mathsf{k}2}$ is cut-free derivable in $\mathsf{nK} + \Diamond_{\mathsf{k}\{2\}}$
  while the conclusion $[[p_0]]$ is not satisfied on the total $1$-world frame on `Unit` (hence not
  derivable in $\mathsf{nK} + \Diamond_{\mathsf{k}\{2\}}$). `prop_smallstrucadm` and
  `prop_strucadm` (`Completion.lean`) use the uniform innermost sequent `Δ_n` in both premise and
  conclusion, matching Proposition 15 (`main.tex:717, 725`).

## Source & Attribution

- **Title**: *Nested Sequents for Quasi-transitive Modal Logics*
- **Author(s)**: Sonia Marin, Paaras Padhiar
- **Copyright**: Copyright © 2024 Sonia Marin, Paaras Padhiar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09300 (`arXiv:2406.09300v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, structural admissibility results, syntactic
cut-elimination steps, and modularity theorems of `arXiv:2406.09300v1` under standard Lean axioms:

- **Section 1 & Section 2 (Preliminaries, Definitions 1–9, Figures 1–4)**:
  - Negation-normal-form modal formulas `Formula Atm` with De Morgan negation `Formula.neg`,
    modal degree `Formula.degree`, structural complexity `Formula.size`, classical propositional
    evaluation `Formula.propEval`, and canonical translations to `ModalFormula`
    (`PaperLib.Logic.Modal.Defs`) and `MultiModal.Formula Unit Atm`
    (`PaperLib.Logic.NeighborhoodModal.Syntax`).
  - Finite-multiset nested sequents `NestedSequent Atm`, corresponding formula translation
    `NestedSequent.form` / `NestedSequent.FormRel`, single-hole contexts `Context Atm` with
    `Context.depth` and `Context.fill`, two-hole contexts `BiContext Atm`, and structural context
    overlap `Context.overlap`.
  - Hilbert calculus `HilbertProves X` ($\mathsf{K} + \mathsf{4}^{\mathsf{X}}$), exact equivalence
    with `MultiModal.normalLogicClosure` (`hilbertProves_fromMultiModal_iff`), Kripke frame
    correspondence for quasi-transitivity (`isQuasiTransitive_iff_validOnFrame_ax4`), and Kripke
    frame soundness (`HilbertProves.validOnFrame`).
  - Nested sequent derivation trees `Deriv`, height `Deriv.height`, cut-rank `Deriv.cutRank`,
    cut-size bound `Deriv.maxCutSize`, and provability predicates `NKProves`, `NKCutProves`,
    `NKCutSizeProves`, and `N4Proves`.
  - **Proposition 10** (`prop_invadm`, comprising `gid_admissible`, `wk_admissible`,
    `or_inv_admissible`, `and_inv_left_admissible`, `and_inv_right_admissible`,
    `box_inv_admissible`, `dia_inv_admissible`, `diak_inv_admissible`, `cut_inv_left_admissible`,
    `cut_inv_right_admissible`, and `cont_admissible`) and **Theorem 11** (`thm_cutcompleteness`).
- **Section 3 (Syntactic Cut-Elimination)**:
  - **Definition 12** (`completionStage`, `completion`) and **Proposition 13**
    (`prop_completion_closed`).
  - **Propositions 14 and 15** (`prop_smallstrucadm`, `prop_strucadm`): cut-rank-preserving
    admissibility of modal structural rules $\boxtimes_{\mathsf{k}n}$ for $n \in \mathsf{X}$ and
    $n \in \hat{\mathsf{X}}$.
  - **Lemma 16** (`lem_cutred`), **Theorem 17** (`thm_cutelim`), and **Corollary 18**
    (`cor_firstresult`).
- **Section 4 (Modularity)**:
  - **Proposition 19** (`prop_wk_n4`, `prop_wk_n4_preserving`): height- and cut-rank-preserving
    admissibility of weakening in $\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}$.
  - **Proposition 20** (`prop_translation`, `deriv_k_to_n4`): translation from
    $\mathsf{nK} + \Diamond_{\mathsf{k}\mathsf{X}}$ to
    $\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}$.
  - **Lemma 21** (`lem_sysred`, `dia4_stage_admissible`): system completion reduction from
    $\mathsf{nK} + \Diamond_{\mathsf{4}\hat{\mathsf{X}}}$ to
    $\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}$.
  - **Lemma 22** (`lem_soundnesslemma`) and **Theorem 23** (`thm_modular`, `n4_soundness`):
    soundness and cut-free completeness $\mathsf{K} + \mathsf{4}^{\mathsf{X}} \vdash A \iff
    \mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}} \vdash A$.

Note: Section 4 (`main.tex:884`) mentions in passing an informal remark conjecturing that a direct
cut-elimination procedure in $\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}$ might be possible
using an analogue of Brünnler's $\mathsf{4cut}$ rule; no formal conjecture statement or rule
definition is given in the paper, and none of the paper's theorems assume it. Minor statement and
typographic discrepancies repaired during formalization are documented in `## Formalization Notes`.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2406_09300.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2406_09300/Syntax.lean` | NNF formulas, modal degree/size, upstream modal bridges, and multiset nested sequents |
| `Papers/arxiv_2406_09300/Context.lean` | Formula translation `form`, single-/two-hole contexts, depth, and overlap decomposition |
| `Papers/arxiv_2406_09300/Hilbert.lean` | Hilbert calculus $\mathsf{K} + \mathsf{4}^{\mathsf{X}}$, frame correspondence, and Lemma 22 |
| `Papers/arxiv_2406_09300/Calculus.lean` | Derivation trees, height, cut-rank, `gid` admissibility, and chain-box overlap |
| `Papers/arxiv_2406_09300/Weakening.lean` | Height- and cut-rank-preserving weakening admissibility |
| `Papers/arxiv_2406_09300/Inversion.lean` | Height- and cut-rank-preserving admissibility of all rule inverses |
| `Papers/arxiv_2406_09300/Medial.lean` | Height- and cut-rank-preserving admissibility of the medial rule |
| `Papers/arxiv_2406_09300/Contraction.lean` | General contraction admissibility and Proposition 10 (`prop_invadm`) |
| `Papers/arxiv_2406_09300/CutCompleteness.lean` | Completeness with cut (Theorem 11, `thm_cutcompleteness`) |
| `Papers/arxiv_2406_09300/Completion.lean` | System completion (Definition 12, Proposition 13) and $\boxtimes_{\mathsf{k}n}$ admissibility (Propositions 14–15) |
| `Papers/arxiv_2406_09300/CutElimination.lean` | Cut reduction (Lemma 16), cut-elimination (Theorem 17), and Corollary 18 |
| `Papers/arxiv_2406_09300/Modularity.lean` | Propositions 19–20, Lemma 21, Theorem 23 (`thm_modular`), non-vacuity witnesses, and formalization notes counterexamples |
