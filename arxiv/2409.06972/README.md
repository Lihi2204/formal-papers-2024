# Formalization of `arXiv:2409.06972v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *How to Demonstrate Metalinearness and Regularity by Tree-Restricted General Grammars* by Martin Havel, Zbyněk Křivka, and Alexander Meduna, verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *How to Demonstrate Metalinearness and Regularity by Tree-Restricted General Grammars*
- **Author(s)**: Martin Havel, Zbyněk Křivka, Alexander Meduna
- **Copyright**: Copyright © 2024 Martin Havel, Zbyněk Křivka, Alexander Meduna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06972 (`arXiv:2409.06972v1`); DOI: https://doi.org/10.4204/EPTCS.407.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, lemmas, claims, theorems, examples, and Section 5–6 discussions from the source paper (`arXiv:2409.06972v1`) inside `namespace Papers.arxiv_2409_06972` using canonical Mathlib language carriers (`Language`, `ContextFreeGrammar`, `Language.IsContextFree`, `DFA`, `Language.IsRegular`). Where the literal text of `arXiv:2409.06972v1` contains minor precision or boundary issues (detailed in [Formalization Notes](#formalization-notes)), the formalization provides both public, `sorry`-free counterexample theorems under standard Lean axioms and sharp repaired theorems covering the complete mathematical theory.

## Module Structure

The formalization comprises 19 submodules under [`Papers/arxiv_2409_06972/`](Papers/arxiv_2409_06972/):

| Module | Contents |
| :--- | :--- |
| `Grammars.lean` | General grammars (`GeneralRule`, `GeneralGrammar`), derivation relations (`Produces`, `DerivesN`, `Derives`, `DerivesPlus`), grammar classes (linear core, left linear core, KNF, context-sensitive, linear, right-linear, `k`-linear), and language families (`IsRecursivelyEnumerable`, `IsContextSensitiveLanguage`, `IsLinearLanguage`, `IsKLinearLanguage`, `IsMetalinear`). |
| `RegularBridges.lean` | Equivalences linking `GeneralGrammar` classes to Mathlib `ContextFreeGrammar`, `Language.IsContextFree`, `DFA`, and `Language.IsRegular`, including propagating right-linear grammars for `ε`-free regular languages. |
| `NormalForms.lean` | Full Kuroda normal form conversion (`exists_knf_of_generalGrammar`) preserving noncontractingness and context-freeness, and **Lemma 1** (`lemma1_re_iff_linearCore`). |
| `ContextSensitive.lean` | Five-rule locked-step conversion of propagating linear core general grammars to Chomsky context-sensitive grammars, **Lemma 2** (`lemma2_cs_iff_propagatingLinearCore`), and linear `ε`-elimination (`exists_propagating_linear_of_linear`). |
| `OrderedTrees.lean` | Labeled ordered trees (`TreeAddr`, `LabeledOrderedTree`), subtree addressing, parent/sibling/predecessor/descendant relations, paths, leaf replacement, and frontiers (Definition 1). |
| `DerivationTrees.lean` | Nonterminal neighboring paths, branching degree, slow-branching trees (Definitions 6 and 7), derivation trees for linear core general grammars (`IsDerivationTree`, Definition 5; cf. Definition 4 for the context-free case), and `mem_language_iff_exists_derivationTree`. |
| `TreeProperties.lean` | Structural invariant `TreeInv` for derivation trees (`treeInv_of_isDerivationTree`), LCA splitting, and terminal/propagating barriers. |
| `TreeSpines.lean` | Right/left spine characterization of nonterminal neighboring paths and the propagating context-locality theorem (`propagating_ctxOnlyOnNeighboring`). |
| `TreePending.lean` | Chronological pending context lists (`leftPending`, `rightPending`), subtree branching counts, and subtree frontier decompositions. |
| `UnboundedSimulation.lean` | The paper's literal unguarded simulation (`paperSimGrammar`), synchronized derivations (`PaperSyncStep`), **Claim 3** (`claim3_paperSim_sound`), and the repaired terminal-guarded simulation `unboundedSimGrammar` proving `isContextFree_of_bounded_ctx`. |
| `Simulation.lean` | Phased `k`-linear simulation grammar (`simGrammar`), soundness (`simGrammar_sound`), completeness (`simGrammar_complete`), and repaired **Claim 4** (`isKLinearLanguage_of_simGrammar`). |
| `RegularSimulation.lean` | Regularity of the phased simulation for left linear core grammars (`isRegular_of_simGrammar_leftLinearCore`). |
| `RightComb.lean` | Right-comb slow-branching conversion (`rightCombGrammar`) and exact tree-degree/context-freedom analysis (`rightCombGrammar_tree_properties`). |
| `MainTheorems.lean` | Headline characterizations: sharp and metalinear **Theorems 1–4** (`theorem1_sharp`, `theorem1_sharp_le`, `theorem1_metalinear`, `theorem2_sharp`, `theorem2_metalinear`, `theorem3_sharp`, `theorem3_literal_iff_isContextFree`, `theorem4_sharp`). |
| `Examples.lean` | **Example 1** (`example1Tree`, Fig. 1) and non-degenerate propagating left linear core context-dependent witnesses (`propCtxGrammar`). |
| `Example2.lean` | **Example 2** (`example2Grammar`, Fig. 2) and the **Section 5** demonstration (`mem_example2Grammar_language_iff`, `example2_sample_word_mem`, `example2Grammar_tree_properties`, `example2Grammar_isFiveLinear`, `example2Grammar_isMetalinear`). |
| `Pumping.lean` | Linear outer and windowed midpoint pumping lemmas (`linear_outer_pumping`, `linear_midpoint_pumping`), `not_isLinearLanguage_L2`, `not_isMetalinear_of_sixAlphabet`, and `not_isRegular_anbn`. |
| `SimCounterexamples.lean` | Public counterexample theorems for literal `paperSimGrammar`, **Claim 2**, **Claim 4**, the fixed-`k` shift in **Theorems 1–2**, and empty-word exclusion in **Theorems 2 and 4**. |
| `Counterexamples.lean` | Public counterexample theorems for exact-degree exclusion in **Theorem 2**, omitted slow-branching in **Theorems 3–4**, **Section 6 / Definition 7**, and unrestricted **Definition 3**. |

## Main Results

Every formalizable definition, lemma, claim, theorem, and example in the source paper (`arXiv:2409.06972v1`) maps 1:1 to public declarations in `Papers.arxiv_2409_06972`:

| Source Item (`main.tex`) | Lean Declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| Definition 1 (`L203–242`): Labeled ordered trees & nonterminal neighboring paths | `LabeledOrderedTree`, `IsParentOf`, `IsDirectLeftSibling`, `IsLeftSibling`, `IsSibling`, `IsPredecessor`, `IsDescendant`, `IsPath`, `frontier`, `IsNonterminalNeighboringPaths` | Faithful |
| Definition 2 (`L246–279`): General, propagating, CF, linear core, left linear core, and KNF grammars | `GeneralRule`, `GeneralGrammar`, `Produces`, `Derives`, `language`, `IsPropagating`, `IsContextFree`, `IsLinearCore`, `IsLeftLinearCore`, `IsKurodaNormalForm` | Faithful |
| Lemma 1 (`L281–288`): RE languages iff linear core general grammars | `lemma1_re_iff_linearCore`, `exists_knf_of_generalGrammar` | Faithful (full KNF conversion proved) |
| Lemma 2 (`L290–299`): CS languages iff propagating linear core general grammars | `lemma2_cs_iff_propagatingLinearCore`, `exists_contextSensitive_of_propagating_linearCore` | Faithful (5-rule locked-step CS conversion proved) |
| Definition 3 (`L300–319`): Linear, `k`-linear, and metalinear grammars/languages | `IsLinear`, `IsKLinear`, `IsLinearLanguage`, `IsKLinearLanguage`, `IsMetalinear`, `isKLinearLanguage_one_iff_isLinearLanguage` | Standard non-reentry (`A, B ≠ S`) enforced; see [Note 2](#2-definition-3-non-reentry-into-the-start-symbol-maintex300-319) |
| Definition 4 (`L321–333`): Derivation trees for linear core GGs without binary rules | `DerivationTree`, `IsDerivationTree` | Captured as the context-free case of `IsDerivationTree` |
| Example 1 (Fig. 1, `L335–395`) | `example1Tree`, `example1Tree_frontier`, `example1Tree_root_children_siblings`, `example1Tree_d_e_h`, `example1Tree_node_e_relations`, `example1Tree_isPath_bejpr`, `example1Tree_neighboring_abejpr_acglqs` | Verified; see [Note 1](#1-example-1-neighboring-path-root-maintex351-352) |
| Definition 5 (`L397–465`): Derivation trees for linear core GGs and context-dependent pairs | `DerivationTree`, `IsDerivationTree`, `IsContextDependent`, `mem_language_iff_exists_derivationTree` | Faithful |
| Definition 6 (`L468–474`): Slow-branching trees & degree `k` | `IsSlowBranching`, `IsSlowBranchingOfDegree`, `IsSlowBranchingOfDegreeLe` | Intended no-terminal-child reading; see [Note 3](#3-definition-6-slow-branching-wording-maintex468-474) |
| Example 2 (Fig. 2, `L477–666`) & Section 5 (`Use`, `L959–1034`) | `example2Grammar`, `example2Grammar_isLinearCore`, `example2Word`, `example2Word_mem_language`, `example2_sample_word_mem`, `mem_example2Grammar_language_iff`, `example2Grammar_tree_properties`, `example2Grammar_isFiveLinear`, `example2Grammar_isMetalinear` | Verified (`5`-linear, degree `4`, context bound `u = 1`); see [Note 7](#7-section-5-language-block-and-context-bound-notes-maintex999-1008) |
| Theorem 1 (`L670–681`): Metalinear / `k`-linear characterization | `theorem1_metalinear`, `theorem1_sharp`, `theorem1_sharp_le` | Metalinear reading faithful; fixed-`k` degree is `k - 1` (repaired + counterexample; see [Note 5](#5-theorems-1-and-2-fixed-k-off-by-one-empty-word-and-exact-degree-maintex670-681-898-904)) |
| Construction `G'` (`L684–703`), Claim 1 (`L726–786`), Claim 2 (`L787–812`), Claim 3 (`L814–869`), Claim 4 (`L874–885`) | `paperSimGrammar`, `PaperSyncStep`, `claim3_paperSim_sound`, `unboundedSimGrammar`, `simGrammar`, `simGrammar_sound`, `simGrammar_complete`, `isKLinearLanguage_of_simGrammar` | Claim 3 verified directly; literal `G'`, Claim 2, and Claim 4 repaired via terminal-guarded phased `simGrammar` (with counterexamples; see [Note 4](#4-construction-g-claim-2-and-claim-4-maintex684-703-787-806-874-877)) |
| Theorem 2 (`L898–909`): Propagating metalinear / `k`-linear characterization | `propagating_ctxOnlyOnNeighboring`, `theorem2_sharp`, `theorem2_metalinear` | Condition (2) redundancy proved; sharp characterization holds for `ε`-free languages (`[] ∉ L`) with degree `≤ k - 1` (see [Note 5](#5-theorems-1-and-2-fixed-k-off-by-one-empty-word-and-exact-degree-maintex670-681-898-904)) |
| Theorem 3 (`L911–926`): Regularity via left linear core GGs | `theorem3_sharp`, `theorem3_literal_iff_isContextFree`, `isRegular_of_simGrammar_leftLinearCore` | Literal statement characterizes `Language.IsContextFree`; repaired with slow-branching degree `≤ k` (see [Note 6](#6-theorems-3-and-4-omitted-slow-branching-condition-maintex911-934)) |
| Theorem 4 (`L928–938`): Propagating regularity via left linear core GGs | `theorem4_sharp` | Repaired with `[] ∉ L` and slow-branching degree `≤ k` (see [Note 6](#6-theorems-3-and-4-omitted-slow-branching-condition-maintex911-934)) |
| Section 6 / Definition 7 (`L1042–1050`): Relaxed slow-branching trees | `IsAltSlowBranching`, `IsAltSlowBranchingOfDegree`, `defAlt_not_metalinear` | Paper's remark confirmed formally by counterexample (see [Note 8](#8-section-6--definition-7-relaxed-slow-branching-maintex1042-1050)) |

## Formalization Notes

During formalization of `arXiv:2409.06972v1`, several literal statements in the source paper (`main.tex`) required small clarifications or refinements to hold unconditionally. Each discrepancy below is accompanied by a compiling, `sorry`-free counterexample theorem under standard Lean axioms and, where applicable, the corresponding sharp repaired theorem.

### 1. Example 1 neighboring-path root (`main.tex:351-352`)

In Example 1 (`main.tex:351-352`, `arXiv:2409.06972v1`), the text states that `cglqs` is neighboring to `bejpr` (unlike `acglqs`), omitting the common parent node `a`. However, Definition 1 (`main.tex:224-225`) defines two nonterminal neighboring paths as $\alpha = (o, m_1, \dots, m_r)$ and $\beta = (o, n_1, \dots, n_s)$ both starting at their shared parent $o$ (which Example 2, `main.tex:661`, also follows by including $S$). Under Definition 1, the neighboring pair in Fig. 1 is `abejpr` and `acglqs`, verified in `Papers.arxiv_2409_06972.example1Tree_neighboring_abejpr_acglqs`.

### 2. Definition 3 non-reentry into the start symbol (`main.tex:300-319`)

In Definition 3 (`main.tex:310-315`, `arXiv:2409.06972v1`), the start-symbol rules $S \to W$ restrict $W \in (V - (T \cup \{S\}))^k$, whereas the linear rules $A \to x$ and $A \to x B y$ write $A, B \in V - T$ without excluding $B = S$. Allowing $B = S$ enables re-entry into $S$ and breaks metalinearness: `Papers.arxiv_2409_06972.unrestricted_kLinear_not_metalinear` proves that the 8-rule grammar `unrestrictedTwoLinG` ($S \to C D \mid A E$, $A \to a S b$, $E \to \varepsilon$, $C \to c C d \mid c d$, $D \to e D f \mid e f$) satisfies `IsUnrestrictedKLinear 2` yet generates a non-metalinear language (`¬ IsMetalinear unrestrictedTwoLinG.language`). Our `GeneralGrammar.IsKLinear` enforces the standard restriction $A, B \neq S$ (matching the textbook definition of $k$-linear grammars).

### 3. Definition 6 slow-branching wording (`main.tex:468-474`)

Definition 6 (`main.tex:468-474`, `arXiv:2409.06972v1`) writes "there is no reachable terminal node from nodes of the path between the root and any branching nonterminal node". Read literally as graph reachability, no terminal leaf could appear anywhere below a branching node. As confirmed by Example 2 (`main.tex:553-556`, Fig. 2), Claim 4 (`main.tex:881`), and Section 5 (`main.tex:1008`), the intended condition is that no node on the path from the root to any branching nonterminal node directly emits a terminal (or $\varepsilon$) child; this is captured by `LabeledOrderedTree.IsSlowBranching`.

### 4. Construction `G'`, Claim 2, and Claim 4 (`main.tex:684-703`, `787-806`, `874-877`)

In the proof of Theorem 1 (`main.tex:684-703`, `arXiv:2409.06972v1`), rule (I) of the constructed context-free grammar $G'$ (`paperSimGrammar`) adds $A_{l \mid r} \to x E_{l \mid r} y$ for arbitrary $x, y \in T^*$ and $l, r \in (P_{cs} \cup \{\varepsilon\})^u$, without checking whether pending context obligations $l$ or $r$ are empty. Consequently, $G'$ can emit terminals between two nonterminals that are still waiting to apply a shared binary rule $A B \to C D$, producing spurious words outside $L(G)$ that cannot be reordered into synchronized steps (Claim 2, `main.tex:787-806`). Furthermore, $G'$ retains branching rules $A_{l \mid r} \to B_{l \mid x} C_{x \mid r}$ from non-initial nonterminals (Claim 4, `main.tex:874-877`, marked `%TODO` in the source).

- **Counterexamples:** `Papers.arxiv_2409_06972.claim2_and_paperSim_counterexample` exhibits the propagating left linear core grammar `paperSimBugG` ($S \to A B$, $B \to b B$, $A B \to C D$, $C \to c$, $D \to d$) with $L(G) = \{cd\}$ and every word having a degree-$1$ slow-branching tree with $u = 1$ (`paperSimBugG_tree_properties`), yet $cbd \in L(G') \setminus L(G)$ and $cbd$ admits no synchronized `PaperSyncStep` derivation. `Papers.arxiv_2409_06972.claim4_counterexample` proves `∀ k, ¬ (paperSimGrammar paperSimBugG 1).IsKLinear k`.
- **Repairs:** Claim 3 (`main.tex:814-819`) holds verbatim and is proved as `claim3_paperSim_sound`. Adding the terminal guard `(l = [] ∨ x = []) ∧ (r = [] ∨ y = [])` gives the sound unbounded simulation `unboundedSimGrammar` (`isContextFree_of_bounded_ctx`), and adding explicit branching-budget tracking gives the phased simulation `simGrammar` satisfying `simGrammar_sound`, `simGrammar_complete`, and repaired Claim 4 (`isKLinearLanguage_of_simGrammar` with degree $k$ yielding $(k + 1)$-linearity).

### 5. Theorems 1 and 2: fixed-`k` off-by-one, empty word, and exact degree (`main.tex:670-681`, `898-904`)

Three boundary details arise in the literal statements of Theorem 1 (`main.tex:670-681`, `arXiv:2409.06972v1`) and Theorem 2 (`main.tex:898-904`):

1. **Branching degree $k$ yields $(k + 1)$-linearity, not $k$-linearity:** A slow-branching tree with $k$ binary branching nonterminal nodes has $k + 1$ linear subtrees (leaves of the branching skeleton). `Papers.arxiv_2409_06972.theorem1_and_2_fixedK_counterexample` proves that $L_2 = \{a^m b^m c^n d^n \mid m, n \ge 1\}$ (`langL2`) is generated by a propagating linear core grammar whose every word admits a slow-branching derivation tree of exact degree $k = 1$ with $u = 0$, yet `¬ IsKLinearLanguage 1 langL2` (`not_isLinearLanguage_L2`).
2. **Propagating linear core grammars are $\varepsilon$-free:** `Papers.arxiv_2409_06972.theorem2_emptyWord_counterexample` shows that $\{\varepsilon\}$ is $1$-linear, whereas no propagating linear core general grammar can generate $\varepsilon$ (`IsLinearCore.not_nil_mem_language_of_isPropagating`).
3. **Propagating grammars cannot pad short words to exact branching degree $k \ge 1$:** Any terminal derivation tree of a propagating linear core general grammar with branching degree $\ge 1$ yields a word of length $\ge 2$ (`Papers.arxiv_2409_06972.two_le_length_of_propagating_branching`). Consequently, `Papers.arxiv_2409_06972.theorem2_exactDegree_counterexample` proves that the $\varepsilon$-free $2$-linear language $\{a\} \cup L_2$ (`langL2PlusA`) admits no propagating linear core general grammar in which every word has a slow-branching derivation tree of exact degree $k$ (for any fixed $k \in \mathbb{N}$).

- **Sharp repairs:** `theorem1_metalinear` captures the existentially quantified metalinear equivalence; `theorem1_sharp` and `theorem1_sharp_le` give the exact fixed-$k$ ($k \ge 1$) characterization of `IsKLinearLanguage k L` via degree $k - 1$ (equivalently $\le k - 1$); and `theorem2_sharp` / `theorem2_metalinear` give the sharp propagating characterization for $\varepsilon$-free languages (`[] ∉ L`) with degree $\le k - 1$ (dropping Condition (2) via `propagating_ctxOnlyOnNeighboring`).

### 6. Theorems 3 and 4: omitted slow-branching condition (`main.tex:911-934`)

The literal statements of Theorem 3 (`main.tex:911-921`, `arXiv:2409.06972v1`) and Theorem 4 (`main.tex:928-934`) omit the slow-branching (bounded branching degree) condition from the derivation-tree hypothesis. Without a branching-degree bound, every context-free grammar in Kuroda normal form is already a left linear core general grammar with $u = 0$ context-dependent pairs, so the literal RHS of Theorem 3 characterizes `Language.IsContextFree` rather than `Language.IsRegular` (`Papers.arxiv_2409_06972.theorem3_literal_iff_isContextFree`).

- **Counterexamples:** `Papers.arxiv_2409_06972.theorem3_and_4_literal_counterexample` shows that `anbnGrammar` ($S \to A B \mid A C$, $C \to S B$, $A \to a$, $B \to b$) is a propagating left linear core general grammar generating $\{a^n b^n \mid n \ge 1\}$ (`langAnBn`) with $u = 0$ context-dependent pairs, yet `¬ langAnBn.IsRegular` (`not_isRegular_anbn`). In addition, `Papers.arxiv_2409_06972.theorem4_emptyWord_counterexample` notes that $\{\varepsilon\}$ is regular but cannot be generated by any propagating left linear core grammar.
- **Sharp repairs:** Over any finite alphabet `[Finite T]`, restoring slow-branching degree $\le k$ yields exact characterizations of regularity (`theorem3_sharp`) and $\varepsilon$-free regularity (`theorem4_sharp`).

### 7. Section 5 language block and context-bound notes (`main.tex:999`, `1008`)

In Section 5 (`Use`, `arXiv:2409.06972v1`), `main.tex:999` writes the terminal pattern of Example 2 loosely as $a^* 0^* 1^* a^* b^* 0^* 1^* c^* a^* 0^* 1^* b^*$, whereas rules (7) ($B \to b B c$) and (15) ($E \to 0 E 1$) couple the middle block to $b^j 0^m 1^m c^j$; the exact language is proved in `Papers.arxiv_2409_06972.mem_example2Grammar_language_iff`. Likewise, `main.tex:1008` writes "$u$ is always $4$" while referring to the branching degree $k = 4$ before correctly stating on `main.tex:1012` that every pair of neighboring paths contains at most $u = 1$ context-dependent pair; both $k = 4$ and $u = 1$ are verified in `Papers.arxiv_2409_06972.example2Grammar_tree_properties`, yielding `example2Grammar_isFiveLinear` and `example2Grammar_isMetalinear`.

### 8. Section 6 / Definition 7 relaxed slow-branching (`main.tex:1042-1050`)

Section 6 (`main.tex:1042-1050`, `arXiv:2409.06972v1`) notes that omitting the no-terminal-child clause of Definition 6 is insufficient to guarantee $k$-linearity. We confirm this formally in `Papers.arxiv_2409_06972.defAlt_not_metalinear`: the propagating linear core grammar `altGrammar` ($S \to a S b \mid a B b$, $B \to C D$, $C \to c C d \mid c d$, $D \to e D f \mid e f$) generates $\{a^p c^m d^m e^n f^n b^p \mid p, m, n \ge 1\}$ with every word admitting a derivation tree satisfying `IsAltSlowBranchingOfDegree 1` and $u = 0$, yet `¬ IsMetalinear altGrammar.language`.

## Verification

All declarations build and pass Lean 4 module-system, axiom, and linter checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

```bash
lake build
lake exe module-system Papers.arxiv_2409_06972
lake exe axioms Papers
lake exe runLinter --no-build
```
