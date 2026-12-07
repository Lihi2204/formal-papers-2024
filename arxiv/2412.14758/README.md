# Semantic Foundations of Reductive Reasoning (`arXiv:2412.14758`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Semantic Foundations of Reductive Reasoning* by Alexander V. Gheorghiu and
David J. Pym (`arXiv:2412.14758`, *Topoi* 2024, Special issue *'Meaning and Understanding via
Proofs'*).

## Formalization Notes

- **Paper**: Alexander V. Gheorghiu and David J. Pym, *"Semantic Foundations of Reductive
  Reasoning"*, `arXiv:2412.14758` (*Topoi* 2024, Special issue *'Meaning and Understanding via
  Proofs'*).
- **Compiled source**: `main.tex`.

Below we record three minor statement discrepancies encountered while formalizing the compiled TeX
source in Lean 4, together with their compiling counterexamples and amended statements inside
`namespace Papers.arxiv_2412_14758`.

---

### 1. Section 1: Inductive and Coinductive String Fixed-Point Example (`main.tex`, lines 176–207)

- **Compiled source statement**:
  1. Lines 177–184 define a subset $\mathbb{S}$ of finite strings over $\{a, b\}$ inductively by
     $\varepsilon \in \mathbb{S}$, $w \in \mathbb{S} \Longrightarrow aw \in \mathbb{S}$, and
     $aw \in \mathbb{S} \Longrightarrow baw \in \mathbb{S}$, and state that $\mathbb{S}$ is "the set
     of strings of $a$ and $b$ with no two subsequent $b$s."
  2. Lines 186–206 define the monotone operator
     $$f(X) := X \cup \{\varepsilon\} \cup \{aw \mid w \in X\} \cup \{baw \mid aw \in X\}$$
     and state that its greatest fixed point $\mathbb{S}'$ consists of strings over $\{a, b\}$ with
     no consecutive occurrences of $b$.
- **Note**:
  1. Every rule introducing $b$ in $\mathbb{S}$ requires an immediately following $a$ ($aw \mapsto
     baw$), so finite strings ending in $b$ (such as the length-$1$ string $b$, which contains no
     two consecutive $b$s) are excluded from $\mathbb{S}$.
  2. Because the operator $f$ explicitly unions with $X$ ($X \subseteq f(X)$ for every set $X$),
     every inflationary fixed point above the universe of strings is preserved; in particular, the
     full set of strings $X = \mathrm{Set.univ}$ satisfies $f(\mathrm{Set.univ}) =
     \mathrm{Set.univ}$, so the greatest fixed point of $f$ is $\mathrm{Set.univ}$ and contains
     strings with consecutive $b$s such as $bb$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2412_14758.not_noConsecB_singleton_b` (`Denotational.lean`): proves
    `¬ NoConsecB [.b]` on the length-1 string `[.b]` (which contains no adjacent `.b` entries).
  - `Papers.arxiv_2412_14758.coindErratumOp_gfp_eq_univ` and
    `Papers.arxiv_2412_14758.erratum_coind_gfp_counterexample` (`Denotational.lean`): prove that
    `OrderHom.gfp coindErratumOp = Set.univ` and exhibit `[.b, .b] ∈ OrderHom.gfp coindErratumOp`
    with consecutive `.b` entries.
- **Amended statements in Lean**:
  - `Papers.arxiv_2412_14758.noConsecB_iff_no_adj_b_and_getLast_ne_b` (`Denotational.lean`):
    characterizes `NoConsecB w` (and equivalently `w ∈ OrderHom.lfp noConsecBOp`, as well as
    `w ∈ OrderHom.lfp coindErratumOp`) sharply as having no adjacent `.b`s *and* not ending in `.b`.
  - `Papers.arxiv_2412_14758.mem_gfp_noConsecBStreamOp_iff` and
    `Papers.arxiv_2412_14758.iInter_iterate_noConsecBStreamOp_univ` (`Denotational.lean`): pass to
    infinite streams `Stream' AbChar` and drop the inflationary $X \cup$ and finite $\{\varepsilon\}$
    clauses via `noConsecBStreamOp(X) = {a · s | s ∈ X} ∪ {b · a · s | a · s ∈ X}`, proving that
    `OrderHom.gfp noConsecBStreamOp` (and $\bigcap_{n \in \mathbb{N}} f^n(\top)$) equals the exact
    set of infinite streams over $\{a, b\}$ without consecutive `.b`s.

---

### 2. Section 3.1, Example 5: Termination T2 Irreducibility Condition (`main.tex`, lines 390–392)

- **Compiled source statement**:
  With $\rho_1: (\varphi \supset \psi, \Gamma \triangleright \chi) \mapsto \{(\varphi \supset \psi,
  \Gamma \triangleright \varphi), (\psi, \varphi \supset \psi, \Gamma \triangleright \chi)\}$
  (Example 3) and $\rho_2: (\varphi, \Gamma \triangleright
  \varphi) \mapsto \varnothing$ (Example 4), Example 5 states: *"When $\varphi \neq
  \psi$, the goal $(\varphi \triangleright \psi)$ is irreducible using the reduction operators
  $\{\rho_1, \rho_2\}$."*
- **Note**:
  While $\varphi \neq \psi$ prevents $\rho_2$ from applying to $(\varphi \triangleright \psi)$,
  $\rho_1$ (`impLeftOp`, selecting the rightmost implication in the antecedent) matches any
  singleton-antecedent sequent $(\varphi \triangleright \psi)$ ($\Gamma = \varnothing$) whose sole
  antecedent formula $\varphi$ is an implication. Whenever $\varphi = \chi_1 \supset \chi_2$ with
  $(\chi_1 \supset \chi_2) \neq \psi$, $\rho_1$ applies to $(\varphi \triangleright \psi)$, so
  $\{(\varphi \triangleright \psi)\}$ is reducible under $\{\rho_1, \rho_2\}$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2412_14758.erratum_t2_counterexample` (`Denotational.lean`): takes $\varphi =
    p_0 \supset p_1$ and $\psi = p_2$, proves $\varphi \neq \psi$, and proves
    `¬ IsIrreducibleState ljImpAxOps {[φ] ▷ ψ}`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2412_14758.ex_t2_repaired` and
    `Papers.arxiv_2412_14758.isIrreducibleState_singleton_iff` (`Denotational.lean`): prove that
    `IsIrreducibleState ljImpAxOps {⟨[φ], ψ⟩}` holds if and only if `φ ≠ ψ` and `∀ χ₁ χ₂, φ ≠
    χ₁.imp χ₂` (for instance, whenever $\varphi$ and $\psi$ are distinct propositional variables or
    non-implicational formulas).

---

### 3. Section 4.1: Turi–Plotkin Bialgebra Coalgebra Signature and Empty-State Clause (`main.tex`, lines 632–643)

- **Compiled source statement**:
  Over state space $X = \mathrm{List}(\mathbb{GOALS})$ with list monad algebra $\alpha:
  \mathrm{List}(X) \to X$ (list concatenation) and distributive law $\lambda: \mathrm{List} \circ
  \mathcal{P}_{<\omega} \Rightarrow \mathcal{P}_{<\omega} \circ \mathrm{List}$
  ($[X_1, \dots, X_n] \mapsto \{[x_1, \dots, x_n] \mid x_i \in X_i\}$), lines 635–637 write the
  coalgebra map as $\beta : X \to \mathcal{P}_{<\omega}(\mathrm{List}(X))$ (a typographic slip for
  $\beta : X \to \mathcal{P}_{<\omega}(X)$, since $X = \mathrm{List}(\mathbb{GOALS})$ already wraps
  lists of goals and the pentagonal law on line 628 is $\beta \circ \alpha = S\alpha \circ \lambda
  \circ T\beta$ for $T = \mathrm{List}$ and $S = \mathcal{P}_{<\omega}$) defined by
  $$\beta(S) = \{S' \in \mathrm{List}(\mathbb{GOALS}) \mid \exists \rho \in \mathsf{A} : S
  \overset{\rho}{\longrightarrow} S'\}.$$
- **Note**:
  Under the small-step operational rules $(\uparrow_\rho)$ and $(\uparrow)$ (`main.tex`, lines
  588–608), the empty goal list $S = []$ (`\Box`) has no outgoing small-step transitions, so the
  literal set $\{S' \mid \exists \rho \in \mathsf{A} : [] \overset{\rho}{\longrightarrow} S'\}$ is
  $\varnothing$. Evaluating the pentagonal law $\beta \circ \alpha = S\alpha \circ \lambda \circ
  T\beta$ on the empty outer list $[] \in \mathrm{List}(X)$, however, gives
  $(\beta \circ \alpha)([]) = \beta([])$ on the left-hand side and
  $(S\alpha \circ \lambda \circ T\beta)([]) = S\alpha(\lambda([])) = S\alpha(\{[]\}) = \{[]\}$ on
  the right-hand side, because the empty Cartesian product $\lambda([])$ is the singleton $\{[]\}$.
  Consequently, any coalgebra $\beta : X \to \mathcal{P}_{<\omega}(X)$ satisfying the pentagonal law
  with $\alpha = \mathrm{List.flatten}$ and $\lambda$ must satisfy $\beta([]) = \{[]\} \neq
  \varnothing$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2412_14758.not_pentagon_naiveOpCoalg` and
    `Papers.arxiv_2412_14758.erratum_bialgebra_empty_counterexample` (`Operational.lean`): define
    `naiveOpCoalg` faithfully by $S \mapsto \{S' \mid \exists a,\, S \xrightarrow{R(a)} S'\}$ and
    prove that it violates the Turi–Plotkin pentagonal law on every action family `R` (evaluated at
    `[] : List (List Goals)`).
- **Amended statements in Lean**:
  - `Papers.arxiv_2412_14758.opBialgebra`, `Papers.arxiv_2412_14758.opBialgebra_pentagon`,
    `Papers.arxiv_2412_14758.mem_opBialgebra_coalg_iff_opSmallStep`, and
    `Papers.arxiv_2412_14758.mem_opBialgebra_coalg_nil_iff` (`Operational.lean`): construct the
    canonical Turi–Plotkin free bialgebra on $X = \mathrm{List}(\mathbb{GOALS})$ induced by the
    single-goal destructor `opDestructor : Goals → Finset (List Goals)`, proving that it satisfies
    the pentagonal law unconditionally, agrees with $\{S' \mid \exists a,\, S \xrightarrow{R(a)}
    S'\}$ on every nonempty state $S \neq []$, and maps $[] \mapsto \{[]\}$ (treating the empty goal
    state as an idle/self-looping terminal configuration in the induced coalgebra).

## Source & Attribution

- **Title**: *Semantic Foundations of Reductive Reasoning*
- **Author(s)**: Alexander V. Gheorghiu, David J. Pym
- **Copyright**: Copyright © 2025 Alexander V. Gheorghiu, David J. Pym (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14758 (`arXiv:2412.14758v3`); Topoi 2024, Special issue 'Meaning and Understanding via Proofs'
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations specific to this paper live inside `namespace Papers.arxiv_2412_14758` and are
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
external `megatheorem` axioms and no unproved conjecture hypotheses.

- **Formalized scope**: Sections 1 and 3–5 of `main.tex`, including
  the inductive/coinductive string fixed-point preliminaries in Section 1, denotational reduction
  operators, termination conditions T1/T2, greatest-fixed-point reduction spaces, reduction trees,
  Worrell stage-$2\omega$ coalgebraic coherence (Theorem 10), deductive soundness and completeness
  (Proposition 11) in Section 3, GSOS small-step/large-step operational semantics, Turi–Plotkin
  bialgebra models, process-algebra control operators, reduction-operator compositions, and Milner's
  tactical proof semantics in Section 4, and control-regime expressivity, substructural
  multiplicative conjunction splitting, and Hodas–Miller input/output resource management in
  Section 5, together with all numbered definitions, propositions, theorems, examples, and
  mathematical reduction-tree/input-output diagrams (Figures 3–4 and Example 21).
- **Narrative sections without formal theorems**: Section 2 (*The Semantics of Reductive Logic*,
  including the conceptual correspondence diagrams in Figures 1–2) and Section 6 (*Conclusion*) are
  historical and philosophical exposition without new formal definitions or theorems.
- **Statement discrepancies**: Three minor statement discrepancies in `main.tex` (in the Section 1
  string fixed-point example, the Section 3.1 T2 irreducibility example, and the Section 4.1
  empty-state Turi–Plotkin bialgebra clause) are documented with compiling counterexamples and sharp
  repairs in `## Formalization Notes`.

## Module Overview

### Paper Modules (`Papers/arxiv_2412_14758/`)

- [`Denotational.lean`](Papers/arxiv_2412_14758/Denotational.lean):
  - **Section 1**: Inductive string predicate `NoConsecB`, monotone
    operator `noConsecBOp`, Kleene $\omega$-chain convergence (`mem_lfp_noConsecBOp_iff`,
    `iUnion_iterate_noConsecBOp_empty`), infinite-stream coinductive operator `noConsecBStreamOp`
    and dual $\omega^{\mathrm{op}}$-chain convergence (`mem_gfp_noConsecBStreamOp_iff`,
    `iInter_iterate_noConsecBStreamOp_univ`), alongside counterexamples for the inflationary finite
    string operator (`not_noConsecB_singleton_b`, `erratum_coind_gfp_counterexample`).
  - **Section 3.1**: Denotational reduction operators
    `ReductionOp`, single-operator transitions `RedStep`, system transitions `RedSystemStep` and
    `ReducesTo`, termination conditions T1 (`IsEmptyState`) and T2 (`IsIrreducibleState`), system
    soundness/completeness (`IsSystemSound`, `IsSystemComplete`), Alice–Bob goal reductions
    (`aliceBobRedOp`), intuitionistic implication/axiom examples (`impLeftOp`, `axHeadOp`,
    `ex_infinite_reduction`, `ex_t1_terminating`, `erratum_t2_counterexample`, `ex_t2_repaired`,
    `isIrreducibleState_singleton_iff`).
  - **Section 3.3**: Set-premised `DeductiveSystem`, faithfulness (`IsFaithful`), adequacy
    (`IsAdequate`), Proposition 11 (`isSystemSound_of_isFaithful`,
    `isSystemComplete_of_isAdequate`), and instantiation on intuitionistic propositional sequents
    bridging to `PropForm.LIProves` (`ljImpAxCalculus_provable_liProves`).
- [`ReductionSpace.lean`](Papers/arxiv_2412_14758/ReductionSpace.lean):
  - **Section 3.2**: Collected destructor `redDestructor` and subgoal union `subgoalsOf`, cofree
    comonad carrier `RedSpace` and `redSpaceComonad` for $\mathcal{P}_{<\omega} \circ
    \mathcal{P}_{<\omega}$, non-tautological Knaster–Tarski greatest-fixed-point specification
    `IsReductionSpaceFor` (Definition 6), existence and uniqueness
    (`existsUnique_isReductionSpaceFor`, `reductionSpace`, `reductionSpace_bullet_existsUnique`),
    coinductive and well-founded reduction trees (`RedTree`, `IsReductionTree`, `FinReductionTree`,
    `nonempty_finReductionTree_iff_reducesTo_empty`), Figures 3–4 (`ex_fig_reduction_space`,
    `figReductionTree`, `ex_fig_reduction_tree`), Worrell stage-$2\omega$ approximants `redNabla`,
    and Theorem 10 (`redNabla_eq_reductionSpace`).
- [`Tactical.lean`](Papers/arxiv_2412_14758/Tactical.lean):
  - **Section 4.1 (Compositions) & Section 4.2**: List-valued
    reduction operators `ListRedOp`, Milner `Procedure`s and `Tactic`s, `Tactic.IsValid` and
    `ListRedOp.IsValid` (including separation when procedures are restricted vs. equivalence over
    `Set.univ`), reduction-operator compositions `RedOpComposition` and sequential tacticals
    (`tacticThen`, `listRedOpSeq`, `seqComposition`), Alice–Bob timestamped arrival/wait models
    (`AliceBobEvent`, `waitProcedure`, `aliceBobTactic_isValidAt_iff`,
    `aliceBobEvening_not_isValid`), and Milner's proof-search machine (Example 19,
    `TarskianConsequence`, `milner_isValid_listRedOp_iff_admissible`, `lkConsequence`,
    `impRightTactic_isValid`).
- [`Bialgebra.lean`](Papers/arxiv_2412_14758/Bialgebra.lean):
  - **Section 4.1 (Bialgebra bridge)**: Local compatibility aliases (`FunctorDistributiveLaw`,
    `Bialgebra`, `MonadFunctorDistributiveLaw` with monad unit/multiplication coherence laws,
    `listFinsetDistributiveLaw`, `listFinsetFreeCoalg`, `listFinsetFreeBialgebra`) delegating to
    `PaperLib.CategoryTheory.Monad.Endofunctor.Bialgebra` in support of `Operational.lean`.
- [`Operational.lean`](Papers/arxiv_2412_14758/Operational.lean):
  - **Section 4.1**: GSOS small-step and large-step operational
    semantics (`OpSmallStep`, `OpLargeStep`), Turi–Plotkin bialgebra model (`opDestructor`,
    `opBialgebra`, `opBialgebra_pentagon`, `erratum_bialgebra_empty_counterexample`), process
    algebra of reduction actions (`RedAction`, `ActionStep`, `;`, `+`, `*`, `actionStep_sound`),
    and operational faithfulness/adequacy implying soundness/completeness (`opSound_of_isOpFaithful`,
    `opComplete_of_isOpAdequate`).
- [`Control.lean`](Papers/arxiv_2412_14758/Control.lean):
  - **Section 5**: Realizability of sequential process control (`;`) by
    reduction-operator composition (`seqComposition_realizes_seq`, `exists_redOpComposition_seq`)
    versus impossibility of realizing nondeterministic choice (`+`) by any binary
    `RedOpComposition` (`not_exists_redOpComposition_choice`); multiplicative conjunction splitting
    both in the commutative multiset setting with exchange (`CommMultSequent`, `CommMultProves`,
    `commTensorSplitOp`, `commMultAxOp`, `opLargeStep_commMultSplitAct_iff_commMultProves`,
    `ex_commMultiplicative_split_choice`) and in the ordered non-commutative fragment (`MultForm`,
    `MultProves`, `tensorSplitOp`, `multAxOp`, `opLargeStep_multSplitAct_iff_multProves`,
    `ex_multiplicative_split_choice`); and Hodas–Miller input/output resource threading in both
    the commutative multiset (`CommIOProves`, `commIORun`, `CommIOProves.out_unique`,
    `commIOProves_zero_iff_commMultProves`, `ex_commIOProves_multiplicative`) and ordered
    (`IOProves`, `ioRun`, `IOProves.out_unique`, `ioProves_nil_iff_multProves`,
    `ex_ioProves_multiplicative`) settings.

### Shared Library Prerequisites (`PaperLib/`)

- `PaperLib/CategoryTheory/Monad/Endofunctor/FinalSequence.lean`: Finitary set endofunctors
  (`finsetFunctor`, `listFunctor`, `Endofunctor.prodFunctor`), ordinal final sequence up to
  $2\omega$, Trnková's finite-intersection lemma, and Worrell's stage-$2\omega$ terminal coalgebra
  theorem (`terminalCoalgebraOfHasFiniteSupport`), plus $\omega$-non-stabilization and powerset
  non-stabilization sharpness witnesses.
- `PaperLib/CategoryTheory/Monad/Endofunctor/CofreeComonad.lean`: Cofree comonad `cofreeComonad`
  and forgetful–cofree adjunction `cofreeCoalgebraAdjunction` on finitary set endofunctors via
  stage $2\omega$, together with `cofreeNabla` and specialization to
  $\mathcal{P}_{<\omega} \circ \mathcal{P}_{<\omega}$.
- `PaperLib/CategoryTheory/Monad/Endofunctor/Bialgebra.lean`: Functorial distributive laws
  (`FunctorDistributiveLaw`), monad–endofunctor distributive laws
  (`MonadEndofunctorDistributiveLaw` with `unit_law` and `mul_law`), $(T, S, \lambda)$-bialgebras
  (`Bialgebra`), Turi–Plotkin's free bialgebra theorem (`freeBialgebra`, `freeBialgebraHomEquiv`),
  and the Cartesian product distributive law
  `listFinsetDistributiveLaw : listMonad ∘ finsetFunctor ⇒ finsetFunctor ∘ listMonad`.
- Upstream `PaperLib.Logic.ProofTheory.SequentCalculus.Defs` and
  `PaperLib.Logic.ProofTheory.HilbertCompleteness`: Propositional formulas `PropForm` and
  Gentzen `LK`/`LI` sequent calculi reused in the proof-search instantiations of Sections 3.3 and
  4.2.
