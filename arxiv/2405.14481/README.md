# A logic of judgmental existence and its relation to proof irrelevance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivo Pezlar, *A logic of judgmental existence and its relation to proof
irrelevance*, `arXiv:2405.14481v1` ([https://arxiv.org/abs/2405.14481](https://arxiv.org/abs/2405.14481)).

## Formalization Notes

All claims below concern the compiled LaTeX source `main.tex`
(`arXiv:2405.14481v1`). Each discrepancy admits a clean repair under which the downstream
theorems in Section 3 are formally proved under standard Lean axioms; every counterexample and
amended theorem cited below is proved in `Papers.arxiv_2405_14481`.

### 1. Recursive Clauses of Existential Substitution (Section 3.2.1, `main.tex:1128-1138`)

- **Statement in `arXiv:2405.14481v1`**: In Section 3.2.1 (`main.tex:1128-1138`), the six-clause
  definition of $\llbracket e / x \rrbracket e'$ maps $\langle e'' \rangle_{\mathrm{j}}$,
  $\lambda_{\mathrm{j}} x.\, e''$, and $\mathsf{ap}_{\mathrm{j}}(e'', t)$ to
  $\langle \llbracket e'' / x \rrbracket e' \rangle$,
  $\lambda_{\mathrm{j}} x.\, \llbracket e'' / x \rrbracket e'$, and
  $\mathsf{ap}_{\mathrm{j}}(\llbracket e'' / x \rrbracket e', t)$, respectively.
- **Note**: Wrapping the recursive result inside the outer constructor of $e$ changes the
  syntactic constructor and target type of $e'$ (for instance, turning an expression $e'$ of type
  $\gamma$ into a $\langle \cdot \rangle$-expression or $\lambda_{\mathrm{j}}$-expression that no
  longer has type $\gamma$), violating Lemma 5 (`sub1`, `main.tex:1173`). Clause 5 also uses the
  substituted variable $x$ directly as the binder in $\lambda_{\mathrm{j}} x.\, \cdot$.
- **Verified counterexamples (`Papers/arxiv_2405_14481/CompSyntax.lean`)**:
  - `Papers.arxiv_2405_14481.paperHereditarySubst_counterexample_boxJ`: with the verbatim
    formula `Expr.paperHereditarySubst`, substituting $\Gamma \vdash \langle 0 \rangle_{\mathrm{j}}
    \therefore \triangle p$ into $\Gamma, 2 : \triangle p \vdash \mathsf{ap}(1, 2) \therefore q$
    yields $\langle \mathsf{ap}(1, 0) \rangle$, which is not typable at $q$.
  - `Papers.arxiv_2405_14481.paperHereditarySubst_counterexample_closed_lamJ`: in the empty
    context `[]`, substituting $\cdot \vdash \lambda_{\mathrm{j}} 0.\, \mathsf{let}\;\langle 1
    \rangle\;\mathsf{be}\;0\;\mathsf{in}\;1 \therefore \triangle p \to p$ into
    $3: \triangle p \to p \vdash \lambda 2.\, \mathsf{ap}(2, 3) \therefore ((\triangle p \to p) \to
    q) \to q$ produces an ill-typed expression under `Expr.paperHereditarySubst`.
  - `Papers.arxiv_2405_14481.paperHereditarySubst_counterexample_closed_apJ`: in the empty
    context `[]`, substituting $\cdot \vdash \mathsf{ap}_{\mathrm{j}}(\lambda_{\mathrm{j}} 0.\,
    \langle 0 \rangle_{\mathrm{j}}, \lambda 1.\, 1) \therefore \triangle(p \to p)$ into
    $3 : \triangle(p \to p) \vdash \mathsf{let}\;\langle 2 \rangle\;\mathsf{be}\;3\;\mathsf{in}\;2
    \therefore p \to p$ produces an ill-typed expression under `Expr.paperHereditarySubst`.
- **Formalization**: In `Expr.hereditarySubst` (`CompSyntax.lean`), Clause 4 evaluates
  $\llbracket \langle e'' \rangle_{\mathrm{j}} / x \rrbracket e'$ to $[\langle e'' \rangle / x] e'$,
  and the non-eliminative proof-irrelevant cases $\lambda_{\mathrm{j}}$ and $\mathsf{ap}_{\mathrm{j}}$
  are internalized via $\mathsf{let}\;\langle x \rangle\;\mathsf{be}\;\langle e \rangle\;\mathsf{in}\;e'$.
  Under this definition, Lemma 5 (`comp_sub1`, `comp_sub1_rel`, `comp_sub2`) holds unconditionally.

### 2. Guard Condition and Scrutinee Congruence for $\triangle\mathrm{C}$ / $\triangle\mathrm{Cj}$ (Section 3.1, `main.tex:1018-1022, 1087-1091, 1314-1322`)

- **Statement in `arXiv:2405.14481v1`**: The reduction rules $\triangle\mathrm{C}$ and
  $\triangle\mathrm{Cj}$ (`main.tex:1018-1022` and `1087-1091`) state
  $\Gamma \vdash \mathsf{let}\;\langle x \rangle\;\mathsf{be}\;\langle e' \rangle\;\mathsf{in}\;e
  \Longrightarrow \llbracket e' / x \rrbracket e$ for arbitrary $e' \therefore \varphi$ (and write
  $\Gamma \vdash t : \triangle\varphi$ / $\Gamma \vdash e'' \existsJ \triangle\varphi$ as the second
  premise), while Section 3.1 lists $\mathsf{apC}$ / $\mathsf{apCj}$ without explicit scrutinee
  congruence rules $\mathsf{letC}$ / $\mathsf{letCj}$, even though the proof of Lemma 8
  (`main.tex:1314-1322`) reduces the scrutinee inside `let`.
- **Discrepancy and counterexamples (`Papers/arxiv_2405_14481/Reduction.lean`)**:
  - `Papers.arxiv_2405_14481.raw_exiC_breaks_subject_reduction`: evaluating unguarded
    $\triangle\mathrm{C}$ via `Expr.paperHereditarySubst` on
    $\mathsf{let}\;\langle 2 \rangle\;\mathsf{be}\;\langle \langle 0 \rangle_{\mathrm{j}} \rangle\;
    \mathsf{in}\;\mathsf{ap}(1, 2)$ breaks Lemma 6 (Subject Reduction, `main.tex:1196-1198`).
  - `Papers.arxiv_2405_14481.unguarded_exiC_self_loop`: even with the type-preserving
    `Expr.hereditarySubst`, applying $\triangle\mathrm{C}$ without a substitutability guard to the
    closed typed expression $\mathsf{let}\;\langle 1 \rangle\;\mathsf{be}\;\langle \lambda_{\mathrm{j}}
    0.\, 0 \rangle\;\mathsf{in}\;1$ yields $(\lambda_{\mathrm{j}} 0.\, 0).\mathrm{hereditarySubst}\;
    1\;1 = \mathsf{let}\;\langle 1 \rangle\;\mathsf{be}\;\langle \lambda_{\mathrm{j}} 0.\, 0 \rangle\;
    \mathsf{in}\;1$, creating a one-step self-loop that breaks Theorem 1 (Strong Normalization,
    `main.tex:1377-1379`).
- **Formalization**: `RedStep` and `CtxRedStep` (`Reduction.lean`) include scrutinee
  congruence (`letCongr`/`letC` and `letCongrJ`/`letCJ`) and require `e'.IsSubstitutable` on
  $\triangle\mathrm{C}$ and $\triangle\mathrm{Cj}$ (`exiBeta`/`exiC` and `exiBetaJ`/`exiCJ`),
  restricting direct elimination to proof terms, `.boxJ`, and nested `letBox`/`letBoxJ` chains.
  With these conditions, Lemma 6 (`subject_reduction`), Lemma 8 (`fundamental_lemma`), and Theorem 1
  (`strong_normalization`, `isTerminating_ctxRedStep`, `isChurchRosser_ctxRedStep`) all hold.

### 3. Reducibility Predicate $\mathbf{R}$ and Closed Proof-Irrelevant Normal Forms (Section 3.2.3, `main.tex:1233-1259, 1377-1383`)

- **Statement in `arXiv:2405.14481v1`**: In Section 3.2.3 (`main.tex:1233-1252`),
  $\Gamma \vdash e \star \triangle \varphi \in \mathbf{R}$ requires
  $\Gamma \vdash e \Longrightarrow \langle a \rangle$ for a proof term $a$ with
  $\Gamma \vdash a : \varphi \in \mathbf{R}$, and
  $\Gamma \vdash e \star \varphi \to \psi \in \mathbf{R}$ requires
  $\Gamma \vdash e \Longrightarrow \lambda x.\, t$ for a proof term $t$ even when
  $\star = \mathord{\therefore}$, while omitting the atomic proposition base case $p$.
- **Discrepancy and counterexamples (`Papers/arxiv_2405_14481/Normalization.lean`)**:
  - `Papers.arxiv_2405_14481.paper_inR_exi_counterexample`: the closed typed expression
    $\cdot \vdash \langle \lambda_{\mathrm{j}} 0.\, \mathsf{let}\;\langle 1 \rangle\;\mathsf{be}\;0\;
    \mathsf{in}\;1 \rangle: \triangle(\triangle p \to p)$ satisfies `InR`, yet no proof term $a$
    satisfies $\cdot \vdash a : \triangle p \to p$.
  - `Papers.arxiv_2405_14481.paper_inR_imp_irr_counterexample`: the closed typed normal form
    $\cdot \vdash \lambda_{\mathrm{j}} 0.\, 0 \therefore p \to p$ satisfies `InR`, yet never reduces
    to any proof-relevant $\lambda x.\, t$.
  - `Papers.arxiv_2405_14481.closed_irr_neutral_normalForm`: in proof-irrelevant mode,
    $\cdot \vdash \mathsf{ap}_{\mathrm{j}}(\lambda 0.\, 0, \lambda 1.\, 1) \therefore p \to p$ is a
    well-typed closed normal form under `CtxRedStep []` that is neutral rather than canonical.
- **Formalization**: `Red` / `InR` (`Normalization.lean`) includes atomic strong normalization,
  tests implication against both `.apJ` and `.ap` (after reduction to a proof term), and requires
  reducible proof-irrelevant witnesses inside both `.box` and `.boxJ` reducts. Under this
  definition, every well-typed expression reduces to a well-typed normal form (`existence_of_value`,
  `strong_normalization`, matching Lemma 7 and Theorem 1), and every closed proof-relevant
  expression reduces to a canonical introduction value (`closed_rel_imp_canonical`,
  `closed_rel_exi_canonical`, `strong_normalization_closed`).

### 4. Well-Typedness Premise for Backward Preservation (Lemma 9, `main.tex:1385-1387`)

- **Statement in `arXiv:2405.14481v1`**: Lemma 9 (`main.tex:1385-1387`) states: if
  $\Gamma \vdash e' \star \varphi \in \mathbf{R}$ and $\Gamma \vdash e \Longrightarrow e'$, then
  $\Gamma \vdash e \star \varphi \in \mathbf{R}$, without an explicit typing hypothesis on $e$.
- **Discrepancy and counterexamples (`Papers/arxiv_2405_14481/Normalization.lean`)**: Because the
  contextual reduction judgment $\Gamma \vdash e \Longrightarrow e'$ (`CtxRedStep`) carries
  neither a typing mode nor a type, and the congruence rule $\mathsf{apC}$ (`main.tex:998-1000`)
  does not constrain the function position to be a well-typed proof term, subject expansion fails
  in **both** typing modes:
  - `Papers.arxiv_2405_14481.lemma9_fails_without_hasType_rel` (`.rel` mode): in
    $\Gamma = [(0, p)]$, $\mathsf{ap}_{\mathrm{j}}(\lambda_{\mathrm{j}} 1.\, 0, 0) \Longrightarrow
    0$ by $\to\mathrm{Cj}$, where $0$ satisfies `InR Γ (.var 0) .rel (.atom p)` yet the redex is
    not a proof term (`¬ HasType Γ e .rel (.atom p)`).
  - `Papers.arxiv_2405_14481.lemma9_fails_without_hasType_irr` (`.irr` mode): in
    $\Gamma = [(0, p \to p), (2, p)]$, $\mathsf{ap}(\mathsf{ap}_{\mathrm{j}}(\lambda_{\mathrm{j}}
    1.\, 0, 2), 2) \Longrightarrow \mathsf{ap}(0, 2)$ by $\mathsf{apC}$ + $\to\mathrm{Cj}$, where
    $\mathsf{ap}(0, 2)$ satisfies `InR Γ (.ap (.var 0) (.var 2)) .irr (.atom p)` yet the redex
    places a non-term in the function position of `.ap` and is ill-typed in both modes.
- **Formalization**: `inR_backward_preservation` (`Normalization.lean`) adds the explicit
  well-typedness premise `(ht : HasType Γ e m φ)`, matching all downstream uses in the proof of
  Lemma 8 (`fundamental_lemma`).

### 5. Freshness Side Condition for Local Expansion (`CtxExpandStep`, `main.tex:991-1101`)

- **Statement in `arXiv:2405.14481v1`**: The local expansion rules $\to\mathrm{CE}$,
  $\triangle\mathrm{CE}$, $\to\mathrm{CEj}$, and $\triangle\mathrm{CEj}$
  (`main.tex:991-995, 1028-1032, 1060-1064, 1096-1100`) introduce a bound variable $x$ implicitly
  assumed fresh under Barendregt's variable convention.
- **Formalization**: In named syntax, `CtxExpandStep` (`Reduction.lean`) explicitly includes the
  standard freshness side condition `x ∉ e.freeVars`, which is sharp for typing preservation
  (`CtxExpandStep.preserves_hasType`): for example, expanding $0 : p \to p$ in
  $\Gamma = [(0, p \to p)]$ at $x = 0$ produces $\lambda 0.\, \mathsf{ap}(0, 0)$, which fails to
  type-check because the binder shadows $0 : p \to p$ with $0 : p$.

## Source & Attribution

- **Title**: *A logic of judgmental existence and its relation to proof irrelevance*
- **Author(s)**: Ivo Pezlar
- **Copyright**: Copyright © 2024 Ivo Pezlar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14481 (`arXiv:2405.14481v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers.arxiv_2405_14481` and the supporting textbook module
`PaperLib/Logic/Intuitionistic/LaxLogic.lean` compile with zero `sorry`s under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every compiled definition, logical and computational inference rule,
substitution and structural lemma, modal equivalence, subject reduction, strong normalization,
Church–Rosser confluence, propositional truncation correspondence, and lax-logic translation
presented in `main.tex` (`arXiv:2405.14481v1`). The Section 3 statement-level repairs and sharp
local hypotheses—the verbatim recursive formula for hereditary substitution, the guarded modal
reduction rules $\triangle\mathrm{C}$ / $\triangle\mathrm{Cj}$ with scrutinee congruence, the
repaired clauses for the reducibility predicate $\mathbf{R}$, the explicit well-typedness premise
on Lemma 9 (`inR_backward_preservation`), and the named-syntax freshness guard on
`CtxExpandStep`—are documented with explicit counterexamples and proved in amended form in
`## Formalization Notes`. No external pillars or conjecture axioms are used.

## Module Map

### Shared Mathematical Infrastructure
- [`PaperLib/Logic/Intuitionistic/LaxLogic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Logic/Intuitionistic/LaxLogic.lean) — Implicational judgmental propositional lax logic (`LaxLogic.LaxFormula`, `LaxLogic.Derives`), Fairtlough–Mendler modal laws, and algebraic soundness via Mathlib `Nucleus` on Heyting algebras, including a `Fin 3` closed-nucleus independence witness (`LaxLogic.not_derives_lax_imp_self_lax`).
- Reuses `Mathlib.Logic.Relation` (`Relation.ReflTransGen`, `Relation.TransGen`), `Mathlib.Analysis.SpecialFunctions.Log.Basic` (`Real.log`, `Real.exp_log`), and `PaperLib.Logic.ProofTheory.Rewriting` (`Relation.IsNormalForm`, `Relation.IsTerminating`, Newman's Lemma `Relation.isConfluent_of_isTerminating_of_isLocallyConfluent`).

### Paper Formalization (`namespace Papers.arxiv_2405_14481`)
- [`LogicalSystem.lean`](Papers/arxiv_2405_14481/LogicalSystem.lean) — Section 2.1–2.2: `PropForm`, `JudgmentKind`, `LogicalDeriv` / `LogicalDerives`, derived $\twoheadrightarrow$ rules, Exchange (Lemma 1), Weakening (Lemma 2), Contraction (Lemma 3), Substitution `sub1`/`sub2` (Lemma 4), and $\mathbb{Z}/2\mathbb{Z}$-equivariant set semantics (`Z2Set`) separating $\textit{true}$ from $\textit{just true}$.
- [`LogicalProperties.lean`](Papers/arxiv_2405_14481/LogicalProperties.lean) — Section 2.3 & Section 5.2: local reduction ($\Rightarrow_R$) and expansion ($\Rightarrow_E$) on derivations, Propositions 1–6, lax modality axioms (Proposition 7), bidirectional equivalence with `LaxLogic.Derives` on the `j`-free fragment $\vdash_E$ (Propositions 8–9), full equivalence $\vdash_{E+R} \iff \vdash$ (Proposition 10), and independence of $\to\mathrm{Ij}$ / rule $\mathrm{R}$ over $\vdash_E$.
- [`CompExpr.lean`](Papers/arxiv_2405_14481/CompExpr.lean) — Section 3.1 & 3.2.1: named proof-expression grammar `Expr`, proof-term subgrammar `Expr.IsTerm`, free variables `Expr.freeVars`, size-preserving renaming `Expr.renameVar`, and capture-avoiding single substitution `Expr.subst` ($[u/x]e$).
- [`CompSyntax.lean`](Papers/arxiv_2405_14481/CompSyntax.lean) — Section 3.1 & 3.2.1: typing modes `TypingMode`, contexts `CompCtx`, typing judgment `HasType`, Curry–Howard correspondence (`hasType_toCompCtx_iff_logicalDerives`), `Expr.IsSubstitutable`, repaired `Expr.hereditarySubst` ($\llbracket e/x \rrbracket e'$), Lemma 5 (`comp_sub1`, `comp_sub1_rel`, `comp_sub2`), and counterexamples to the verbatim six-clause formula (`Expr.paperHereditarySubst`).
- [`Reduction.lean`](Papers/arxiv_2405_14481/Reduction.lean) — Section 3.1 & 3.2.2: neutral/canonical classification (`Expr.IsNeutral`, `Expr.IsCanonical`), operational reduction `RedStep`, typed contextual reduction `CtxRedStep`, local expansion `CtxExpandStep`, determinism, local confluence, Subject Reduction (Lemma 6), and counterexamples motivating the `IsSubstitutable` side condition and scrutinee congruence (`raw_exiC_breaks_subject_reduction`, `unguarded_exiC_self_loop`).
- [`LocallyNameless.lean`](Papers/arxiv_2405_14481/LocallyNameless.lean) — Section 3.1–3.2: locally-nameless representation `LNExpr`, erasure `Expr.toLN`, and syntactic $\alpha$-equivalence `Expr.AlphaEquiv` with invariance of `size`, `IsTerm`, `IsSubstitutable`, `IsNeutral`, and `IsCanonical`.
- [`AlphaBisimulation.lean`](Papers/arxiv_2405_14481/AlphaBisimulation.lean) — Section 3.2: $\alpha$-invariance of `Expr.subst` and `Expr.hereditarySubst`, associativity modulo $\alpha$-equivalence (`alphaEquiv_hereditarySubst_assoc`), and bisimulation of `RedStep` along `Expr.AlphaEquiv`.
- [`ParallelSubst.lean`](Papers/arxiv_2405_14481/ParallelSubst.lean) — Section 3.2.3: capture-avoiding simultaneous parallel substitution `Expr.psubst`, commutation with `Expr.toLN`, binder-opening bridges modulo $\alpha$-equivalence, and parallel typing preservation (`HasType.psubst` and binder body lemmas).
- [`Normalization.lean`](Papers/arxiv_2405_14481/Normalization.lean) — Section 3.2.3: strong normalization accessibility `SN`, Tait–Girard reducibility `Red` / `InR`, backward and forward preservation (Lemmas 9–10), Existence of Value (Lemma 7), Fundamental Lemma (Lemma 8), Strong Normalization, global termination, and Church–Rosser confluence via Newman's Lemma (Theorem 1), plus closed counterexamples to the literal prose `InR` clauses and closed proof-irrelevant neutral normal forms.
- [`Truncation.lean`](Papers/arxiv_2405_14481/Truncation.lean) — Section 4: de Bruijn's real logarithm illustration (`IsPositiveReal`, `deBruijnLogTrunc`), computational and logical correlates of HoTT propositional truncation rules (a)–(c), strict generality of `HasType.exiIntro` (`trunc_exiIntro_strictly_stronger`), and the proof-irrelevant equivalence $\varphi \leftrightarrow \triangle \varphi$.
