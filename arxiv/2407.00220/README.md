# A Reflection Principle for Potential Infinite Models of Type Theory (`arXiv:2407.00220v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthias Eberl, *A Reflection Principle for Potential Infinite Models of
Type Theory* (`arXiv:2407.00220v1`). All definitions, constructions, examples, lemmas,
propositions, theorems, and corollaries of the paper are formalized inside
`namespace Papers.arxiv_2407_00220` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with three statement discrepancies documented and accompanied by compiling
counterexamples and sharp amended theorems (see `## Formalization Notes`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `ReflPotInf.tex` of Matthias Eberl,
*A Reflection Principle for Potential Infinite Models of Type Theory*, `arXiv:2407.00220v1`.
Each item is verified by a self-contained compiling counterexample on finite-stage carriers in
`Papers/arxiv_2407_00220/ErrataCounterexample.lean` together with a sharp amended statement.

### 1. Completeness Clause of Proposition 2.14 (`ReflPotInf.tex` lines 660–686)

- **Source statement (`arXiv:2407.00220v1`, Section 2.5, Proposition 2.14, lines 660–686)**:
  For targets $\mathcal{M}$ and $\mathcal{N}$ of factor systems $\mathcal{M}_{\mathcal{I}}$ and
  $\mathcal{N}_{\mathcal{J}}$ under Condition `(D)`, if $\mathcal{N}$ is maximal
  (respectively extensional, complete) over $\mathcal{N}_{\mathcal{J}}$, then
  $[\mathcal{M} \to_{\mathfrak{D}} \mathcal{N}]$ is maximal (respectively extensional, complete)
  over $[\mathcal{M}_{\mathcal{I}} \to \mathcal{N}_{\mathcal{J}}]$.
- **Note**:
  The maximality and extensionality clauses hold as stated (`dFun_isMaximal` and
  `dFun_isExtensional`). In the proof of the completeness clause (lines 679–685), for a consistent
  set $\zeta$ in $[\mathcal{M}_{\mathcal{I}} \to \mathcal{N}_{\mathcal{J}}]$ and $a \in \mathcal{M}$,
  defining $f(a) \in \mathcal{N}$ as a limit element of
  $\beta(a) := \{g_{i \to j}(a_i) \mid g_{i \to j} \in \zeta \cap [\mathcal{M}_i \to \mathcal{N}_j] \text{ and } a \stackrel{p}{\longmapsto} a_i\}$
  guarantees $\mathrm{Ext}(f(a))^m = \beta(a)^m$, and Condition `(D)` shows
  $\mathcal{I}_{\beta(a)} = \mathcal{I}_\zeta[\mathcal{I}_a] \in \mathfrak{D}(\mathcal{J})$ (written
  as $\mathcal{I}_f = \mathcal{I}_\zeta[\mathcal{I}_a]$ on line 683). However, when $\mathcal{N}$ is
  complete without being maximal over $\mathcal{N}_{\mathcal{J}}$, the elements
  $g_{i \to j}(a_i) \in \beta(a)^m$ need not lie in $\mathrm{Ext}(f(a))$ itself, and the stages at
  which $f(a)$ has predecessors in $\mathcal{N}$ can be delayed arbitrarily across infinitely many
  inputs $a \in \mathcal{M}$, causing $\mathcal{I}_f \notin \mathfrak{D}(\mathcal{I} \times \mathcal{J})$.
- **Counterexample (`ErrataCounterexample.lean`: `eqcondprop_completeness_counterexample`, `dFun_delayedBinSeq_not_isComplete`)**:
  Take $\mathcal{I} = \mathcal{J} = \mathbb{N}^+$ (`ℕ+` / `PNat`) with the tail filter
  `atTopPotentialFilter` satisfying `(Filter)` and Condition `(D)` (`atTopPotentialFilter_conditionD`),
  domain factor system `natDirectFactorSystem` ($\mathcal{M}_i = \mathrm{Fin}\,i$) with factor limit
  $\mathcal{M} = \mathbb{N}$ (`natDirectFactorTarget`), and codomain factor system
  `binSeqFactorSystem` ($\mathcal{N}_j = \mathrm{Fin}\,j \to \mathrm{Bool}$, a standard, stable,
  inverse factor system of finite sets). Equipping $\mathbb{N} \to \mathrm{Bool}$ with standard
  stage embeddings and projections and delaying predecessors on the non-embedded step sequences
  $\delta^{(n)}(t) = (n \le t)$ until stage $j \ge n + 1$ yields a genuine `FactorTarget`
  (`delayedBinSeqFactorTarget`) that is both complete (`delayedBinSeq_isComplete`) and extensional
  (`delayedBinSeq_isExtensional`) over `binSeqFactorSystem`, yet
  $[\mathbb{N} \to_{\mathfrak{D}} \mathcal{N}]$ fails completeness
  (`dFun_delayedBinSeq_not_isComplete`).
- **Amended statement (`FunctionSpaceLimits.lean`: `dFun_isComplete`, `eqcondprop`)**:
  If $\mathcal{N}$ is both maximal and complete over $\mathcal{N}_{\mathcal{J}}$ under Condition `(D)`,
  then $[\mathcal{M} \to_{\mathfrak{D}} \mathcal{N}]$ is complete over
  $[\mathcal{M}_{\mathcal{I}} \to \mathcal{N}_{\mathcal{J}}]$. Because every factor limit is maximal,
  extensional, and complete, Corollary 2.15 (`dFun_isFactorLimit` and
  `dFunEquivDynamicElement`) holds unconditionally as stated.

### 2. Core-Fragment Characterization Lemma (Lemma 3.2, `ReflPotInf.tex` lines 744–746)

- **Source statement (`arXiv:2407.00220v1`, Section 3.1, Lemma 3.2, lines 744–746)**:
  The typed term $\Gamma \vdash \mathsf{r} : \varrho$ is in the core fragment
  (the Section 3.1 context restriction: every context variable has type in $\mathit{Typ}^+ \cup \mathit{Typ}^-$)
  if and only if $(\Gamma \to \varrho) \in \mathit{Typ}^c$.
- **Note**:
  The forward implication holds for all typing derivations (`HasType.inCoreFragment_imp_isCore_ctxArr`).
  For the converse implication, in an application rule `(App)` deriving $\Gamma \vdash \mathsf{r}\,\mathsf{s} : \sigma$
  from $\Gamma \vdash \mathsf{r} : \tau \to \sigma$ and $\Gamma \vdash \mathsf{s} : \tau$, the
  intermediate argument type $\tau$ does not appear in $\Gamma \to \sigma$. A non-$\beta$-normal
  term can therefore bind a non-core variable $\mathsf{x}_n^{\tau}$ ($\tau \notin \mathit{Typ}^+ \cup \mathit{Typ}^-$)
  inside $\mathsf{r}$ even when $(\Gamma \to \sigma) \in \mathit{Typ}^c$ (and under a root-context-only
  reading of the Section 3.1 context restriction, the forward implication fails on closed abstractions over
  non-core types).
- **Counterexample (`ErrataCounterexample.lean`: `coreFragment_iff_counterexample`, `redex_hasState_isEmpty`, `rootOnlyCounterexample`)**:
  Over `NatBoolBase` (`prop`, `nat`), the typed term
  $(\mathit{nat}) \vdash (\lambda \mathsf{x}_1^{\mathit{nat} \to \mathit{nat}}.\,\mathsf{x}_1\,\mathsf{x}_0)\,(\lambda \mathsf{x}_1^{\mathit{nat}}.\,\mathsf{x}_1) : \mathit{nat}$
  (`redexHasType`) satisfies $(\Gamma \to \varrho) = (\mathit{nat} \to \mathit{nat}) \in \mathit{Typ}^c$
  (`redex_isCore_ctxArr`), yet its subderivation extends the context by
  $\mathit{nat} \to \mathit{nat} \notin \mathit{Typ}^+ \cup \mathit{Typ}^-$
  (`redex_not_inCoreFragment`), and the term admits zero state judgements in every stage preorder
  assignment (`redex_hasState_isEmpty`).
- **Amended statement (`Judgements.lean`: `HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal`, `HasType.inCoreFragment_iff_allSub_isCore`)**:
  Every core-fragment derivation satisfies $(\Gamma \to \varrho) \in \mathit{Typ}^c$; for
  $\beta$-normal terms (`IsBetaNormal`), $\Gamma \vdash \mathsf{r} : \varrho$ lies in the core
  fragment if and only if $(\Gamma \to \varrho) \in \mathit{Typ}^c$; and for arbitrary terms, a
  derivation lies in the core fragment if and only if $(\Gamma' \to \tau) \in \mathit{Typ}^c$ holds
  at every subderivation (`AllSubIsCore`).

### 3. Limit Evaluation of $\lambda$-Abstractions Under `(Filter)` and `(D)` (`ReflPotInf.tex` lines 805–812)

- **Source statement (`arXiv:2407.00220v1`, Section 3.3, unlabelled Definition, lines 805–812)**:
  For a typed term $\Gamma \vdash \mathsf{r} : \varrho$ and $\Gamma$-environment
  $\boldsymbol{A} \in \llbracket \Gamma \rrbracket$, recursive evaluation defines
  $\llbracket \mathsf{r} \rrbracket_{\boldsymbol{A}} \in \llbracket \varrho \rrbracket$, with
  abstraction clause
  $\llbracket \lambda \mathsf{x}_n^{\varrho}\,\mathsf{r} \rrbracket_{\boldsymbol{A}}(B) := \llbracket \mathsf{r} \rrbracket_{\boldsymbol{A}.B} \in \llbracket \varrho \to \sigma \rrbracket = [\llbracket \varrho \rrbracket \to_{\mathfrak{D}} \llbracket \sigma \rrbracket]$.
- **Note**:
  Membership in $[\llbracket \varrho \rrbracket \to_{\mathfrak{D}} \llbracket \sigma \rrbracket]$
  requires $\mathcal{I}_f \in \mathfrak{D}(\mathcal{I}_\varrho \times \mathcal{I}_\sigma)$. As noted
  by the author in Section 3.1 (lines 756–758), constructing stage filters $\mathfrak{D}_\Gamma$
  under which every core-fragment term admits $\mathfrak{D}$-many state judgements is deferred to a
  subsequent paper; under `(Filter)` and Condition `(D)` alone, product `Filter.atTop` filters satisfy
  both `(Filter)` and `(D)` while excluding diagonal upper cones such as $\{(i, j) \mid i \le j\}$.
- **Counterexample (`ErrataCounterexample.lean`: `abstraction_limit_eval_counterexample`; `ReflectionPrinciple.lean`: `natBoolAtTop_id_not_hasLimValue`)**:
  In the standard model `natBoolAtTopInterpretation` where $\llbracket \mathit{nat} \rrbracket = \mathbb{N}$
  over `natDirectFactorSystem` and $\mathfrak{D}$ is `atTopPotentialFilter` (satisfying both `(Filter)`
  and Condition `(D)`), the closed $\beta$-normal core-fragment identity term
  $() \vdash \lambda \mathsf{x}_0^{\mathit{nat}}.\,\mathsf{x}_0 : \mathit{nat} \to \mathit{nat}$
  evaluates pointwise to $\mathrm{id}_{\mathbb{N}}$, whose defined-stage set is
  $\{(i, j) \in \mathbb{N}^+ \times \mathbb{N}^+ \mid i \le j\} \notin \mathrm{atTop}(\mathbb{N}^+ \times \mathbb{N}^+)$,
  so no limit value in $[\mathbb{N} \to_{\mathfrak{D}} \mathbb{N}]$ exists.
- **Amended formalization (`ReflectionPrinciple.lean`: `HasLimValue`, `HasLimValue.exists_lam_of_mem_filter`, `mainthm`, `evalRawLim`, `mainthm_raw`, `appcor1`, `natBoolLex_id_mainthm`)**:
  1. On the exact `[M →_D N]` limit hierarchy `M.lim ρ`, `HasLimValue` characterizes terms admitting
     verified values in `M.lim ρ` (unique by `HasLimValue.unique`, guaranteed to exist whenever an
     abstraction admits $\mathfrak{D}$-many state judgements via `HasLimValue.exists_lam_of_mem_filter`,
     and inhabited on `natBoolLexInterpretation` via `lexPotentialFilter`), and Theorem 3.9 (`mainthm`) proves the
     reflection principle $\llbracket \mathsf{r} \rrbracket_{\boldsymbol{A}} \stackrel{p}{\longmapsto} \llbracket \mathsf{r} \rrbracket_{\boldsymbol{a} : C}^i$.
  2. On the ambient type structure `RawLim` over the base limits, `evalRawLim` is total on all typed
     terms, satisfies `mainthm_raw` and Boolean truth coincidence `mainthm_bool`, and yields
     Corollary 3.10 (`appcor1`) and derivation independence (`evalState_consistent`)
     unconditionally for every `TypeInterpretation`.

## Source & Attribution

- **Title**: *A Reflection Principle for Potential Infinite Models of Type Theory*
- **Author(s)**: Matthias Eberl
- **Copyright**: Copyright © 2024 Matthias Eberl (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2407.00220 (`arXiv:2407.00220v1`); arXiv cs.LO / math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical sections of `arXiv:2407.00220v1` (`ReflPotInf.tex`)
under standard Lean axioms, with zero external axioms or open-conjecture hypotheses:

1. **Stage Filters and Factor Systems (Sections 1.2 and 2.1)**:
   - Potential-infinite stage filters (`PotentialFilter`) on directed preorders consisting of
     cofinal sets and containing all nonempty upward-closed sets (`(Filter)`).
   - Stage-indexed systems (`System`), consistency (`System.Consistent`), standardness (`(Fun)`,
     `System.IsStandard`, `System.isStandard_iff_pmap_unique`), stability (`(Stab)`,
     `System.IsStable`), prefactor systems (`(Factor)`, `PrefactorSystem`), coherent
     `≍`-embeddings (`(Emb)`, `CompEmb`, `IsCoherentEmb`) and `≍`-projections (`(Proj)`,
     `CompProj`, `IsCoherentProj`), factor systems (`FactorSystem`), direct (`(Dir)`,
     `IsDirect`) and inverse (`(Inv)`, `IsInverse`) prefactor/factor systems, Lemma 2.5,
     and system/prefactor/factor-system homomorphisms and isomorphisms (Definition 2.6).

2. **Function Spaces of Factor Systems (Section 2.2)**:
   - Consistency-preserving stage functions (`ConsistentFun`), the logical-relation predecessor
     order and contravariant-covariant embedding-projection pair on `I × J`
     (`funSpaceFactorSystem`), and Proposition 2.7 (`funspprop`).

3. **Targets, Compactifications, Consistent Sets, and Dynamic Elements (Sections 2.3 and 2.4)**:
   - Targets (`Target`, `PrefactorTarget`, `TargetWithEmb`, `TargetWithProj`, `FactorTarget`),
     top-compactifications over `WithTop I` (`compactify`, `compactifyPrefactor`,
     `compactifyFactorSystem`), canonical target projections (`projOfTarget`, Equations (5) and
     (6)), and universal limits (`IsLimit`, `IsPrefactorLimit`, `IsFactorLimit`).
   - Consistent sets (`ConsistentSet`), maximal closures (`closure`), dynamic elements
     (`DynamicElement`, `elFactorTarget`), Lemmata 2.9 and 2.10,
     characterization of limits as maximal, extensional, and complete targets
     (`isPrefactorLimit_iff_maximal_extensional_complete`,
     `isFactorLimit_iff_maximal_extensional_complete`), Proposition 2.11, and
     Corollary 2.12.
   - Examples 2.3, 2.4, and 2.8: Mathlib
     `DirectedSystem`, `DirectLimit`, and `InverseSystem` as factor systems and factor limits, all
     three factor systems on `(Fin i.1)_{i ∈ ℕ+}`, and their concrete factor limits `ℕ`,
     `Option ℕ`, and `Unit` (together with non-equivalence of `Unit` with both the direct limit and
     the inverse limit in the third case).

4. **Function-Space Targets and Limits (Section 2.5)**:
   - Filter section `filterApp` and Condition `(D)` (`ConditionD`), `DFun` and
     `dFunFactorTarget` (`[M →_D N]`), consistent-set application `consApp` (`(Appl)`),
     extensionality Lemma 2.13 (`appextlem`, `elApp_ext`), Proposition 2.14
     (`dFun_isMaximal`, `dFun_isExtensional`, and the repaired completeness
     theorem `dFun_isComplete` adding `N.toPrefactorTarget.IsMaximal`), and Corollary 2.15
     (`dFun_isFactorLimit` and `dFunEquivDynamicElement`).

5. **Core Simply Typed λ-Calculus, State Judgements, and the Reflection Principle (Section 3)**:
   - Simple types (`Ty`), contexts (`Ctx`), Church-style λ-terms (`Term`), typing derivations
     (`HasType`, `HasType.unique_ty`), positive, negative, and core types (Section 3.1,
     `IsPos`, `IsNeg`, `IsCore`, `IsPureProp`), core-fragment characterization (Lemma 3.2,
     `InCoreFragment`, forward direction and β-normal/subderivation characterization), and state judgement
     derivations (`HasState`).
   - Type interpretations (Section 3.2, `TypeInterpretation`), polarity predecessor Lemma 3.5
     (`embpmaplem_pos`, `embpmaplem_neg`), stage evaluation `evalState` (Section 3.3),
     verified `[M →_D N]` limit evaluation (`HasLimValue`, `interpPair`, Theorem 3.9 /
     `mainthm`, `HasLimValue.bool_eq`), ambient type-structure evaluation (`RawLim`, `evalRawLim`,
     `mainthm_raw`, Boolean truth reflection `mainthm_bool`), unconditional stage coherence
     Corollary 3.10 (`appcor1`, `evalState_consistent`), and concrete intended-domain
     models on `NatBoolBase` (`natBoolLexInterpretation` via `lexPotentialFilter`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| §1.2, §2.1 | `Papers/arxiv_2407_00220/FactorSystem.lean` | `PotentialFilter`, `System`, `PrefactorSystem`, `FactorSystem`, `IsDirect`, `IsInverse`, Lemma 2.5, `SystemHom`, `FactorSystemIso` |
| §2.1 (Examples 2.3–2.4) | `Papers/arxiv_2407_00220/Examples.lean` | `DirectedSystem`/`InverseSystem` factor systems, `ℕ+`, `natDirectFactorSystem`, `natInverseFactorSystem`, `natBothFactorSystem` |
| §2.2 | `Papers/arxiv_2407_00220/FunctionSpace.lean` | `ConsistentFun`, `funSpaceFactorSystem`, Proposition 2.7 |
| §2.3 | `Papers/arxiv_2407_00220/Targets.lean` | `Target`, `PrefactorTarget`, `FactorTarget`, `compactifyFactorSystem`, `projOfTarget`, `IsLimit`, `IsPrefactorLimit`, `IsFactorLimit` |
| §2.3 (Example 2.8) | `Papers/arxiv_2407_00220/ExampleLimits.lean` | `DirectLim`, `mathlibDirectLimitEquiv`, `InverseLim`, `natTailFilter`, `natDirectFactorTarget` (`ℕ`), `natInverseFactorTarget` (`Option ℕ`), `natBothFactorTarget` (`Unit`) |
| §2.4 | `Papers/arxiv_2407_00220/DynamicElements.lean` | `ConsistentSet`, `closure`, `DynamicElement`, Lemmata 2.9 & 2.10, `elFactorTarget`, Proposition 2.11, Corollary 2.12 |
| §2.5 | `Papers/arxiv_2407_00220/FunctionSpaceLimits.lean` | `ConditionD`, `DFun`, `dFunFactorTarget`, `consApp`, Lemma 2.13, Proposition 2.14, Corollary 2.15 |
| §3.1 | `Papers/arxiv_2407_00220/Judgements.lean` | `Ty`, `Ctx`, `Term`, `HasType`, `IsPos`, `IsNeg`, `IsCore`, Lemma 3.2 (`HasType.InCoreFragment`), `HasState` |
| §3.2, §3.3 | `Papers/arxiv_2407_00220/TypeInterpretation.lean` | `boolFactorSystem`, `boolFactorTarget`, `TypeInterpretation`, Lemma 3.5, `StageEnv`, `evalState` |
| §3.3 | `Papers/arxiv_2407_00220/ReflectionPrinciple.lean` | `HasLimValue`, `evalRawLim`, Theorem 3.9, `HasLimValue.bool_eq`, `mainthm_bool`, Corollary 3.10, `natBoolLexInterpretation` |
| Statement Discrepancies | `Papers/arxiv_2407_00220/ErrataCounterexample.lean` | Compiling counterexamples on finite-stage carriers for Proposition 2.14 completeness, Lemma 3.2, and §3.3 abstraction evaluation |
