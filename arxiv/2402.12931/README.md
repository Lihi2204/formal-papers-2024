# Lean 4 Formalization of `arXiv:2402.12931`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Krzysztof A. Krawczyk, *Epstein Semantics: Characterization, Interpolation,
Undefinability, and (In)Completeness*, Journal of Logic and Computation (2024), DOI:
`10.1093/logcom/exae027` (`arXiv:2402.12931`, CC BY 4.0).

**Umbrella module**: `Papers/arxiv_2402_12931.lean` (`Papers.arxiv_2402_12931`).

## Formalization Notes

Krzysztof A. Krawczyk, *Epstein Semantics: Characterization, Interpolation, Undefinability, and
(In)Completeness*, Journal of Logic and Computation (DOI: `10.1093/logcom/exae027`).

Formalization adjustments, boundary conditions, and minor typographical notes relative to
`Epstein_semantics_krawczyk.tex` are documented below, together with the corresponding Lean 4
declarations.

---

### Note 1 — Missing $0 \notin S$ Hypothesis in Lemma 5.6

1. **Source location**: `Epstein_semantics_krawczyk.tex`, Section 5,
   Lemma 5.6 (lines 230–235), where
   $p^0 := q \looparrowright p$ and $p^{n+1} := p \to p^n$ (lines 220–222):
   > *"Let $S$ be a non-empty subset of $\omega$. Then
   > $\{\sigma(q \looparrowright p^n): n \in S, \sigma \in \mathsf{Subst}\} \nvDash
   > p \looparrowright p$."*

2. **Boundary explanation**: When $0 \in S$ (for instance $S = \{0\}$, which is a non-empty
   subset of $\omega$), the formula $q \looparrowright p^0 = q \looparrowright (q \looparrowright p)$
   belongs to $\Lambda_S$. Under the substitution $\sigma(q) := \top$ and $\sigma(p) := \bot$, the
   instance $\sigma(q \looparrowright p^0) = \top \looparrowright (\top \looparrowright \bot)$ lies
   in $\{\sigma(q \looparrowright p^n) : n \in S, \sigma \in \mathsf{Subst}\}$. In **every**
   generalised Epstein model $\mathfrak{M}$, $\mathfrak{M} \vDash \top$ and
   $\mathfrak{M} \nvDash \bot$, so $\mathfrak{M} \vDash \top \looparrowright (\top \looparrowright
   \bot)$ implies $\mathfrak{M} \vDash \top \looparrowright \bot$ and hence $\mathfrak{M} \vDash
   \bot$, a contradiction. Thus $\{\sigma(q \looparrowright p^n): n \in S, \sigma \in
   \mathsf{Subst}\}$ is unsatisfiable whenever $0 \in S$, and vacuously entails
   $p \looparrowright p$ (indeed $\mathcal{F}\Lambda_S = \mathrm{FOR}_{\mathrm{E}}$ is the
   inconsistent trivial logic, which is Epstein-complete with respect to $X = \emptyset$). In the
   author's proof on line 234, the case $\psi = \varphi = p$ implicitly assumes $n \ge 1$ so that
   $\sigma(p^n) = p \to \dots \to (p \looparrowright p)$ has $p$ as an antecedent; for $n = 0$,
   $\sigma(p^0) = p \looparrowright p$ lacks that outer $p \to (\cdot)$ guard. Note that Lemma 5.5
   (line 225), line 236, Lemma 5.7 (line 238), and Theorem 5.8 (line 255) all explicitly restrict to
   $\omega \setminus \{0\}$, so **Theorem 5.8 holds unconditionally as stated**.

3. **Counterexample declarations for $0 \in S$** (`Papers/arxiv_2402_12931/Incompleteness.lean`):
   - `entails_substInstances_incompleteLambda_singleton_zero`: proves
     `({0} : Set ℕ).Nonempty ∧ EpsteinModel.Entails (substInstances (incompleteLambda {0})) (.epsteinImp (.var 0) (.var 0))`.
   - `not_forall_nonempty_not_entails_incompleteLambda`: refutes the unguarded universal statement
     `∀ S : Set ℕ, S.Nonempty → ¬ EpsteinModel.Entails (substInstances (incompleteLambda S)) (.epsteinImp (.var 0) (.var 0))`.
   - `epsteinExt_incompleteLambda_eq_univ_of_zero_mem` and
     `isEpsteinComplete_extOf_incompleteLambda_of_zero_mem`: prove that whenever $0 \in S$,
     $\mathcal{F}\Lambda_S = \mathrm{FOR}_{\mathrm{E}}$ and $\mathcal{F}\Lambda_S$ is Epstein-complete.

4. **Repaired theorem(s) under $0 \notin S$** (`Papers/arxiv_2402_12931/Incompleteness.lean`):
   - `not_entails_substInstances_incompleteLambda`: proves that for every $S \subseteq \mathbb{N}$
     with $0 \notin S$ (even without requiring $S \ne \emptyset$),
     `¬ EpsteinModel.Entails (substInstances (incompleteLambda S)) (.epsteinImp (.var 0) (.var 0))`.
   - `self_epsteinImp_notMem_epsteinExt_incompleteLambda`: proves $p_0 \looparrowright p_0 \notin
     \mathcal{F}\Lambda_S$ whenever $0 \notin S$.
   - `isEpsteinIncomplete_extOf_incompleteLambda_iff`: proves the exact necessary and sufficient
     characterization `(EpsteinLogic.extOf (incompleteLambda S)).IsEpsteinIncomplete ↔ S.Nonempty ∧ 0 ∉ S`.
   - `mk_isEpsteinIncomplete`: proves Theorem 5.8 unconditionally (`Cardinal.mk {L : EpsteinLogic // L.IsEpsteinIncomplete} = Cardinal.continuum`).

---

### Note 2 — Quantifier Order in the Definition of Relation Expressibility (Proposition 6.12)

1. **Source location**: `Epstein_semantics_krawczyk.tex`, Section 6.2,
   line 408 and Proposition 6.12 (lines 411–416):
   > *"Say that $\mathrm{FOR}_{\mathrm{E}}$ expresses Epstein relations iff for any
   > $\mathfrak{R} \subseteq \mathrm{FOR}_{\mathrm{E}}^2$, any $\varphi, \psi \in
   > \mathrm{FOR}_{\mathrm{E}}$, there is $\chi \in \mathrm{FOR}_{\mathrm{E}}$, s.t.
   > $\langle \varphi, \psi \rangle \in \mathfrak{R}$ iff $\mathfrak{R} \vDash \chi$."*
   > *"Proposition 6.12 ($\mathfrak{R}$ inexpressibility). $\mathrm{FOR}_{\mathrm{E}}$ does not
   > express Epstein relations."*

2. **Clarification**: In the prose definition on line 408, the existential quantifier
   $\exists \chi$ is written *inside* the universal quantifier $\forall \mathfrak{R}$, allowing $\chi$
   to depend on $\mathfrak{R}$. For any given $\mathfrak{R}$ and $\varphi, \psi$, if
   $\langle \varphi, \psi \rangle \in \mathfrak{R}$ one may choose $\chi := \top$ (since
   $\mathfrak{R} \vDash \top$ for every $\mathfrak{R}$), and if $\langle \varphi, \psi \rangle \notin
   \mathfrak{R}$ one may choose $\chi := \bot$ (since $\mathfrak{R} \nvDash \bot$ for every
   $\mathfrak{R}$). Hence the pointwise formula $\forall \mathfrak{R}\,\varphi\,\psi,\,\exists \chi,
   (\langle \varphi, \psi \rangle \in \mathfrak{R} \leftrightarrow \mathfrak{R} \vDash \chi)$ holds
   trivially. Both Klonowski's notion cited on line 406 and the author's own proof on line 415
   (*"Assume that there is $\chi \in \mathrm{FOR}_{\mathrm{E}}$ such that for any
   $\mathfrak{R} \subseteq \mathrm{FOR}_{\mathrm{E}}^2$, $\mathfrak{R} \vDash \chi$ iff
   $\langle \top, \bot \rangle \in \mathfrak{R}$"*) use the intended uniform quantifier order
   $\forall \varphi\,\psi,\,\exists \chi,\,\forall \mathfrak{R}, (\langle \varphi, \psi \rangle \in
   \mathfrak{R} \leftrightarrow \mathfrak{R} \vDash \chi)$.

3. **Pointwise vs. uniform declarations** (`Papers/arxiv_2402_12931/Completeness.lean`):
   - `expressesRelationsPointwise`: proves `ExpressesRelationsPointwise`
     (`∀ R φ ψ, ∃ χ, ((φ, ψ) ∈ R ↔ EpsteinModel.RelValid R χ)`).
   - `not_not_expressesRelationsPointwise`: notes that `¬ ExpressesRelationsPointwise` is false.
   - `not_exists_formula_expresses_verum_falsum`: proves the intended uniform witness refutation
     `¬ ∃ χ : EpsteinFormula, ∀ R, ((.verum, .falsum) ∈ R ↔ EpsteinModel.RelValid R χ)`.
   - `not_expressesRelations`: proves `¬ ExpressesRelations`
     (`¬ ∀ φ ψ, ∃ χ, ∀ R, ((φ, ψ) ∈ R ↔ EpsteinModel.RelValid R χ)`).

---

### Note 3 — Disjoint-Variable Corner Case in Craig Interpolation Without Primitive $0$-ary Constants (Theorem 7.1)

1. **Source location**: `Epstein_semantics_krawczyk.tex`, Section 7,
   Theorem 7.1 (lines 516–518), together with Section 2, line 101:
   > *"Theorem 7.1 (Interpolation). If $\varphi \to \psi \in \mathcal{F}$ then there is $\chi$ such
   > that $\mathcal{V}(\chi) \subseteq \mathcal{V}(\varphi) \cap \mathcal{V}(\psi)$ and
   > $\varphi \to \chi \in \mathcal{F}$, $\chi \to \psi \in \mathcal{F}$."*

2. **Convention clarification**: By Section 2 (lines 100–101), the language $\mathrm{FOR}_{\mathrm{E}}$
   is generated solely from propositional letters $\Phi = \{p_0, p_1, \dots\}$ without primitive
   0-ary Boolean constants ($\top := p_0 \lor \neg p_0$ and $\bot := \neg \top$ are syntactic
   abbreviations containing $p_0$). Consequently, **every** formula $\chi \in
   \mathrm{FOR}_{\mathrm{E}}$ has $\mathcal{V}(\chi) \ne \emptyset$
   (`EpsteinFormula.vars_nonempty`). Taking $\varphi := p_1 \land \neg p_1$ and
   $\psi := p_2 \lor \neg p_2$ gives $\varphi \to \psi \in \mathcal{F}$ with
   $\mathcal{V}(\varphi) \cap \mathcal{V}(\psi) = \{1\} \cap \{2\} = \emptyset$, so no formula
   $\chi \in \mathrm{FOR}_{\mathrm{E}}$ can satisfy $\mathcal{V}(\chi) \subseteq \emptyset$. (In the
   source proof on lines 566–585, invoking $\{\bot\}$ and $\{\neg \bot\}$ as separators implicitly
   assumes a shared variable $p_r \in \mathcal{V}(\varphi) \cap \mathcal{V}(\psi)$ so that
   $\bot_r := \neg(p_r \lor \neg p_r)$ and $\top_r := p_r \lor \neg p_r$ have variables inside
   $\mathcal{V}(\varphi) \cap \mathcal{V}(\psi)$; in addition, line 575 writes
   $\{\neg(\gamma \vartriangle \delta)\}$ for both cases (c) and (d), whereas case (c) requires the
   separator $\{\neg(\gamma \looparrowright \delta)\}$.)

3. **Disjoint-variable witness and repaired theorems** (`Papers/arxiv_2402_12931/Interpolation.lean`):
   - `imp_mem_epsteinF_and_not_hasInterpolant_disjoint`: proves
     `EpsteinFormula.imp (.and (.var 1) (.neg (.var 1))) (.or (.var 2) (.neg (.var 2))) ∈ epsteinF ∧ ¬ HasInterpolant (.and (.var 1) (.neg (.var 1))) (.or (.var 2) (.neg (.var 2)))`.
   - `not_forall_imp_mem_epsteinF_hasInterpolant`: refutes the unguarded claim
     `∀ φ ψ : EpsteinFormula, .imp φ ψ ∈ epsteinF → HasInterpolant φ ψ`.
   - **Shared-variable Craig interpolation** (`hasInterpolant_of_imp_mem_epsteinF`): proves that
     whenever `.imp φ ψ ∈ epsteinF` and `(φ.vars ∩ ψ.vars).Nonempty`, `HasInterpolant φ ψ` holds.
   - **Unconditional Craig/Lyndon trichotomy** (`interpolation_trichotomy`, zero extra hypotheses):
     proves that for **all** $\varphi, \psi \in \mathrm{FOR}_{\mathrm{E}}$, `.imp φ ψ ∈ epsteinF`
     implies `.neg φ ∈ epsteinF ∨ ψ ∈ epsteinF ∨ HasInterpolant φ ψ` (via disjoint-subformula model
     gluing `neg_mem_epsteinF_or_mem_epsteinF_of_imp_mem_of_disjoint` when $\mathcal{V}(\varphi) \cap
     \mathcal{V}(\psi) = \emptyset$).

4. **Remark 7.4 (`interpRelAlt`)**: `interpRelAlt` transcribes the literal disjunction written in
   Remark 7.4 (line 592). Because $\neg(\varphi \looparrowright \psi) \notin \Gamma$ and
   $\varphi \looparrowright \psi \notin \Gamma$ cannot both fail in any satisfiable set $\Gamma$,
   `interpRelAlt_eq_univ_of_satisfiable` proves that `interpRelAlt Γ Δ = Set.univ` for every
   satisfiable $\Gamma$ (failing to falsify $\Delta$ in general), whereas Theorem 7.1 uses the sound
   canonical relation `interpRel`.

---

### Minor Proof / Exposition Typos Not Affecting Theorem Statements

- **Section 6.2, Definition 6.7 (line 360)**: The prose remark writes *"Observe that
  $\emptyset \vdash_{\mathsf{F}\Lambda} \varphi$ means $\varphi \in \mathsf{F}$. By theses of
  $\mathsf{F}\Lambda$ we mean elements of $\mathsf{F}$"*, omitting $\Lambda$; `Hilbert.lean` proves
  the exact equivalence `derivable_empty_iff : Derivable Λ ∅ φ ↔ φ ∈ epsteinExt Λ` together with the
  base specialization `derivable_empty_empty_iff : Derivable ∅ ∅ φ ↔ φ ∈ epsteinF`.
- **Section 6.4, Proof of Theorem 6.16 (line 449)**: Writes $\neg\neg\varphi \to \psi \in \Sigma^+$
  where $\langle \neg\varphi, \psi \rangle \in N$ actually yields
  $\neg\neg\varphi \looparrowright \psi \in \Sigma^+$ (which is what the next step with axiom $(n2)$
  uses); `Completeness.lean` carries out the exact step for `derivable_axiomsN_of_relEntails_predNegRelClass`.

## Source & Attribution

- **Title**: *Epstein Semantics: Characterization, Interpolation, Undefinability, and (In)Completeness*
- **Author(s)**: Krzysztof A. Krawczyk
- **Source**: [https://arxiv.org/abs/2402.12931](https://arxiv.org/abs/2402.12931) (latest arXiv record: [`arXiv:2402.12931v2`](https://arxiv.org/abs/2402.12931v2), 2024-03-07); DOI: [10.1093/logcom/exae027](https://doi.org/10.1093/logcom/exae027)
- **Copyright**: Copyright © 2024 Krzysztof A. Krawczyk (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2402_12931.lean` and `Papers/arxiv_2402_12931/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Structure (`Papers/arxiv_2402_12931/`)

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2 & 3 (lines 100–115, 126–147) | 0-ary-free `EpsteinFormula` syntax, `EpsteinSubst` endomorphisms (`ofVar`), `EpsteinModel` over `SetRel`, satisfaction, pullback models, semantic consequence/validity, Definition 3.1 (`ModelEquiv`), Lemma 3.2 (`mem_sSet_iff_modelEquiv`, `sSet_eq_equivClass`), Theorem 3.3 (`mk_sSet = Cardinal.continuum`), and uncountability of equivalence classes. |
| `Hilbert.lean` | Sections 2, 6.1 & 6.2 (lines 116–125, 307–405) | Classical tautologies `cplSet`, Hilbert systems $\mathcal{F}$ (`epsteinF`) and $\mathcal{F}\Lambda$ (`epsteinExt`, `EpsteinLogic`), finite proof sequences (`IsHilbertProof`, `Derivable`), Deduction Theorem, Lindenbaum's Lemma 6.9 (`exists_isMCS_superset`), Proposition 6.10 (`IsMCS.*`), syntactic $\mathsf{S}$-sets (Def 6.5 & Lemma 6.6 `syntacticSSet_theory_eq`), Proposition 6.11 (`setOf_satisfiesSet_eq_syntacticSSet`), and strong completeness of $\mathcal{F}$ (`derivable_empty_iff_entails`). |
| `Characterization.lean` | Section 4 (lines 148–173) | Extended language `ExtAtom` & `ExtFormula`, $\mathsf{CPL}$ semantics and Tychonoff compactness (`satisfiableCPL_iff_forall_finset`), standard translation `stdTrans` & adequacy (`satisfiesCPL_stdTrans`), Definition 4.1 (`IsSSetInvariant`), and Theorem 4.2 van Benthem characterization analogon (`exists_stdTrans_equiv_iff_isSSetInvariant`). |
| `Incompleteness.lean` | Section 5 (lines 174–257) | `IsEpsteinComplete` / `IsEpsteinIncomplete`, Theorem 5.1 (`mk_isEpsteinComplete = Cardinal.continuum`), Lemmas 5.2–5.3 & Theorem 5.4 (`isEpsteinIncomplete_incompleteAlpha`), Lemma 5.5, Lemma 5.6 counterexample + sharp $0 \notin S$ repair (`isEpsteinIncomplete_extOf_incompleteLambda_iff`), Lemma 5.7, and unconditional Theorem 5.8 (`mk_isEpsteinIncomplete = Cardinal.continuum`). |
| `Completeness.lean` | Section 6 (lines 258–306, 406–473) & Section 8 (line 610) | `SetRel.IsSymm` & `IsPredNegElim`, Def 6.1, undefinability Prop 6.2, Cor 6.3, Prop 6.4, relation inexpressibility Prop 6.12 (pointwise disproof + uniform proof `not_expressesRelations`), weak/strong soundness & strong completeness of $\mathsf{F}S$ (Thms 6.13–6.14), $\mathsf{F}N$ (Thms 6.15–6.16), and $\mathsf{F}SN$ (Thms 6.17–6.18), plus strict non-additivity $\mathcal{F}(\{s\} \cup N) \subsetneq \mathsf{F}SN$. |
| `Interpolation.lean` | Section 7 (lines 513–607) | Realisable & separable pairs (Defs 7.2–7.3), Theorem 7.1 disjoint-variable disproof + shared-variable Craig interpolation (`hasInterpolant_of_imp_mem_epsteinF`) + unconditional Craig/Lyndon trichotomy (`interpolation_trichotomy`), Remark 7.4 ($\emptyset$ vs $\mathrm{FOR}^2$ relation divergence), and Remark 7.5 (`epsteinImp_notMem_epsteinF`, `epsteinImp_interpolation_vacuous`). |
