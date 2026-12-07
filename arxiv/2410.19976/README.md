# Nobody Needs Equations (`arXiv:2410.19976v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Adonai Schlup Sant'Anna, *"Nobody needs equations"* (`arXiv:2410.19976v1`).

## Formalization Notes

The notes below record four places where displayed formulas or informal set-theoretic shorthand in
Adonai Schlup Sant'Anna, *"Nobody needs equations"* (`arXiv:2410.19976v1`, 2024,
`main.tex`) diverge from the intended mathematical statements as
indicated by the surrounding prose and cited references (Jech, *Set Theory*, 2003; Mendelson,
*Introduction to Mathematical Logic*, 1997). In each case, both a counterexample to the literal
text on standard set-theoretic carriers (`ZFSet`) and the amended statement are formalized under standard
Lean axioms.

---

### 1. Prenex Quantifier Scope in Displayed Extensionality (`ZF1`)

- **Source location**: `arXiv:2410.19976v1`, Section 2 ("ZF", line 88) and Section 4 (proof
  of Proposition 2, line 218).
- **Note**: Line 84 states in prose *"Sets who share the same elements are identical"*,
  whereas the displayed formula on line 88 writes
  $$\forall x\forall y\forall z\bigl((z\in x \Leftrightarrow z\in y)\Rightarrow x = y\bigr)$$
  with $\forall z$ in prenex scope outside the implication rather than inside the antecedent
  $\forall x\forall y\bigl(\forall z\,(z\in x \Leftrightarrow z\in y)\Rightarrow x = y\bigr)$
  (and analogously $\forall t\bigl((t\in_U x \Leftrightarrow t\in_U y)\Rightarrow x = y\bigr)$ on
  line 218). Because $\forall z\,(P(z)\Rightarrow Q)$ is logically equivalent to
  $(\exists z,\,P(z))\Rightarrow Q$, the prenex formula identifies any two sets $x, y$ that agree on
  membership of even a single witness $z$.
- **Counterexample**: Formalized as `Papers.arxiv_2410_19976.LiteralZF1Extensionality` in
  `Papers/arxiv_2410_19976/SyntaxAndAxioms.lean`:
  - `not_literalZF1Extensionality_zfSet` and `not_literalZF1Extensionality_vonNeumann_univ`: in
    `ZFSet` (and in `(ZFSet.vonNeumann Ordinal.univ).toSubstructure`), $x = \emptyset$,
    $y = \{\{\emptyset\}\}$, and $z = \emptyset$ satisfy $z \notin x$ and $z \notin y$, yet
    $x \neq y$.
  - `subsingleton_of_literalZF1Extensionality` and `not_literalZF1Extensionality_of_isZFModelStructure`:
    in any structure satisfying Pairing (`ZF3`), Union (`ZF5`), and Separation (`ZF6`), Russell
    separation $r = \{t \in x \cup y \mid t \notin t\}$ satisfies $r \notin x$ and $r \notin y$,
    collapsing the universe to a subsingleton and contradicting Empty Set (`ZF2`) + Pairing (`ZF3`).
- **Formalized statement**: Standard Extensionality
  $\forall x\forall y\bigl(\forall z\,(z\in x \Leftrightarrow z\in y)\Rightarrow x = y\bigr)$ is
  formalized in `SatisfiesZFAxiom .zf1Extensionality` and `zfSentenceExtensionality` and verified on
  `ZFSet` (`isZFModelStructure_zfSet`) and `ZFSet.vonNeumann Ordinal.univ`
  (`isZFModelStructure_vonNeumann_univ`).

---

### 2. Uniqueness Abbreviation $\exists! y\,\mathcal{F}(x, y)$ in Replacement (`ZF8`)

- **Source location**: `arXiv:2410.19976v1`, Section 2 ("ZF", line 152).
- **Note**: In the Axiom Schema of Replacement (`ZF8`), line 152 defines the uniqueness
  quantifier $\exists! y\,\mathcal{F}(x, y)$ as an abbreviation for
  $$\exists y\exists z\bigl((\mathcal{F}(x, y)\wedge \mathcal{F}(x, z))\Rightarrow y = z\bigr).$$
  Because $\exists z$ scopes over the conditional, choosing $z := y$ makes
  $(\mathcal{F}(x, y)\wedge \mathcal{F}(x, y))\Rightarrow y = y$ hold trivially for every $x$ in any
  nonempty universe, regardless of whether $\mathcal{F}$ is functional (or even satisfied).
- **Counterexample**: Formalized as `Papers.arxiv_2410_19976.LiteralZF8Replacement` and
  `Papers.arxiv_2410_19976.LiteralZPhi8Replacement` in
  `Papers/arxiv_2410_19976/SyntaxAndAxioms.lean`:
  - `not_literalZF8Replacement_of_zf2_zf3_zf6`, `not_literalZF8Replacement_zfSet`, and
    `not_literalZF8Replacement_vonNeumann_univ`: instantiating $\mathcal{F}(x, y) := \top$ on a
    singleton $\{e\}$ yields a universal set containing every element of the model, contradicting
    Russell separation.
  - `not_literalZPhi8Replacement_of_zphi2_zphi3_zphi6` and
    `not_literalZPhi8Replacement_of_isZPhiModel`: the analogous substitution in $Z\Phi$ (replacing
    $y = z$ by $y \cong z$) likewise yields a universal element and contradicts equation-free
    Russell separation in every model of $Z\Phi$.
- **Formalized statement**: Standard functional existence-and-uniqueness
  $\exists y\bigl(\mathcal{F}(x, y)\wedge \forall y'\,(\mathcal{F}(x, y')\Rightarrow y = y')\bigr)$
  (and $\exists y\bigl(\mathcal{F}(x, y)\wedge \forall y'\,(\mathcal{F}(x, y')\Rightarrow
  y \cong y')\bigr)$ in $Z\Phi$) is formalized in `SatisfiesZFAxiom .zf8Replacement`,
  `zfSentenceReplacement`, `SatisfiesZPhiAxiom .zphi8Replacement`, and `zphiSentenceReplacement`.

---

### 3. Converse of Transitivity-Implies-Extensionality and Proposition 1

- **Source location**: `arXiv:2410.19976v1`, Section 3 ("Models of ZF", line 176) and
  Section 4, Proposition 1 (lines 198–208).
- **Note**: Line 176 asserts that for $\in$-interpretations translating identity as true
  equality, *"Axiom of Extensionality holds in $\mathcal{U}$ iff $\mathcal{U}$ is transitive"*, and
  the proof of Proposition 1 (line 206) invokes the `Extensionality → transitive` direction to
  conclude that every model of $\mathrm{ZF}$ is literally a transitive model of $Z\Phi$. While every
  transitive $\in$-interpretation satisfies Extensionality, the converse does not hold literally
  prior to passing to the Mostowski collapse (Jech, *Set Theory*, 2003, Theorem 6.15): an
  $\in$-interpretation can satisfy Extensionality — and in fact all nine axioms of $\mathrm{ZF}$ —
  while omitting ambient elements of its members.
- **Counterexample**: Formalized in `Papers/arxiv_2410_19976/MetatheoremsAndCalculus.lean`:
  - `extensional_and_not_isTransitive_singleton_singleton_empty`: the singleton interpretation
    $M = \{\{\emptyset\}\}$ satisfies Extensionality (`ZF1`) while failing transitivity
    ($\emptyset \in \{\emptyset\} \in M$, $\emptyset \notin M$).
  - `nonTransShift`, `nonTransZFClass`, `nonTransZFSetModel`, `isZFModelStructure_nonTransZFClass`,
    `isZFModelStructure_nonTransZFSetModel`, `not_isTransitiveClass_nonTransZFClass`, and
    `not_isTransitive_nonTransZFSetModel`: recursively mapping $x \mapsto \{\emptyset\} \cup
    \{\mathrm{nonTransShift}(y) \mid y \in x\}$ embeds `ZFSet` and `ZFSet.vonNeumann Ordinal.univ`
    via $\in$-isomorphisms onto class-sized and set-sized $\in$-substructures that satisfy all nine
    proper axioms of $\mathrm{ZF}$ (with identity interpreted as true equality and membership as
    ambient $\in$) while failing transitivity ($\emptyset \in \{\emptyset\} \in
    \mathrm{nonTransZFSetModel}$, $\emptyset \notin \mathrm{nonTransZFSetModel}$).
- **Amended statements**: Formalized in `Papers/arxiv_2410_19976/MetatheoremsAndCalculus.lean`:
  - `satisfiesZFAxiom_extensionality_of_isTransitiveClass` and
    `satisfiesZFAxiom_extensionality_of_isTransitive`: every transitive class or set
    $\in$-interpretation satisfies Extensionality (`ZF1`).
  - `isZPhiModel_of_isZFModelStructure` and `isTransitiveClass_and_isZPhiModel_of_isZFModelStructure`:
    every model of $\mathrm{ZF}$ is directly a model of $Z\Phi$ on the same universe, and every
    transitive $\in$-model of $\mathrm{ZF}$ is a transitive $\in$-model of $Z\Phi$.
  - `existsUnique_transitive_zf_and_zphi_model_relIso`,
    `existsUnique_transitive_zphiModel_of_set_zfModel`, and `mostowskiCollapseSet_nonTransZFSetModel`:
    every small well-founded model of $\mathrm{ZF}$ (and unconditionally every set-sized $\in$-model
    of $\mathrm{ZF}$) is membership-isomorphic via Mostowski collapse to a unique transitive set
    that models both $\mathrm{ZF}$ and $Z\Phi$.

---

### 4. Cumulative Set Closure in the $\mathrm{ZFA}$ and Atom-Dropped $Z\Phi$ Universes

- **Source location**: `arXiv:2410.19976v1`, Section 6, items 2, 4, and 6 (lines 296, 300, and 304).
- **Note**: In the eight-step construction of Section 6, $s$ denotes the pure sets (whose
  transitive closures contain no atoms) and $a$ denotes a nonempty finite set of atoms. Item 2 (line
  296) writes the $\mathrm{ZFA}$ universe as $\mathcal{U} = (s \cup a, I)$, and item 6 (line 304)
  writes the atom-dropped $Z\Phi$ universe as $\mathcal{U}' = (s \cup \wp(a), I')$. Taken literally
  as two-summand unions without closing under cumulative set formation over $s \cup a$:
  1. $s \cup a$ contains no set having an atom $a_0 \in a$ as a member, so $(s \cup a, \in)$ does
     not satisfy $\mathrm{ZFA}$ Pairing.
  2. In $s \cup \wp(a)$, $a$ itself (and every singleton $\{a_0\}$ for $a_0 \in a$) belongs to
     $\wp(a)$ and has no $\in$-members in $s \cup \wp(a)$, so $a \cong \emptyset$; consequently,
     $Z\Phi$ Pairing (`ZΦ3`), Powerset (`ZΦ4`), Infinity (`ZΦ7`), and Replacement (`ZΦ8`) each
     require an element of $s \cup \wp(a)$ containing $a$ as a member, whereas no member of $s$ or
     $\wp(a)$ can contain $a$.
  3. In item 4 (line 300), replacing $x = y$ by $\forall t\,(t \in_{\mathcal{U}} x \Leftrightarrow
     t \in_{\mathcal{U}} y)$ inside $\mathrm{ZFA}$ agrees with equality on *sets* (`isSet x ∧
     isSet y`), whereas any two distinct atoms $a_1 \neq a_2$ in $a$ are both $\in_{\mathcal{U}}$-empty
     and therefore satisfy $\forall t\,(t \in_{\mathcal{U}} a_1 \Leftrightarrow t \in_{\mathcal{U}} a_2)$.
- **Counterexamples**: Formalized in `Papers/arxiv_2410_19976/QuantumIndiscernibility.lean`:
  - `not_satisfiesZFAAxiom_pair_pureKernel_union_zfaAtoms` and
    `not_isZFAModel_pureKernel_union_zfaAtoms_pair01`: for any nonempty finite atom index set $S$
    (including $S = \{0, 1\}$), `(pureKernel ∪ zfaAtoms S).toSubstructure` refutes `zfaPair`.
  - `not_satisfiesZPhiAxiom_pair_and_power_union_powerset`: for *any* transitive set $s$ and set $a$
    with $a_0 \in a \setminus s$, `(s ∪ a.powerset).toSubstructure` refutes both `zphi3Pair` and
    `zphi4Power`.
  - `not_isZPhiModel_pureKernel_union_powerset_zfaAtoms` and
    `not_isZPhiModel_pureKernel_union_powerset_zfaAtoms_pair01`: for any nonempty $S$ (including
    $S = \{0, 1\}$), `(pureKernel ∪ (zfaAtoms S).powerset).toSubstructure` refutes `zphi3Pair`,
    `zphi4Power`, `zphi7Infinity`, and `zphi8Replacement`.
  - `similar_zfaUniverse_atoms_and_ne`: distinct atoms in `zfaUniverse S` satisfy `Similar` while
    remaining unequal.
- **Amended statements**: Following the cumulative $\mathrm{ZFA}$ hierarchy over atoms (Jech, *Set
  Theory*, 2003, p. 250) and the description on line 312 (*"where we drop $a$"* from the full
  $\mathrm{ZFA}$ model), `QuantumIndiscernibility.lean` constructs `zfaUniverse S = zfaSets S ∪
  zfaAtoms S` inside `ZFSet.{2}`:
  - `isZFAModel_zfaUniverse`, `sep_transitiveClosure_disjoint_zfaAtoms_eq_pureKernel`, and
    `similar_zfaUniverse_iff_eq_of_mem_zfaSets`: `zfaUniverse S` satisfies all eleven proper axioms
    and first-order schemas of $\mathrm{ZFA}$, its pure-set kernel is `pureKernel`, and `Similar`
    coincides with equality on all $\mathrm{ZFA}$ sets.
  - `isZPhiModel_quasiSetUniverse`, `isZPhiModel_zfaSets`, `not_isTransitive_zfaSets`,
    `pureKernel_union_powerset_zfaAtoms_subset_zfaSets`, `pureKernel_transitive_submodel_zfaSets`,
    `indiscernible_singletons_and_not_substitutive`, and `quasiSetUniverse_macro_micro_dichotomy`:
    dropping the atoms yields `zfaSets S` (containing `pureKernel ∪ (zfaAtoms S).powerset`), a
    non-transitive $\in$-model of all eight axioms and first-order schemas of $Z\Phi$ that contains
    `pureKernel` as a transitive $\mathrm{ZF}$ submodel, realizes indiscernible yet distinct atom
    singletons $\{a_1\} \cong \{a_2\}$ failing substitutivity, and generalizes directly to disjoint
    macro-atom and micro-atom ensembles (`quasiSetUniverse S_M S_m`).

## Source & Attribution

- **Title**: *Nobody needs equations*
- **Author(s)**: Adonai Schlup Sant'Anna
- **Copyright**: Copyright © 2024 Adonai Schlup Sant'Anna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19976 (`arXiv:2410.19976v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, worked example, and model-theoretic construction across
Sections 1–6 of `arXiv:2410.19976v1` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero unproven assumptions.
Four minor discrepancies in displayed formulas or compressed set-union
notation in the preprint are documented with concrete `ZFSet` counterexamples and sharp repaired
theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Sections 1, 2 ("ZF"), 4 (axioms of $Z\Phi$), 5 (line 266), 6 (Definition 3) | [`Papers/arxiv_2410_19976/SyntaxAndAxioms.lean`](Papers/arxiv_2410_19976/SyntaxAndAxioms.lean) | Equation-free syntax `IsEqFree` and `ZPhiBoundedFormula` (`range_toSetFormula`), pure membership semantics and surjective-map invariance (`realize_comp_iff_of_surjective`), non-definability of `=` in $Z\Phi$ (`not_exists_zphiFormula_realize_iff_eq`), similarity $\cong$ (`Similar`, `equivalence_similar`) and equality elimination (`elimEq`, `realize_elimEq_iff_of_extensional`), closed first-order theories `zfTheory` and `zphiTheory`, contextual substitutivity of $\Leftrightarrow$ (`zphiContext_plug_iff_of_iff`), and disproofs of literal prenex `ZF1` and `ZF8` formulas |
| Sections 3 ("Models of ZF"), 4 (Propositions 1–2; Equations (1)–(2)), 5 (lines 254–260), 6 (line 288) | [`Papers/arxiv_2410_19976/MetatheoremsAndCalculus.lean`](Papers/arxiv_2410_19976/MetatheoremsAndCalculus.lean) | Transitivity implies Extensionality and full substitutivity of $\cong$ (`satisfiesZFAxiom_extensionality_of_isTransitiveClass`, `substitutive_similar_of_isTransitiveClass`), non-transitive $\in$-models of full $\mathrm{ZF}$ (`nonTransZFClass`, `nonTransZFSetModel`), Proposition 1 directly (`isZPhiModel_of_isZFModelStructure`) and via Mostowski collapse (`existsUnique_transitive_zf_and_zphi_model_relIso`), Proposition 2 (`isZFModelStructure_of_isTransitiveClass_of_isZPhiModel`, `realize_sentence_iff_elimEq_of_isTransitiveClass`), and the equation-free encoding of $\frac{dy}{dx} = y$ via `realDerivGraph` and `realFunGraph` (`hasDerivAt_self_iff_forall_mem_realDerivGraph`, `deriv_eq_self_iff_similar_in_transitive_zphiModel`) |
| Sections 4 (line 192) and 6 (lines 268–313) | [`Papers/arxiv_2410_19976/QuantumIndiscernibility.lean`](Papers/arxiv_2410_19976/QuantumIndiscernibility.lean) | Pure-membership finite ordinals (`IsZPhiFiniteOrdinal`), uniqueness under extensionality vs. multiplicity at every $n \in \mathbb{N}$ (`exists_distinct_isZPhiFiniteOrdinal_zfaSets`), first-order $\mathrm{ZFA}$ and cumulative hierarchy `zfaUniverse S` in `ZFSet.{2}` (`isZFAModel_zfaUniverse`), unified non-transitive $Z\Phi$-models `quasiSetUniverse S_M S_m` (`isZPhiModel_quasiSetUniverse`), atom-dropped LPII violation and substitutivity failure (`isZPhiModel_zfaSets`, `indiscernible_singletons_and_not_substitutive`), macro-/micro-atom quasi-set dichotomy (`quasiSetUniverse_macro_micro_dichotomy`), and disproofs of literal $s \cup a$ and $s \cup \wp(a)$ |
| Umbrella export | [`Papers/arxiv_2410_19976.lean`](Papers/arxiv_2410_19976/) | Re-exports all three modules under `namespace Papers.arxiv_2410_19976` |
