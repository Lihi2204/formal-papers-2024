# First-order Logic with Being a Thesis Modal Operator (`arXiv:2406.16133v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcin Łyczak, *"First-order Logic with Being a Thesis Modal Operator"*, `arXiv:2406.16133v2` (`math.LO`, submitted 2024-06-23, https://arxiv.org/abs/2406.16133).

All declarations live inside `namespace Papers.arxiv_2406_16133` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or unproved conjecture hypotheses. Four mathematical discrepancies in `arXiv:2406.16133v2` (omission of $\Box$-freeness in schema `(!)` on line 119, unstated cardinality side-conditions in Lemma 1 on lines 176–183, $\exists$-saturation of arbitrary model truth sets in the proof of the final theorem on line 266, and target-variable freshness in $\Diamond \exists x A(x) \to \Diamond A(y/x)$ on line 62) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2406_16133/Errata.lean`.

## Formalization Notes

- **Paper**: Marcin Łyczak, *First-order Logic with Being a Thesis Modal Operator*, `arXiv:2406.16133v2` (`math.LO`, 2024-06-23, https://arxiv.org/abs/2406.16133).
- **Compiled source**: `main.tex`.
- **Counterexamples module**: `Papers/arxiv_2406_16133/Errata.lean` (verified under standard Lean axioms).

The notes below record four mathematical discrepancies in the compiled source of `arXiv:2406.16133v2`, together with self-contained counterexamples on genuine first-order modal carriers in `Papers/arxiv_2406_16133/Errata.lean` and the corresponding repairs used in the formalization.

---

### 1. Axiom Schema `(!)` (Section 3, `main.tex` line 119)

- **Compiled statement (`main.tex` line 119)**:
  $$\neg \Box A, \quad \text{if } A \notin \mathsf{FOL}.$$
  Earlier in Section 2 (`main.tex` line 71), $\mathsf{FOL}$ is defined as the set of $\Box$-free first-order theses. Unlike axiom schema `(=)` on line 117 ("if $A$ is a $\Box$-free formula"), line 119 omits the side-condition that $A$ is $\Box$-free, whereas the surrounding text on lines 127, 151, and 208 applies `(!)` specifically to $\Box$-free formulas $A$.
- **Counterexample under literal reading (`Papers/arxiv_2406_16133/Errata.lean`)**:
  Let $A := \Box(x_0 = x_0)$. Because $A$ contains $\Box$, $A \notin \mathsf{FOL}$ (`FOL` contains only $\Box$-free formulas). Under the literal schema `(!)` (`UnrestrictedIsThesis.axBangUnrestricted`), $\neg \Box \Box(x_0 = x_0)$ is an axiom (`unrestrictedIsThesis_neg_box_box_id`), while identity reflexivity `(ID)` and two applications of necessitation `(RG)` derive $\Box \Box(x_0 = x_0)$ (`unrestrictedIsThesis_box_box_id`). Consequently, every formula becomes derivable (`unrestrictedIsThesis_inconsistent`), and Theorem 1 (`main.tex` line 148) fails over `Var = ℕ` (`not_logicallyValid_neg_box_box_id`, `unrestrictedIsThesis_not_sound`).
- **Repair (`Papers/arxiv_2406_16133/ProofSystem.lean`)**:
  `IsThesis.axBang` includes the explicit side-condition `A.IsBoxFree` alongside `A ∉ FOL L Var`, matching the proof of Theorem 1 (`main.tex` line 151) and Lemma 3 (`main.tex` line 208).

---

### 2. Saturated Lindenbaum Extension (Lemma 1, Section 4, `main.tex` lines 176–183)

- **Compiled statement (`main.tex` lines 176–183)**:
  "For any $\mathsf{FOL}\Box$-consistent set $\Sigma$, there exists a set $\Gamma$ such that $\Sigma \subseteq \Gamma$ and $\Gamma$ is $\exists$-saturated maximal $\mathsf{FOL}\Box$-consistent..."
  Here $\Gamma$ is formed in the same fixed language $\mathcal{L}(\forall, \Box)$ without adjoining fresh witness constants outside `Var`.
- **Counterexamples (`Papers/arxiv_2406_16133/Errata.lean`)**:
  1. *Free-variable exhaustion on a countable unary relational language (`Var = ℕ`)*: Over `unaryRelLang` with a single unary predicate $P$ and `Var = ℕ`, the set
     $$T = \{\neg P(x_n) \mid n \in \mathbb{N}\} \cup \{\neg \forall x_0 \neg P(x_0)\}$$
     (`exhaustedWitnessTheory`) is $\mathsf{FOL}\Box$-consistent (`exhaustedWitnessTheory_consistent`, witnessed in any universal structure on a world with an element inside $P$ and an element outside $P$), yet no consistent superset $\Gamma \supseteq T$ over `Var = ℕ` can be $\exists$-saturated (`exhaustedWitnessTheory_no_saturated_extension`), since any witness $x_y$ for $\neg \forall x_0 \neg P(x_0)$ forces $\neg \neg P(x_y) \in \Gamma$ against $\neg P(x_y) \in T$.
  2. *Closed sentences over an uncountable signature (`Var = ℕ`, `freeVarsSet = ∅`)*: Over `uncountableUnaryLang` with unary predicates $\{P_S \mid S \subseteq \mathbb{N}\}$ and `Var = ℕ`, the closed theory
     $$T' = \{\neg \forall x_0 \neg P_S(x_0) \mid S \subseteq \mathbb{N}\} \cup \{\forall x_0 \neg(P_S(x_0) \land P_R(x_0)) \mid S \neq R\}$$
     (`uncountableSentenceTheory`) has no $\forall\Box$-free variables (`freeVarsSet_uncountableSentenceTheory`), is $\mathsf{FOL}\Box$-consistent (`uncountableSentenceTheory_consistent`), and admits no $\exists$-saturated consistent extension over countable `Var = ℕ` (`uncountableSentenceTheory_no_saturated_extension`) by Cantor's theorem (`Set ℕ` cannot inject into witness variables in `ℕ`).
- **Repair (`Papers/arxiv_2406_16133/Lindenbaum.lean`, `CanonicalFrame.lean`, `Completeness.lean`)**:
  `exists_saturated_maxConsistent` proves the transfinite Henkin–Lindenbaum extension when `[Infinite Var]`, `#(ModalFOFormula L Var) ≤ Cardinal.lift (#Var)`, and `#(freeVarsSet T) < #Var`. For single-formula completeness (`completeness`, Theorem 3) and single-formula countermodels in $\mathcal{MC}$ (`exists_mem_MC_of_not_isThesis`), reducing to the finite relational sublanguage of the formula (`listSubLanguage`) and lifting back via an infinite-fiber valuation on a universal structure eliminates any cardinality restriction on the signature `L`, requiring only `[Infinite Var]`.

---

### 3. Model Truth Set Membership in $\mathcal{MC}$ (Proof of Theorem 4, Section 5, `main.tex` line 266)

- **Compiled proof step (`main.tex` line 266)**:
  Given an arbitrary universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$, valuation $v$, and world $w$ with $\mathcal{A}, v, w \models \Box A$, line 266 defines
  $$\Gamma = \{B \in \mathcal{L}(\forall, \Box) \colon \mathcal{A}, v, w \models B\}$$
  and states "that is maximal consistent, i.e., $\Gamma \in \mathcal{MC}$", before applying Theorem 2 to $(\Gamma, \Delta)$ on $\mathcal{MC}$. Earlier (`main.tex` line 198), $\mathcal{MC}$ is defined as the family of all *$\exists$-saturated* maximal $\mathsf{FOL}\Box$-consistent sets.
- **Counterexample (`Papers/arxiv_2406_16133/Errata.lean`)**:
  For every signature `L` and every universal structure $\mathcal{A} \in \mathfrak{U}\mathfrak{C}$ over `Var = ℕ`, there exist a world $w$ with at least two distinct elements $a_0 \neq a_1$ in $\mathcal{D}_w$ and a constant valuation $v(n, w) = a_0$ such that $\mathcal{A}, v, w \models \Box(x_0 = x_0)$ and $\Gamma = \{B \mid \mathcal{A}, v, w \models B\}$ satisfies `IsMaxConsistent Γ`, yet $\neg \forall x_1 (x_0 = x_1) \in \Gamma$ has no witness $\neg(x_0 = y) \in \Gamma$ because $v(0, w) = v(y, w) = a_0$ for all $y \in \mathbb{N}$; thus `¬ IsExistsSaturated Γ` and $\Gamma \notin \mathcal{MC}$ (`exists_unsaturated_truthSet_of_isUniversal`, `exists_unsaturated_truthSet_of_nontrivial`).
- **Repair (`Papers/arxiv_2406_16133/CanonicalFrame.lean`, `Completeness.lean`)**:
  The universality of the canonical accessibility relation (`isMaxConsistent_rel_universal` in `CanonicalFrame.lean`) holds between arbitrary maximal $\mathsf{FOL}\Box$-consistent sets without requiring $\exists$-saturation on $\Gamma$; `isThesis_of_satisfies_box` in `Completeness.lean` applies `isMaxConsistent_rel_universal` directly to the maximal consistent truth set $\Gamma$ and $\Delta \in \mathcal{MC}$, establishing Theorem 4 unconditionally for `[Infinite Var]` across arbitrary signatures and universes.

---

### 4. Target-Variable Freshness in $\Diamond \exists x A(x) \to \Diamond A(y/x)$ (Abstract, `main.tex` line 62)

- **Compiled statement (`main.tex` line 62)**:
  "We also have $\Diamond \exists x A(x) \to \Diamond A(^{y}/_{x})$, and $\forall x \Box A(x) \to \Box A(^{y}/_{x})$, if $A$ is a $\Box$-free formula."
  By the definition of $\forall\Box$-free substitution (`main.tex` line 131), substituting $y$ for $x$ in $A$ requires only that no $\forall\Box$-free occurrence of $x$ in $A$ lies in the scope of a quantifier binding $y$; it does not preclude $\forall\Box$-free occurrences of $y$ in $A$ when $y \neq x$. While $\forall x \Box A(x) \to \Box A(^{y}/_{x})$ holds unconditionally under `A.IsSubstitutable y x` (`isThesis_all_box_imp_box_substFree`), $\Diamond \exists x A(x) \to \Diamond A(^{y}/_{x})$ requires in addition that $y = x$ or $y$ does not occur $\forall\Box$-free in $A$.
- **Counterexample (`Papers/arxiv_2406_16133/Errata.lean`)**:
  Over any relational signature `L` and `Var = ℕ`, take $x = 0$, $y = 1$, and $A := \neg(x_0 = x_1)$. Then $0 \neq 1$, $A$ is $\Box$-free, $1$ is $\forall\Box$-substitutable for $0$ in $A$, and $0$ occurs $\forall\Box$-free in $A$. However, $\Diamond \exists x_0 \neg(x_0 = x_1)$ is a thesis of $\mathsf{FOL}\Box$ (`dia_ex_neg_equal_isThesis`, since $\neg \exists x_0 \neg(x_0 = x_1)$ fails in a two-element model), whereas $A(1/0) = \neg(x_1 = x_1)$ satisfies $\neg \Diamond \neg(x_1 = x_1)$ (`neg_dia_substFree_neg_equal_isThesis`, by `(ID)` and `(RG)`). Hence $\Diamond \exists x_0 A \to \Diamond A(1/0)$ is neither a thesis of $\mathsf{FOL}\Box$ nor logically valid (`diaExSubst_counterexample`, `exists_diaExSubst_counterexample`).
- **Repair (`Papers/arxiv_2406_16133/ProofSystem.lean`)**:
  `isThesis_dia_ex_imp_dia_substFree` adds the explicit freshness condition `y = x ∨ ¬ A.hasFreeOcc y` alongside `A.IsSubstitutable y x` (while generalizing beyond $\Box$-free $A$).

## Source & Attribution

- **Title**: *First-order Logic with Being a Thesis Modal Operator*
- **Author(s)**: Marcin Łyczak
- **Copyright**: Copyright © 2024 Marcin Łyczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16133 (`arXiv:2406.16133`, version `arXiv:2406.16133v2`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

The paper introduces a quantified modal logic $\mathsf{FOL}\Box$ over a relational first-order signature `L` (`FirstOrder.Language`) and variable type `Var` in which the necessity modality $\Box A$ expresses that $A$ is a logical thesis. Formulas are interpreted in variable-domain structures $\mathcal{A} = \langle \mathcal{W}, \{\mathcal{D}_w\}_{w \in \mathcal{W}}, I \rangle$ restricted to the universal class $\mathfrak{U}\mathfrak{C}$ of structures whose globally valid $\Box$-free formulas belong to first-order logic $\mathsf{FOL}$ (bridged to Mathlib's `FirstOrder.Language.Theory.ModelsBoundedFormula` and `FirstOrder.Language.Theory.HilbertProves`).

| Module | Contents & Source Correspondence (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv_2406_16133/Syntax.lean` | Syntax `ModalFOFormula L Var` of $\mathcal{L}(\forall, \Box)$, derived connectives (`dia`, `ex`, `or`, `and`, `iff`), $\Box$-free predicate `IsBoxFree` and translation `toFOLFormula` to `FirstOrder.Language.Formula`, $\forall\Box$-free occurrences `hasFreeOcc`, capture-avoiding substitutability `IsSubstitutable`, $\forall\Box$-free substitution `substFree`, partial replacement `IsPartialFreeSubst`, classical tautologies `IsClassicalTaut`, and Section 3 substitution examples (lines 69–71, 128–140). |
| `Papers/arxiv_2406_16133/Semantics.lean` | Variable-domain structures `VariableDomainStructure L`, valuations and single-world variants `Valuation.update`, satisfaction `Satisfies` and structure validity `ValidIn`, coincidence and substitution lemmas, $\mathsf{FOL}$ (`FOL L Var`) and its equivalence with semantic validity and `Theory.HilbertProves`, universal structures `IsUniversal` (condition $(\mathfrak{U}\mathfrak{C})$), logical validity `LogicallyValid`, existence of universal structures `exists_universal_structure`, and infinitude of worlds and individuals (`infinite_worlds`, `infinite_sigma_dom`, lines 72–103). |
| `Papers/arxiv_2406_16133/ProofSystem.lean` | Inductive Hilbert system `IsThesis` ($\mathsf{FOL}\Box$), soundness Theorem 1 (`soundness`) and consistency `not_isThesis_botWith`, derived $\mathsf{S5}$ and quantifier metatheorems, Lemma 4 equivalences (`isThesis_1a`, `isThesis_1b`, `isThesis_1c`, `isThesis_1d`), elementary disjunctions `IsElemDisj`, conjunctive forms `IsConjForm`, Lemma 5 (`exists_conjForm`), and specific theses from the abstract (`isThesis_barcan`, `isThesis_converse_barcan`, non-contingency of atomic formulas, lines 62, 108–127, 147–153, 189–197, 215–233). |
| `Papers/arxiv_2406_16133/Lindenbaum.lean` | Local derivability `Derives`, syntactic consistency `Consistent`, Zorn Lindenbaum extension `exists_maxConsistent` with properties $(\Gamma_\vdash)$, $(\Gamma_\neg)$, $(\Gamma_\to)$, Lemma 2 (`consistent_boxPreimage_insert`), $\exists$-saturation `IsExistsSaturated`, canonical world family `MC L Var`, and repaired transfinite Henkin–Lindenbaum Lemma 1 (`exists_saturated_maxConsistent`, lines 174–187, 198). |
| `Papers/arxiv_2406_16133/CanonicalFrame.lean` | Bound-variable alpha-renaming `exists_alpha_substitutable`, canonical term-quotient `mcSetoid` and single-world structure `mcWorldStructure`, finite relational sublanguage reduction `listSubLanguage`, provability of all $\Box$-free first-order theses `fol_subset_isThesis`, Lemma 3 (`mem_MC_box_iff_of_isBoxFree`, `mem_MC_dia_iff_of_isBoxFree`, `mem_MC_box_iff_of_isElemDisj`), Theorem 2 (`canonicalRel_universal`, `isMaxConsistent_rel_universal`), Lemma 6 (`mem_MC_box_iff`), and modal decidability `isThesis_box_or_neg_box` (lines 62, 127, 199–213, 234–245). |
| `Papers/arxiv_2406_16133/Completeness.lean` | Unrestricted $\mathcal{MC}$ countermodel existence `exists_mem_MC_of_not_isThesis` (`[Infinite Var]`, arbitrary signature `L`), canonical structure `canonicalStructure` ($\mathcal{A}^{\mathcal{MC}}$) and `canonicalValuation`, Lemma 7 Truth Lemma (`canonicalStructure_satisfies_iff`), `canonicalStructure_isUniversal`, Theorem 3 completeness (`completeness`, `isThesis_iff_logicallyValid`), Theorem 4 (`isThesis_of_satisfies_box`, `satisfies_box_iff_isThesis`), and countable and non-isomorphic universal structures (`exists_countable_universal_structure`, `exists_nonisomorphic_universal_structures`, lines 97–98, 246–267). |
| `Papers/arxiv_2406_16133/Errata.lean` | Compiling counterexamples on genuine carriers for unrestricted `(!)` (`UnrestrictedIsThesis`, `unrestrictedIsThesis_not_sound`), unrestricted Lemma 1 (`exhaustedWitnessTheory_no_saturated_extension`, `uncountableSentenceTheory_no_saturated_extension`), unsaturated model truth sets in Theorem 4's proof (`exists_unsaturated_truthSet_of_isUniversal`), and omitted freshness in $\Diamond \exists x A \to \Diamond A(y/x)$ (`diaExSubst_counterexample`). |
