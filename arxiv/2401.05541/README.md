# Implications in Pseudocomplemented and Stone Lattices (`arXiv:2401.05541`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Implications in pseudocomplemented and Stone lattices* by Ivan Chajda and Helmut Länger (`arXiv:2401.05541`).

## Formalization Notes

The notes below record the statement discrepancies identified in Ivan Chajda and Helmut Länger, *Implications in pseudocomplemented and Stone lattices* (`arXiv:2401.05541`, `main.tex`), together with compiling Lean counterexamples and repaired formal statements.

---

### 1. Typographical Variable Substitution in Lemma 2.3(ii)

- **Source location**: Section 2, Lemma 2.3(ii) (`\label{lem7}` in `main.tex`, `arXiv:2401.05541`).
- **Source statement**: If $(L, \vee, \wedge, 0, 1)$ is a bounded distributive lattice and $a, c$ are complemented to each other and $b, d$ are complemented to each other, then $a \vee b$ and $c \wedge d$ are complemented to each other, and $a \wedge b$ and $c \vee b$ are complemented to each other.
- **Note**: In the second conclusion, $c \vee b$ is a typographical substitution for $c \vee d$. On the two-element Boolean algebra $\mathbf{2} = \{\bot, \top\}$, taking $a = b = \top$ and $c = d = \bot$ satisfies all hypotheses ($a$ and $c$ are complements, as are $b$ and $d$), yet $(a \wedge b) \wedge (c \vee b) = \top \wedge \top = \top \neq \bot$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2401_05541.lemma7_ii_literal_counterexample` in [Defs.lean](Papers/arxiv_2401_05541/Defs.lean) proves `∃ (L : Type) (_ : DistribLattice L) (_ : BoundedOrder L) (a b c d : L), IsCompl a c ∧ IsCompl b d ∧ ¬ IsCompl (a ⊓ b) (c ⊔ b)` on `Bool`.
  - Amended statement: `Papers.arxiv_2401_05541.lem7_ii` and `Papers.arxiv_2401_05541.complemented_pairs_distrib` in [Defs.lean](Papers/arxiv_2401_05541/Defs.lean) establish `IsCompl (a ⊔ b) (c ⊓ d) ∧ IsCompl (a ⊓ b) (c ⊔ d)`.

---

### 2. Bottom Element of the Lattice of Deductive Systems of the Second Kind

- **Source location**: Section 5, paragraph immediately following Definition 5.5 (`\label{def2}` in `main.tex`, `arXiv:2401.05541`).
- **Source statement**: States that the complete lattice of deductive systems of the second kind of $\mathbf{L}$ with respect to inclusion has bottom element $\{1\}$.
- **Note**: In any bounded pseudocomplemented lattice $\mathbf{L}$ possessing a dense element $x \neq 1$ (so $x^* = 0$ and $x^{**} = 1$), the singleton $\{1\}$ satisfies $1 \in \{1\}$ and $1 \Rightarrow x = 1^* \vee x^{**} = 0 \vee 1 = 1 \in \{1\}$, whereas $x \notin \{1\}$. Thus $\{1\}$ is not closed under modus ponens for $\Rightarrow$. In general, every deductive system of the second kind contains the dense set $D(\mathbf{L}) = \{x \in L \mid x^* = 0\}$, and $D(\mathbf{L})$ itself is a deductive system of the second kind and forms the true bottom element of the complete lattice of deductive systems of the second kind (coinciding with $\{1\}$ if and only if $D(\mathbf{L}) = \{1\}$).
- **Lean counterexample & repaired structure**:
  - General theorem and counterexample: `Papers.arxiv_2401_05541.denseElements_isSecondDeductiveSet`, `Papers.arxiv_2401_05541.denseElements_subset_of_isSecondDeductiveSet`, and `Papers.arxiv_2401_05541.singleton_top_not_secondDeductiveSet_of_exists_dense_ne_top` in [SecondDeductiveSystems.lean](Papers/arxiv_2401_05541/SecondDeductiveSystems.lean).
  - Repaired complete lattice bottom: `Papers.arxiv_2401_05541.SecondDeductiveSub.instBot` in [SecondDeductiveSystems.lean](Papers/arxiv_2401_05541/SecondDeductiveSystems.lean) sets `(⊥ : SecondDeductiveSub L).carrier = PseudocomplementedLattice.denseElements L`.

---

### 3. Inclusion of `{1}` in Example 5.6 for Figure 1(b) and Figure 1(c)

- **Source location**: Section 5, Example 5.6 (`main.tex`, `arXiv:2401.05541`).
- **Source statement**: Lists $\{1\}$ among the deductive systems of the second kind for both the six-element Stone lattice in Figure 1(b) (five listed sets) and the five-element distributive pseudocomplemented lattice in Figure 1(c) (five listed sets).
- **Note**: In both Figure 1(b) and Figure 1(c), the element $c \neq 1$ satisfies $c^* = 0$ and $c^{**} = 1$, giving $1 \Rightarrow c = 1^* \vee c^{**} = 0 \vee 1 = 1 \in \{1\}$ with $c \notin \{1\}$. Hence $\{1\}$ is not a deductive system of the second kind in Figure 1(b) or Figure 1(c) (whereas $\{1\}$ is a deductive system of the second kind in Figure 1(a), where $D(\mathbf{L}) = \{1\}$). Each of Figure 1(b) and Figure 1(c) therefore has four deductive systems of the second kind.
- **Lean counterexamples & repaired classifications**:
  - Counterexamples: `Papers.arxiv_2401_05541.fig1b_singleton_one_not_secondDeductiveSet` and `Papers.arxiv_2401_05541.fig1c_singleton_one_not_secondDeductiveSet` in [SecondDeductiveSystems.lean](Papers/arxiv_2401_05541/SecondDeductiveSystems.lean) prove `¬ IsSecondDeductiveSet ({.one})`.
  - Repaired classifications: `Papers.arxiv_2401_05541.fig1b_secondDeductiveSets` and `Papers.arxiv_2401_05541.fig1c_secondDeductiveSets` in [SecondDeductiveSystems.lean](Papers/arxiv_2401_05541/SecondDeductiveSystems.lean) establish the exact four-element classifications for both lattices.

## Source & Attribution

- **Title**: *Implications in pseudocomplemented and Stone lattices*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2024 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05541 (`arXiv:2401.05541v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, propositions, and theorems across Sections 1–6 of the preprint (`main.tex`) are formalized and proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. Three minor statement discrepancies in the source text—regarding Lemma 2.3(ii), the bottom element of the lattice of deductive systems of the second kind following Definition 5.5, and the inclusion of `{1}` in Example 5.6 for Figure 1(b)–(c)—are shown not to hold as stated via counterexample and repaired in the corresponding Lean theorems (see `## Formalization Notes`).

## Section-to-Module Map

| Paper Section | Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1–2 | Pseudocomplement calculus, complemented pairs, Stone lattice identities, Figure 1(a)–(c) lattices, density of $a \vee a^*$, non-distributive Stone-identity witness | [Defs.lean](Papers/arxiv_2401_05541/Defs.lean) |
| Section 3 | First implication $x \rightarrow y := x^* \vee y$, operation tables, exchange property, distributive Modus Ponens, Stone adjointness, equational Stone characterization | [Defs.lean](Papers/arxiv_2401_05541/Defs.lean), [FirstImplication.lean](Papers/arxiv_2401_05541/FirstImplication.lean) |
| Section 4 | Second implication $x \Rightarrow y := x^* \vee y^{**}$, contraposition, operation tables, general/Stone-identity/distributive/Stone properties | [Defs.lean](Papers/arxiv_2401_05541/Defs.lean), [SecondImplication.lean](Papers/arxiv_2401_05541/SecondImplication.lean) |
| Section 5 (5.1–5.3) | Deductive systems of the first kind, complete lattice structure, Figure 1(a)–(c) classifications, order filters, congruence $1$-classes | [FirstDeductiveSystems.lean](Papers/arxiv_2401_05541/FirstDeductiveSystems.lean) |
| Section 5 (5.5–5.7) | Deductive systems of the second kind, complete lattice structure, Figure 1(a)–(c) classifications, Stone-identity upward closure, congruence $\Theta(A)$ | [SecondDeductiveSystems.lean](Papers/arxiv_2401_05541/SecondDeductiveSystems.lean) |
| Section 6 | Top identities $x \Rightarrow 1 = 1$ and $1 \Rightarrow x = x^{**}$, comparison with Abbott's implication algebras and Łukasiewicz implication, skeleton homomorphism | [SecondImplication.lean](Papers/arxiv_2401_05541/SecondImplication.lean) |

The root umbrella module is [Papers/arxiv_2401_05541.lean](Papers/arxiv_2401_05541/), building on the general pseudocomplemented and Stone lattice library in `PaperLib.Order.Pseudocomplemented.Basic`, `PaperLib.Order.Pseudocomplemented.Stone`, and `PaperLib.Order.BooleanAlgebra.ImplicationAlgebra`.
