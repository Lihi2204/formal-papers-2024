# Knuth's Non-Associative "Group" on $\mathcal{P}(\mathbb{N})$ (`arXiv:2401.08635v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominic van der Zypen's preprint *"Knuth's non-associative 'group' on $\mathcal{P}(\mathbb{N})$"* (`arXiv:2401.08635v1`). Every definition, example, diagram calculation, proposition, and open inquiry in Sections 1–5 of the source preprint is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Knuth's non-associative "group" on ${\mathcal P}(\mathbb{N})$*
- **Author(s)**: Dominic van der Zypen
- **Copyright**: Copyright © 2023 Dominic van der Zypen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08635 (`arXiv:2401.08635v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Section Mapping

All project declarations are placed inside `namespace Papers.arxiv_2401_08635` and exported by [Papers/arxiv_2401_08635.lean](Papers/arxiv_2401_08635/).

### 1. Basic Operations, Properties, and Inverse Preliminaries ([Basic.lean](Papers/arxiv_2401_08635/Basic.lean))

- **Section 1 (Bitwise addition identity)**:
  - `nat_add_eq_xor_add_and_shiftLeft`: proves Knuth's identity $a + b = (a \oplus_{\mathrm{xor}} b) + ((a \land b) \ll 1)$ for all $a, b \in \mathbb{N}$.
- **Section 2 (Binary operation $\oplus$ on $\mathcal{P}(\mathbb{N})$)**:
  - `shiftOne` ($A + 1 = \{a + 1 : a \in A\}$) and `knuthAdd` ($A \oplus B := (A \,\triangle\, B) \,\triangle\, ((A \cap B) + 1)$, with scoped infix `⊕ₖ`), together with elementwise characterizations at `0` (`zero_mem_knuthAdd`) and successors `n + 1` (`succ_mem_knuthAdd`).
- **Section 3 (Commutativity, neutrality, non-associativity)**:
  - `knuthAdd_comm`: $A \oplus B = B \oplus A$.
  - `empty_knuthAdd`, `knuthAdd_empty`, `eq_empty_of_knuthAdd_eq_self`: $\emptyset$ is the unique two-sided neutral element.
  - `knuthAdd_assoc_witness`, `not_knuthAdd_assoc`: for $A = B = \{0\}$ and $C = \{1\}$, $(A \oplus A) \oplus C = \{2\}$ whereas $A \oplus (A \oplus C) = \emptyset$.
- **Section 4 (Symmetric difference criterion and examples)**:
  - `symmDiff_eq_empty_iff`, `knuthAdd_eq_empty_iff`: $A \oplus A' = \emptyset \iff A \,\triangle\, A' = (A \cap A') + 1$.
  - `knuthAdd_singleton_inv` ($\{n\} \oplus \{n, n+1\} = \emptyset$), `knuthAdd_example_345` ($\{3, 4, 5\} \oplus \{3, 5, 6\} = \emptyset$), and `mem_of_isLeast_of_knuthAdd_eq_empty` / `min_mem_of_knuthAdd_eq_empty` ($\min(A) \in A'$ whenever $A \neq \emptyset$ and $A \oplus A' = \emptyset$).

### 2. Backward Stretch and Explicit Inverses ([Inverse.lean](Papers/arxiv_2401_08635/Inverse.lean))

- **Section 4 (Backward stretch and Proposition on explicit inverses)**:
  - `backwardStretch`: defines $\mathrm{stretch}(A, n) = 0$ for $n \notin A$ and $\max\{k \le n : [n - k, n] \subseteq A\} + 1$ for $n \in A$, with full interval (`le_backwardStretch_iff`), recurrence (`backwardStretch_zero_of_mem`, `backwardStretch_succ_of_mem`), and parity (`backwardStretch_even_iff`) characterizations.
  - `knuthInv`: defines $A' = \{x \in A : \mathrm{stretch}(A, x)\text{ odd}\} \cup \{y \in \mathbb{N} \setminus A : y > 0 \text{ and } \mathrm{stretch}(A, y - 1)\text{ odd}\}$.
  - `knuthAdd_knuthInv`: proves $A \oplus \mathrm{knuthInv}(A) = \emptyset$ for all $A \in \mathcal{P}(\mathbb{N})$ (generalizing the non-empty assumption in the preprint).
  - `exampleSetA`, `exampleSetA'`, `knuthInv_exampleSetA`, `knuthAdd_exampleSetA`, and `backwardStretch_exampleSetA_*`: verifies the worked diagram example $A = \{3, 4, 5, 10, 12\}$ and $A' = \{3, 5, 6, 10, 11, 12, 13\}$ along with all labeled stretch values.

### 3. Further Inquiries Resolved ([FurtherInquiries.lean](Papers/arxiv_2401_08635/FurtherInquiries.lean))

- **Section 5.1 (Uniqueness of inverses and unique solvability of $A \oplus X = B$)**:
  - `knuthAdd_left_cancel`, `knuthAdd_right_cancel`, `eq_knuthInv_of_knuthAdd_eq_empty`, and `existsUnique_knuthAdd_eq_empty`: proves that the inverse constructed in Section 4 is unique.
  - `knuthDiv`, `knuthAdd_knuthDiv`, `existsUnique_knuthAdd_eq`: constructs by recursion on $\mathbb{N}$ the unique $X \in \mathcal{P}(\mathbb{N})$ satisfying $A \oplus X = B$ for arbitrary $A, B \in \mathcal{P}(\mathbb{N})$.
  - `ScopedLoop.instLoopSetNat`: equips $\mathcal{P}(\mathbb{N})$ with a scoped commutative loop structure having two-sided inverses given by `knuthInv`.
- **Section 5.2 (Associative subgroups, Zorn's Lemma, Abelian subgroups, and maximal cardinality)**:
  - `not_knuthAdd_assoc_four_of_nonempty`: proves that for every non-empty $A \in \mathcal{P}(\mathbb{N})$ with $m = \min(A)$, $m + 2 \in (A \oplus A) \oplus (A \oplus A)$ while $m + 2 \notin A \oplus (A \oplus (A \oplus A))$, so $(A \oplus A) \oplus (A \oplus A) \neq A \oplus (A \oplus (A \oplus A))$.
  - `IsKnuthAssociativeSubset`, `IsKnuthSubgroup`, `subset_singleton_empty_of_isKnuthAssociativeSubset`, and `isKnuthSubgroup_iff_eq_singleton_empty`: deduces that $\{\emptyset\}$ is the unique subgroup (and the only non-empty associative subset closed under $\oplus$).
  - `exists_maximal_isKnuthSubgroup`, `exists_maximal_isKnuthAssociativeSubset`: formalizes the Zorn's Lemma argument showing every subgroup (and every associative subset) is contained in a $\subseteq$-maximal one.
  - `subsingleton_of_isKnuthGroupEquiv`, `exists_isKnuthGroupEquiv_punit`: answers the first question of Section 5.2 by proving that an Abelian group is isomorphic to a subgroup of $(\mathcal{P}(\mathbb{N}), \oplus)$ if and only if it is trivial.
  - `cardinal_mk_eq_one_of_isMaximalKnuthSubgroup`, `cardinal_mk_eq_of_isMaximalKnuthSubgroup`: answers the second question of Section 5.2 affirmatively by proving that $\{\emptyset\}$ is the unique maximal subgroup and every maximal subgroup has cardinality $1$.
