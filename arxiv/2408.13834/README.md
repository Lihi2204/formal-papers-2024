# Formalization of *An NP-hard generalization of Nim* (`arXiv:2408.13834v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Chunlei Liu, *"An NP-hard generalization of Nim"*, `arXiv:2408.13834v1`

---

### 1. Lemma 2.4, Item 1: Printed Outcome $\mathrm{Truth}(A) = 0$ vs. $\mathrm{Truth}(A) = 1$

- **Source location**: `main.tex` (`arXiv:2408.13834v1`), Section 2,
  Lemma 2.4 (first bullet, lines 244–247), and its proof (lines 281–283 and 285–303).
- **Note**:
  In Lemma 2.4, when no subset $I \subseteq \{1, \dots, n\}$ satisfies
  $|\bigcup_{i \in I} Y_i| = t$, the first bullet considers a position $A \in S$ with
  $|A \cap V| = |A \cap W| - 1 = n - |J|$, $A \cap Y = \bigcup_{j \notin J} Y_j$, and
  $|A \cap L| = 2n(t - \sum_{j \in J_1} t_j) + n - |J|$ where $\sum_{j \in J_1} t_j < t$.
  Line 247 prints the conclusion $\mathrm{Truth}(A) = 0$ (and line 302 repeats
  $\mathrm{Truth}(A) = 0$ at the end of the third paragraph of the proof). However:
  1. In the second paragraph of the proof of Lemma 2.4 (lines 281–283), after an arbitrary move
     $\sigma \in O_1\mid_{A,S}$ from a second-bullet position, the author writes:
     *"Thus $A - \sigma$ satisfies conditions in the first item. By induction,
     $\mathrm{Truth}(A - \sigma) = 1$. Since $\sigma$ is arbitrary chosen, we have
     $\mathrm{Truth}(A) = 0$."*
     This inductive step uses $\mathrm{Truth}(A - \sigma) = 1$ as the conclusion of the first item.
  2. In the third paragraph (lines 285–303), for a position $A$ satisfying the first item, every
     admissible move $\sigma \in O\mid_{A,S} = O_2\mid_{A,S}$ leads to a position $A - \sigma$
     satisfying the second item, where $\mathrm{Truth}(A - \sigma) = 0$ by the induction
     hypothesis. Since $\sum_{j \in J_1} t_j < t$ implies $|A \cap L| \ge 2n + n - |J| \ge 1$ and
     $|A \cap W| = n - |J| + 1 \ge 1$, such a move $\sigma \in O_2\mid_{A,S}$ exists, so the
     moving player has a winning move to a P-position and therefore $\mathrm{Truth}(A) = 1$.
- **Counterexample in Lean**:
  `Papers.arxiv_2408_13834.lemma_2_4_item1_counterexample` in
  `Papers/arxiv_2408_13834/SubsetSumEquilibrium.lean` constructs the instance $n = 1$, $t_1 = 2$,
  $t = 1$, $J = \{0\}$, $J_1 = \emptyset$, and $A = W \cup L \in S$, verifying all hypotheses of
  the first item of Lemma 2.4 and proving $\mathrm{Truth}(A) = 1 \ne 0$.
- **Amended statement in Lean**:
  `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_one_of_no_subsetSum` in
  `Papers/arxiv_2408_13834/SubsetSumEquilibrium.lean` proves $\mathrm{Truth}(A) = 1$ for the first
  item simultaneously with $\mathrm{Truth}(A) = 0$ for the second item
  (`Papers.arxiv_2408_13834.truth_subsetSumGame_eq_zero_of_no_subsetSum`).

---

### 2. Lemma 2.4: Inclusion Constraint $J_1 \subseteq J$ and $J' \subseteq J$

- **Source location**: `main.tex` (`arXiv:2408.13834v1`), Section 2,
  Lemma 2.4 (lines 244–252) and its proof (lines 267–283).
- **Note**:
  In the statement of Lemma 2.4 (lines 245–251), the index subsets $J_1$ and $J'$ appearing in
  $|A \cap L| = 2n(t - \sum_{j \in J_1} t_j) + n - |J|$ and
  $|A \cap L| = 2n(t - \sum_{j \in J'} t_j) + n - 1 - |J|$ are written without stating that they
  are subsets of the already-played index set $J$ ($J_1 \subseteq J$ and $J' \subseteq J$). In the
  inductive proof (lines 274–281), when Player 1 chooses an unplayed block $Y_{j_0}$ with
  $j_0 \notin J$ and removes $2n t_{j_0}$ elements from $L$, the new index set $J_1$ is formed by
  adjoining $j_0$ to $J'$ ($J_1 = J' \cup \{j_0\}$), which subtracts $t_{j_0}$ from
  $t - \sum_{j \in J'} t_j$ only when $j_0 \notin J'$. If $J' \not\subseteq J$ is allowed, an
  unplayed index $j_0 \in J' \setminus J$ can be subtracted a second time so that the remaining
  $L$-count drops to $0$ while $\sum_{j \in J'} t_j + t_{j_0} = t$, giving Player 1 a winning
  move from a second-item position.
- **Counterexample in Lean**:
  `Papers.arxiv_2408_13834.lemma_2_4_item2_unconstrained_sub_counterexample` in
  `Papers/arxiv_2408_13834/SubsetSumEquilibrium.lean` takes $n = 2$, $(t_1, t_2) = (1, 3)$,
  $t = 2$ (no subset of $\{1, 3\}$ sums to $2$), $J = \{1\}$, and $J' = \{0\} \not\subseteq J$,
  constructing a position $A \in S$ satisfying all literal conditions of the second item of
  Lemma 2.4 for which $\mathrm{Truth}(A) = 1 \ne 0$.
- **Amended statement in Lean**:
  `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_one_of_no_subsetSum` and
  `Papers.arxiv_2408_13834.truth_subsetSumGame_eq_zero_of_no_subsetSum` include the invariant
  inclusions `J₁ ⊆ J` and `J' ⊆ J` (which hold at the initial position $A = X$ where
  $J = J' = \emptyset$, so Corollary 2.5 and Theorem 1.7 follow unchanged).

---

### 3. Lemma 2.4 and Corollary 2.5: Explicit Positivity Preconditions ($n \ge 1$ and $t_i \ge 1$)

- **Source location**: `main.tex` (`arXiv:2408.13834v1`), Section 2,
  Lemma 2.4 (lines 237–304) and Corollary 2.5 (lines 306–316).
- **Note**:
  In `Papers/arxiv_2408_13834/SubsetSumEquilibrium.lean`,
  `truth_subsetSumGame_eq_one_of_no_subsetSum`, `truth_subsetSumGame_eq_zero_of_no_subsetSum`,
  `truth_univ_subsetSumGame_eq_one_of_exists_subsetSum`,
  `truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum`, and
  `truth_univ_subsetSumGame_eq_one_iff` include explicit positivity preconditions ($1 \le n$ and,
  for Lemma 2.4 and Corollary 2.5 item 2, $\forall i,\, 1 \le t_i$):
  1. **Empty index set edge case ($n = 0$, $t = 0$)**: When $n = 0$ and $t = 0$, the empty subset
     $I = \emptyset \subseteq \mathrm{Fin}\, 0$ sums to $0 = t$, yet the ground carrier
     `SubsetSumCarrier 0 ts t` is empty ($|V| = |W| = |L| = |Y| = 0$), so
     $\mathrm{Truth}(X) = \mathrm{Truth}(\emptyset) = 0 \ne 1$ (`truth_univ_subsetSumGame_zero` in
     `Papers/arxiv_2408_13834/NPHardness.lean`). Thus $n \ge 1$ is genuinely required in
     Corollary 2.5 (including item 1 when $t = 0$).
  2. **Zero-weight degeneracy ($t_i = 0$)**: When $t_i = 0$ for some $i$, the corresponding block
     $Y_i$ is empty ($Y_i = \emptyset$), so the set equality $A \cap Y = \bigcup_{j \notin J} Y_j$
     no longer uniquely determines which indices $J \subseteq \{1, \dots, n\}$ have been played,
     and playing index $i$ removes $0$ elements from $Y$ and $L$. Lemma 2.3 and Corollary 2.5
     item 1 avoid $\forall i,\, 1 \le t_i$ because Lemma 2.3 explicitly carries the invariant
     indices $J$ and $I$ directly rather than inferring them from $A \cap Y$.
  3. **Reduction impact**: Karp's 3-SAT-to-Subset-Sum construction (`threeSATToSubsetSum` in
     `Papers/arxiv_2408_13834/SubsetSumComplexity.lean`) emits strictly positive tuples ($n \ge 1$
     and $\forall i,\, 1 \le t_i$), and `posSubsetSumToOccupationTruth` maps any non-positive input
     to `([], 0)` where $\mathrm{Truth}(X) = 0$.

---

### 4. Theorem 1.7: Succinct Representation of Occupation Games

- **Source location**: `main.tex` (`arXiv:2408.13834v1`), Section 1, Theorem 1.7 (lines 90–91),
  Section 2, Definition 2.1 (lines 94–110), and Proof of Theorem 1.7 (lines 319–328).
- **Note**:
  In Definition 2.1, the occupation game $(X, S, O)$ associated with a Subset Sum tuple
  $(t_1, \dots, t_n, t)$ has ground set cardinality $|X| = 3n - 1 + 2nt + \sum_{i=1}^n t_i$,
  which is **exponential** in the binary input length of $(t_1, \dots, t_n, t)$, and
  exponentially (respectively doubly-exponentially) many admissible states $S$ and moves $O$.
  Accordingly, Theorem 1.7 holds under a **succinct** representation of $(X, S, O, A)$ rather
  than an explicit listing of $X$, $S$, and $O$.
- **Lean formalization**:
  - `Papers/arxiv_2408_13834/SuccinctOccupationGame.lean` defines a general succinct occupation-game
    representation `SuccinctOccupationGame` with canonical binary encoding
    `encSuccinctOccupationGame` and decision language `succinctOccupationGameTruthLanguage`,
    representing $X = \mathrm{Fin}\, \mathrm{numElems}$ ($\le 2^{\mathrm{numBits}}$), $A \subseteq X$
    by a De Morgan Boolean circuit `position`, and $S, O \subseteq \mathcal{P}(X)$ by De Morgan
    circuits `SuccinctSetFamily` over atomic cardinality comparisons
    $|B \cap R_1| + c_1 \le |B \cap R_2| + c_2$ (`CardAtom`). Universality
    (`toSuccinctOccupationGame`, `toSuccinctOccupationGame_wellFormed`,
    `toSuccinctOccupationGame_eq`) proves that every finite occupation game $(G, A)$ on `Fin N`
    admits a faithful well-formed `SuccinctOccupationGame`.
  - `Papers/arxiv_2408_13834/SubsetSumSuccinctGame.lean` and
    `Papers/arxiv_2408_13834/SubsetSumSuccinctPoly.lean` construct the polynomial-time compiler
    `rawSubsetSumSuccinctGame` using interval comparator circuits (`intervalCircuit`,
    `unionIntervalCircuit`, `constCircuit`, `movesFormulaCircuit`), prove well-formedness
    (`rawSubsetSumSuccinctGame_wellFormed`), prove $\mathrm{Truth}$ preservation via
    `OccupationGame.truth_map_equiv` (`rawSubsetSumSuccinctGame_eq_truth`), and certify
    polynomial-time computability (`computableInPolyTime_rawSubsetSumSuccinctGame`).
  - `Papers/arxiv_2408_13834/NPHardness.lean` proves Theorem 1.7 unconditionally for
    `succinctOccupationGameTruthLanguage` under `encSuccinctOccupationGame`
    (`isNPHard_succinctOccupationGameTruthLanguage`, via
    `polyTimeManyOneReducible_posSubsetSum_succinctOccupationGameTruth`) and instantiates
    `isNPHard_occupationGameTruth_of_realization` with `f := rawSubsetSumSuccinctGame`
    (`isNPHard_succinctOccupationGameTruth_via_transfer`), alongside separation witnesses
    (`succinctOccupationGameTruthLanguage_witness_separation`).

## Source & Attribution

- **Title**: *An NP-hard generalization of Nim*
- **Author(s)**: Chunlei Liu
- **Copyright**: Copyright © 2024 Chunlei Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13834 (`arXiv:2408.13834v1`); arXiv cs.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

This directory formalizes the mathematical definitions, examples, lemmas, corollary, and main
$\mathrm{NP}$-hardness theorem of Chunlei Liu, *"An NP-hard generalization of Nim"*
(`arXiv:2408.13834v1`) in Lean 4 inside `namespace Papers.arxiv_2408_13834`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction)**:
  - **Definition 1.1 (`admissibleRestriction`)**: the $S$-admissible move restriction
    $O\mid_{A,S} = \{\sigma \in O \mid \sigma \subseteq A \wedge A \setminus \sigma \in S\}$.
  - **Definition 1.2 (`OccupationGame`, `OccupationGame.toDigraph`)**: occupation games $(X, S, O)$
    and their canonical realization as well-founded, out-locally finite impartial game digraphs on
    `Finset X`.
  - **Nash equilibrium truth value (`OccupationGame.truth`, `OccupationGame.truth_empty`,
    `OccupationGame.truth_eq_one_iff`, `OccupationGame.truth_eq_zero_iff`)**: connection to
    N-positions, P-positions, and Sprague–Grundy values (`Digraph.IsNPosition`,
    `Digraph.IsPPosition`, `Digraph.grundy`), together with the recursive characterizations of
    $\mathrm{Truth}(A) \in \{0, 1\}$.
  - **Examples 1.3 & 1.5 (`subtractionGame`, `truth_subtractionGame_xor_one_eq_prod`)**: $n$-pile
    Subtraction as an occupation game and the binary product formula for
    $\mathrm{Truth}(\bigcup_{i=1}^n A_i) \oplus 1$ in terms of the binary digits of
    $|A_i| \bmod 3$.
  - **Examples 1.4 & 1.6 (`nimGame`, `truth_nimGame_xor_one_eq_prod`)**: $n$-pile Nim as an
    occupation game, Bouton's XOR criterion, and the binary product formula for
    $\mathrm{Truth}(\bigcup_{i=1}^n A_i) \oplus 1$.
  - **Theorem 1.7 (`SuccinctOccupationGame`, `encSuccinctOccupationGame`,
    `succinctOccupationGameTruthLanguage`, `isNPHard_succinctOccupationGameTruthLanguage`,
    `isNPHard_succinctOccupationGameTruth_via_transfer`,
    `isNPHard_occupationGameTruth_of_realization`)**: unconditional $\mathrm{NP}$-hardness of
    computing $\mathrm{Truth}(A)$ in succinctly encoded occupation games.
- **Section 2 ($\mathrm{NP}$-hardness)**:
  - **Definition 2.1 (`SubsetSumCarrier`, `subsetSumStates`, `subsetSumMovesO1`,
    `subsetSumMovesO2`, `subsetSumMoves`, `subsetSumGame`)**: the occupation game $(X, S, O)$
    associated to a tuple $(t_1, \dots, t_n, t)$ with $X = (V \sqcup W) \sqcup L \sqcup Y$.
  - **Lemma 2.2 (`admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge`,
    `admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt`)**: turn alternation between $O_1$ and
    $O_2$.
  - **Lemma 2.3 (`truth_subsetSumGame_eq_zero_of_subset_or_superset`,
    `truth_subsetSumGame_eq_one_of_ssubset_or_superset`)**: inductive characterization of
    $\mathrm{Truth}(A)$ when a subset $I \subseteq \{1, \dots, n\}$ satisfies
    $|\bigcup_{i \in I} Y_i| = t$.
  - **Lemma 2.4 (`truth_subsetSumGame_eq_one_of_no_subsetSum`,
    `truth_subsetSumGame_eq_zero_of_no_subsetSum`)**: inductive characterization of
    $\mathrm{Truth}(A)$ when no subset $I \subseteq \{1, \dots, n\}$ satisfies
    $|\bigcup_{i \in I} Y_i| = t$, together with counterexamples
    `lemma_2_4_item1_counterexample` and `lemma_2_4_item2_unconstrained_sub_counterexample`
    certifying the two source discrepancies documented in `## Formalization Notes`.
  - **Corollary 2.5 (`truth_univ_subsetSumGame_eq_one_of_exists_subsetSum`,
    `truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum`,
    `truth_univ_subsetSumGame_eq_one_iff`)**: $\mathrm{Truth}(X) = 1$ if and only if a subset of
    $\{t_1, \dots, t_n\}$ sums to $t$, and $\mathrm{Truth}(X) = 0$ otherwise.
  - **Proof of Theorem 1.7 (`threeSATToSubsetSum`, `posSubsetSumLanguage_isNPHard`,
    `subsetSumLanguage_isNPHard`, `rawSubsetSumSuccinctGame`,
    `computableInPolyTime_rawSubsetSumSuccinctGame`,
    `polyTimeManyOneReducible_posSubsetSum_succinctOccupationGameTruth`,
    `isNPHard_succinctOccupationGameTruthLanguage`)**: polynomial-time reduction from 3-SAT to
    Subset Sum and from Subset Sum to the computation of $\mathrm{Truth}(A)$ in succinctly encoded
    occupation games.

---

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Definitions 1.1–1.2 & $\mathrm{Truth}(A)$ | `Papers/arxiv_2408_13834/OccupationGame.lean` | `admissibleRestriction`, `OccupationGame`, `OccupationGame.admissible`, `OccupationGame.toDigraph`, `OccupationGame.truth`, `OccupationGame.truth_empty`, `OccupationGame.truth_eq_one_iff`, `OccupationGame.truth_eq_zero_iff` |
| Section 1, Examples 1.3–1.6 (Subtraction & Nim) | `Papers/arxiv_2408_13834/SubtractionNim.lean` | `finXorSum`, `prod_one_xor_finXorSum_eq`, `subtractionGame`, `truth_subtractionGame_xor_one_eq_prod`, `nimGame`, `truth_nimGame_xor_one_eq_prod` |
| Section 1, General Succinct Occupation Games | `Papers/arxiv_2408_13834/SuccinctOccupationGame.lean` | `CardAtom`, `SuccinctSetFamily`, `SuccinctOccupationGame`, `encSuccinctOccupationGame`, `succinctOccupationGameTruthLanguage`, `OccupationGame.truth_map_equiv`, `toSuccinctOccupationGame`, `toSuccinctOccupationGame_wellFormed`, `toSuccinctOccupationGame_eq` |
| Section 2, Definition 2.1 & Lemma 2.2 | `Papers/arxiv_2408_13834/SubsetSumGame.lean` | `SubsetSumCarrier`, `vSet`, `wSet`, `lSet`, `yPiece`, `ySet`, `subsetSumStates`, `subsetSumMovesO1`, `subsetSumMovesO2`, `subsetSumMoves`, `subsetSumGame`, `admissibleRestriction_subsetSumMovesO2_eq_empty_of_ge`, `admissibleRestriction_subsetSumMovesO1_eq_empty_of_lt` |
| Section 2, Lemmas 2.3–2.4 & Corollary 2.5 | `Papers/arxiv_2408_13834/SubsetSumEquilibrium.lean` | `truth_subsetSumGame_eq_zero_of_subset_or_superset`, `truth_subsetSumGame_eq_one_of_ssubset_or_superset`, `truth_subsetSumGame_eq_one_of_no_subsetSum`, `truth_subsetSumGame_eq_zero_of_no_subsetSum`, `lemma_2_4_item1_counterexample`, `lemma_2_4_item2_unconstrained_sub_counterexample`, `truth_univ_subsetSumGame_eq_one_of_exists_subsetSum`, `truth_univ_subsetSumGame_eq_zero_of_not_exists_subsetSum`, `truth_univ_subsetSumGame_eq_one_iff` |
| Section 2, Subset Sum $\mathrm{NP}$-hardness | `Papers/arxiv_2408_13834/SubsetSumComplexity.lean` | `encodeSubsetSumTuple`, `subsetSumLanguage`, `posSubsetSumLanguage`, `mem_subsetSumLanguage_iff_exists_maskedSum`, `threeSATToSubsetSum`, `threeSATToSubsetSum_mem_subsetSumLanguage_iff`, `threeSATToSubsetSum_mem_posSubsetSumLanguage_iff`, `computableInPolyTime_threeSATToSubsetSum`, `posSubsetSumLanguage_isNPHard`, `subsetSumLanguage_isNPHard` |
| Section 2, Succinct Subset Sum Realization | `Papers/arxiv_2408_13834/SubsetSumSuccinctGame.lean` | `movesFormulaCircuit`, `evalCircuit_movesFormulaCircuit`, `rawSubsetSumSuccinctGame`, `rawSubsetSumSuccinctGame_wellFormed`, `rawSubsetSumSuccinctGame_eq_truth` |
| Section 2, Succinct Compiler Polytime Certificate | `Papers/arxiv_2408_13834/SubsetSumSuccinctPoly.lean` | `computableInPolyTime_rawSubsetSumSuccinctGame` |
| Section 1, Theorem 1.7 & Section 2 Proof | `Papers/arxiv_2408_13834/NPHardness.lean` | `subsetSumOccupationTruthLanguage`, `posSubsetSumToOccupationTruth`, `polyTimeManyOneReducible_posSubsetSum_subsetSumOccupationTruth`, `isNPHard_subsetSumOccupationTruthLanguage`, `isNPHard_occupationGameTruth_of_realization`, `polyTimeManyOneReducible_posSubsetSum_succinctOccupationGameTruth`, `isNPHard_succinctOccupationGameTruthLanguage`, `isNPHard_succinctOccupationGameTruth_via_transfer`, `succinctOccupationGameTruthLanguage_witness_separation` |
