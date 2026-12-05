# Ramsey-Type Problems for Generalised Sidon Sets (`arXiv:2409.04809`)

## Formalization Notes

### 1. Theorem 1.1, Clause `(iv)` (`main.tex` line 460)

- **Source location**: `main.tex`, Section 1 (Theorem 1.1, clause `(iv)`, line 460) in `arXiv:2409.04809v2`.
- **Note**: The statement of clause `(iv)` asserts that for every $1 \le i < j$ with $i + j < 2k$,
  $$\rho_{X,i}(n) + \rho_{X,j}(n) \le 1 \quad \text{for all } n \in \mathbb{N}.$$
  For every $k, \ell \ge 2$ and every $B_{k,\ell}$-set $X \subseteq \mathbb{N}$ (i.e., $\sup_{n \in \mathbb{N}} \rho_{X,k}(n) = \ell$), taking $i = 1$, $j = k$, and any $n \in \mathbb{N}$ with $\rho_{X,k}(n) = \ell$ satisfies $1 \le 1 < k$ and $1 + k < 2k$, whereas
  $$\rho_{X,1}(n) + \rho_{X,k}(n) \ge 0 + \ell = \ell \ge 2 > 1.$$
  In Section 3 (`main.tex` lines 972–973), the proof applies Claim 3.2 to rule out the simultaneous existence of an $i$-term representation and a $j$-term representation of the same $n$ when $i < j$ and $i + j < 2k$, which yields $\rho_{X,i}(n) = 0 \lor \rho_{X,j}(n) = 0$ (and hence $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ when $j < k$, where $\rho_{X,j}(n) \le 1$ as well).
- **Lean formalization**:
  - Counterexample to the literal printed inequality for $i + j < 2k$: `Papers.arxiv_2409_04809.not_theorem_1_1_literal_clause_iv` in `Papers/arxiv_2409_04809/MainTheorem.lean` (non-vacuously witnessed by `Papers.arxiv_2409_04809.exists_isBklSet_of_le` in `Papers/arxiv_2409_04809/BklWitness.lean` under standard Lean axioms).
  - Sharp amended statements: `Papers.arxiv_2409_04809.theorem_1_1` (proving `orderedAddRepCount X i n = 0 ∨ orderedAddRepCount X j n = 0` for all $1 \le i < j$ with $i + j < 2k$) and `Papers.arxiv_2409_04809.theorem_1_1_clause_iv_lt_k` (retaining all clauses of `theorem_1_1` while giving `orderedAddRepCount X i n + orderedAddRepCount X j n ≤ 1` for all $1 \le i < j < k$) in `Papers/arxiv_2409_04809/MainTheorem.lean`.

## Source & Attribution

- **Title**: *Ramsey-type problems for generalised Sidon sets*
- **Authors**: Christian Reiher, Vojtěch Rödl, and Mathias Schacht
- **Copyright**: Copyright © 2024 Christian Reiher, Vojtěch Rödl, Mathias Schacht (retained under CC BY 4.0).
- **Source**: `arXiv:2409.04809` (`https://arxiv.org/abs/2409.04809`, version `v2`), published in *Proceedings of the American Mathematical Society*, DOI `10.1090/proc/17675`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (`https://creativecommons.org/licenses/by/4.0/`, legal code at `https://creativecommons.org/licenses/by/4.0/legalcode`), provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint inside `namespace Papers.arxiv_2409_04809`, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with Proposition 2.1 and Theorem 1.1 taking `SimpleGraph.OrderedGirthRamsey` as an explicit `: Prop` preprint hypothesis; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & External Prerequisite

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2409.04809` are formalized inside `namespace Papers.arxiv_2409_04809` and exported via `Papers/arxiv_2409_04809.lean` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `megatheorem` axioms.

- **Ordered Girth-Ramsey Prerequisite (`SimpleGraph.OrderedGirthRamsey`)**: Theorem 2.3 (`main.tex:737-749`) states the ordered girth-Ramsey theorem as an adaptation of Theorem 13.12 and Section 3.5 of C. Reiher and V. Rödl (*The girth Ramsey theorem*, `arXiv:2308.15589`, an unrefereed 2023 `arXiv`-only preprint) from unordered graphs to ordered graphs.
  Following repository policy for unrefereed `arXiv`-only preprints and target-paper extensions, this prerequisite is kept as the canonical `: Prop` predicate `SimpleGraph.OrderedGirthRamsey` in `PaperLib/Combinatorics/GirthRamseyTheory/OrderedGirthRamsey.lean` (with `SimpleGraph.OrderedGirthRamsey.of_finite` and `SimpleGraph.OrderedGirthRamsey.edgeCovered`) and passed as an explicit `(hGRT : SimpleGraph.OrderedGirthRamsey)` hypothesis binder to `proposition_2_1_no_thetaSucc`, `proposition_2_1`, `theorem_1_1`, and `theorem_1_1_clause_iv_lt_k`.
- **Minor Discrepancy in Theorem 1.1 Clause `(iv)`**: In `main.tex` line 460, clause `(iv)` of Theorem 1.1 is printed as $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ for $1 \le i < j$ with $i + j < 2k$, which fails for $i = 1$ and $j = k$ whenever $\rho_{X,k}(n) = \ell \ge 2$. `theorem_1_1` formalizes the sharp conclusion proved in Section 3 ($\rho_{X,i}(n) = 0 \lor \rho_{X,j}(n) = 0$ for $1 \le i < j$ with $i + j < 2k$), `theorem_1_1_clause_iv_lt_k` establishes $\rho_{X,i}(n) + \rho_{X,j}(n) \le 1$ for $1 \le i < j < k$ alongside all remaining clauses of `theorem_1_1`, `not_theorem_1_1_literal_clause_iv` gives an unconditional formal refutation of the literal printed bound, and `exists_isBklSet_of_le` unconditionally constructs a nonempty $B_{k,\ell}$-set witness under standard Lean axioms; see `## Formalization Notes`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.OrderedGirthRamsey` (`PaperLib.Combinatorics.GirthRamseyTheory.OrderedGirthRamsey`) — ordered girth-Ramsey statement (Theorem 2.3, `main.tex:737-749`), adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint C. Reiher and V. Rödl (*The girth Ramsey theorem*, `arXiv:2308.15589`). Used as an explicit `(hGRT : SimpleGraph.OrderedGirthRamsey)` binder by: `Papers.arxiv_2409_04809.proposition_2_1_no_thetaSucc`, `Papers.arxiv_2409_04809.proposition_2_1`, `Papers.arxiv_2409_04809.theorem_1_1`, `Papers.arxiv_2409_04809.theorem_1_1_clause_iv_lt_k`.

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Introduction, Subsection 1.1) & Section 3 (Fact 3.1, ascending-path-free lemma) | `Papers/arxiv_2409_04809/Defs.lean` | `orderedAddRepSet`, `orderedAddRepCount`, `orderedAddRepSup`, `IsBklSet`, `IsBkSet`, `HasAddRepRamsey`, `isBkSet_iff_isAddSidonOfOrder`, `int_eq_zero_of_sum_mul_pow_eq_zero`, `finset_exists_subset_no_ascending_path` |
| Section 2 (ordered $\Theta_{k,\ell}$ graphs) | `Papers/arxiv_2409_04809/ThetaGraph.lean` | `ThetaVert`, `thetaPathVertex`, `thetaGraph`, `card_edgeFinset_thetaGraph`, `thetaGraph_cycle_length`, `thetaGraph_cycle_paths`, `thetaGraph_cycle_isChordless`, `connected_induce_compl_singleton_thetaGraph`, `connected_induce_compl_pair_of_adj_thetaGraph`, `exists_cycle_length_le_add_one_of_chord_thetaGraph` |
| Section 2 (Proposition 2.1) | `Papers/arxiv_2409_04809/LocalRamsey.lean` | `HasOrderedThetaRamsey`, `HasUniqueShortCycleThetaCopy`, `HasUniqueShortCycleThetaCopy.girth_ge`, `proposition_2_1_no_thetaSucc`, `proposition_2_1` |
| Section 3 (power vertex set & difference set) | `Papers/arxiv_2409_04809/GraphDifferences.lean` | `powSet`, `powSet_infinite`, `diffSetOfGraph`, `diffToEdgeEquiv`, `liftWalkToOrderedEmbedding`, `exists_cycle_of_minDegree_two`, `isChordless_of_cycle_length_eq_two_mul`, `list_pairwise_le_of_monotone` |
| Section 3 (Claim 3.2) | `Papers/arxiv_2409_04809/Claim31.lean` | `claim_3_1` |
| Section 1 (Theorem 1.1) & Section 3 (proof of Theorem 1.1) | `Papers/arxiv_2409_04809/MainTheorem.lean` | `theorem_1_1`, `theorem_1_1_clause_iv_lt_k`, `not_theorem_1_1_literal_clause_iv` |
| Non-vacuity witness for clause `(iv)` counterexample | `Papers/arxiv_2409_04809/BklWitness.lean` | `exists_isBklSet_of_le` |
| Top-level export | `Papers/arxiv_2409_04809.lean` | Re-exports all paper modules |
