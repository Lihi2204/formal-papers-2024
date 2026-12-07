# Formalization of *On the Lucky and Displacement Statistics of Stirling Permutations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement discrepancies in the source preprint (`arXiv:2403.03280v1`), together with compiling Lean counterexamples on `Combinatorics.StirlingPermutation` and the sharp amended statements formalized in Lean.

---

### 1. Lemma 2.5 (Section 2.1)

- **Source statement** (Lemma 2.5):
  > Let $w = w(1)w(2)\cdots w(2n) \in Q_n$ and $x \in [2n]$. If $w(i) < x$ for all $i \le x$, then $x \notin \mathsf{Lucky}(w)$.

- **Note**:
  The hypothesis asks for all entries in positions $1, \dots, x$ to be strictly less than $x$, while the conclusion claims that *car $x$* (the car at position $x$) is unlucky, rather than that *any car preferring spot $x$* is unlucky. The proof in Section 2.1 correctly shows that some car among positions $1, \dots, x$ occupies spot $x$, so the first car $j$ with $w(j) = x$ (which satisfies $j > x$) cannot park in spot $x$ and hence $j \notin \mathsf{Lucky}(w)$ (and likewise the second car with preference $x$ is unlucky). However, car $x$ itself can prefer a spot smaller than $x$ whose earlier spots were not all claimed, and park there.

  This occurs both when $x \le n$ and when $x > n$:
  1. For $n = 3$ and $x = 3$ ($x \le n$), take $w = 221331 \in Q_3$ (zero-indexed `w₂₂₁₃₃₁ = ![1, 1, 0, 2, 2, 0]`). Its first three entries $\{2, 2, 1\}$ are all $< 3$, yet car $3$ prefers spot $1$, which is still open after cars $1, 2$ park in spots $2, 3$, so $3 \in \mathsf{Lucky}(221331)$.
  2. For $n = 3$ and $x = 5$ ($x > n$), take $w = 332211 \in Q_3$ (zero-indexed `w₃₃₂₂₁₁ = ![2, 2, 1, 1, 0, 0]`). Every entry satisfies $w(i) \le 3 < 5$, yet cars $1, 2, 3, 4$ park in spots $3, 4, 2, 5$, leaving spot $1$ open for car $5$, so $5 \in \mathsf{Lucky}(332211)$.

  Note that Corollary 2.7 remains true as stated, because for every $y \in [2, n]$, if $w(i) < y$ for all $i \le y$, then no car preferring spot $y$ is lucky, leaving spot $1$ as the only spot available for a lucky car (`isExtremelyUnlucky_iff_prefix_lt`).

- **Lean counterexamples and adjusted formulation** (`Papers/arxiv_2403_03280/Basic.lean`):
  - `Papers.arxiv_2403_03280.w₂₂₁₃₃₁`, `prefix_lt_w₂₂₁₃₃₁`, `two_mem_luckySet_w₂₂₁₃₃₁` (zero-indexed car `2`, i.e., one-based car `3`, is in `luckySet w₂₂₁₃₃₁`).
  - `Papers.arxiv_2403_03280.w₃₃₂₂₁₁`, `prefix_lt_w₃₃₂₂₁₁`, `four_mem_luckySet_w₃₃₂₂₁₁` (zero-indexed car `4`, i.e., one-based car `5`, is in `luckySet w₃₃₂₂₁₁`).
  - Adjusted formulation: `Papers.arxiv_2403_03280.not_mem_luckySet_of_prefix_lt` (together with `firstPos_not_mem_luckySet_of_prefix_lt` and `secondPos_not_mem_luckySet_of_prefix_lt`), proving that if `∀ i, i.1 ≤ x.1 → (w i).1 < x.1` for `x : Fin n`, then every car `j` with `w j = x` satisfies `j ∉ luckySet w`.

---

### 2. Proposition 4.4 (Section 4.2)

- **Source statement** (Proposition 4.4):
  > The set $\{1, n-1, 2n-2\}$ is an $n$-admissible lucky set if and only if $n$ is even.

- **Note**:
  The proof in Section 4.2 restricts to $n > 3$ ("Assume $n > 3$, with the result being easy to check in small cases"). For $n = 3$, however, the set $\{1, n-1, 2n-2\} = \{1, 2, 4\}$ is $3$-admissible even though $3$ is odd: the Stirling permutation $w = 133221 \in Q_3$ (which also appears in Table 3 of the paper with displacement composition $(0, 0, 1, 0, 3, 5)$) has lucky car set $\mathsf{Lucky}(133221) = \{1, 2, 4\}$ (zero-indexed $\{0, 1, 3\}$). For $n = 2$, the formula $\{1, n-1, 2n-2\}$ degenerates to $\{1, 2\}$, which is $2$-admissible via $1221$ (and $2$ is even). For $n \le 1$, $\{1, n-1, 2n-2\}$ is not of cardinality $3$ and $2n - 2 \le 0$.

- **Lean counterexample and adjusted formulations** (`Papers/arxiv_2403_03280/Admissible.lean`):
  - `Papers.arxiv_2403_03280.w₁₃₃₂₂₁`, `luckySet_w₁₃₃₂₂₁`, `oneBasedLuckySet_w₁₃₃₂₂₁`, `isAdmissible_three_counterexample`: establishes `IsAdmissible 3 {0, 1, 3} ∧ ¬ Even 3` (one-based `{1, 2, 4}`).
  - Adjusted formulation for `4 ≤ n`: `Papers.arxiv_2403_03280.isAdmissible_triple_iff`, proving `IsAdmissible n {0, n - 2, 2 * n - 3} ↔ Even n` for all `4 ≤ n`.
  - Complete adjusted formulation for `2 ≤ n`: `Papers.arxiv_2403_03280.isAdmissible_triple_iff_of_two_le`, proving `IsAdmissible n {0, n - 2, 2 * n - 3} ↔ Even n ∨ n = 3` for all `2 ≤ n`.

## Source & Attribution

- **Title**: *On the Lucky and Displacement Statistics of Stirling Permutations*
- **Author(s)**: Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner
- **Copyright**: Copyright © 2024 Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03280 (`arXiv:2403.03280v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and concrete examples in **Sections 1–5** of `arXiv:2403.03280v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 consists of open problems and numerical tables and is not formalized.

Two source statements in Sections 2.1 and 4.2 admit counterexamples as written (Lemma 2.5 and Proposition 4.4); both counterexamples and their sharp amended statements are formalized and documented in `## Formalization Notes`.

Foundational definitions and properties of Stirling permutations (`Combinatorics.IsStirlingPermutation`, `Combinatorics.StirlingPermutation`, `firstPos`/`secondPos`, `toParking`, `totalDisplacement_toParking`, and Gessel–Stanley enumeration `card_stirlingPermutation`) reside in [`PaperLib/Combinatorics/StirlingPermutation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/StirlingPermutation.lean) and [`PaperLib/Combinatorics/StirlingPermutation/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Permutation/StirlingPermutation/Basic.lean).

## Conventions

- **Zero-based vs. one-based indexing**: In Lean, a Stirling permutation of order `n` is modeled as `w : Combinatorics.StirlingPermutation n` (a word `Fin (2 * n) → Fin n` where every letter `v : Fin n` occurs twice and intermediate values exceed `v`), embedded into `UnitInterval.ParkingFunction (2 * n)` via `w.toParking`. Thus car index `i : Fin (2 * n)` corresponds to one-based car `i + 1`, and preferred spot `w i : Fin n` corresponds to one-based spot `w i + 1`. The paper's one-based lucky set is exposed via `oneBasedLuckySet w` alongside the zero-based `luckySet w`.

## Section-to-Module Mapping

| Source section | Contents | Lean module |
|:--- |:--- |:--- |
| Section 1 | Stirling permutations as parking functions (Definitions 1.2 and 1.4), `luckySet`, `lucky`, `oneBasedLuckySet`, `IsAdmissible`, `123321` / `123231` witnesses | [`PaperLib.Combinatorics.StirlingPermutation.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Permutation/StirlingPermutation/Basic.lean), [`Papers.arxiv_2403_03280.Basic`](Papers/arxiv_2403_03280/Basic.lean) |
| Section 2.1 | Range bounds `1 ≤ lucky w ≤ n` (Lemma 2.1, Remark 2.2), Lemma 2.5 counterexamples (`w₂₂₁₃₃₁`, `w₃₃₂₂₁₁`) and adjusted formulation (`not_mem_luckySet_of_prefix_lt`), characterization (Corollary 2.7) and `(n - 1)!` enumeration (Theorem 2.9), examples (`112233`, `112332`, `112235546643`) | [`Papers.arxiv_2403_03280.Basic`](Papers/arxiv_2403_03280/Basic.lean) |
| Section 2.2 | Extremely lucky characterizations (Proposition 2.13), explicit Dyck-word bijection `extremelyLuckyEquivDyckWord` (Theorem 2.14), Catalan enumeration `card_extremelyLucky` (Corollary 2.16), order-`6` / order-`3` examples | [`Papers.arxiv_2403_03280.ExtremelyLucky`](Papers/arxiv_2403_03280/ExtremelyLucky.lean) |
| Section 3 | Order-`4` witnesses (Example 3.2), stability under `n → n + 1` (Theorem 3.3), endpoint membership (Corollary 3.4), initial unlucky parking positions (Lemma 3.5, Remark 3.6), parity of stubborn first occurrences (Lemma 3.7, Proposition 3.8), second-lucky bounds (Lemmas 3.9 and 3.10), penultimate lucky car characterization (Theorem 3.11) | [`Papers.arxiv_2403_03280.Admissible`](Papers/arxiv_2403_03280/Admissible.lean) |
| Section 4 | Two-element admissible set characterization (Theorem 4.1) and `n - 1 + n / 2` enumeration (Corollary 4.2), structure when second lucky car is `n - 1` (Lemma 4.3), and `n = 3` counterexample (`w₁₃₃₂₂₁`) plus adjusted formulations (`4 ≤ n` and `2 ≤ n`) for `{1, n - 1, 2n - 2}` (Proposition 4.4) | [`Papers.arxiv_2403_03280.Admissible`](Papers/arxiv_2403_03280/Admissible.lean) |
| Section 5 | Displacement invariance and total displacement `n ^ 2` (Lemma 5.2, Corollary 5.3), displacement composition `dispVec` and bounds (Corollary 5.6), unlucky preferences/outcomes/displacements in extremely lucky permutations (Lemma 5.7), injectivity of `dispVec` (Theorem 5.8), Catalan enumeration of `n`-nonzero displacement compositions (Corollary 5.10), examples (`11244233`, `113322`, `331122`, `1455423321`) | [`Papers.arxiv_2403_03280.Displacement`](Papers/arxiv_2403_03280/Displacement.lean) |
| Umbrella | Re-exports all paper modules and foundational Stirling permutation theory | [`Papers.arxiv_2403_03280`](Papers/arxiv_2403_03280/) |
