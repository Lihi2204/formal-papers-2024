# Derangement Representation of Graphs (`arXiv:2404.13424v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Derangement Representation of Graphs* by Somayeh Ashofteh and Moharram N.
Iradmusa (`arXiv:2404.13424v1`). All declarations reside in `namespace Papers.arxiv_2404_13424`
and are verified under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) with
no additional axioms or megatheorems.

## Formalization Notes

The notes below record statement, figure, proof-matrix, and computational-table discrepancies noted
while formalizing `arXiv:2404.13424v1` (*Derangement Representation of Graphs*, by Somayeh Ashofteh
and Moharram N. Iradmusa), together with the corresponding compiling counterexamples and repaired
statements in `namespace Papers.arxiv_2404_13424`.

### 1. Theorem 22 at $n = 4$

- **Source location**: `arXiv:2404.13424v1`, Section 3, Theorem 22 (,
  `1403-02-01-DerangementRepresentation.tex` lines 580--586).
- **Source statement**: $\mathrm{drn}(C_n) \le \lceil n / 2 \rceil + 1$ for every positive integer
  $n \ge 3$, proved in Case 1 ($n = 2k$) using an idempotent Latin square of order $k$.
- **Note**: At $n = 4$ ($k = 2$), no Latin square of order $2$ is idempotent (neither in the
  normalized sense $\forall i,\, L_{i,i} = i$ nor in the diagonal-surjective sense of Definition 21),
  and $P_3$ embeds as an induced subgraph of $C_4$ with $\mathrm{drn}(P_3) = 4$, giving
  $\mathrm{drn}(C_4) = 4 > 3 = \lceil 4 / 2 \rceil + 1$.
- **Lean counterexamples and amended theorem**:
  - `not_exists_isIdempotentLatinSquare_two` and `not_exists_isDiagSurjectiveLatinSquare_two`
    (`CyclePathBounds.lean`);
  - `derangementRepNum_cycleGraph_four` ($\mathrm{drn}(C_4) = 4$) and
    `not_derangementRepNum_cycleGraph_four_le` (`CyclePathBounds.lean`);
  - `derangementRepNum_cycleGraph_le` (`CyclePathBounds.lean`), proving
    $\mathrm{drn}(C_n) \le \lceil n / 2 \rceil + 1$ for all $n \ge 3$ with $n \neq 4$.

### 2. Proof Witness Matrix for $K_5 - K_3$ in Theorem 15(1)

- **Source location**: `arXiv:2404.13424v1`, Section 3, proof of Theorem 15(1) (,
  `1403-02-01-DerangementRepresentation.tex` lines 345--351).
- **Note**: Theorem 15(1) itself ($\mathrm{drn}(K_5 - K_3) = 5$) holds as stated, but in the
  displayed $5 \times 5$ matrix $L(K_5 - K_3)$ (with non-adjacent triple $\{v_1, v_2, v_3\}$ on the
  first three rows), the fourth row $(2, 3, 5, 4, 1)$ shares symbol $4$ in column $4$ with the
  adjacent first row $(1, 2, 3, 4, 5)$.
- **Counterexample and formalization**:
  - `not_isDerangementMatrix_k5MinusK3PrintedMatrix` on `k5MinusK3PrintedMatrix`
    (`SmallDeletions.lean`);
  - `derangementRepNum_completeGraphMinus_five_top_three` (`SmallDeletions.lean`), replacing the
    fourth row by $(2, 5, 4, 3, 1)$ (`![1, 4, 3, 2, 0]` in `0`-indexed coordinates) to prove
    $\mathrm{drn}(K_5 - K_3) = 5$.

### 3. Printed Vertex Labels on the Fork Graph in Figure 2

- **Source location**: `arXiv:2404.13424v1`, Section 4, Figure 2 (,
  `1403-02-01-DerangementRepresentation.tex` lines 765--785).
- **Note**: On the $5$-vertex fork tree (`forkGraph`), the printed tuples $(1, 2, 4, 3)$,
  $(3, 1, 2, 4)$, $(2, 4, 3, 1)$, $(1, 4, 2, 3)$, and $(1, 2, 3, 4)$ assign symbol $4$ in the
  second coordinate to both adjacent vertices $(2, 4, 3, 1)$ and $(1, 4, 2, 3)$ (and assign
  coordinatewise disjoint permutations to the non-adjacent pair $(1, 2, 4, 3)$ and $(2, 4, 3, 1)$).
- **Counterexample and formalization**:
  - `not_isDerangementMatrix_forkGraph_fig2PrintedMatrix` on `fig2PrintedMatrix`
    (`SmallGraphs.lean`);
  - `isDerangementMatrix_forkMatrix` and `derangementRepNum_forkGraph` (`SmallGraphs.lean`),
    confirming $\mathrm{drn}(\text{fork}) = 4$ via `forkMatrix`.

### 4. Computational Values in Section 4, Tables 1, 2, and 3

- **Source location**: `arXiv:2404.13424v1`, Section 4, Table 1 (lines 788--800), Table 2 (lines
  803--816), and Table 3 (lines 819--843) of `1403-02-01-DerangementRepresentation.tex`.
- **Discrepancies**:
  1. **Table 1 ($\mathrm{drn}(C_n)$)**: Table 1 lists $\mathrm{drn}(C_n) = 5$ for $7 \le n \le 12$
     and $\mathrm{drn}(C_n) = 6$ for $13 \le n \le 20$. However, $\mathrm{drn}(C_8) = 4$, and
     $\mathrm{drn}(C_{13}) = \mathrm{drn}(C_{14}) = \mathrm{drn}(C_{16}) = 5$.
  2. **Table 2 ($\mathrm{drn}(P_n)$)**: Table 2 lists $\mathrm{drn}(P_n) = 6$ for
     $15 \le n \le 22$, whereas $P_{15}$ admits a derangement $5$-representation and satisfies
     $\mathrm{drn}(P_{15}) = 5$.
  3. **Table 3 ($\mathrm{drn}(K_{r,s})$)**: Table 3 lists $\mathrm{drn}(K_{r,9}) = 6$ for
     $3 \le r \le 6$, $\mathrm{drn}(K_{r,9}) = 7$ for $7 \le r \le 9$, and
     $\mathrm{drn}(K_{r,10}) = 7$ for $7 \le r \le 10$. However, $K_{4,9}$ admits a derangement
     $5$-representation so $\mathrm{drn}(K_{3,9}) = \mathrm{drn}(K_{4,9}) = 5$, and $K_{12,12}$
     admits a block derangement $6$-representation in $S_6$ so $\mathrm{drn}(K_{r,s}) \le 6$ for all
     $r, s \le 12$.
- **Lean counterexamples and exact values (`SmallGraphs.lean`)**:
  - Table 1: `c8Matrix`, `derangementRepNum_cycleGraph_eight`,
    `derangementRepNum_cycleGraph_eight_ne_five`; `c13Matrix`,
    `derangementRepNum_cycleGraph_thirteen`, `derangementRepNum_cycleGraph_thirteen_ne_six`;
    `c14Matrix`, `derangementRepNum_cycleGraph_fourteen`; `c16Matrix`,
    `derangementRepNum_cycleGraph_sixteen`.
  - Table 2: `p15Matrix`, `derangementRepNum_pathGraph_fifteen`,
    `derangementRepNum_pathGraph_fifteen_ne_six` (and `derangementRepNum_pathGraph_eq_five_of_thirteen_le`).
  - Table 3: `derangementRepNum_completeBipartiteGraph_eq_five`,
    `derangementRepNum_completeBipartiteGraph_three_nine`,
    `derangementRepNum_completeBipartiteGraph_three_nine_ne_six`,
    `derangementRepNum_completeBipartiteGraph_four_nine`,
    `derangementRepNum_completeBipartiteGraph_four_nine_ne_six`,
    `isDerangementRepresentable_completeBipartiteGraph_six`,
    `derangementRepNum_completeBipartiteGraph_le_six`,
    `derangementRepNum_completeBipartiteGraph_ne_seven`.

## Source & Attribution

- **Title**: *Derangement Representation of Graphs*
- **Author(s)**: Somayeh Ashofteh, Moharram N. Iradmusa
- **Copyright**: Copyright © 2024 Somayeh Ashofteh, Moharram N. Iradmusa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13424 (`arXiv:2404.13424v1`, submitted 2024-04-20; arXiv
  `math.CO` (2024))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

A **derangement $k$-representation** of a simple graph $G = (V, E)$ is an injective map
$\pi : V \to S_k$ such that $v$ and $u$ are adjacent in $G$ if and only if $\pi(v)(i) \neq \pi(u)(i)$
for every $i \in \{1, \dots, k\}$, equivalently $\pi(v)^{-1} \circ \pi(u) \in D_k$. The
**derangement representation number** $\mathrm{drn}(G)$ (`derangementRepNum G`) is the least $k$
for which $G$ admits a derangement $k$-representation.

- **Sections 1--3 (Definitions 1, 7, 8, 10, 11, 21; Examples 2, 19, 23, 25; Theorems 3, 4, 5, 12,
  13--18, 20, 22, 24, 26; Lemma 6; Corollary 9)**: Every definition, lemma, corollary, theorem, and
  explicit matrix example in Sections 1--3 of `arXiv:2404.13424v1` is formalized and proved under
  standard Lean axioms on canonical `SimpleGraph`, `Equiv.Perm`, `derangements`,
  `SimpleGraph.mulCayley`, `LatinSquare`, `IsLatinRectangle`,
  `SimpleGraph.IsEdgeDisjointCliqueDecomp`, and `Equiv.Perm.IsIntersectingSet` carriers. Theorem 22 requires the hypothesis $n \neq 4$, since $\mathrm{drn}(C_4) = 4 > 3 =
  \lceil 4/2 \rceil + 1$ (`derangementRepNum_cycleGraph_four`,
  `not_derangementRepNum_cycleGraph_four_le`); see `## Formalization Notes`.
- **Section 4 (Computational Sage benchmarks, Tables 1--4, Figures 2--3)**: Section 4 presents
  SageMath computations rather than numbered theorem statements. In `SmallGraphs.lean`, we formalize:
  - the fork tree (`\mathrm{drn}(\text{fork}) = 4` via `forkMatrix`, together with a formal disproof
    `not_isDerangementMatrix_forkGraph_fig2PrintedMatrix` of the vertex tuples printed in Figure 2);
  - explicit verified order-six derangement $6$-representation arrays from Figure 3 for $K_6 - K_3$,
    $K_6 - 2K_2$, and $K_6 - K_2$;
  - complete small-order non-embeddability classifications into $\mathrm{Cay}(S_i, D_i)$ for
    $1 \le i \le 4$ (`isDerangementRepresentable_one_of_card_eq_one`,
    `not_isDerangementRepresentable_two_iff`, `not_isDerangementRepresentable_three_iff`,
    `isDerangementRepresentable_four_of_card_eq_four`, matching Table 4 for $1 \le i \le 4$);
  - verified values and formal counterexamples for Tables 1--3 (`C_3, C_4, C_5, C_6, C_8, C_{13},
    C_{14}, C_{16}`; `P_2..P_8` and `P_{13}..P_{15}`; `K_{1,1}`, `K_{r,s}` for $1 \le r \le 2,
    2 \le s \le 3$ and $1 \le r \le 4, 4 \le s \le 9$, and $\mathrm{drn}(K_{r,s}) \le 6$ for all
    $r, s \le 12$; see `## Formalization Notes`).
  Exhaustive computer enumerations for the remaining intermediate entries of Tables 1--3, for
  $\mathrm{Cay}^{\mathrm{not}}(i)$ at $5 \le i \le 7$ in Table 4, and for the exhaustive order-six
  search narrative are not carried out in Lean.
- **Section 5 (Conjecture 27 and Problem 28)**:
  - Conjecture 27 is stated as the open `Prop` definition
    `DerangementRepOrderConjecture` (not proved or assumed globally), proved equivalent to its
    universe-polymorphic `Fintype` formulation (`derangementRepOrderConjecture_iff_forall_fintype`),
    paired with verification that every graph in the exceptional family
    $\mathcal{F} = \{\overline{K_2}, \overline{K_3}, P_3\}$ satisfies $|V(G)| < \mathrm{drn}(G)$
    (`card_lt_derangementRepNum_of_isExceptionalOrderGraph`), and proved unconditionally for all
    graphs of order $|V(G)| \le 4$ (`derangementRepNum_le_card_of_card_le_four`).
  - Problem 28 is formalized via the predicate `IsUpwardDerangementRepresentable`, and the Section 5
    results that every finite complete graph $K_n$ (`isUpwardDerangementRepresentable_top`) and
    every finite edgeless graph $\overline{K_n}$ (`isUpwardDerangementRepresentable_bot`) are
    derangement $k$-representable for all $k \ge \mathrm{drn}(G)$ ($k \ge 1$) are proved
    unconditionally.

## Conventions

- **Positive integers vs. `ℕ`**: Throughout `arXiv:2404.13424v1`, $\mathbb{N}$ denotes the positive
  integers $\{1, 2, \dots\}$ (e.g., $[k] = \{1, \dots, k\}$, $1 \notin D_l$ in $\mathrm{Cay}(S_l,
  D_l)$, and $(k - 1)! < n \le k!$). Because Lean's `ℕ` includes `0`, statements that rely on
  nonemptiness of `Fin l` or non-underflow of `k - 1` carry explicit `1 ≤ l` / `1 ≤ k` guards.
- **Indexing and integer rounding**: Finite vertex models `Fin n` and symbol sets `Fin k` are
  `0`-indexed (`{0, …, n - 1}`), whereas matrices and permutations in the preprint are `1`-indexed
  (`{1, …, n}`). Ceiling and floor expressions $\lceil m / 2 \rceil$ and $\lfloor m / 2 \rfloor$ on
  natural numbers are written `(m + 1) / 2` and `m / 2`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2404_13424/Defs.lean` | Definition 1, Example 2 & Figure 1 (`P_3`), Theorem 3 (`Cay(S_l, D_l)`), Lemma 6, Definition 7, finite representability, `completeGraphMinus`, `disjointUnionFin` |
| `Papers/arxiv_2404_13424/GeneralBounds.lean` | Definitions 8, 10, 11; Theorems 4(1)--(3), 5, 12; Corollary 9 (`\omega(G) \le \mathrm{drn}(G)`); Deza--Frankl intersecting permutation bound |
| `Papers/arxiv_2404_13424/SmallDeletions.lean` | Theorems 13--17: exact values for $K_n - P_3$, $K_n - 2K_2$, $K_n - K_3$, $K_n - P_4$, and $K_n - (P_3 \sqcup P_2)$ |
| `Papers/arxiv_2404_13424/PathsCyclesCliques.lean` | Theorem 18, Example 19 ($K_8 - P_6$), and Theorem 20: lower and upper bounds for $K_n - P_k$ and $K_n - C_k$ |
| `Papers/arxiv_2404_13424/CyclePathBounds.lean` | Definition 21 (idempotent Latin squares), Theorem 22 ($C_n$ upper bound for $n \neq 4$ and $C_4$ counterexample), Example 23, Theorem 24 ($P_n$ upper bound), Example 25, Theorem 26 ($K_n - K_r$) |
| `Papers/arxiv_2404_13424/SmallGraphs.lean` | Section 4 fork graph & Figure 2 note, Tables 1--4 benchmarks & counterexamples, Figure 3 arrays; Section 5 Conjecture 27 & Problem 28 |
