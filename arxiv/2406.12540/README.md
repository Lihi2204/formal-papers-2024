# Heritability of König's Property from Finite Edge Sets (`arXiv:2406.12540v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marc Kaufmann and Dominic van der Zypen, *"Heritability of König's Property
from finite edge sets"*, `arXiv:2406.12540v1` (submitted 18 June 2024).

## Formalization Notes

The notes below record statement and proof discrepancies identified while formalizing Marc Kaufmann
and Dominic van der Zypen, *"Heritability of König's Property from finite edge sets"*,
`arXiv:2406.12540v1` (2024-06-18, https://arxiv.org/abs/2406.12540), in Lean 4. Every counterexample
below is verified on genuine hypergraphs and simple graphs satisfying all standing assumptions of
the paper (in particular, nonempty hyperedges $\emptyset \notin E$).

---

### 1. Support Inclusion $C_0 \subseteq \bigcup M_0$ in Definition 2.2 (`arXiv:2406.12540v1`, `main.tex` lines 93–98)

- **Compiled source location (`arXiv:2406.12540v1`)**: Section 2, Definition 2.2 (`main.tex` lines
  93–98), in comparison with Section 1, Theorem 1.2 (`main.tex` lines 63–65), Section 2,
  Observation 2.4 (`\label{eqobs}`, `main.tex` lines 107–109), and Section 2, Example 2.5
  (`main.tex` lines 120–127).
- **Description**: In Theorem 1.2 (`main.tex` line 64) and in Ron Aharoni's formulation (*Discrete
  Mathematics* **95** (1991), 5–22; *J. London Math. Soc.* (2) **29** (1984), 1–12), König's
  Property requires a matching $M_0 \subseteq E$ and a vertex cover $C_0 \subseteq V$ consisting of
  the choice of precisely one vertex from each edge in $M_0$, i.e., $C_0 \subseteq \bigcup M_0$ and
  $|C_0 \cap e| = 1$ for every $e \in M_0$. Definition 2.2 (`main.tex` lines 93–98) writes the
  abstract condition as $|C_0 \cap e| = 1$ for all $e \in M_0$ without explicitly stating
  $C_0 \subseteq \bigcup M_0$. When $C_0 \subseteq \bigcup M_0$ is omitted
  (`Hypergraph.HasUnrestrictedKonigProperty`), additional vertices in $C_0 \setminus \bigcup M_0$
  can cover edges outside $M_0$ while making $|C_0| > |M_0|$, so Observation 2.4 (König's Property
  implies König's Weak Property) and Example 2.5 ($K_\omega$ does not have König's Property) do not
  hold literally:
  1. On the connected finite $2$-uniform triangle $K_3$ on `Fin 3`
     (`(⊤ : SimpleGraph (Fin 3)).toHypergraph`), every hyperedge has size $2 > 0$, the covering
     number is $\nu(K_3) = 2$, and every matching has cardinality at most $1$ (so $K_3$ fails
     König's Weak Property), yet the nonempty inclusion-maximal matching $M_0 = \{\{0, 1\}\}$ and
     vertex cover $C_0 = \{1, 2\}$ satisfy $|C_0 \cap \{0, 1\}| = |\{1\}| = 1$.
  2. On the countably infinite complete graph $K_\omega$ on $\mathbb{N}$
     (`(⊤ : SimpleGraph ℕ).toHypergraph`), $M_0 = \{\{0, 1\}\}$ and $C_0 = \mathbb{N} \setminus \{0\}$
     likewise satisfy $|C_0 \cap \{0, 1\}| = |\{1\}| = 1$.
- **Formalized counterexamples and sharp statement**:
  - Unrestricted definition: `Hypergraph.HasUnrestrictedKonigProperty`
    (`Papers/arxiv-2406.12540/Defs.lean`).
  - Counterexamples: `Hypergraph.counterexample_unrestrictedKonig_top_fin_three` and
    `Hypergraph.hasUnrestrictedKonigProperty_top_nat` (`Papers/arxiv-2406.12540/Defs.lean`).
  - Intended definition matching Theorem 1.2 and Aharoni's definition: `Hypergraph.HasKonigProperty`
    (including $C_0 \subseteq \bigcup M_0$), under which Observation 2.4
    (`Hypergraph.HasKonigProperty.hasWeakKonigProperty`), Example 2.5
    (`Hypergraph.not_hasKonigProperty_top_nat`), Proposition 2.6, Proposition 3.1, and Proposition
    3.2 all hold as stated in `arXiv:2406.12540v1`.

---

### 2. Unnumbered Remark Following Definition 2.7 (`arXiv:2406.12540v1`, `main.tex` lines 156–157)

- **Compiled source location (`arXiv:2406.12540v1`)**: Section 2, lines 156–157, immediately
  following Definition 2.7 (`main.tex` lines 150–154).
- **Description**: Lines 156–157 state: *"It is easily seen that any hypergraph satisfying König's
  Property is bipartite."* Even under `Hypergraph.HasKonigProperty` (with $C_0 \subseteq \bigcup M_0$)
  and even for finite connected $2$-uniform simple graphs, a König vertex cover $C_0$ meets every
  edge of $M_0$ in one vertex and misses $V \setminus C_0$ on $M_0$, but can contain both endpoints
  of an edge outside $M_0$. Specifically, consider the connected $6$-vertex triangle-corona (3-sun)
  graph $G$ on `Fin 6` with triangle $\{0, 1\}, \{1, 2\}, \{0, 2\}$ and pendant edges
  $\{0, 3\}, \{1, 4\}, \{2, 5\}$. The perfect matching $M_0 = \{\{0, 3\}, \{1, 4\}, \{2, 5\}\}$ and
  vertex cover $C_0 = \{0, 1, 2\} \subseteq \bigcup M_0$ satisfy $|C_0 \cap e| = 1$ for every
  $e \in M_0$ (with $\nu(G) = 3 = |M_0|$), so $G$ satisfies König's Property, whereas the triangle
  $\{0, 1, 2\}$ prevents any bipartition of $G$. (Note that Proposition 3.2 in Section 3 remains
  unaffected because it assumes König's Property for *all* finite subgraphs of $G$, which rules out
  every odd cycle $C_{2k+1}$.)
- **Formalized counterexample and sharp sufficient conditions**:
  - Counterexample on a connected simple graph on `Fin 6`:
    `Hypergraph.exists_connected_graph_hasKonigProperty_not_isBipartite`
    (`Papers/arxiv-2406.12540/Defs.lean`).
  - Repaired sufficient conditions:
    1. If a vertex cover $C_0 \subseteq V(H)$ contains no nontrivial hyperedge $e \in E(H)$ (i.e.,
       $C_0$ is strongly independent on nontrivial hyperedges), then $D = C_0$ witnesses
       bipartiteness (`Hypergraph.HasKonigProperty.isBipartiteHypergraph_of_exists_isStrongIndep` and
       `Hypergraph.IsVertexCover.isBipartiteHypergraph_of_isStrongIndep` in
       `Papers/arxiv-2406.12540/Defs.lean`).
    2. If $|C \cap e| = 1$ holds for *every* $e \in E(H)$ (the choosability property `(CP)` of
       Definition 4.1), then $H$ is bipartite unconditionally
       (`Hypergraph.HasChoosabilityProperty.isBipartiteHypergraph` in
       `Papers/arxiv-2406.12540/Defs.lean`).
    3. For a simple graph $G$, if every finite edge-set subgraph of $G$ satisfies König's Property
       (or König's Weak Property), then $G$ is bipartite
       (`SimpleGraph.isBipartite_of_forall_finite_spanningSub_hasKonigProperty` and
       `SimpleGraph.forall_finite_spanningSub_hasKonigProperty_iff_isBipartite` in
       `Papers/arxiv-2406.12540/Heritability.lean`).

---

### 3. Proof Notes on Section 4 (`arXiv:2406.12540v1`, `main.tex` lines 348–349 and 384–396)

The theorem and proposition statements in Section 4 hold without modification; two minor points in
the exposition are noted for completeness:

1. **Proposition 4.4 proof (`main.tex` lines 384–396)**: Proposition 4.4
   (`Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`) is true as stated. In the
   proof on line 385, the open sets in the selector product $K = \prod_{e \in E} e$ are written as
   $U(e, e') = \{f \in K : f(e) \in e'\}$ for $e \neq e'$. When a single vertex $x \in C \cap e \cap e'$
   is chosen simultaneously for both $e$ and $e'$, a valid selector $f$ with $f(e) = f(e') = x$
   still witnesses `(CP)` via $C = \mathrm{ran}(f)$ while belonging to $U(e, e')$; for example, on
   the $3$-uniform hypergraph $E = \{\{0, 1, 2\}, \{0, 1, 3\}, \{0, 2, 3\}\}$ on `Fin 4`, $C = \{0\}$
   witnesses `(CP)` even though $\bigcup_{e \neq e'} \{f \in K : f(e) \in e'\} = K$
   (`Hypergraph.counterexample_prop44_selector_cover` in
   `Papers/arxiv-2406.12540/Choosability.lean`). Adding $f(e) \neq f(e')$ to $U(e, e')$, or applying
   Tychonoff compactness directly to indicator maps in $\{0, 1\}^V$ as formalized in
   `Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`, yields a complete proof.
2. **Line 348 wording (`main.tex` lines 348–349)**: The sentence *"every maximal almost disjoint
   family is contained in a maximal almost disjoint (``MAD'') family"* contains a minor typographical
   repetition of *"maximal"*; the intended Zorn extension of every almost disjoint family to an
   inclusion-maximal almost disjoint family is formalized in
   `Topology.IsAlmostDisjointFamily.exists_maximal_superset`
   (`Papers/arxiv-2406.12540/Choosability.lean`).

## Source & Attribution

- **Title**: *Heritability of König's Property from finite edge sets*
- **Authors**: Marc Kaufmann (ETH Zürich) and Dominic van der Zypen (Bern)
- **Source**: [https://arxiv.org/abs/2406.12540](https://arxiv.org/abs/2406.12540) (`arXiv:2406.12540v1`, 2024-06-18; MSC 2010: `05C15`, `05C83`)
- **Copyright**: Copyright © 2024 Marc Kaufmann and Dominic van der Zypen (retained under the source license; the first-named author acknowledges support from Swiss National Science Foundation grant `200021 192079`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2406.12540.lean` and `Papers/arxiv-2406.12540/*.lean`) and companion documentation (`Papers/arxiv-2406.12540/README.md`) constitute an AI-generated formalization adapted from `arXiv:2406.12540v1`, translating the mathematical definitions, theorems, examples, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

---

## Mathematical Scope

This formalization covers all definitions, observations, examples, propositions, and introductory
duality theorems in the compiled source of `arXiv:2406.12540v1`:

- **Section 1 (Theorems 1.1 & 1.2) and Infinite Special Cases**: König's 1931 finite bipartite
  min–max duality theorem
  (`SimpleGraph.IsBipartite.exists_isVertexCover_maximum_isMatching_of_finite`), countable and
  one-sided locally finite infinite bipartite König duality
  (`PaperLib/Combinatorics/InfiniteMatching/KonigDuality.lean`), and Aharoni's 1984 general
  infinite bipartite duality theorem (`SimpleGraph.IsBipartite.hasKonigProperty_toHypergraph`, via
  `PaperLib/Combinatorics/InfiniteMatching/AharoniKonig.lean`).
- **Section 2 (Preliminaries)**: cardinal-valued hypergraph covering number $\nu(H)$
  (`Hypergraph.cardVertexCoverNum`), Observation 2.1 (`Hypergraph.IsMatching.card_le_cardVertexCoverNum`),
  König's Property (`Hypergraph.HasKonigProperty`), König's Weak Property
  (`Hypergraph.HasWeakKonigProperty`), Observation 2.4
  (`Hypergraph.HasKonigProperty.hasWeakKonigProperty`), Example 2.5 on $K_\omega$
  (`Hypergraph.hasWeakKonigProperty_top_nat`, `Hypergraph.not_hasKonigProperty_top_nat`),
  Proposition 2.6 (`Hypergraph.HasWeakKonigProperty.hasKonigProperty_of_cardVertexCoverNum_lt_aleph0`,
  `SimpleGraph.hasKonigProperty_toHypergraph_of_hasWeakKonigProperty`), hypergraph bipartiteness
  (`Hypergraph.IsBipartiteHypergraph`), and the statement-discrepancy counterexamples and sharp
  amended criteria documented in `## Formalization Notes`.
- **Section 3 (Heritability from finite edge sets)**: Proposition 3.1 resolving Aharoni's Problem
  6.7 negatively via the cofinite hypergraph $(\omega, \{A \subseteq \omega : \omega \setminus A \text{ finite}\})$
  (`Hypergraph.hasKonigProperty_spanningSub_cofiniteHypergraphNat`,
  `Hypergraph.not_hasKonigProperty_cofiniteHypergraphNat`), Proposition 3.2 showing finite
  heritability of König's Property on simple graphs and its equivalence with bipartiteness
  (`SimpleGraph.forall_finite_spanningSub_hasKonigProperty_iff_isBipartite`,
  `SimpleGraph.hasKonigProperty_toHypergraph_of_forall_finite_spanningSub`), Example 3.3 on
  $(\omega, [\omega]^\omega)$, Proposition 3.4 (Tychonoff compactness heritability of
  bipartiteness for finite-edge hypergraphs,
  `Hypergraph.isBipartiteHypergraph_of_forall_finite_spanningSub`), and Proposition 3.5 (Zorn +
  cardinal arithmetic + Tychonoff compactness heritability of König's Weak Property for
  finite-edge hypergraphs, `Hypergraph.hasWeakKonigProperty_of_forall_finite_spanningSub`).
- **Section 4 (Other notions of bipartiteness)**: the Choosability Property `(CP)`
  (`Hypergraph.HasChoosabilityProperty`), `(CP)` $\implies$ bipartiteness and equivalence on
  $2$-uniform hypergraphs, Zorn extension of almost disjoint families on $\omega$ to maximal
  almost disjoint (`MAD`) families, an explicit construction of an Erdős–Shelah (1972, Theorem 1.1)
  non-bipartite `MAD` family (`Hypergraph.erdosShelahMadFamily`,
  `Hypergraph.exists_nonBipartite_madFamily`), Example 4.3 showing non-heritability of `(CP)` for
  infinite edges, and Proposition 4.4 proving finite heritability of `(CP)` for finite-edge
  hypergraphs (`Hypergraph.hasChoosabilityProperty_of_forall_finite_spanningSub`).

---

## Module Structure & Section Mapping

| File | Paper Coverage (`arXiv:2406.12540v1`) |
|:--- |:--- |
| `Papers/arxiv-2406.12540/Defs.lean` | Section 2 (Preliminaries: $\nu(H)$, Observations 2.1 & 2.4, Definitions 2.2, 2.3 & 2.7, Example 2.5 on $K_\omega$, Proposition 2.6, Definition 4.1 `(CP)`, and counterexamples/repairs for Definition 2.2 and lines 156–157) |
| `Papers/arxiv-2406.12540/Heritability.lean` | Section 1 (Theorems 1.1 & 1.2) and Section 3 (Propositions 3.1, 3.2, 3.4 & 3.5, Example 3.3 on $(\omega, [\omega]^\omega)$, and countable/locally finite special cases) |
| `Papers/arxiv-2406.12540/Choosability.lean` | Section 4 ($2$-uniform agreement, Definition 4.2, Zorn `MAD` extension, Erdős–Shelah 1972 non-bipartite `MAD` family construction, Example 4.3, and Proposition 4.4) |
| `Papers/arxiv-2406.12540.lean` | Top-level paper umbrella re-exporting `Defs`, `Heritability`, and `Choosability` |
| `## Formalization Notes` | Statement discrepancies, formalization notes, and compiling counterexamples |
