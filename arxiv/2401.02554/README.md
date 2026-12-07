# A Note on the Eigenvalues of Zero Divisor Graphs Associated with Commutative Rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2401.02554v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Bilal Ahmad Rather, *"A note on the eigenvalues of zero divisor graphs associated with
commutative rings"*, `arXiv:2401.02554v2` (`Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`).

All main structural, spectral, energy-bound, energetic-classification, and Zagreb-index results of
`arXiv:2401.02554v2` hold as stated. Below we record three localized notation/statement
discrepancies in compiled displays of `arXiv:2401.02554v2`, together with compiling Lean 4
counterexamples on the paper's canonical carriers and the corresponding amended statements.

*(Note: Theorems 2.2 and 3.3 in `arXiv:2401.02554v2` are quoted statements from Johnson and Sankar
(2023) that Rather provides an explicit counterexample to at $p = 3$; those refutations are
formalized directly as part of the paper's results rather than as errata to `arXiv:2401.02554v2`.)*

---

### 1. Displayed Set-Builder Expressions for Vertex Parts $B$ and $C$ (Section 2, lines 81–82)

- **Source location (`arXiv:2401.02554v2`)**: Section 2, unnumbered display on
  lines 81–82 of `Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`:
  $$B = \bigl\{\, l x^3 + l x^2 \;\big|\; l = 1, 2, \dots, (p - 1) \text{ and } p \nmid l \,\bigr\},$$
  $$C = \bigl\{\, m x^3 + l x^2 + k x \;\big|\; m = 1, 2, \dots, (p - 1) \text{ and } p \nmid m \,\bigr\}.$$
- **Note**: In $B$, reusing the single parameter $l$ for both the $x^3$ and $x^2$
  coefficients yields a subset of cardinality $p - 1$ rather than $|B| = p(p - 1)$ (line 84), and
  omits elements such as $x^2$ listed in Equation (1) (line 104). In $C$, constraining $m \neq 0$
  rather than $k \neq 0$ includes elements with $k = 0$ (such as $x^3 \in A$, whose square is
  $0 \bmod x^4$, so the set is neither disjoint from $A$ nor an independent set) while omitting
  elements with $m = 0, k \neq 0$ (such as $x$, listed first on line 105).
- **Lean counterexample**: `Papers.arxiv_2401_02554.counterexample_displayed_partB_partC_three` in
  `Papers/arxiv_2401_02554/RingStructure.lean` verifies on the canonical ring
  `Papers.arxiv_2401_02554.ModXPowFour 3` ($p = 3$) that the literal $l x^3 + l x^2$ set has
  cardinality $2 \neq 3(3 - 1) = 6$, and that the literal $m \neq 0$ set is not an independent set
  in `SimpleGraph.zeroDivisorGraph (Papers.arxiv_2401_02554.ModXPowFour 3)`.
- **Amended definition**: Following lines 84–108 of `arXiv:2401.02554v2`,
  `Papers.arxiv_2401_02554.zeroDivisorPartB p` consists of nonzero zero divisors $l x^3 + k x^2$
  with $l \in \mathbb{Z}_p$ and $k \in \mathbb{Z}_p^\times$ ($|B| = p^2 - p$,
  `Papers.arxiv_2401_02554.card_zeroDivisorPartB`), and
  `Papers.arxiv_2401_02554.zeroDivisorPartC p` consists of nonzero zero divisors
  $m x^3 + l x^2 + k x$ with $m, l \in \mathbb{Z}_p$ and $k \in \mathbb{Z}_p^\times$
  ($|C| = p^3 - p^2$, independent set `Papers.arxiv_2401_02554.isIndepSet_zeroDivisorPartC`).

---

### 2. Open-Neighborhood Difference vs. Closed-Neighborhood Union in Lemma 2.4 (Section 2, line 243)

- **Source location (`arXiv:2401.02554v2`)**: Lemma 2.4 (line 243 of
  `Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`):
  > *"Suppose $G$ is a graph of order $n$ with vertices $\{v_1, v_2, \dots, v_k\}, (k < n)$
  > satisfying $N(v_i) \setminus \{v_i\} = N(v_j) \setminus \{v_j\}$ for all
  > $i, j \in \{1, 2, \dots, k\}$. Then $G$ has at least $k - 1$ eigenvalues equal to the
  > eigenvalue $-1$."*
- **Note**: In Section 1 (line 54), $N_G(v)$ is defined as the open neighborhood of
  $v$. Because a simple graph is loopless, $v_i \notin N_G(v_i)$, so
  $N_G(v_i) \setminus \{v_i\} = N_G(v_i) = N_G(v_j) = N_G(v_j) \setminus \{v_j\}$ describes
  non-adjacent vertices sharing a common open neighborhood (false twins, which yield eigenvalue $0$
  by Lemma 2.3 rather than $-1$). Eigenvalue $-1$ with multiplicity at least $k - 1$ arises for
  pairwise adjacent vertices sharing the same closed neighborhood
  $N_G(v_i) \cup \{v_i\} = N_G(v_j) \cup \{v_j\}$ (true twins), which is how Lemma 2.4 is applied
  to the cliques $A$ and $B$ in the proof of Theorem 2.5 (lines 273 and 279).
- **Lean counterexample**:
  `Papers.arxiv_2401_02554.counterexample_openNeighbor_sdiff_self_neg_one` in
  `Papers/arxiv_2401_02554/SpectrumEnergy.lean` exhibits the connected graph
  `G = SimpleGraph.pathGraph 3` ($K_{1, 2}$, order $n = 3$) and $S = \{0, 2\}$ ($k = 2 < 3$), where
  $N_G(0) \setminus \{0\} = \{1\} = N_G(2) \setminus \{2\}$, while `(G.adjMatrix ℝ).charpoly = X^3 - 2X`
  has multiplicity $0 < k - 1 = 1$ at $-1$.
- **Formalized statement**:
  `Papers.arxiv_2401_02554.closedNeighbor_eq_le_rootMultiplicity_neg_one` (and
  `Papers.arxiv_2401_02554.closedNeighbor_eq_le_count_neg_one_roots`) in
  `Papers/arxiv_2401_02554/SpectrumEnergy.lean` proves that whenever
  `∀ u ∈ S, ∀ v ∈ S, insert u (G.neighborSet u) = insert v (G.neighborSet v)`, the adjacency
  eigenvalue `-1` has multiplicity at least `S.card - 1`.

---

### 3. Fourth-Summand Degree Subscript in Corollary 3.6(i)–(iv) (Section 3, lines 566–569)

- **Source location (`arXiv:2401.02554v2`)**: Corollary 3.6 (lines 566–569 of
  `Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`).
- **Note**: By Theorem 3.1 (line 484), the
  $(p^3 - p^2)(p - 1) = p^2(p - 1)^2$ edges between $A$ and $C$ connect vertices of degree
  $d_u = p^3 - 2$ in $A$ to vertices of degree $d_w = p - 1$ in $C$ (and there are no edges between
  $B$ and $C$). In Corollary 3.6(i)–(iv), the fourth summand $p^2(p - 1)^2(\cdots)$ writes $d_v$ in
  place of $d_u$ (and in item (iii) writes $d_2$ in place of $d_w$ in the denominator):
  - (i) prints $p^2(p - 1)^2 (d_v d_w)^\alpha$ in place of $p^2(p - 1)^2 (d_u d_w)^\alpha$;
  - (ii) prints $p^2(p - 1)^2 (d_v + d_w)^\alpha$ in place of $p^2(p - 1)^2 (d_u + d_w)^\alpha$;
  - (iii) prints $p^2(p - 1)^2 \bigl(\frac{d_v d_w}{d_v + d_2}\bigr)^\alpha$ in place of
    $p^2(p - 1)^2 \bigl(\frac{d_u d_w}{d_u + d_w}\bigr)^\alpha$;
  - (iv) prints $p^2(p - 1)^2 (d_v^2 + d_w^2)^\alpha$ in place of
    $p^2(p - 1)^2 (d_u^2 + d_w^2)^\alpha$.

  At $\alpha = 1$, $R_1(G) = M_2(G)$ and $\chi_1(G) = M_1(G)$, so items (i) and (ii) as printed
  also disagree with Corollary 3.2 and Remark 3.4 ($M_2 = 5260$, $M_1 = 1616$ at $p = 3$).
- **Lean counterexamples**: On
  `G = SimpleGraph.zeroDivisorGraph (Papers.arxiv_2401_02554.ModXPowFour 3)` at $p = 3$ and
  $\alpha = 1$ ($d_u = 25$, $d_v = 7$, $d_w = 2$), the four theorems in
  `Papers/arxiv_2401_02554/TopologicalIndices.lean` prove:
  - `Papers.arxiv_2401_02554.counterexample_generalRandicIndex_printed_fourth_term`:
    $R_1(G) = 5260 \neq 3964$;
  - `Papers.arxiv_2401_02554.counterexample_generalSumConnectivityIndex_printed_fourth_term`:
    $\chi_1(G) = 1616 \neq 968$;
  - `Papers.arxiv_2401_02554.counterexample_generalInverseSumIndegIndex_printed_fourth_term`:
    $S_1(G) = \frac{4735}{24} \neq \frac{1493}{8}$;
  - `Papers.arxiv_2401_02554.counterexample_generalSomborIndex_printed_fourth_term`:
    $SO_1(G) = 33452 \neq 12716$.
- **Amended statements**:
  `Papers.arxiv_2401_02554.generalRandicIndex_zeroDivisorGraph_modXPowFour`,
  `Papers.arxiv_2401_02554.generalSumConnectivityIndex_zeroDivisorGraph_modXPowFour`,
  `Papers.arxiv_2401_02554.generalInverseSumIndegIndex_zeroDivisorGraph_modXPowFour`, and
  `Papers.arxiv_2401_02554.generalSomborIndex_zeroDivisorGraph_modXPowFour` in
  `Papers/arxiv_2401_02554/TopologicalIndices.lean` prove the exact closed formulas with $d_u$ and
  $d_w$ in the fourth summand for every prime $p$ and every $\alpha \in \mathbb{R}$.

## Source & Attribution

- **Title**: *A note on the eigenvalues of zero divisor graphs associated with commutative rings*
- **Author**: Bilal Ahmad Rather (Department of Mathematical Sciences, College of Science, United
  Arab Emirates University, Al Ain 15551, Abu Dhabi, UAE)
- **Copyright**: Copyright © 2024 Bilal Ahmad Rather, retained under the license below.
- **Source**: https://arxiv.org/abs/2401.02554 — formalized version `arXiv:2401.02554v2`
  (submitted 2024-01-04).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2401_02554.lean`,
  `Papers/arxiv_2401_02554/*.lean`, `Papers/arxiv_2401_02554/README.md`, and
  `## Formalization Notes` constitute an AI-generated Lean 4 formalization adapted from
  `arXiv:2401.02554v2`, translating its mathematical definitions, counterexamples, statements, and
  proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original
  author or copyright holder is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems,
corollaries, and concrete counterexamples in `arXiv:2401.02554v2` (Sections 1–3; Section 4 is a
short prose conclusion). Every result is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using no `megatheorem` axioms and no conditional
conjecture hypotheses.

For any prime $p$, the ring $\mathbb{Z}_p[x]/\langle x^4 \rangle$ is modeled directly as the
quotient ring `Papers.arxiv_2401_02554.ModXPowFour p := Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X ^ 4}`,
and its Anderson–Livingston zero-divisor graph $\Gamma(\mathbb{Z}_p[x]/\langle x^4 \rangle)$ is
modeled as `SimpleGraph.zeroDivisorGraph (Papers.arxiv_2401_02554.ModXPowFour p)` on
`Ring.nonZeroZeroDivisors (Papers.arxiv_2401_02554.ModXPowFour p)` (with all paper-specific
declarations placed in `namespace Papers.arxiv_2401_02554`).

Three localized notation/statement discrepancies in `arXiv:2401.02554v2` (the displayed set-builder
formulas for vertex parts $B$ and $C$ on lines 81–82, the `\setminus` vs. `\cup` neighborhood
condition in Lemma 2.4, and the fourth-summand degree subscript $d_v$ vs. $d_u$ in Corollary
3.6(i)–(iv)) are documented in `## Formalization Notes` alongside compiling counterexamples and
sharp amended theorems.

## Section-to-Module Mapping

| Source section (`arXiv:2401.02554v2`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 & general graph preliminaries | `PaperLib.Combinatorics.SimpleGraph.Energetic`, `PaperLib.Combinatorics.TopologicalIndex.Randic`, `PaperLib.Combinatorics.TopologicalIndex.Parametric` | Graph singularity, simple spectrum, twin eigenvalue multiplicities, complete-graph energy, Gutman's energetic classes (hyperenergetic, borderenergetic, non-hyperenergetic, hypoenergetic), parametric VDB indices ($R_\alpha, \chi_\alpha, S_\alpha, SO_\alpha$), and the Hansen–Vukičević Zagreb ratio property |
| Section 2 (lines 75–186, 265–272; Remark 2.1) | `Papers.arxiv_2401_02554.RingStructure` | Coordinate linear equivalence `(ZMod p)[X]/⟨X⁴⟩ ≃ₗ (Fin 4 → ZMod p)`, unit and zero-divisor characterizations (`p^3 - 1` vertices), partition $A \sqcup B \sqcup C$ of sizes $(p - 1, p^2 - p, p^3 - p^2)$, vertex degrees $(p^3 - 2, p^2 - 2, p - 1)$, clique number $p^2 - 1$, edge count $\frac{1}{2}(p - 1)(3p^3 - p^2 - 2p - 2)$, block-equitable adjacency matrix equivalence, and `p = 3` structural benchmark |
| Section 2 (lines 125–263, 273–469; Lemmas 2.3–2.4, Theorem 2.5, Remark 2.6, Corollary 2.7, Theorem 2.8, Remark 2.9, Proposition 2.10) | `Papers.arxiv_2401_02554.SpectrumEnergy` | Twin multiplicity bounds, explicit `A`/`B`/`C` zero-sum eigenvectors and block-constant quotient eigenvector lift, equitable quotient matrix $Q$ and monic cubic factor $P_p(\lambda)$, full characteristic polynomial $(\lambda + 1)^{p^2 - 3}\lambda^{p^3 - p^2 - 1} P_p(\lambda)$ and root multiplicities, singularity and repeated eigenvalues, `p = 3` refutation of Johnson–Sankar Theorem 3.2, Maclaurin energy lower/upper bounds and equality characterizations, `23.6997 ≤ E(Γ(ℤ₃[x]/⟨x⁴⟩)) ≤ 25.1311`, non-hyperenergeticity ($p \ge 2$), and hypoenergeticity ($p \ge 3$ and all primes $p$) |
| Section 3 (lines 471–573; Theorem 3.1, Corollary 3.2, Remark 3.4, Conjecture 1, Proposition 3.5, Corollary 3.6) | `Papers.arxiv_2401_02554.TopologicalIndices` | Master VDB topological-index formula on $\Gamma(\mathbb{Z}_p[x]/\langle x^4 \rangle)$, closed formulas for $M_1(G)$ and $M_2(G)$, `p = 3` refutation of Johnson–Sankar Theorem 3.4 ($M_2 = 5260 \neq 6008$), unconditional proof of the Hansen–Vukičević inequality $M_1(G)/|V(G)| \le M_2(G)/|E(G)|$, and closed formulas for $R_\alpha, \chi_\alpha, S_\alpha, SO_\alpha$ and classical VDB indices |
| Paper umbrella | `Papers.arxiv_2401_02554` | Public re-export of all paper modules |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2401_02554
```
