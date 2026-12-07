# On the Structure and Generators of the $n$th-Order Chromatic Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ethan Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`). Every definition, construction, lemma, proposition, theorem, and small-order enumeration in `arXiv:2401.06095v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records two repairable statement discrepancies encountered when formalizing Ethan Yi-Heng Liu, *On the Structure and Generators of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`). In both cases, the literal phrasing in the source text is formalized alongside a standard-Lean-axioms counterexample on the genuine carriers, and the intended mathematical formulation is proved together with all downstream results of the paper.

---

### 1. Section 3.3, Definition of the Chromatic Basis $B_n$ (`main.tex:628-630`, `arXiv:2401.06095v1`)

- **Source text (`main.tex:628-630`)**:
  > *"Let $B_n \subset \mathcal{G}_n$ be the set of all $n$th-order chromatic diagrams without inner edges."*
  Immediately afterward (`main.tex:632-634`), Proposition 3.6 states that $B_n$ is a linear basis of $\mathcal{C}_n$, and Section 4 (`main.tex:776-995`) proves a bijection $\alpha : B_n \to P_{2n}$ onto singleton-free noncrossing partitions of $2n$ points (`|B_3| = 15` in `main.tex:638-769`).
- **Discrepancy under the literal definition**:
  In Section 2.4 (`main.tex:389`) and Section 3.1–3.2 (Definition 3.2(3) and Proposition 3.4(4)), $\mathcal{G}_n$ explicitly includes chromatic diagrams containing zero-valent isolated inner vertices, as well as vertexless closed circles (which arise under vertical stacking), $1$-valent inner vertices (incident to a single outer edge), and $2$-valent inner vertices (incident to two outer edges). None of those configurations uses an inner edge (an edge between two inner vertices, `main.tex:432`), so all of them satisfy the literal no-inner-edges condition (`Papers.arxiv_2401_06095.ChromaticDiagram.HasNoInnerEdges`). Consequently:
  1. The subtype `{G : ChromaticDiagram n // G.HasNoInnerEdges}` is infinite for every $n \ge 0$, witnessed by adding arbitrarily many zero-valent isolated inner vertices to `verticalIdentity n` (`Papers.arxiv_2401_06095.instInfiniteHasNoInnerEdges`).
  2. For every $n \ge 1$, the image of `{G : ChromaticDiagram n // G.HasNoInnerEdges}` in `ChromaticAlgebra n` fails to be linearly independent over $\mathbb{C}((Q))$, because the chromatic relations $(1)$–$(3)$ imply that adding a zero-valent isolated vertex leaves a diagram's class in $\mathcal{C}_n$ unchanged (`Papers.arxiv_2401_06095.diagramClass_addIsolatedVertex`), yielding a nontrivial linear dependence (`Papers.arxiv_2401_06095.not_linearIndependent_hasNoInnerEdges`).
- **Resolution**:
  Consistent with Figure 5 (`B_3`, `main.tex:638-769`) and the Section 4 bijection with singleton-free noncrossing partitions (`main.tex:899-912`, where inner vertices correspond to blocks of size $\ge 3$ and blocks of size $2$ are direct outer strands without inner vertices), `Papers.arxiv_2401_06095.ChromaticDiagram.IsBasisDiagram` and `Papers.arxiv_2401_06095.ChromaticBasisDiagram` define $B_n$ as the set of chromatic diagrams in $\mathcal{G}_n$ with no inner edges, zero isolated inner vertices, zero circles, and every active inner vertex of valency at least $3$. On this carrier, Proposition 3.6 (`Papers.arxiv_2401_06095.chromaticBasis`), Lemma 4.7 (`Papers.arxiv_2401_06095.alphaEquiv`), Theorem 1 (`Papers.arxiv_2401_06095.finrank_chromaticAlgebra`), and Theorem 2 (`Papers.arxiv_2401_06095.adjoin_generatorSet_eq_top`) all hold unconditionally.

---

### 2. Section 4, Indexing of the Riordan Recurrence (`main.tex:997-999`, `arXiv:2401.06095v1`)

- **Source text (`main.tex:997-999`)**:
  > *"The Riordan numbers $R_n$ are an integer sequence given by $R_1 = 1$, $R_2 = 0$, and $(n + 1) R_n = (n - 1)(2 R_{n - 1} + 3 R_{n - 2})$ for all $n \ge 3$."*
  Remark 4.9 (`main.tex:1001-1003`) simultaneously characterizes $R_n$ as the difference between the central trinomial coefficient and its predecessor in $(1 + x + x^2)^n$ (citing OEIS A005043), and Theorem 1 / Figure 8 (`main.tex:780-782, 1006-1024`) state $|B_n| = R_{2n}$ with $R_2 = 1, R_4 = 3, R_6 = 15, \dots$.
- **Discrepancy under the literal $1$-indexed recurrence**:
  Pairing the $1$-indexed initial values $R_1 = 1, R_2 = 0$ ($n \ge 3$) with the unshifted $0$-indexed coefficient $(n + 1) R_n = (n - 1)(2 R_{n - 1} + 3 R_{n - 2})$ yields $(3 + 1) R_3 = (3 - 1)(2 \cdot 0 + 3 \cdot 1)$, i.e., $4 R_3 = 6$, which has no integer solution (`Papers.arxiv_2401_06095.not_exists_isOneIndexedUnshiftedRiordanSeq`), and furthermore sets $R_2 = 0$ whereas $|B_1| = R_2 = 1$ in Figure 8 (`main.tex:1018`).
- **Resolution**:
  Under the standard $0$-indexed OEIS A005043 convention (`Nat.riordan`, $R_0 = 1$, $R_1 = 0$, and $(n + 1) R_n = (n - 1)(2 R_{n - 1} + 3 R_{n - 2})$ for all $n \ge 2$), the integer recurrence has a unique solution (`Papers.arxiv_2401_06095.existsUnique_isZeroIndexedRiordanSeq`), agrees with the trinomial-difference formula of Remark 4.9 (`Papers.arxiv_2401_06095.riordan_trinomial_diff`), satisfies Bernhart's enumeration $|P_m| = R_m$ (`Papers.arxiv_2401_06095.card_singletonFreeNoncrossingPartition`), and yields $\dim_{\mathbb{C}((Q))}(\mathcal{C}_n) = |B_n| = R_{2n}$ (`Papers.arxiv_2401_06095.finrank_chromaticAlgebra`) matching all eleven entries of Figure 8 (`Papers.arxiv_2401_06095.finrank_chromaticAlgebra_small_orders`).

## Source & Attribution

- **Title**: *On the Structure and Generators of the $n$th-order Chromatic Algebra*
- **Author(s)**: Ethan Yi-Heng Liu
- **Copyright**: Copyright © 2024 Ethan Yi-Heng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06095 (`arXiv:2401.06095v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Boundary indexing convention**: Columns along the bottom and top sides of the rectangular frame are indexed by `Fin n` (`0 ≤ i < n`), corresponding via $i \mapsto i + 1$ to the paper's $1$-indexed convention $1 \le i \le n$; counterclockwise boundary points are indexed by `Fin (2 * n)`.
- **Statement repairs**: Two repairable statement discrepancies in `arXiv:2401.06095v1` — the literal no-inner-edges phrasing of the chromatic basis $B_n$ in Section 3.3 (`main.tex:628-630`) and the $1$-indexed initial conditions paired with the unshifted Riordan recurrence in Section 4 (`main.tex:997-999`) — are formalized alongside explicit counterexamples to the literal phrasings and complete proofs of all downstream theorems on the repaired formulations; see [Formalization Notes](#formalization-notes) above.
- **Open conjectures in Section 5 (`main.tex:1518-1523`)**: At the end of Section 5, the author poses two open minimality conjectures for $E_n$: weak minimality (no proper subset of $E_n$ generates $\mathcal{C}_n$) and strong minimality ($E_n$ attains the minimum cardinality among all generating sets of $\mathcal{C}_n$). As unproven open conjectures of the preprint, they are recorded here in prose rather than declared as `: Prop` items in `Papers/arxiv_2401_06095/`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `PaperLib/Combinatorics/Enumerative/RiordanNumbers.lean` | Reusable Riordan number sequence `Nat.riordan`, trinomial-difference formula, three-term recurrence, alternating binomial-Catalan identities, parity, and exponential lower bounds |
| `Papers/arxiv_2401_06095/Diagram.lean` | Planar ribbon-graph model of $n$th-order chromatic pre-diagrams (`PreDiagram n`), isotopy quotient $\mathcal{G}_n$ (`ChromaticDiagram n`), boundary partitions, and repaired basis carrier $B_n$ (`ChromaticBasisDiagram n`) |
| `Papers/arxiv_2401_06095/PlanarRibbon.lean` | Componentwise Euler-characteristic planarity (`IsComponentPlanar`) and planarity preservation under inner-edge contraction, deletion, and $2$-valent smoothing |
| `Papers/arxiv_2401_06095/Riordan.lean` | Singleton-free noncrossing partitions $P_m$ (`SingletonFreeNoncrossingPartition m`), Bernhart's enumeration $|P_m| = R_m$, small-order table, and recurrence index analysis |
| `Papers/arxiv_2401_06095/PartitionBlocks.lean` | Generator partitions $e_{i,j}^n$, left strand-prepending on partitions, top/bottom/crossing block trichotomy, block-covering relation, and leftmost-block surgical decompositions |
| `Papers/arxiv_2401_06095/Stacking.lean` | Middle-seam contraction graph and vertical stacking `PreDiagram.vcomp` preserving componentwise planarity |
| `Papers/arxiv_2401_06095/StackingIso.lean` | Isotopy congruence and vertical-identity laws for `PreDiagram.vcomp` |
| `Papers/arxiv_2401_06095/StackingMonoid.lean` | Associativity of vertical stacking, `Monoid (ChromaticDiagram n)`, and the free chromatic algebra $\mathcal{F}_n = \mathbb{C}((Q))[\mathcal{G}_n]$ (`FreeChromaticAlgebra n`) |
| `Papers/arxiv_2401_06095/DiagramSurgery.lean` | Planar pre-diagram surgeries (non-loop contraction/deletion, loop deletion, $2$-valent vertex smoothing, edge subdivision, circle/isolated-vertex operations) |
| `Papers/arxiv_2401_06095/BasisBijection.lean` | Canonical labeled adjacency matrices, injectivity and surjectivity of $\alpha : B_n \to P_{2n}$, explicit inverse $\beta : P_{2n} \to B_n$, equivalence `alphaEquiv`, and $|B_n| = R_{2n}$ |
| `Papers/arxiv_2401_06095/ChromaticAlgebra.lean` | Chromatic relation step `ChromaticRelStep n`, quotient algebra $\mathcal{C}_n$ (`ChromaticAlgebra n`), derived edge-case relations $(4)$–$(6)$, and counterexamples on literal `HasNoInnerEdges` |
| `Papers/arxiv_2401_06095/FlowPolynomial.lean` | Tutte nowhere-zero flow polynomial on finite multigraphs (`flowPoly`), deletion-contraction, bridge vanishing, loop evaluation, and $2$-valent series invariance |
| `Papers/arxiv_2401_06095/TransferMatrix.lean` | Catalecticant Hankel determinant of shifted Catalan numbers and nonvanishing determinant of the $Q$-meander Gram matrix over $P_{2n}$ |
| `Papers/arxiv_2401_06095/FlowInvariant.lean` | Dual-graph flow trace functional `chromaticTraceLinear n : ChromaticAlgebra n →ₗ[ChromaticField] ChromaticField`, planar duality pairing on $B_n \times P_{2n}$, and linear independence of $B_n$ |
| `Papers/arxiv_2401_06095/ChromaticBasis.lean` | Spanning reduction into $B_n$, `Module.Basis` construction `chromaticBasis`, $\dim_{\mathbb{C}((Q))}(\mathcal{C}_n) = R_{2n}$, $1 \le n \le 11$ table, and non-equivalence with Fendley–Krushkal's $(1')$–$(3')$ |
| `Papers/arxiv_2401_06095/StrandEmbedding.lean` | Left strand-prepending algebra homomorphisms `prependOneAlgHom` and `prependAlgHom` and order-congruence equivalences `congrAlgEquiv` |
| `Papers/arxiv_2401_06095/VerticalReflection.lean` | Vertical-reflection involution `flipVertPartition` and anti-homomorphism `flipVertAlgHom` / `flipVertLinear` on $\mathcal{C}_n$ |
| `Papers/arxiv_2401_06095/MultiEdgeReduction.lean` | Multi-edge contraction-deletion linear combination `diagramClass_multiEdge` and `diagramClass_deleteMultiEdge` |
| `Papers/arxiv_2401_06095/GeneratorSeam.lean` | Middle-circle vanishing, disjoint-seam generator multiplication, and unified multi-edge seam identity `basisElem_eq_of_generator_multiEdge_seam` |
| `Papers/arxiv_2401_06095/GeneratingSet.lean` | Generator set $E_n$ (`generatorSet n`), cardinality $\binom{n}{2}$, isolated-block removal, all-crossing reduction, and `adjoin_generatorSet_eq_top` |
| `Papers/arxiv_2401_06095.lean` | Top-level umbrella module re-exporting all submodules |

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2401.06095v1`) | Lean Declaration(s) in `Papers.arxiv_2401_06095` |
| :--- | :--- |
| Section 2, Definitions 2.2, 2.4–2.5 ($\mathcal{G}_n$, stacking, $\mathbb{C}((Q))$, $\mathcal{F}_n$) | `PreDiagram`, `ChromaticDiagram`, `instMonoidChromaticDiagram`, `ChromaticField`, `FreeChromaticAlgebra`, `freeChromaticBasis` |
| Section 3.1, Definitions 3.2–3.3 ($I_n$, $\mathcal{C}_n$, relations $(1)$–$(3)$) | `ChromaticRelStep`, `ChromaticAlgebra`, `diagramClass`, `diagramClass_nonLoopInnerEdge`, `diagramClass_loopInnerEdge`, `diagramClass_smoothTwoValentLoop`, `diagramClass_smoothTwoValentEdge` |
| Section 3.2, Proposition 3.4 (relation $(4)$, derived circle/isolated-vertex evaluations) & $(1')$–$(3')$ comparison | `diagramClass_eq_zero_of_hasOneValentInnerVertex`, `diagramClass_addCircle`, `diagramClass_addIsolatedVertex`, `FendleyKrushkalAlgebra`, `fkDiagramClass_subdividedVerticalIdentity1_ne_one`, `not_injective_fkToChromaticAlgHom_one` |
| Section 3.3, Definition 3.5 & Proposition 3.6 ($B_n$ basis of $\mathcal{C}_n$) | `ChromaticDiagram.IsBasisDiagram`, `ChromaticBasisDiagram`, `linearIndependent_basisElem`, `top_le_span_basisElem`, `chromaticBasis`, `card_chromaticBasisDiagram_three` |
| Section 4, Definitions 4.1–4.2 ($P_m$, $\alpha : B_n \to P_{2n}$) | `IsSingletonFree`, `SingletonFreeNoncrossingPartition`, `PreDiagram.boundaryPartition`, `alpha` |
| Section 4, Lemmas 4.3–4.7 (`lem:adjacency-matrix-equivalence`, `lem:injective-partitions`, `lem:surjective-partitions`, `lem:bijective-partitions`) | `canonicalAdjacencyMatrix_eq_iff`, `alpha_injective`, `beta`, `alpha_beta`, `beta_alpha`, `alpha_surjective`, `alpha_bijective`, `alphaEquiv` |
| Section 4, Definition 4.8 & Remark 4.9 (Riordan numbers $R_n$) | `Nat.riordan`, `riordan_three_term_recurrence`, `riordan_trinomial_diff`, `card_singletonFreeNoncrossingPartition`, `existsUnique_isZeroIndexedRiordanSeq` |
| Section 4, Theorem 1 (`thm:dimension`) & Figure 8 (`fig:dimension`) | `card_chromaticBasisDiagram`, `finrank_chromaticAlgebra`, `finrank_chromaticAlgebra_small_orders` |
| Section 5, Definition 5.1, Remark 5.2, Figure 9, Remark 5.10, Figure 10 ($e_{i,j}^n$, $E_n$, $|E_n| = \binom{n}{2}$) | `generatorPartition`, `generatorBasisDiagram`, `generatorElem`, `generatorBasisFinset`, `generatorFinset`, `generatorSet`, `card_generatorFinset`, `generatorBasisFinset_one`, `generatorBasisFinset_two_iff`, `generatorBasisFinset_three_iff`, `card_generatorFinset_small_orders` |
| Section 5, Definitions 5.4–5.5 (top/bottom-isolated & crossing blocks, covering) | `IsBottomIsolatedBlock`, `IsTopIsolatedBlock`, `IsCrossingBlock`, `isolatedBlockCount`, `IsAllCrossing`, `TopBlockCovers`, `BottomBlockCovers`, `BlockCovers` |
| Section 5, Lemma 5.6 (`lem:contraction-deletion-linear-combination`) | `multiEdgeCoeff`, `PreDiagram.contractMultiEdge`, `PreDiagram.deleteMultiEdge`, `diagramClass_multiEdge`, `diagramClass_deleteMultiEdge` |
| Section 5, Lemma 5.7 (`lem:isolated-component-contraction`) | `eq_image_topPt_Icc_of_uncovered_top`, `eq_image_bottomPt_Icc_of_uncovered_bottom`, `basisElem_mem_adjoin_of_uncovered_isolated` |
| Section 5, Lemma 5.8 (`lem:isolated-component-removal`) | `exists_uncovered_isolated_block`, `exists_allCrossing_mem_adjoin_insert` |
| Section 5, Lemma 5.9 (`lem:only-crossing-reduction`) | `exists_leftmost_allCrossing_intervals`, `allCrossing_decomp_eq`, `allCrossing_decomp_bottom_lt_top`, `allCrossing_decomp_top_lt_bottom`, `basisElem_mem_adjoin_generatorSet_union_prepended_of_isAllCrossing` |
| Section 5, Theorem 2 (`thm:chromatic-generating-set`) | `adjoin_generatorSet_eq_top`, `adjoin_empty_chromaticAlgebra_one` |
