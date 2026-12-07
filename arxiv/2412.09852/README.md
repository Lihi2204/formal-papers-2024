# A Composition of Condorcet Domains (`arXiv:2412.09852v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominic Keehan and Arkadii Slinko, *A composition of Condorcet domains* (`arXiv:2412.09852v1`).

## Source & Attribution

- **Title**: *A composition of Condorcet domains*
- **Author(s)**: Dominic Keehan, Arkadii Slinko
- **Copyright**: Copyright © 2024 Dominic Keehan, Arkadii Slinko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09852 (`arXiv:2412.09852v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every compiled definition, proposition, theorem, small-domain calculation, and example** in `NLjoins.tex` (`arXiv:2412.09852v1`, excluding the inactive `\iffalse...\fi` draft block at lines 442–507), including exact edge characterizations of the covering graphs in Figures 1–9.

- **Repaired source discrepancies**: Six typographical or omission discrepancies in the compiled preprint (affecting the literal statement of Theorem 1 and notations/decompositions in Examples 1, 2, 4, 6, and 9) are documented in [Formalization Notes](#formalization-notes), witnessed by Lean counterexample theorems, and repaired alongside full proofs of all downstream examples.

## Module Architecture

### Reusable Library Foundation (`PaperLib/Combinatorics/CondorcetDomain/`)

- `PaperLib.Combinatorics.CondorcetDomain.LinearOrdering`: universe-polymorphic unbundled strict linear orderings (`CondorcetDomain.LinearOrdering`), reversal, equivalence transport, restriction, deletion (`erase`), `extendBottom` / `extendTop`, `ofEquiv`, and `card_linearOrdering` (`n!`).
- `PaperLib.Combinatorics.CondorcetDomain.Basic`: triple rank positions (`RankPos`, `AtTripleRank`), never-conditions (`SatisfiesNever`, `HasNeverCondition`), strict majority relation (`strictMajorityRel`), Condorcet domains (`IsCondorcet`), Sen's value restriction equivalence (`isCondorcet_iff_forall_hasNeverCondition`), and closure under `restrictSet` / `eraseAlt`.
- `PaperLib.Combinatorics.CondorcetDomain.TripleDomains`: `neverTripleDomain`, the three canonical three-alternative domains `triple31`, `triple32`, `triple33`, cardinality `4`, and uniqueness of never-conditions for four-element domains on a triple.
- `PaperLib.Combinatorics.CondorcetDomain.Properties`: `IsMaximal`, `IsAmple`, `IsCopious`, `HasMaximalWidth`, `isAmple_of_isCopious`, Arrow and Black single-peakedness (`IsArrowSinglePeaked`, `blackSinglePeaked`, `IsBlackSinglePeaked`), `IsSingleCrossing`, `IsBetween`, and `coveringGraph`.

### Paper Modules (`Papers/arxiv_2412_09852/` & `Papers/arxiv_2412_09852.lean`)

- `Papers/arxiv_2412_09852.lean`: public umbrella re-exporting all eight paper submodules.
- `Papers.arxiv_2412_09852.FinPermReflect`: alternative set `Alt n = {1, ..., n}`, `altEquivFin`, `PermTuple3`/`PermTuple4`, and decidable boolean reflection bridges for all domain predicates and covering-graph adjacency.
- `Papers.arxiv_2412_09852.DomainBridge`: equivalence-transport bridges, Black single-peaked maximality/width criteria, and `Alt 4` constructors (`mkAlt4`, `domainAlt4`, `neverDomainAlt4`, `domainAlt4_eq_inter_four_never_of_bool`, `coveringGraph_domainAlt4_exact_edges_of_bool`).
- `Papers.arxiv_2412_09852.NlJoin`: never-last composition `nlJoin`, interior restriction union `joinInterior`, right obstructions `IsRightObstruction`, `isRightObstruction_iff` (Proposition 1), and `nlJoin_isCondorcet` (repaired Theorem 1 Condorcetness).
- `Papers.arxiv_2412_09852.NlJoinProperties`: `nlJoin_isAmple`, `nlJoin_isAmple_of_card`, `nlJoin_isMaximal`, and `nlJoin_isCopious` (repaired Theorem 1 ampleness, maximality, and copiousness).
- `Papers.arxiv_2412_09852.NlJoinNat`: specialization `nlJoinNat` / `joinInteriorNat` to `{1, ..., n}` and computable factor-lifting bridges (`nlJoinNat4_eq_domainAlt4`).
- `Papers.arxiv_2412_09852.SmallDomains`: Section 1 small-domain identities (`small2Join_eq_univ`, `join23_eq_univ`, `triple33_eq_nested_nlJoinNat`, `triple31_ne_nlJoin`, `triple32_ne_nlJoin`) and explicit `Theorem 1` counterexamples (`thm1_condorcet_counterexample`, `thm1_copious_counterexample`, `thm1_literal_interior_subscript_mismatch`).
- `Papers.arxiv_2412_09852.ExamplesPart1`: Section 2 Examples 1–4 (`D_{4,4}`, `D_{4,5}`, `D_{4,6}`, `D_{4,7}`), covering graphs (`edgesFig1`–`edgesFig4`), `D4_4_via_thm1`, and `D_{4,7}` discrepancy proofs (`D4_7_literal_L342_fails`, `D4_7_ne_literal_L375`, `D4_7_literal_L375_not_isCondorcet`).
- `Papers.arxiv_2412_09852.ExamplesPart2`: Section 2 Examples 5–9 (`D_{4,11}`, `D_{4,16}`, `D_{4,17}`, `D_{4,2}`, `D_{4,3}`), covering graphs (`edgesFig5`–`edgesFig9`), converse failure (`thm1_converse_failure`), and discrepancy proofs for Examples 2, 6, and 9.

## Paper-to-Lean Correspondence

| Source Location (`NLjoins.tex`) | Content | Lean Declaration(s) (`Papers.arxiv_2412_09852.*`) |
| :--- | :--- | :--- |
| Sec. 1 (`L102–L115`) | Never-last composition `D₁ ◇ D₂` | `nlJoin`, `nlJoinNat`, `nlJoinNat4_eq_domainAlt4` |
| Sec. 1 (`L117–L127`) | `(1) ◇ (2)`, `D_{3,1}`, `D_{3,2}`, `D_{3,3} = ((1)◇(2))◇((2)◇(3))`, irreducibility | `small2Join_eq_univ`, `domainAlt3_list31_eq_triple31`..`33`, `triple33_eq_nested_nlJoinNat`, `triple31_ne_nlJoin`, `triple32_ne_nlJoin` |
| Def. 1 (`L132–L134`), Prop. 1 (`L136–L150`) | Right obstruction definition and never-condition characterization | `IsRightObstruction`, `isRightObstruction_iff` |
| Thm. 1 (`\label{thm:maxmax}`, `L152–L166`) | Sufficiency for Condorcetness, ampleness, maximality, copiousness (repaired) & counterexamples | `nlJoin_isCondorcet`, `nlJoin_isAmple`, `nlJoin_isMaximal`, `nlJoin_isCopious`, `nlJoinNat_is*`, `thm1_condorcet_counterexample`, `thm1_copious_counterexample`, `thm1_literal_interior_subscript_mismatch` |
| Ex. 1 (`\label{ex:4-SP}`, Fig. 1, `L175–L222`) | Single-peaked `D_{4,4} = D_{3,3}(1,2,3) ◇ D_{3,3}(2,3,4)` | `D4_4*`, `D4_4_eq_blackSinglePeaked`, `D4_4_unique_blackSinglePeaked`, `D4_4_via_thm1`, `coveringGraph_D4_4_adj_iff` |
| Ex. 2 (`\label{ex:4-strange}`, Fig. 2, `L224–L274`) | The Crab `D_{4,5} = D_{3,3}(1,2,3) ◇ D_{3,3}(3,2,4)` | `D4_5*`, `D4_5_isArrowSP`, `D4_5_not_isBlackSinglePeaked`, `D4_5_eq_fourNever`, `D4_5_eq_nlJoin`, `coveringGraph_D4_5_adj_iff` |
| Ex. 3 (Fig. 3, `L276–L325`) | The Sun `D_{4,6} = D_{3,1}(2,1,3) ◇ D_{3,1}(2,4,3)` | `D4_6*`, `D4_6_eq_fourNever`, `D4_6_eq_nlJoin`, `coveringGraph_D4_6_adj_iff` |
| Ex. 4 (Fig. 4, `L327–L377`) | Half Crab half Sun `D_{4,7} = D_{3,1}(2,1,3) ◇ D_{3,3}(2,3,4)` (repaired) | `D4_7*`, `D4_7_eq_fourNever`, `D4_7_eq_nlJoin`, `D4_7_literal_L342_fails`, `D4_7_ne_literal_L375`, `coveringGraph_D4_7_adj_iff` |
| Ex. 5 (Fig. 5, `L379–L427`) | Boring I `D_{4,11} = D_{3,3}(1,2,3) ◇ D_{3,2}(4,2,3)` | `D4_11*`, `D4_11_eq_fourNever`, `D4_11_eq_nlJoin`, `coveringGraph_D4_11_adj_iff` |
| Ex. 6 (Fig. 6, `L429–L543`) | Boring VI `D_{4,16} = D_{3,2}(1,2,3) ◇ D_{3,2}(4,2,3)` (repaired) | `D4_16*`, `D4_16_eq_fourNever`, `D4_16_eq_nlJoin`, `D4_16_ne_literal_L510`, `coveringGraph_D4_16_adj_iff` |
| Ex. 7 (Fig. 7, `L545–L602`) | Boring VII `D_{4,17} = D_{3,1}(2,1,3) ◇ D_{3,2}(4,2,3)` | `D4_17*`, `D4_17_eq_fourNever`, `D4_17_eq_nlJoin`, `coveringGraph_D4_17_adj_iff` |
| Ex. 8 (Fig. 8, `L604–L644`) | The Snake `D_{4,2} = E ◇ D_{3,1}(2,3,4)` & converse failure of Thm. 1 | `D4_2*`, `snakeE*`, `D4_2_isSingleCrossing`, `snake_rightObstruction`, `snake_insert_*`, `thm1_converse_failure`, `coveringGraph_D4_2_adj_iff` |
| Ex. 9 (Fig. 9, `L646–L689`) | The Broken Snake `D_{4,3} = E ◇ D_{3,2}(3,2,4)` | `D4_3*`, `brokenE*`, `brokenSnake_rightObstruction`, `brokenSnake_insert_*`, `brokenE_not_subset_list32`, `brokenE_subset_*`, `coveringGraph_D4_3_adj_iff` |

## Formalization Notes

All line citations below refer to `NLjoins.tex` (`arXiv:2412.09852v1`, compiled scope; the inactive `\iffalse...\fi` block at `L442–L507` is excluded). All counterexample and repaired proofs in `Papers.arxiv_2412_09852` depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1 (`\label{thm:maxmax}`, `NLjoins.tex:152–166`)

The printed statement of Theorem 1 has three discrepancies relative to the proof and to finite counterexamples:

1. **Interior domain subscripts (`L154`)**: The statement defines the interior domain as $(\mathcal{D}_1)_{-(n-1)} \cup (\mathcal{D}_2)_{-1}$, whereas the proof (`L159`) deletes the overlapping endpoint from each factor, $(\mathcal{D}_1)_{-1} \cup (\mathcal{D}_2)_{-n}$ on $\{2, \dots, n - 1\}$. For $n \ge 4$, the literal index sets $\{1, \dots, n - 2\}$ and $\{2, \dots, n\}$ differ (`Papers.arxiv_2412_09852.thm1_literal_interior_subscript_mismatch`).
2. **Boundary never-third conditions (`L154–L155`)**: Even with $\mathcal{E} = (\mathcal{D}_1)_{-1} \cup (\mathcal{D}_2)_{-n}$ and no right obstruction of $1$ in $\mathcal{D}_1$ or $n$ in $\mathcal{D}_2$, $\mathcal{D}_1 \diamond \mathcal{D}_2$ need not be Condorcet if $1$ is ranked third in some restriction of $\mathcal{D}_1$ to $\{1, i, j\}$ or $n$ is ranked third in some restriction of $\mathcal{D}_2$ to $\{i, j, n\}$ while the other factor realizes both $ij$ and $ji$. At $n = 4$, taking $\mathcal{D}_1 = \mathcal{D}_{3,3}(1, 2, 3)$ and $\mathcal{D}_2 = \mathcal{D}_{3,3}(2, 4, 3)$ satisfies every literal hypothesis of Theorem 1 (Condorcetness, maximality, ampleness, copiousness, Condorcet interior, and absence of right obstructions), yet $\mathcal{D}_1 \diamond \mathcal{D}_2$ is not Condorcet (hence neither maximal nor copious): `Papers.arxiv_2412_09852.thm1_condorcet_counterexample`. The proof at `L159` implicitly relies on `¬SatisfiesNever D₁ 1 1 i j .third` and `¬SatisfiesNever D₂ n n i j .third` so that `D_{2}|_{i,j,n} ∪ {ijn, jin}` already has size $4$ and `D_{1}|_{i,j,n}` adds no new triples; under those hypotheses, Condorcetness holds unconditionally (`Papers.arxiv_2412_09852.nlJoin_isCondorcet`, `Papers.arxiv_2412_09852.nlJoinNat_isCondorcet`).
3. **Domain size for copiousness (`L155`) and finiteness for maximality (`L155`)**: At $n = 3$, taking $\mathcal{D}_1 = \{12\}$ and $\mathcal{D}_2 = \{23\}$ satisfies all Condorcetness, copiousness, and boundary hypotheses (and produces a Condorcet join of size $2$), yet $\mathcal{D}_1 \diamond \mathcal{D}_2$ is not copious (`Papers.arxiv_2412_09852.thm1_copious_counterexample`). The proof (`L162–L165`) derives $j N_{\{1, j, n\}} 3$ for $1 < j < n$ using ampleness (or $4 \le n$, which implies ampleness from copiousness on non-trivial triples). Maximality also uses finiteness of the alternative set (`[Finite α]`). These sharp repaired hypotheses are proved in `Papers.arxiv_2412_09852.nlJoin_isAmple`, `Papers.arxiv_2412_09852.nlJoin_isMaximal`, and `Papers.arxiv_2412_09852.nlJoin_isCopious`.

### 2. Example 1 (`\label{ex:4-SP}`, `NLjoins.tex:216–218`)

Lines 216–218 mix alternative labels $a, b, c, d$ with $1, 2, 3, 4$ and write $\mathcal{D}_{4,1}$ at `L218` for $\mathcal{D}_{4,4}$ (the single-peaked domain). The formalization in `ExamplesPart1.lean` proves all claims for `D4_4` (`D4_4_eq_blackSinglePeaked`, `D4_4_unique_blackSinglePeaked`, `D4_4_via_thm1`).

### 3. Example 2 (`\label{ex:4-strange}`, `NLjoins.tex:240–244`)

Lines 240, 242, and 244 write $\mathcal{D}_{4,2}$ instead of $\mathcal{D}_{4,5}$ ("The Crab") when identifying the maximal domain defined by $\{2N_{\{1,2,3\}}3, 2N_{\{1,2,4\}}3, 3N_{\{1,3,4\}}3, 2N_{\{2,3,4\}}3\}$ and noting copiousness (whereas Example 8 defines $\mathcal{D}_{4,2}$ as "The Snake"). While $\mathcal{D}_{4,2}$ happens to be copious (`Papers.arxiv_2412_09852.D4_2_isCopious`), `D4_2` violates $2N_{\{2,3,4\}}3$ (`Papers.arxiv_2412_09852.D4_2_not_never_2_234_3`) and differs from that four-never domain (`Papers.arxiv_2412_09852.D4_2_ne_crab_fourNever`), whereas `D4_5` matches the matrix, never-conditions, and copiousness (`Papers.arxiv_2412_09852.D4_5_eq_fourNever`, `Papers.arxiv_2412_09852.D4_5_isCopious`).

### 4. Example 4 (`NLjoins.tex:327–377`; `\label{fig:b-ladder}` at `L371`; errata at `L342, 375`)

1. **Swapped never-conditions (`L342`)**: Line 342 lists $\{3N_{\{1,2,3\}}1, 1N_{\{1,2,4\}}3, 1N_{\{1,3,4\}}3, 2N_{\{2,3,4\}}3\}$ for $\mathcal{D}_{4,7}$. Every one of these four conditions fails on $\mathcal{D}_{4,7}$ (`3124` violates $3N_{\{1,2,3\}}1$, and `4321` violates the other three): `Papers.arxiv_2412_09852.D4_7_not_literal_L342_1`..`4` and `Papers.arxiv_2412_09852.D4_7_literal_L342_fails`. The true defining never-conditions are $\{1N_{\{1,2,3\}}1, 2N_{\{1,2,4\}}3, 3N_{\{1,3,4\}}3, 3N_{\{2,3,4\}}3\}$ (`Papers.arxiv_2412_09852.D4_7_eq_fourNever`).
2. **Factor typo (`L375`)**: Line 375 writes $\mathcal{D}_{4,7} = \mathcal{D}_{3,1}(2, 1, 3) \diamond \mathcal{D}_{3,1}(2, 3, 4)$. That join is not Condorcet (`Papers.arxiv_2412_09852.D4_7_literal_L375_not_isCondorcet`) and differs from $\mathcal{D}_{4,7}$ (`3421 ∈ D4_7`, `Papers.arxiv_2412_09852.D4_7_ne_literal_L375`). Replacing the right factor by $\mathcal{D}_{3,3}(2, 3, 4)$ yields exact equality (`Papers.arxiv_2412_09852.D4_7_eq_nlJoin`).

### 5. Example 6 (`NLjoins.tex:510`)

Line 510 writes $\mathcal{D}_{4,16} = \mathcal{D}_{3,3}(1, 2, 3) \diamond \mathcal{D}_{3,2}(4, 2, 3)$. That join equals $\mathcal{D}_{4,11}$ (Example 5, `Papers.arxiv_2412_09852.D4_11_eq_nlJoin`) and omits `1324 ∈ D_{4,16}` (`Papers.arxiv_2412_09852.D4_16_witness_not_in_literal_L510`, `Papers.arxiv_2412_09852.D4_16_ne_literal_L510`). The correct decomposition uses $\mathcal{D}_{3,2}(1, 2, 3)$ on the left (`Papers.arxiv_2412_09852.D4_16_eq_nlJoin`).

### 6. Example 9 (`NLjoins.tex:659`)

Line 659 states that the non-maximal left factor $E = \{132, 312, 321\}$ of $\mathcal{D}_{4,3}$ ("The Broken Snake") satisfies $E \subseteq \mathcal{D}_2 = \{123, 132, 231, 321\}$ (referring to $\mathcal{D}_{3,2}$). However, `312 ∉ D_{3,2}` (`Papers.arxiv_2412_09852.brokenE_witness_not_in_list32`, `Papers.arxiv_2412_09852.brokenE_not_subset_list32`). The maximal three-alternative supersets containing $E$ are instead $\mathcal{D}_{3,1}(1, 2, 3)$ (`Papers.arxiv_2412_09852.brokenE_subset_triple31`) and $\mathcal{D}_{3,3}(1, 3, 2)$ (`Papers.arxiv_2412_09852.brokenE_subset_triple33_132`).
