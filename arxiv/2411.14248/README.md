# The `dib`-Chromatic Number of Digraphs (`arXiv:2411.14248v1`)

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source `Dib20260309.tex` of Nahid Y. Javier-Nol, Christian Rubio-Montiel, and Ingrid Torres-Ramos, *"The dib-chromatic number of digraphs"*, `arXiv:2411.14248v1`.

### 1. Induced-Subdigraph Monotonicity (Equation (3), Section 1, lines 69–72)

- **Source statement**: Equation (3) asserts that for every induced subdigraph $H$ of a digraph $D$,
  $$dib(H) \leq dib(D).$$
- **Note**: Even for finite loopless symmetric digraphs (which correspond bijectively to simple graphs, on which $dib$ coincides with the classical $b$-chromatic number), $dib$ is not monotone under induced subdigraphs. Specifically, Irving and Manlove (1999) constructed an 8-vertex simple graph $G$ with $b(G) = 2$ containing an induced 6-cycle $C_6$ with $b(C_6) = 3$. Viewing $G$ and $C_6$ as symmetric loopless digraphs yields $dib(H) = 3 > 2 = dib(D)$.
- **Downstream impact**: The proof of Corollary 8 (lines 194–196) invokes Equation (3) to deduce $\lceil x / 2 \rceil \leq dib(T)$ from the existence of an induced transitive subtournament of order $x$ in a tournament $T$.
- **Lean counterexample**: `Papers.arxiv_2411_14248.not_forall_dib_induce_le` in `Papers/arxiv_2411_14248/Basic.lean` constructs the 8-vertex symmetric loopless digraph `irvingManloveDigraph` (`dib = 2`) and its 6-vertex induced subdigraph `irvingManloveSubdigraph` (`dib = 3`).
- **Amended formalization**: In `Papers/arxiv_2411_14248/Tournaments.lean`, `IsTournament.ceil_div_two_le_dib_of_isAcyclic_induce_le_four` proves $\lceil |S| / 2 \rceil \leq dib(T)$ unconditionally whenever $|S| \leq 4$, yielding unconditional proofs of Corollary 8 (`IsTournament.le_two_mul_chromaticNumber_mul_dib_of_mais_le_four`) for tournaments with $\mathcal{A}(T) \leq 4$ and of the strong-component corollary (`IsTournament.ceil_sccCard_div_two_le_dib_of_le_four`) for $k \leq 4$ components, alongside the general conditional forms (`IsTournament.le_two_mul_chromaticNumber_mul_dib_of_subtournament_bound`, `IsTournament.ceil_sccCard_div_two_le_dib_of_subtournament_bound`, and `IsHero.dib_theta_of_subtournament_bound`).

### 2. Overlapping Positive and Negative Bases with Digons (Theorems 14 & 15, Section 4, lines 252–272)

- **Source statement**: Theorem 14 (lines 252–254) states that for any digraph $D$ with $\Delta(D) = \Delta$ containing $(\Delta + 1)$-element sets $B^+ = \{u_1, \dots, u_{\Delta+1}\}$ with $\deg^+(u_i) = \Delta$ and $B^- = \{v_1, \dots, v_{\Delta+1}\}$ with $\deg^-(v_i) = \Delta$ such that $d(x, y) \geq 4$ for all distinct $x, y \in B^+ \cup B^-$, one has $dib(D) = \Delta + 1$. Theorem 15 (lines 265–267) deduces $dib(D) = r + 1$ for every $r$-regular digraph with $r \geq 2$ and $|V(D)| \geq 8 r^4$.
- **Note**: In the proof of Theorem 14 (lines 256–260), the construction aligns $u_i = v_i$ for $1 \leq i \leq |B^+ \cap B^-|$ and assigns color $i$ to $u_i = v_i$, then bijects $N^+(u_i)$ onto $\{1, \dots, \Delta + 1\} \setminus \{i\}$ and colors the remaining uncolored vertices of $N^-(v_i)$ from $\{1, \dots, \Delta + 1\} \setminus \{i\}$. When $D$ contains symmetric digons and $u_i = v_i \in B^+ \cap B^-$, no acyclic $3$-coloring of the closed $1$-neighborhood $N[u_i]$ can make $u_i$ simultaneously a $b^+$-vertex and a $b^-$-vertex: on the $4$-vertex loopless digraph with arc set $\{(0, 1), (1, 0), (0, 2), (3, 0), (2, 3), (3, 2)\}$, one has $\Delta = 2$ and $\deg^+(0) = \deg^-(0) = 2$, yet every $3$-coloring making $0$ both a $b^+$-vertex and a $b^-$-vertex induces either the monochromatic $2$-cycle $0 \to 1 \to 0$ or the monochromatic $2$-cycle $2 \to 3 \to 2$. Moreover, in Theorem 15 (lines 269–271), selecting $2(r + 1)$ vertices at pairwise weak distance $\geq 4$ so that $B^+$ and $B^-$ are disjoint requires $(2(r + 1) - 1) B < |V(D)|$, where $B = 1 + 2r + 2r(2r - 1) + 2r(2r - 1)^2 < 8 r^3$, which holds for $|V(D)| \geq 8 r^3 (2r + 1)$ (whereas $|V(D)| \geq 8 r^4$ suffices for $r + 1$ vertices in oriented $r$-regular digraphs).
- **Lean counterexample**: `Papers.arxiv_2411_14248.not_exists_acyclicColoring_bPlus_bMinus_zero` in `Papers/arxiv_2411_14248/WeakDistance.lean` constructs the $4$-vertex loopless gadget `overlappingVertexGadget` ($\Delta = 2$, $\deg^+(0) = \deg^-(0) = 2$) and proves that no acyclic $3$-coloring makes vertex `0` simultaneously a `b⁺`-vertex and a `b⁻`-vertex.
- **Amended formalization**: In `Papers/arxiv_2411_14248/Regular.lean`, we prove both sharp amended forms of Theorem 14:
  - `dib_eq_minMaxDegree_add_one_of_disjoint_bases` for arbitrary finite loopless digraphs when $B^+ \cap B^- = \emptyset$, and
  - `IsOriented.dib_eq_minMaxDegree_add_one_of_bases` for oriented (digon-free) digraphs with arbitrary, possibly overlapping $B^+$ and $B^-$.
  Correspondingly, Theorem 15 is formalized as `IsRegularOfDegree.dib_eq_add_one_of_isOriented` for oriented $r$-regular digraphs with $|V(D)| \geq 8 r^4$ and `IsRegularOfDegree.dib_eq_add_one` for general $r$-regular loopless digraphs with $|V(D)| \geq 8 r^3 (2r + 1)$.

## Source & Attribution

- **Title**: *The dib-chromatic number of digraphs*
- **Author(s)**: Nahid Y. Javier-Nol, Christian Rubio-Montiel, Ingrid Torres-Ramos
- **Copyright**: Copyright © 2024 Nahid Y. Javier-Nol, Christian Rubio-Montiel, Ingrid Torres-Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14248 (`arXiv:2411.14248v1`); arXiv math.CO (2024); formalization based on the author-provided LaTeX source `Dib20260309.tex` (2026-03-09).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Authors**: Nahid Y. Javier-Nol, Christian Rubio-Montiel, Ingrid Torres-Ramos
- **Title**: *The dib-chromatic number of digraphs*
- **Source**: `arXiv:2411.14248v1` (`Dib20260309.tex`, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/))
- **Root module**: `Papers.arxiv_2411_14248` (`Papers/arxiv_2411_14248.lean`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope and Mathematical Notes

This formalization covers all definitions, equations, theorems, and corollaries in Sections 1–4 of `arXiv:2411.14248v1` under standard Lean axioms, with two source discrepancies resolved explicitly (see `## Formalization Notes`):

1. **Induced subdigraph monotonicity (Equation 3)**: The inequality `dib(H) ≤ dib(D)` for induced subdigraphs `H` of `D` fails even for finite symmetric digraphs (`not_forall_dib_induce_le`, witnessed by the 8-vertex Irving–Manlove graph containing an induced 6-cycle). Because the paper's proof of Corollary 8 invokes Equation 3, we formalize Corollary 8 and its strong-component and hero-tournament consequences unconditionally for `A(T) ≤ 4` (respectively `≤ 4` strong components) and conditionally on the transitive-subtournament lower bound `⌈A(T) / 2⌉ ≤ dib(T)` in general.
2. **Overlapping bases with symmetric digons (Theorem 14) and large regular digraphs (Theorem 15)**: In the proof of Theorem 14 (`Dib20260309.tex`, lines 256–260), when `u_i = v_i ∈ B⁺ ∩ B⁻` participates in symmetric digons, no acyclic `3`-coloring of `N[u_i]` makes `u_i` simultaneously a `b⁺`-vertex and a `b⁻`-vertex (`not_exists_acyclicColoring_bPlus_bMinus_zero` on `overlappingVertexGadget`). We formalize Theorem 14 both for arbitrary loopless digraphs when `Disjoint B⁺ B⁻` (`dib_eq_minMaxDegree_add_one_of_disjoint_bases`) and for oriented digraphs with arbitrary, possibly overlapping `B⁺` and `B⁻` (`IsOriented.dib_eq_minMaxDegree_add_one_of_bases`), and correspondingly prove Theorem 15 for `n ≥ 8 r⁴` in oriented `r`-regular digraphs (`IsRegularOfDegree.dib_eq_add_one_of_isOriented`) and for `n ≥ 8 r³ (2r + 1)` in general loopless `r`-regular digraphs (`IsRegularOfDegree.dib_eq_add_one`).
3. **Concluding remarks**: The small-order database enumeration (`r = 2`, Figure 1) and open conjecture on remaining `2`-regular digraphs in the concluding remarks are outside the formalization scope.

## Section-to-Module Map

| Paper Reference | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Complete colorings, `dac(D)`, `b⁺`/`b⁻`-vertices, `dib(D)`, existence | `Papers.arxiv_2411_14248.Basic` | `IsCompleteColoring`, `dac`, `IsBPlusVertex`, `IsBMinusVertex`, `IsBColoring`, `IsAcyclicBColoring`, `dib`, `exists_bColorable` |
| Section 1, Eq. (1) | Sandwich inequality `dc(D) ≤ dib(D) ≤ dac(D)` | `Papers.arxiv_2411_14248.Basic` | `chromaticNumber_le_dib`, `dib_le_dac`, `chromaticNumber_le_dib_le_dac` |
| Section 1, Eq. (2) | Maximum semidegree bound `dib(D) ≤ Δ(D) + 1` | `Papers.arxiv_2411_14248.Basic` | `maxOutDegree`, `maxInDegree`, `minMaxDegree`, `dib_le_minMaxDegree_add_one` |
| Section 1, Eq. (3) | Induced-subdigraph counterexample (`dib(H) ≰ dib(D)`) | `Papers.arxiv_2411_14248.Basic` | `irvingManloveDigraph`, `irvingManloveSubdigraph`, `not_forall_dib_induce_le` |
| Section 1 | Symmetric graphs, complete digraphs `K_n`, converse `D.reverse` | `Papers.arxiv_2411_14248.Basic` | `dib_toDigraph_eq_bChromaticNumber`, `dib_completeSymmetric_eq`, `dib_reverse` |
| Section 2 | Clique lower bound `ω(D) ≤ dc(D)` | `Papers.arxiv_2411_14248.Bounds` | `Digraph.IsClique.injOn_of_isAcyclicColoring`, `cliqueNum_le_chromaticNumber` |
| Section 2, Theorem 1 | Degree-sequence bound `dib(D) ≤ min {t⁺(D), t⁻(D)}` | `Papers.arxiv_2411_14248.Bounds` | `tPlus`, `tMinus`, `tMin`, `dib_le_tPlus`, `dib_le_tMinus`, `dib_le_tMin` |
| Section 2, Theorem 2 | Nordhaus–Gaddum bound `dib(D) + dib(Dᶜ) ≤ n + 1` | `Papers.arxiv_2411_14248.Bounds` | `looplessCompl`, `dib_add_dib_looplessCompl_le` |
| Section 2, Corollary 3 | Independence bound `dib(D) ≤ n - β(D) + 1` | `Papers.arxiv_2411_14248.Bounds` | `IsIndepSet`, `indepNum`, `dib_add_indepNum_le`, `dib_le_sub_indepNum_add_one` |
| Section 2, Theorem 4 | Diachromatic clique bound `dac(D) ≤ (n + ω(D)) / 2` | `Papers.arxiv_2411_14248.Bounds` | `two_mul_dac_le_add_cliqueNum`, `dac_le_add_cliqueNum_div_two` |
| Section 2, Theorem 5 | Acyclic-number dichromatic bounds | `Papers.arxiv_2411_14248.Bounds` | `indepNum_le_mais`, `div_mais_le_chromaticNumber`, `chromaticNumber_le_sub_mais_add_one` |
| Section 2, Corollary 6 | `dac(D) ≤ ⌈n - A(D) / 2⌉` | `Papers.arxiv_2411_14248.Bounds` | `two_mul_dac_le_two_mul_sub_mais_add_one`, `dac_le_ceil_sub_mais_div_two` |
| Section 3, Corollary 7 | Transitive tournaments `dib(T) = ⌈n / 2⌉` | `Papers.arxiv_2411_14248.Tournaments` | `IsTournament.dib_eq_ceil_div_two_of_isTrans`, `IsTournament.dib_real_eq_ceil_div_two_of_isTrans` |
| Section 3, Corollary 8 | Tournament product bound `n ≤ 2 * dc(T) * dib(T)` | `Papers.arxiv_2411_14248.Tournaments` | `IsTournament.le_two_mul_chromaticNumber_mul_dib_of_mais_le_four`, `IsTournament.le_two_mul_chromaticNumber_mul_dib_of_subtournament_bound` |
| Section 3, Corollaries 9 & 10 | Circulant tournaments and interval circulant digraphs | `Papers.arxiv_2411_14248.Tournaments` | `circulantDigraph`, `circulantDigraphIsoCayley`, `dib_circulantDigraph_tournament`, `dib_circulantDigraph_interval` |
| Section 3, Theorem 11 & Corollaries 12–13 | Strong components condensation and hero tournaments | `Papers.arxiv_2411_14248.Tournaments` | `IsTournament.isTournament_condensation`, `IsTournament.isTrans_condensation`, `IsTournament.exists_isAcyclic_induce_sccCard`, `IsHero`, `IsHero.dib_theta_of_subtournament_bound` |
| Section 4 | Weak distance, Note #2 gadget, greedy acyclic extension | `Papers.arxiv_2411_14248.WeakDistance` | `weakEdist`, `closedWeakNeighborhood`, `overlappingVertexGadget`, `not_exists_acyclicColoring_bPlus_bMinus_zero`, `exists_acyclicColoring_extend_of_le_minMaxDegree` |
| Section 4, Theorem 14 | Distance-`≥ 4` bases imply `dib(D) = Δ(D) + 1` | `Papers.arxiv_2411_14248.Regular` | `dib_eq_minMaxDegree_add_one_of_disjoint_bases`, `IsOriented.dib_eq_minMaxDegree_add_one_of_bases` |
| Section 4, Theorem 15 | Large `r`-regular digraphs satisfy `dib(D) = r + 1` | `Papers.arxiv_2411_14248.Regular` | `closedWeakBall`, `card_closedWeakBall_three_le`, `exists_inj_four_le_weakEdist`, `IsRegularOfDegree.dib_eq_add_one`, `IsRegularOfDegree.dib_eq_add_one_of_isOriented` |
