# Eccentricity and Algebraic Connectivity of Graphs (`arXiv:2407.02535`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes comparing `Eccentricity_and_algebraic_connectivity_of_graphs.tex`
(`arXiv:2407.02535`) against the Lean 4 formalization in `Papers/arxiv_2407_02535/`. All findings
are verified under standard Lean axioms.

### 1. Diameter Corollary Requires $\mathrm{diam}(G) \ge 2$

- **Source location**: Abstract (lines 57–58) and Introduction (lines 103–106) of
  `Eccentricity_and_algebraic_connectivity_of_graphs.tex`.
- **Source statement**: *"As a corollary, if $d$ denotes the diameter of $G$, then
  $\lambda_2 \ge \frac{4}{(d - 2 + 4/n) n}$."* (In the introduction, derived by setting $\ell = d$
  in `\label{g1}`.)
- **Note**: The main vertex-count inequality `(\ref{g1})` is proved for
  $\ell \ge 3$ (with $\ell = 2$ matching $1 \le \lambda_2$ on connected graphs of diameter $2$).
  Without the hypothesis $d \ge 2$, setting $d = 1$ (i.e. $G = K_n$ with $n \ge 2$) evaluates the
  right-hand side to $\frac{4}{4 - n}$, which:
  - strictly exceeds $a(K_3) = 3$ when $n = 3$ (giving $3 < 4$), and
  - has a vanishing denominator when $n = 4$.
- **Lean counterexample**: `Papers.arxiv_2407_02535.top_fin_three_diam_one_counterexample` in
  `Papers/arxiv_2407_02535/VertexCountBound.lean` proves:
  - `(⊤ : SimpleGraph (Fin 3)).Connected`,
  - `(⊤ : SimpleGraph (Fin 3)).diam = 1`,
  - `(⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3`, and
  - `(⊤ : SimpleGraph (Fin 3)).algebraicConnectivity < 4 / ((1 - 2 + 4 / 3) * 3) = 4`.
- **Formalization resolution**: `Papers.arxiv_2407_02535.four_div_le_algebraicConnectivity_of_two_le_diam`
  adds the explicit sharp guard `2 ≤ G.diam` (handling $d = 2$ via
  `one_le_algebraicConnectivity_of_diam_le_two` and $d \ge 3$ via `(\ref{g1})`), while Mohar's
  bound `Papers.arxiv_2407_02535.four_div_diam_mul_card_le_algebraicConnectivity` holds for all
  connected graphs on nontrivial finite vertex sets (including $d = 1$).

### 2. Standing Domain Conventions Made Explicit

The following hypotheses match the standing mathematical conventions of the paper and Mathlib's
totalized definitions rather than discrepancies in the source text:

- **`[Nontrivial V]` ($|V| \ge 2$)**: Because algebraic connectivity $\lambda_2$ is the *second*
  smallest eigenvalue of $L(G)$, the paper implicitly works on graphs with $n \ge 2$ vertices. On a
  $1$-vertex graph ($K_1$), `eccent` vanishes so $s_\ell(K_1) = 1$, while
  `algebraicConnectivity_of_subsingleton` equals $0$.
- **`G.Connected` for finite-diameter statements**: In the source paper, distances between
  disconnected components are $\infty$ (so $s_\ell(G) = 0$ makes `\label{g1}` and `\label{g2}`
  hold unconditionally on all nontrivial finite graphs, which our theorems preserve without
  requiring connectedness). Because Mathlib totalizes `SimpleGraph.diam` to `0` on disconnected
  graphs, diameter-based corollaries (`four_div_le_algebraicConnectivity_of_two_le_diam`,
  `four_div_diam_mul_card_le_algebraicConnectivity`, Lu's corollary) explicitly take `G.Connected`.

## Source & Attribution

- **Title**: *Eccentricity and algebraic connectivity of graphs*
- **Author(s)**: B. Afshari, M. Afshari
- **Copyright**: Copyright © 2026 B. Afshari, M. Afshari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02535 (`arXiv:2407.02535v2`); DOI: https://doi.org/10.1016/j.disc.2025.114663; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization (`v4.36.0`) proves the main spectral lower bounds on algebraic
connectivity from `Eccentricity_and_algebraic_connectivity_of_graphs.tex`
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms:

1. **Eccentricity count $s_\ell(G)$ and universal-vertex bound (`Defs.lean`)**:
   - Defines `eccentLeCount G l` ($s_\ell(G)$, the number of vertices of eccentricity at most
     $\ell$) and establishes its `Set.ncard` characterization, monotonicity, isomorphism invariance,
     vanishing on disconnected graphs, saturation $s_{\mathrm{diam}(G)}(G) = |V|$ on connected
     graphs, and the distance-power identity $s_1(G^{(\ell)}) = s_\ell(G)$.
   - Proves the universal-vertex lower bound $s_1(G) \le a(G)$
     (`eccentLeCount_one_le_algebraicConnectivity`), exact evaluation $a(\top) = |V|$
     (`algebraicConnectivity_top`), the positive-semidefinite distance-power reduction
     (`div_le_algebraicConnectivity_of_posSemidef_sub_graphPower`), and the diameter-at-most-two
     lower bound $1 \le a(G)$ (`one_le_algebraicConnectivity_of_diam_le_two`).

2. **Edge-count bound and Lu's corollary (`EdgeCountBound.lean`)**:
   - Proves $(1 + \ell(e(G^{(\ell)}) - e(G))) L(G) - L(G^{(\ell)}) \succeq 0$ for all finite simple
     graphs $G$ and all $\ell \in \mathbb{N}$ (`posSemidef_sub_graphPower_of_edgeCount`).
   - Deduces `\label{g2}`:
     $$\frac{s_\ell(G)}{1 + \ell(e(G^{(\ell)}) - e(G))} \le a(G)$$
     both via `Set.ncard` (`eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet`) and via
     `edgeFinset.card` (`eccentLeCount_div_le_algebraicConnectivity_of_edgeCount`).
   - Deduces Lu's complement-edge corollary for connected nontrivial finite graphs:
     $$\frac{|V|}{1 + \mathrm{diam}(G) \cdot e(G^c)} \le a(G)$$
     (`card_div_le_algebraicConnectivity_of_ncard_compl_edgeSet` and
     `card_div_le_algebraicConnectivity_of_compl_edgeFinset`), together with the joint witness
     `pathGraph_four_edgeCountBound_witness` on $P_4$.

3. **Distance-layer cut bound (`CutLayerBounds.lean`)**:
   - Establishes the prefix-cut Laplacian identity `sum_prefixSet_lapMatrix_mulVec` and proves the
     combinatorial distance-layer cut inequality `(\ref{e1})` for $\ell \ge 3$
     (`prefixCutSum_graphPower_le_of_three_le` and `prefixCutSum_graphPower_le_gamma`), resolving
     the $\ell = 3$, $(1, 1)$-layer edge cases via order-preserving cut counting on $A_1 \cup B_1$
     and the $(\ell, 1)$-layer edge cases via a direct cut-shift induction.

4. **Vertex-count bound, diameter corollary, and Mohar's bound (`VertexCountBound.lean`)**:
   - Proves $\left((\ell - 2 + \frac{4}{|V|}) \frac{|V|^2}{4}\right) L(G) - L(G^{(\ell)}) \succeq 0$
     for connected graphs on nontrivial finite vertex sets and $\ell \ge 3$
     (`posSemidef_sub_graphPower_of_three_le`) via the spectral contradiction on an antitone
     permutation of an eigenvector of negative eigenvalue.
   - Deduces `\label{g1}` (`mul_eccentLeCount_div_le_algebraicConnectivity`) for all graphs on
     nontrivial finite vertex sets and all $\ell \ge 3$:
     $$\frac{4 s_\ell(G)}{(\ell - 2 + 4 / |V|) |V|^2} \le a(G).$$
     (The paper's introduction cites the $\ell = 2$ bound $\lambda_2 \ge s_2 / n$ from Afshari
     2023 and merges it with $\ell \ge 3$ in the abstract; the formalization covers the theorem
     proved in the paper at $\ell \ge 3$, while `pathGraph_four_cutSum_two_gt_gamma` verifies that
     the intermediate cut inequality `(\ref{e1})` does not extend to $\ell = 2$.)
   - Proves the diameter corollary (`four_div_le_algebraicConnectivity_of_two_le_diam`) for all
     connected graphs with $\mathrm{diam}(G) \ge 2$ (covering $\mathrm{diam}(G) = 2$ via
     `one_le_algebraicConnectivity_of_diam_le_two`), Mohar's bound $\frac{4}{\mathrm{diam}(G)|V|}
     \le a(G)$ (`four_div_diam_mul_card_le_algebraicConnectivity`) for all connected graphs on
     nontrivial finite vertex sets, the $K_3$ sharpness counterexample at $\mathrm{diam}(K_3) = 1$
     (`top_fin_three_diam_one_counterexample`), and concrete witnesses on $P_3$, $P_4$, and $P_5$.

## Canonical Carriers & Interoperability

- `SimpleGraph`, `SimpleGraph.eccent`, `SimpleGraph.diam`, `SimpleGraph.ediam`,
  `SimpleGraph.edist`, `SimpleGraph.dist`, `SimpleGraph.lapMatrix` (`Mathlib.Combinatorics.SimpleGraph.*`)
- `SimpleGraph.graphPower` (`PaperLib.Combinatorics.SimpleGraph.DistancePower`)
- `SimpleGraph.algebraicConnectivity` (`PaperLib.Combinatorics.SpectralGraph.BoxProduct`)

All declarations in `Papers/arxiv_2407_02535/` live strictly inside `namespace Papers.arxiv_2407_02535`.
See `## Formalization Notes` for statement notes and counterexamples.
