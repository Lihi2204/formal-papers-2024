# Forbidden subgraphs generating a finite set of graphs with minimum degree three and large girth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yoshimi Egawa and Michitaka Furuya,
*Forbidden subgraphs generating a finite set of graphs with minimum degree three and large girth*,
`arXiv:2404.10996v1` (`2024-04-16`), built on `SimpleGraph` and related graph carriers from
`Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies encountered while formalizing
Yoshimi Egawa and Michitaka Furuya,
*Forbidden subgraphs generating a finite set of graphs with minimum degree three and large girth*,
`arXiv:2404.10996v1` (`2024-04-16`).

### 1. Index Typo in Section 4 (`\label{lem-Mk-fund1}`, Part (v))

- **Compiled location**: `main.tex`, line 3643 (`arXiv:2404.10996v1`),
  Section 4, Lemma `\label{lem-Mk-fund1}`(v).
- **Printed statement**: Assuming $k = 5$, $u^{(1)}_4 \neq u^{(2)}_4$, and
  $u^{(1)}_2 \notin M_4^w(v)$ in a $\{C_3, C_4\}$-free graph $G$, the printed text writes:
  $$E_G(\{u^{(1)}_2, u^{(1)}_3, u^{(1)}_4\}, \{u^{(2)}_2, u^{(2)}_3, u^{(1)}_4\}) \subseteq \{u^{(1)}_3 u^{(2)}_3, u^{(1)}_4 u^{(2)}_2\}.$$
- **Intended statement**: As shown by the proof immediately following it (which deduces
  $u^{(1)}_2 u^{(2)}_4 \notin E(G)$ from $u^{(1)}_2 \notin M_4^w(v)$ and combines that with
  part (iv)), the final vertex in the second set is $u^{(2)}_4$ rather than $u^{(1)}_4$:
  $$E_G(\{u^{(1)}_2, u^{(1)}_3, u^{(1)}_4\}, \{u^{(2)}_2, u^{(2)}_3, u^{(2)}_4\}) \subseteq \{u^{(1)}_3 u^{(2)}_3, u^{(1)}_4 u^{(2)}_2\}.$$
- **Compiling counterexample (`Papers.arxiv_2404_10996.lem_Mk_fund1_v_printed_counterexample`)**:
  With $u^{(1)}_4$ in the second set, $x = u^{(1)}_3 \in \{u^{(1)}_2, u^{(1)}_3, u^{(1)}_4\}$ and
  $y = u^{(1)}_4 \in \{u^{(2)}_2, u^{(2)}_3, u^{(1)}_4\}$ always form an edge of $Q_1$, yet
  $u^{(1)}_3 \neq u^{(2)}_3$ (by part (ii)), $u^{(1)}_4 \neq u^{(2)}_2$ (also by part (ii)), and
  $u^{(1)}_4 \neq u^{(2)}_3$ (so $x y$ cannot equal $u^{(1)}_3 u^{(2)}_3$ or $u^{(1)}_4 u^{(2)}_2$).
  In `Papers/arxiv_2404_10996/PathSetsT8.lean`, `lem_Mk_fund1_v_printed_counterexample` constructs an
  explicit concrete witness on the $14$-vertex $3$-regular girth-$6$ Heawood graph `heawoodGraph`
  satisfying all standing hypotheses ($G$ finite, connected, $\{C_3, C_4\}$-free,
  $\delta(G) \ge 3$, $v$ and $w$ distinct non-adjacent vertices, $Q_1$ and $Q_2$ induced
  $(v, w; 5)$-paths with $u^{(1)}_2 \neq u^{(2)}_2$, $u^{(1)}_4 \neq u^{(2)}_4$, and
  $u^{(1)}_2 \notin M_4^w(v)$) where the edge $u^{(1)}_3 u^{(1)}_4$ violates the literally
  printed inclusion.
- **Formalized correction**: `Papers.arxiv_2404_10996.lem_Mk_fund1_v` (and the bilateral
  specialization `lem_Mk_fund1_v_both`) in `Papers/arxiv_2404_10996/PathSetsT8.lean` prove the
  intended statement with $u^{(2)}_4$ in the second set, which holds unconditionally under the
  stated hypotheses.

## Source & Attribution

- **Title**: *Forbidden subgraphs generating a finite set of graphs with minimum degree three and large girth*
- **Author(s)**: Yoshimi Egawa, Michitaka Furuya
- **Copyright**: Copyright © 2024 Yoshimi Egawa, Michitaka Furuya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10996 (`arXiv:2404.10996v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Algorithmic vs. structural content in Section 1.1**: The polynomial-time and linear-time
  complexity assertions in Section 1.1 (testing bipartiteness, computing $\chi(G_i)$ in $O(2^s s)$
  time via Björklund–Husfeldt–Koivisto, and finding a peeling sequence in polynomial time) are
  complexity-theoretic motivation rather than formalized Turing-machine bounds; the mathematical
  structural reduction $\chi(G) = \max\{\chi(G - \{u_1,\dots,u_m\}), 3\}$ with component orders
  bounded by a constant $s = s(T)$ and $3$-colorability of $\{C_3, C_4, P_8\}$-free graphs are
  formalized in full.
- **Minor statement adjustments**: All mathematical statements match `arXiv:2404.10996v1` verbatim,
  except for one index typo in Section 4 (`\label{lem-Mk-fund1}`(v)), documented with a compiling
  counterexample in `## Formalization Notes`, and one prose label typo `T_n(0,\dots,0)` for `S_n(0,\dots,0)`
  in Section 2 (remarked in `Trees.lean`).

## Main Theorems

- `Papers.arxiv_2404_10996.thm_diam7_noncat` / `thm_diam7_noncat_ind` (`MainTheorem.lean`):
  For every finite non-caterpillar tree $T$ with $\mathrm{diam}(T) \ge 7$, the family
  $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ of finite connected $\{C_3, C_4, T\}$-free simple graphs
  with minimum degree at least $3$ is finite up to isomorphism if and only if $T$ is a subgraph
  (equivalently, induced subgraph) of $T_8^{(1)}$, $T_8^{(2)}$, or $T_9$.
- `Papers.arxiv_2404_10996.thm_nec_1` / `thm_nec_1_ind` (`Necessity.lean`): Necessity half via
  Kochol's cubic large-girth family (`lem_nec_1`) and host families $H^{(1)}_s$–$H^{(4)}_s$.
- `Papers.arxiv_2404_10996.prop_diambound` (`DiamBound.lean`): Diameter upper bounds
  ($< 20$, $< 16$, $< 12$) for connected $\{C_3, C_4\}$-free graphs of minimum degree at least $3$
  omitting $T_8^{(1)}$, $T_8^{(2)}$, and $T_9$, respectively.
- `Papers.arxiv_2404_10996.prop_maxdegbound` (`MaxDegT9.lean`): Maximum-degree upper bounds
  ($< 943218$, $< 190375$, $< 197433$) for connected $\{C_3, C_4\}$-free graphs of minimum degree at
  least $3$ omitting $T_8^{(1)}$, $T_8^{(2)}$, and $T_9$, respectively.
- `Papers.arxiv_2404_10996.thm_P8_free` (`P8Free.lean`): Chudnovsky–Stacho classification showing
  every finite connected $\{C_3, C_4, P_8\}$-free graph with minimum degree at least $3$ is
  isomorphic to the Petersen graph, the Heawood graph, or the contracted Heawood graph, hence
  $3$-colorable, and `colorable_three_of_isC3C4Free_of_not_pathGraph_eight` for general finite
  $\{C_3, C_4, P_8\}$-free graphs.
- `Papers.arxiv_2404_10996.exists_uniform_component_bound_chromatic_peeling`
  (`ChromaticPeeling.lean`): Chromatic vertex-peeling reduction to bounded-order components when
  $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ is finite.

## Module Map

- `Papers/arxiv_2404_10996.lean`: Top-level module re-exporting the 23 paper modules.
- `Papers/arxiv_2404_10996/Basic.lean`: `IsC3C4Free`, minimum-degree helpers, tree subgraph vs.
  induced-subgraph equivalence, `IsInG3Tilde`, `g3TildeClasses` (on `SimpleGraph.FinGraphIso`),
  `IsG3TildeFinite`.
- `Papers/arxiv_2404_10996/MooreAndPaths.lean`: Moore degree-diameter bound, `IsInducedPathSeq`,
  $(v, w; k)$-path sets $M_k^w(v)$, distance spheres $N_i(w)$, $N_{\ge k}(w)$, and $L(X)$.
- `Papers/arxiv_2404_10996/Trees.lean`: Caterpillar bridge, pendant attachments, $T_n$, $T_9$,
  $S_n$, $S_7(1,0,1)$, $S_8$-variants, $T_8^{(1)}$, $T_8^{(2)}$, trees, diameters, and
  non-caterpillar witnesses.
- `Papers/arxiv_2404_10996/AuxTrees.lean`: $T_n^*$, $T_8^*$, $T_9^*$, $S_8^{(1)}$, $S_8^{(2)}$,
  $T_8^*(p_1, p_2)$, and tuple-based induced-subgraph constructors.
- `Papers/arxiv_2404_10996/CubicGirth.lean`: Kochol's lemma on infinitely many $3$-connected
  $3$-regular graphs of girth at least $g$.
- `Papers/arxiv_2404_10996/HostFamily1Base.lean` & `HostFamily1.lean`: Host family $H^{(1)}_s$,
  $P_{10}$-freeness, and diameter $7$/$8$ subtree classification (`lem_nec_H1_1`).
- `Papers/arxiv_2404_10996/HostFamily2.lean`: Host family $H^{(2)}_s$ and
  $\{S_8(0,0,0,1), T_8^*\}$-freeness (`lem_nec_H2_1`).
- `Papers/arxiv_2404_10996/HostFamilies34.lean`: Host families $H^{(3)}_s$ and $H^{(4)}_s$ and
  exclusions of $S_7(1,0,1)$ (`lem_nec_H3_1`) and $S_8^{(2)}$ (`lem_nec_H4_1`).
- `Papers/arxiv_2404_10996/TreeSqueeze.lean`: Finite-tree squeezes assembling the necessity
  classification into $T_8^{(1)}$, $T_8^{(2)}$, and $T_9$.
- `Papers/arxiv_2404_10996/DiamBound.lean`: Section 3 shortest-path analysis and `prop_diambound`.
- `Papers/arxiv_2404_10996/PathSetsT8.lean`: Section 4 path-intersection lemmas, Ramsey
  independent-set extraction (`cl_lem_Mk_1`, `lem_Mk_1`), and `lem_Mk_2`.
- `Papers/arxiv_2404_10996/PathSetsT9.lean`: Section 4 path-intersection and $T_9$-embedding
  lemmas `lem_Mk_3`, `lem_Mk_4`, and `lem_Mk_5`.
- `Papers/arxiv_2404_10996/MaxDegBase.lean`, `MaxDegT8.lean`, `MaxDegT9.lean`: Section 5
  neighborhood exclusions, cycle-component decomposition of $G[N_2(w)]$, Propositions
  `prop_M81`, `prop_M82`, `prop_M91`, and `prop_maxdegbound`.
- `Papers/arxiv_2404_10996/HeawoodAndPetersen.lean`, `P8FreeFiveBase.lean`,
  `P8FreeGirthFive.lean`, `P8Free.lean`: Petersen, Heawood, contracted Heawood, Chudnovsky–Stacho
  classification (`thm_P8_free`), and $3$-colorability of $\{C_3, C_4, P_8\}$-free graphs.
- `Papers/arxiv_2404_10996/ChromaticPeeling.lean`: Sufficiency of containment in
  $\{T_8^{(1)}, T_8^{(2)}, T_9\}$, sporadic graph witnesses, and chromatic-peeling reduction.
- `Papers/arxiv_2404_10996/Necessity.lean`: Necessity theorem `thm_nec_1` and negative
  non-vacuity witnesses.
- `Papers/arxiv_2404_10996/MainTheorem.lean`: Main theorem `thm_diam7_noncat` and joint
  intended-domain positive and negative non-vacuity witnesses.
