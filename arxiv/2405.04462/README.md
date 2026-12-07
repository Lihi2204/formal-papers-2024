# A Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game*
- **Author(s)**: Matthias Sowa, Anand Srivastav
- **Copyright**: Copyright © 2025 Matthias Sowa, Anand Srivastav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04462 (`arXiv:2405.04462v2`, 2024); DOI: https://doi.org/10.37236/13003; *The Electronic Journal of Combinatorics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all definitions, intermediate remarks/lemmas, and main theorems of
Sowa and Srivastav (`arXiv:2405.04462`, compiled from `C_4-Maker.tex`)
on canonical `Mathlib` (`SimpleGraph`, `SimpleGraph.cycleGraph 4`, `Sym2`, `ZMod`) and `PaperLib`
(`Combinatorics.BiasedMakerWins`, `Combinatorics.MakerWinsBiased`, `Combinatorics.thresholdBias`)
carriers, completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Minor repairable discrepancies in the source arguments—non-integer ceiling effects in the
turn bound of Theorem 2.2 and literal parts (i) and (v) of Lemma 2.7, the missing $e \notin M$
hypothesis in Lemma 2.6 on triangle edges and in the intermediate inclusion step of Lemma 2.7(ii),
and restricting endgame dangerous-edge selection to unclaimed edges $D_a \setminus M$—are documented
with formal counterexamples and sharp repaired proofs in [Formalization Notes](#formalization-notes). Parts (ii),
(iii), and (iv) of Lemma 2.7 hold unweakened under the standing hypotheses via parameter slack in
$\beta' \in (\beta, 1 - \sqrt{c\delta})$. Joint non-vacuity of the standing parameter conditions
and positive integer bias $q \ge 1$ is certified by
`Papers.arxiv_2405_04462.c4_nonvacuity_witness`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers.arxiv_2405_04462.Defs`](Papers/arxiv_2405_04462/Defs.lean) | Def. 2.1, Def. 2.4, strategy & $C_4$ family | `completeEdgeFinset`, `edgeSetToGraph`, `partialMinDegFamily`, `c4WinningFamily`, `IsDegStrategyMove`, `highDegSet`, `threats`, `dangerousEdges`, `directlyDeactivated`, `indirectlyDeactivated`, `activeDangerous` |
| [`Papers.arxiv_2405_04462.PartialMinDegree`](Papers/arxiv_2405_04462/PartialMinDegree.lean) | Theorem 2.2 | `pmd_stopping_state_win_on`, `pmd_stopping_state_win`, `biasedMakerWins_of_degStrategy_on`, `theorem_pmd_game_unrestricted`, `theorem_pmd_game`, `degStrategy_pigeonhole_counterexample` |
| [`Papers.arxiv_2405_04462.Threats`](Papers/arxiv_2405_04462/Threats.lean) | Remark 2.5, Lemma 2.6 | `mem_threats_symm`, `threats_eq_filter_mem`, `card_threats_eq_of_not_mem_c4`, `card_threats_of_not_mem_c4_of_not_mem`, `card_threats_of_not_mem_c4`, `lemma_threats_counterexample`, `insert_threat_mem_c4WinningFamily` |
| [`Papers.arxiv_2405_04462.DangerousEdges`](Papers/arxiv_2405_04462/DangerousEdges.lean) | Lemma 2.7(i)–(vi) | `beta_ineq_of_gt_three_fifths`, `card_breaker_le_of_deg_le`, `card_dangerousEdges_sdiff_ge`, `card_indirectlyDeactivated_bound`, `lemma_dangerous_edges` |
| [`Papers.arxiv_2405_04462.PrimeFieldGraphs`](Papers/arxiv_2405_04462/PrimeFieldGraphs.lean) | $C_4$-free prime-field & affine-incidence graphs | `embedEdges`, `embedEdges_not_mem_c4`, `primeFieldGraph`, `primeFieldGraph_no_common2`, `primeFieldGraph_degree`, `CE2Vert`, `ce2Graph`, `ce2Graph_no_common2` |
| [`Papers.arxiv_2405_04462.ErrataCounterexamples`](Papers/arxiv_2405_04462/ErrataCounterexamples.lean) | Lemma 2.7(i) ceiling counterexample | `lemma_dangerous_edges_i_counterexample` |
| [`Papers.arxiv_2405_04462.IncidenceCounterexample`](Papers/arxiv_2405_04462/IncidenceCounterexample.lean) | Lemma 2.7(v) ceiling counterexample | `lemma_dangerous_edges_v_counterexample` |
| [`Papers.arxiv_2405_04462.C4Game`](Papers/arxiv_2405_04462/C4Game.lean) | Theorem 2.3 & threshold corollary | `c4_two_turn_finish`, `theorem_c4_turns`, `theorem_c4`, `thresholdBias_c4_gt`, `c4_nonvacuity_witness` |
| [`Papers.arxiv_2405_04462`](Papers/arxiv_2405_04462/) | Root export umbrella | Imports all eight paper modules |

## Formalization Notes

Minor repairable discrepancies in Matthias Sowa and Anand Srivastav, *A Constructive Winning
Maker Strategy in the Maker-Breaker $C_4$-Game* (`arXiv:2405.04462`, Electronic Journal of
Combinatorics, 2025, DOI: `10.37236/13003`), relative to `C_4-Maker.tex`:

1. **Non-integer threshold in the pigeonhole turn bound of Theorem 2.2 (`C_4-Maker.tex:93-101`)**:
   - **Literal issue**: The proof of Theorem 2.2 claims that after Maker plays more than
     $(\delta / 2) n^{2-\alpha}$ edges under the $(\delta n^{1-\alpha})$-degree strategy, the
     pigeonhole principle produces a vertex of degree strictly exceeding $\delta n^{1-\alpha}$,
     whereas the strategy only forbids claiming edges with both endpoints of degree $< \delta n^{1-\alpha}$
     and therefore allows vertices to reach integer degree $\lceil \delta n^{1-\alpha} \rceil$.
     When $\delta n^{1-\alpha} \notin \mathbb{Z}$, Maker can play strictly more than
     $(\delta / 2) n^{2-\alpha}$ turns under the unrestricted $d$-degree strategy even before
     winning $\mathcal{F}_{\beta, d}$: [`degStrategy_pigeonhole_counterexample`](Papers/arxiv_2405_04462/PartialMinDegree.lean)
     exhibits a legal $5$-edge sequence on $K_4$ for $d = 2.1$, $\beta = 0.75$ with
     $5 > 2.1 \cdot 4 / 2 = 4.2$, a still-legal next move `s(1, 3)`, and $|X| = 2 < 3$.
   - **Sharp repair**: Under the unrestricted $d$-degree strategy, Maker reaches a winning state in
     at most $\lfloor n \lceil d \rceil / 2 \rfloor$ turns
     ([`theorem_pmd_game_unrestricted`](Papers/arxiv_2405_04462/PartialMinDegree.lean)). Moreover, the stated turn
     bound $\lfloor (\delta / 2) n^{2-\alpha} \rfloor$ holds cleanly by restricting the
     $(\delta n^{1-\alpha})$-degree strategy to a fixed vertex subset $V_0 \subseteq V$ of size
     $\lfloor \gamma n \rfloor$ with $\beta < \gamma < 1$ and $c \delta < (\gamma - \beta)^2$
     ([`theorem_pmd_game`](Papers/arxiv_2405_04462/PartialMinDegree.lean)).

2. **Missing $e \notin M$ hypothesis in Lemma 2.6 (`C_4-Maker.tex:184-195`)**:
   - **Literal issue**: Lemma 2.6 states that if $e = \{v_1, v_2\} \in E(K_n)$
     has $d = \deg_M(v_1) = \deg_M(v_2)$ and $M$ is $C_4$-free, then $|T_e| \in \{d^2 - 1, d^2\}$.
     In the proof, when $N_M(v_1) \cap N_M(v_2) = \{x\}$, the pairs $\{b_1, b_2\}$ with
     $b_1 \in N_M(v_1) \setminus \{x\}$ and $b_2 \in N_M(v_2) \setminus \{x\}$ can still include
     $e$ itself if $e \in M$ (so $v_2 \in N_M(v_1)$ and $v_1 \in N_M(v_2)$), reducing $|T_e|$ to
     $d^2 - 2$. [`lemma_threats_counterexample`](Papers/arxiv_2405_04462/Threats.lean) exhibits $M = E(K_3)$ on
     `Fin 3`, $e = s(0, 1)$, $d = 2$, where $M$ is $C_4$-free and $|T_e| = 2 \notin \{3, 4\}$.
   - **Sharp repair**: Requiring $e \notin M$ restores $|T_e| \in \{d^2 - 1, d^2\}$
     ([`card_threats_of_not_mem_c4_of_not_mem`](Papers/arxiv_2405_04462/Threats.lean)). In general for any
     $e = \{v_1, v_2\} \in E(K_n)$ in a $C_4$-free graph $M$,
     $$|T_e| = \deg_M(v_1)\deg_M(v_2) - |N_M(v_1) \cap N_M(v_2)| - \mathbf{1}_{e \in M}$$
     ([`card_threats_eq_of_not_mem_c4`](Papers/arxiv_2405_04462/Threats.lean)), giving
     $|T_e| \in \{d^2 - 2, d^2 - 1, d^2\}$ when $\deg_M(v_1) = \deg_M(v_2) = d$
     ([`card_threats_of_not_mem_c4`](Papers/arxiv_2405_04462/Threats.lean)).

3. **Ceiling slack and $e \notin M$ gaps in Lemma 2.7 and the proof of Theorem 2.3 (`C_4-Maker.tex:197-267`)**:
   - **Literal issues**:
     (a) `C_4-Maker.tex:173` writes $\deg_M(v) = \delta n^{2/3}$ (typo for $\ge \lceil \delta n^{1/3} \rceil$).
     (b) `C_4-Maker.tex:213-214` and `218` deduce $|B| \le \frac{c\delta}{2} n^2$ and
         $\deg_M(v) \le \delta n^{1/3}$ under the unrestricted $\delta n^{1/3}$-degree strategy,
         whereas non-integrality allows $\deg_M(v) \le \lceil \delta n^{1/3} \rceil$ and
         $|M| \le \lfloor n \lceil \delta n^{1/3} \rceil / 2 \rfloor$. Consequently, literal
         Lemma 2.7(i) (`|B| ≤ (c δ / 2) n^2`) fails asymptotically for every valid parameter tuple
         `c > 0`, `δ > 1`, `c δ < 0.16`, `β < 1 - √(cδ)` via Erdős–Rényi prime-field
         graphs ([`lemma_dangerous_edges_i_counterexample`](Papers/arxiv_2405_04462/ErrataCounterexamples.lean)), and
         literal Lemma 2.7(v) (`|B| ≥ |D_i| (1 - c / δ^2 - n^{-2/3})`) fails asymptotically under
         valid standing parameters via composite prime-field and affine-incidence graphs
         ([`lemma_dangerous_edges_v_counterexample`](Papers/arxiv_2405_04462/IncidenceCounterexample.lean)).
     (c) The proof step at `C_4-Maker.tex:215` asserts $\binom{X}{2} \subseteq D$ using Lemma 2.6
         without checking $e \notin M$; similarly, `C_4-Maker.tex:266` selects $e \in D_a$
         (and cites `(v)` instead of `(vi)`) without checking $e \notin M$. Note that Lemma 2.7(ii)
         and (iv) themselves still hold unweakened for large $n$ because $\beta < 1 - \sqrt{c\delta}$
         gives slack $\beta' \in (\beta, 1 - \sqrt{c\delta})$ absorbing $|M| = O(n^{4/3})$ and the
         ceiling term in $|B|$.
   - **Sharp repair**: [`lemma_dangerous_edges`](Papers/arxiv_2405_04462/DangerousEdges.lean) proves parts (ii), (iii),
     and (iv) of Lemma 2.7 unweakened, establishes ceiling-adjusted bounds for parts (i) and (v),
     and strengthens part (vi) to $(D_a \setminus M) \neq \emptyset$, allowing
     [`c4_two_turn_finish`](Papers/arxiv_2405_04462/C4Game.lean) to validly claim an unclaimed edge $e \in D_a \setminus M$
     and force a $C_4$ in at most $2$ more turns.
